import Lean

/-!
# The axioms of many declarations at once

A program, not part of the library `AtlasOfSpheres`: it is run by the interpreter and loads the
built library at run time.

```
lake env lean --run AxiomAudit.lean [--import MODULE]… [--names FILE] NAME…
```

For each `NAME` it prints the axioms the declaration depends on, one line each, in the words of
`#print axioms`:

```
'NAME' depends on axioms: [AXIOM, …]
'NAME' does not depend on any axioms
```

`scripts/sync_lean_stubs.py --status-from-lean` runs it on every statement of the atlas and every
companion. It replaces one `#print axioms` per declaration: since Lean `v4.38.0-rc1` each
`#print axioms` walks the whole closure of its declaration's dependencies in mathlib and TauCeti
anew, which took about 45 minutes for the atlas. Here one cache serves all declarations, so each
constant is visited once.

The walk is the one of `Lean.CollectAxioms.collect` in Lean's core (whose entry points are not
public): the constants of the type and of the value, the constructors of an inductive type;
constants on a cycle (an inductive type and its constructors) share one result, computed once the
walk returns to the first of them, as in Tarjan's algorithm for strongly connected components. The
modules are imported with their private data, so every body is loaded; an imported constant whose
body were not loaded would be reported as an axiom under its own name, and the audit would not
call its statement proved.
-/

open Lean

namespace AxiomAudit

/-- The state of the walk. -/
structure State where
  /-- The axioms of each constant whose walk is finished. -/
  seen : NameMap NameSet := {}
  /-- The axioms found for the constant being walked. -/
  axioms : NameSet := {}
  /-- The position on `stack` of each constant whose cycle is not finished. -/
  index : NameMap Nat := {}
  /-- The constants whose cycle is not finished, in the order of the walk. -/
  stack : Array Name := #[]
  /-- The lowest position on `stack` reached from the constant being walked. -/
  lowlink : Nat := 0

/-- The union of two sets of names. -/
def union (s t : NameSet) : NameSet :=
  t.foldl (init := s) fun acc n ↦ acc.insert n

/-- Walk the dependencies of the constant `c`, adding its axioms to `State.axioms`. -/
partial def collect (env : Environment) (c : Name) : StateM State Unit := do
  let s ← get
  if let some r := s.seen.find? c then
    set { s with axioms := union s.axioms r }
    return
  if let some i := s.index.find? c then
    -- `c` is on a cycle that is still being walked
    set { s with lowlink := min s.lowlink i }
    return
  let savedAxioms := s.axioms
  let savedLowlink := s.lowlink
  let idx := s.stack.size
  set { s with
    axioms := {}, lowlink := idx, index := s.index.insert c idx, stack := s.stack.push c }
  let walk (e : Expr) : StateM State Unit := e.getUsedConstants.forM (collect env)
  match env.find? c with
  | some (.axiomInfo v) =>
    modify fun s ↦ { s with axioms := s.axioms.insert c }
    walk v.type
  | some (.defnInfo v) => walk v.type *> walk v.value
  | some (.thmInfo v) => walk v.type *> walk v.value
  | some (.opaqueInfo v) => walk v.type *> walk v.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo v) => walk v.type
  | some (.recInfo v) => walk v.type
  | some (.inductInfo v) => walk v.type *> v.ctors.forM (collect env)
  | none => pure ()
  let s ← get
  let result := s.axioms
  if s.lowlink == idx then
    -- `c` is the first constant of its cycle: the result holds for every member
    let members := s.stack.extract idx
    set { s with
      seen := members.foldl (init := s.seen) fun m n ↦ m.insert n result
      index := members.foldl (init := s.index) fun m n ↦ m.erase n
      stack := s.stack.shrink idx }
  modify fun s ↦
    { s with axioms := union savedAxioms result, lowlink := min savedLowlink s.lowlink }

/-- The line of `#print axioms` for a constant with these axioms. -/
def line (c : Name) (axioms : NameSet) : String :=
  if axioms.isEmpty then
    s!"'{c}' does not depend on any axioms"
  else
    let names := (axioms.toList.map toString).toArray.qsort (· < ·)
    s!"'{c}' depends on axioms: [{", ".intercalate names.toList}]"

/-- The command line: the modules to import and the declarations. -/
structure Args where
  modules : Array Name := #[]
  names : Array Name := #[]

/-- Read the command line. -/
partial def parseArgs (a : Args) : List String → IO Args
  | "--import" :: m :: rest => parseArgs { a with modules := a.modules.push m.toName } rest
  | "--names" :: f :: rest => do
    let ls ← IO.FS.lines f
    let ns := ls.filterMap fun l ↦
      if l.trimAscii.isEmpty then none else some l.trimAscii.toString.toName
    parseArgs { a with names := a.names ++ ns } rest
  | n :: rest => parseArgs { a with names := a.names.push n.toName } rest
  | [] => pure a

end AxiomAudit

open AxiomAudit in
/-- Load the modules and print the axioms of every name. Run from the folder `lean/`, under
`lake env`. -/
unsafe def main (args : List String) : IO UInt32 := do
  let a ← parseArgs {} args
  if a.names.isEmpty || a.modules.isEmpty then
    IO.eprintln "usage: lake env lean --run AxiomAudit.lean --import MODULE… [--names FILE] NAME…"
    return 2
  initSearchPath (← findSysroot)
  let env ← importModules (a.modules.map fun m ↦ { module := m }) {} (leakEnv := true)
  let unknown := a.names.filter fun n ↦ !env.contains n
  unless unknown.isEmpty do
    IO.eprintln s!"unknown declarations: {unknown.toList}"
    return 1
  let mut state : State := {}
  for c in a.names do
    let ((), s) := (collect env c).run { state with axioms := {} }
    state := s
    IO.println (line c ((s.seen.find? c).getD {}))
  return 0
