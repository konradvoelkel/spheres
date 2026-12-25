import Lean
import AtlasOfSpheres.AxiomWalk

set_option doc.verso true
set_option doc.verso.suggestions false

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

The walk is `AtlasOfSpheres.AxiomWalk` (`AtlasOfSpheres/AxiomWalk.lean`), shared with
`ArgumentExport.lean`.
-/

open Lean

namespace AxiomAudit

/-- The line of `#print axioms` for a constant with these axioms. -/
def line (c : Name) (axioms : Array Name) : String :=
  if axioms.isEmpty then
    s!"'{c}' does not depend on any axioms"
  else
    s!"'{c}' depends on axioms: [{", ".intercalate (axioms.map toString).toList}]"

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
  let mut state : AtlasOfSpheres.AxiomWalk.State := {}
  for c in a.names do
    let (axioms, s) := (AtlasOfSpheres.AxiomWalk.axiomsOf env c).run state
    state := s
    IO.println (line c axioms)
  return 0
