import Lean

/-!
# The axioms of many declarations, with one cache

A tool, not mathematics: the walk that `#print axioms` does, kept in one state so that many
declarations share it. `lean/AxiomAudit.lean` (the audit of every statement) and
`lean/ArgumentExport.lean` (the proof paths of the proved statements) use it.

Since Lean `v4.38.0-rc1` each `#print axioms`, and each call of `Lean.collectAxioms`, walks the
whole closure of its declaration's dependencies in mathlib and TauCeti anew: one per statement
took about 45 minutes for the atlas. Here each constant is visited once.

The walk is the one of `Lean.CollectAxioms.collect` in Lean's core (whose entry points are not
public): the constants of the type and of the value, the constructors of an inductive type;
constants on a cycle (an inductive type and its constructors) share one result, computed once the
walk returns to the first of them, as in Tarjan's algorithm for strongly connected components. The
programs import the modules with their private data, so every body is loaded; an imported constant
whose body were not loaded would be reported as an axiom under its own name, so a statement
resting on it would not be called proved.
-/

open Lean

namespace AtlasOfSpheres.AxiomWalk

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

instance : Inhabited State := ⟨{}⟩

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

/-- The axioms the constant `c` depends on, sorted by name; the cache of the state grows. -/
def axiomsOf (env : Environment) (c : Name) : StateM State (Array Name) := do
  modify fun s ↦ { s with axioms := {} }
  collect env c
  let r := ((← get).seen.find? c).getD {}
  return r.toList.toArray.qsort (·.toString < ·.toString)

end AtlasOfSpheres.AxiomWalk
