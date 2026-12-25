import Lean
import AtlasOfSpheres.AxiomWalk

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The argument of a proved statement, read from the environment

A program, not part of the library `AtlasOfSpheres`: it is run by the interpreter and loads the
built library at run time.

```
lake env lean --run ArgumentExport.lean [--out FILE] [--import MODULE] [--roots FILE] NAME…
```

For each `NAME` (a declaration, usually a proved theorem of the atlas) it follows the constants of
the statement and of the proof term through _our_ declarations (those of the modules
`AtlasOfSpheres.*`) and stops at every other library. It writes one JSON object:

* `declarations`: for each of our declarations on the way its name, kind, docstring, the
  pretty-printed statement, module, file and lines, the declarations of ours it uses (in the
  statement and in the body, separately) and the leaves it uses;
* `leaves`: for each declaration of another library that one of ours uses directly, its name, kind,
  library, module and docstring;
* `modules`: for each of our modules on the way its file and its module docstrings;
* `roots`: for each `NAME` the declaration and the axioms it depends on;
* `order`: our declarations, each after everything it uses.

The grain is the declaration that a person wrote. A constant that the elaborator made (an
auxiliary proof `foo._proof_1`, a matcher, an equation lemma, a constructor, a projection, a
recursor, a lemma made by an attribute inside another declaration) counts as part of the
declaration it belongs to.

`scripts/argument_page.py` makes a page from the JSON; `lean/STYLE.md` says what the page asks of
the code.
-/

open Lean Meta

namespace ArgumentExport

/-- The first component of the names of our modules. -/
def ourRoot : Name := `AtlasOfSpheres

/-- The module a constant was declared in. -/
def moduleOf? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).bind fun i ↦ env.header.moduleNames[i.toNat]?

/-- Whether a constant is declared in one of our modules. -/
def isOurs (env : Environment) (n : Name) : Bool :=
  (moduleOf? env n).any (·.getRoot == ourRoot)

/-- The library of a module, as the page names it. -/
def libraryOf (m : Name) : String :=
  match m.getRoot with
  | `Mathlib => "mathlib"
  | `TauCeti => "TauCeti"
  | `Init | `Lean | `Std => "Lean"
  | r => r.toString

/-- The file of one of our modules, relative to the repository. -/
def fileOf (m : Name) : String :=
  "lean/" ++ "/".intercalate (m.components.map (·.toString)) ++ ".lean"

/-- A constant that the elaborator made for a declaration, by the shape of its name or its kind. -/
def isAuxiliary (env : Environment) (n : Name) : Bool :=
  (privateToUserName n).isInternalDetail || isAuxRecursor env n || isNoConfusion env n ||
    Meta.isMatcherCore env n || (env.getProjectionFnInfo? n).isSome ||
    match env.find? n with
    | some (.recInfo _) | some (.ctorInfo _) | some (.quotInfo _) => true
    | none => true
    | _ => false

/-- The declaration a constant belongs to by its name and kind alone: the inductive type of a
constructor, a projection or a recursor, and otherwise the nearest prefix of the name that is a
declaration and not auxiliary. `none` if there is none. -/
partial def nameOwner? (env : Environment) (n : Name) : Option Name :=
  match env.find? n with
  | some (.ctorInfo v) => nameOwner? env v.induct
  | some (.recInfo v) => v.all.head?.bind (nameOwner? env)
  | _ =>
    match env.getProjectionFnInfo? n with
    | some info =>
      match env.find? info.ctorName with
      | some (.ctorInfo v) => nameOwner? env v.induct
      | _ => none
    | none =>
      if !isAuxiliary env n then some n
      else if n.isAnonymous then none
      else nameOwner? env n.getPrefix

/-- The lines of a declaration: where it starts (with its docstring), where its name stands, where
it ends. -/
structure Lines where
  /-- The first line of the declaration, with its docstring and attributes. -/
  first : Nat
  /-- The line of the name. -/
  name : Nat
  /-- The last line. -/
  last : Nat
  /-- First line and column, last line and column: for the test of containment. -/
  span : (Nat × Nat) × (Nat × Nat)

/-- Whether the first span lies inside the second and is not equal to it. -/
def Lines.inside (a b : Lines) : Bool :=
  let le (p q : Nat × Nat) : Bool := p.1 < q.1 || (p.1 == q.1 && p.2 ≤ q.2)
  le b.span.1 a.span.1 && le a.span.2 b.span.2 && a.span != b.span

/-- What the program has found so far. -/
structure State where
  /-- For each of our modules, the declarations that have lines and are not auxiliary. -/
  byModule : Std.HashMap Name (Array (Name × Lines)) := {}
  /-- The declaration each of our constants belongs to. -/
  owner : Std.HashMap Name (Option Name) := {}
  /-- Our declarations on the way. -/
  declarations : Std.HashMap Name Json := {}
  /-- Our declarations, each after what it uses. -/
  order : Array Name := #[]
  /-- The declarations being visited (the graph has no cycle; this guards against one). -/
  open_ : NameSet := {}
  /-- The leaves. -/
  leaves : Std.HashMap Name Json := {}
  /-- Our modules on the way. -/
  modules : NameSet := {}
  /-- The namespaces that the source of a module opens. -/
  opens : Std.HashMap Name (Array Name) := {}
  /-- The walk for the axioms of the roots, with one cache for all of them
  (`AtlasOfSpheres.AxiomWalk`). -/
  axiomWalk : AtlasOfSpheres.AxiomWalk.State := {}

/-- The monad of the program. -/
abbrev M := StateRefT State MetaM

/-- The lines of a declaration, if it has any. -/
def lines? (n : Name) : MetaM (Option Lines) := do
  let some r ← findDeclarationRangesCore? n | return none
  return some {
    first := r.range.pos.line
    name := r.selectionRange.pos.line
    last := r.range.endPos.line
    span := ((r.range.pos.line, r.range.pos.column), (r.range.endPos.line, r.range.endPos.column)) }

/-- Fill `byModule`: one pass over the environment. -/
def indexOurModules : M Unit := do
  let env ← getEnv
  let mut acc : Std.HashMap Name (Array (Name × Lines)) := {}
  for (n, _) in env.constants.map₁ do
    let some m := moduleOf? env n | continue
    unless m.getRoot == ourRoot do continue
    if isAuxiliary env n then continue
    let some l ← lines? n | continue
    acc := acc.insert m ((acc.getD m #[]).push (n, l))
  modify fun s ↦ { s with byModule := acc }

/-- The declaration one of our constants belongs to: by name and kind, and then the smallest
declaration of the same module whose text contains it (a lemma made by `@[simps]` or `@[ext]`, a
function of a `where` clause). `none`: the constant is nobody's, and is looked through. -/
def ownerOf (n : Name) : M (Option Name) := do
  if let some o := (← get).owner[n]? then return o
  let env ← getEnv
  let mut o := nameOwner? env n
  if let some c := o then
    match ← lines? c, moduleOf? env c with
    | some l, some m =>
      let mut best : Option (Name × Lines) := none
      for (d, ld) in (← get).byModule.getD m #[] do
        if d != c && l.inside ld then
          if best.all fun b ↦ ld.inside b.2 then best := some (d, ld)
      if let some b := best then o := some b.1
    | none, _ => o := if c.getPrefix.isAnonymous then none else nameOwner? env c.getPrefix
    | _, _ => pure ()
  modify fun s ↦ { s with owner := s.owner.insert n o }
  return o

/-- The kind of a declaration, in the words of the page. -/
def kindOf (env : Environment) (n : Name) (info : ConstantInfo) : String :=
  if Meta.isInstanceCore env n then "instance" else
  match info with
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ =>
    if isClass env n then "class" else if isStructure env n then "structure" else "inductive"
  | .defnInfo _ =>
    if getReducibilityStatusCore env n == .reducible then "abbreviation" else "definition"
  | _ => "other"

/-- The constants of the terms that make up a declaration: of what it states, and of its body.
For an inductive type the statement is its type with the types of its constructors. -/
def constantsOf (env : Environment) (info : ConstantInfo) : NameSet × NameSet :=
  let ofType := info.type.getUsedConstantsAsSet
  match info with
  | .inductInfo v =>
    (v.ctors.foldl (fun s c ↦
      match env.find? c with
      | some ci => s.append ci.type.getUsedConstantsAsSet
      | none => s) ofType, {})
  | _ => (ofType, match info.value? (allowOpaque := true) with
    | some e => e.getUsedConstantsAsSet
    | none => {})

/-- A leaf: a declaration of another library that one of ours uses. Returns its name. -/
def leaf (c : Name) : M (Option Name) := do
  let env ← getEnv
  let some o := nameOwner? env c | return none
  unless (← get).leaves.contains o do
    let some info := env.find? o | return none
    let m := (moduleOf? env o).getD .anonymous
    let doc ← findDocString? env o
    let j := Json.mkObj [
      ("name", o.toString),
      ("kind", kindOf env o info),
      ("library", libraryOf m),
      ("module", m.toString),
      ("doc", match doc with | some d => Json.str d | none => Json.null)]
    modify fun s ↦ { s with leaves := s.leaves.insert o j }
  return some o

/-- A constant that is looked through: an auxiliary proof, a matcher, an equation lemma. Lean
shares such constants between the declarations of a file (`foo._proof_1` is used again by a later
declaration that needs the same fact), so they belong to nobody. -/
def isTransparent (env : Environment) (n : Name) : Bool :=
  ((privateToUserName n).isInternalDetail || Meta.isMatcherCore env n) &&
    (env.getProjectionFnInfo? n).isNone &&
    match env.find? n with
    | some (.thmInfo _) | some (.defnInfo _) | some (.opaqueInfo _) => true
    | _ => false

/-- Sort the constants of a term into our declarations and leaves. A constant of ours that is
transparent, or belongs to `self` or to nobody, is looked through: its own constants are sorted in
its place. -/
partial def sort (self : Name) (consts : NameSet) : M (NameSet × NameSet) := do
  let env ← getEnv
  let mut ours : NameSet := {}
  let mut leaves : NameSet := {}
  let mut seen : NameSet := {}
  let mut todo := consts.toArray
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if isOurs env c then
      unless isTransparent env c do
        if let some o ← ownerOf c then
          if o != self then
            ours := ours.insert o
            continue
      if c != self then
        if let some info := env.find? c then
          let (a, b) := constantsOf env info
          todo := todo ++ a.toArray ++ b.toArray
    else if let some l ← leaf c then
      leaves := leaves.insert l
  return (ours, leaves)

/-- The namespaces that the source file of a module opens (every line `open A B`, `open scoped A`
or `namespace A`), as far as they are namespaces; a name is also tried inside the namespaces opened
before it, as Lean does. The statements are printed with them open and their scoped notation
active, so that they read as in the file. -/
def opensOf (m : Name) : M (Array Name) := do
  if let some o := (← get).opens[m]? then return o
  let env ← getEnv
  let mut acc : Array Name := #[ourRoot]
  let path : System.FilePath := ((fileOf m).drop 5).toString
  if ← path.pathExists then
    for line in (← IO.FS.lines path) do
      for kw in ["open scoped ", "open ", "namespace "] do
        if line.startsWith kw then
          for w in (line.drop kw.length).toString.splitOn " " do
            if w == "in" || w == "hiding" || w == "renaming" || w == "scoped" then break
            let n := w.trimAscii.toString.toName
            if n.isAnonymous then continue
            for cand in #[n] ++ acc.map (· ++ n) do
              if env.isNamespace cand && !acc.contains cand then
                acc := acc.push cand
          break
  modify fun s ↦ { s with opens := s.opens.insert m acc }
  return acc

/-- Run a printer in the scope of the declaration's file: its namespaces open, their scoped
notation active. The environment is restored afterwards. -/
def withFileScope {α : Type} (n : Name) (m : Name) (x : MetaM α) : M α := do
  let opens ← opensOf m
  let ns := (privateToUserName n).getPrefix
  let decls := opens.toList.map fun o ↦ OpenDecl.simple o []
  let env ← getEnv
  try
    for o in opens do activateScoped o
    withTheReader Core.Context (fun c ↦ { c with currNamespace := ns, openDecls := decls }) x
  finally
    setEnv env

/-- A string of a format at the width of our lines. -/
def render (f : Format) : String := f.pretty 100

/-- The statement of a declaration, printed as the hover does: name, hypotheses, conclusion. -/
def statementOf (n m : Name) : M String := do
  try
    withFileScope n m do
      let info ← getConstInfo n
      let e := Expr.const n (info.levelParams.map mkLevelParam)
      let (stx, _) ← PrettyPrinter.delabCore e
        (delab := PrettyPrinter.Delaborator.delabConstWithSignature (universes := false))
      return render (← PrettyPrinter.ppTerm ⟨stx⟩)
  catch _ =>
    let info ← getConstInfo n
    return s!"{privateToUserName n} : {← ppExpr info.type}"

/-- Replace the auxiliary proofs `foo._proof_1 a b` by their terms, so that the printer elides
them as it elides every proof. -/
def unfoldAuxiliaryProofs (env : Environment) (e : Expr) : Expr :=
  e.replace fun t ↦
    match t.getAppFn with
    | .const c us =>
      match env.find? c with
      | some (.thmInfo v) =>
        if (privateToUserName c).isInternalDetail then
          some ((v.value.instantiateLevelParams v.levelParams us).beta t.getAppArgs)
        else none
      | _ => none
    | _ => none

/-- The body of a definition, if it prints in a few lines. Proofs inside it are left out. -/
def valueOf? (n m : Name) (info : ConstantInfo) : M (Option String) := do
  let .defnInfo v := info | return none
  let env ← getEnv
  try
    let s ← withFileScope n m do
      withOptions (fun o ↦ o.setBool `pp.proofs false |>.setBool `pp.deepTerms false
        |>.set `pp.deepTerms.threshold (8 : Nat) |>.set `pp.maxSteps (4000 : Nat)) do
        lambdaTelescope (unfoldAuxiliaryProofs env v.value) fun _ body ↦ do
          return render (← ppExpr body)
    return if s.length ≤ 600 then some s else none
  catch _ => return none

/-- The fields of a structure with their types and docstrings. -/
def fieldsOf (n m : Name) : M (Array Json) := do
  let env ← getEnv
  let mut acc := #[]
  if isStructure env n then
    for f in getStructureFields env n do
      let p := n ++ f
      let some info := env.find? p | continue
      let ty ← try
          withFileScope n m do
            forallTelescope info.type fun xs t ↦ do
              -- the parameters of the structure and the structure itself are not part of the field
              let _ := xs
              return render (← ppExpr t)
        catch _ => pure ""
      let doc ← findDocString? env p
      acc := acc.push <| Json.mkObj [
        ("name", f.toString), ("type", ty),
        ("doc", match doc with | some d => Json.str d | none => Json.null)]
  return acc

/-- The names of a set, as JSON, sorted. -/
def namesJson (s : NameSet) : Json :=
  Json.arr <| (s.toArray.map (·.toString)).qsort (· < ·) |>.map Json.str

/-- Visit one of our declarations: everything it uses first, then itself. -/
partial def visit (n : Name) : M Unit := do
  if (← get).declarations.contains n || (← get).open_.contains n then return
  let env ← getEnv
  let some info := env.find? n | return
  let some m := moduleOf? env n | return
  modify fun s ↦ { s with open_ := s.open_.insert n, modules := s.modules.insert m }
  let (cs, cb) := constantsOf env info
  let (us, ls) ← sort n cs
  let (ub, lb) ← sort n cb
  let ub := ub.filter (!us.contains ·)
  let lb := lb.filter (!ls.contains ·)
  for u in us.toArray ++ ub.toArray do visit u
  let l ← lines? n
  let doc ← findDocString? env n
  let value ← valueOf? n m info
  let j := Json.mkObj [
    ("name", n.toString),
    ("display", (privateToUserName n).toString),
    ("private", isPrivateName n),
    ("kind", kindOf env n info),
    ("doc", match doc with | some d => Json.str d | none => Json.null),
    ("statement", ← statementOf n m),
    ("value", match value with | some v => Json.str v | none => Json.null),
    ("fields", Json.arr (← fieldsOf n m)),
    ("module", m.toString),
    ("file", fileOf m),
    ("firstLine", match l with | some l => Json.num l.first | none => Json.null),
    ("line", match l with | some l => Json.num l.name | none => Json.null),
    ("lastLine", match l with | some l => Json.num l.last | none => Json.null),
    ("usesInStatement", namesJson us),
    ("usesInBody", namesJson ub),
    ("leavesInStatement", namesJson ls),
    ("leavesInBody", namesJson lb)]
  modify fun s ↦ { s with
    declarations := s.declarations.insert n j, order := s.order.push n, open_ := s.open_.erase n }

/-- A root: the declaration a name belongs to, visited, with the axioms it depends on (one walk
with one cache for all roots: since Lean `v4.38.0-rc1` a `collectAxioms` per root walks the
dependencies in mathlib and TauCeti anew each time). -/
def root (n : Name) : M Json := do
  let env ← getEnv
  unless env.contains n do throwError "unknown declaration {n}"
  let some o ← ownerOf n | throwError "{n} is not a declaration of ours"
  visit o
  let (axioms, walk) := (AtlasOfSpheres.AxiomWalk.axiomsOf env n).run (← get).axiomWalk
  modify fun s ↦ { s with axiomWalk := walk }
  return Json.mkObj [
    ("name", n.toString), ("declaration", o.toString),
    ("axioms", Json.arr <| axioms.map (Json.str ·.toString))]

/-- The module docstrings of a module as Markdown, each with its line. Verso keeps them as snippets
with their sections, not as strings; Markdown ones, of a module without `doc.verso`, are strings. -/
def moduleDocs (env : Environment) (m : Name) : CoreM (Array (String × Nat)) := do
  let md := ((getModuleDoc? env m).getD #[]).map fun d ↦ (d.doc, d.declarationRange.pos.line)
  let verso ← ((getVersoModuleDoc? env m).getD #[]).mapM fun s ↦ do
    let text ← s.text.mapM fun b ↦ Doc.MarkdownM.run' (Doc.ToMarkdown.toMarkdown b)
    let parts ← s.sections.mapM fun (level, _, part) ↦
      Doc.MarkdownM.run' (Doc.partMarkdown level part)
    return ("\n\n".intercalate (text ++ parts).toList, s.declarationRange.pos.line)
  return (md ++ verso).qsort (·.2 < ·.2)

/-- The whole export for a list of roots. -/
def export_ (roots : Array Name) : M Json := do
  indexOurModules
  let env ← getEnv
  let rs ← roots.mapM root
  let s ← get
  let modules ← s.modules.toArray.qsort (·.toString < ·.toString) |>.mapM fun m ↦ do
    return (m.toString, Json.mkObj [
      ("file", fileOf m),
      ("docs", Json.arr <| (← moduleDocs env m).map fun (doc, line) ↦
        Json.mkObj [("doc", doc), ("line", line)])])
  return Json.mkObj [
    ("schema", 1),
    ("lean", Lean.versionString),
    ("roots", Json.arr rs),
    ("order", Json.arr <| s.order.map (Json.str ·.toString)),
    ("declarations", Json.mkObj <| s.order.toList.map fun n ↦
      (n.toString, s.declarations.getD n Json.null)),
    ("leaves", Json.mkObj <| (s.leaves.toArray.qsort (·.1.toString < ·.1.toString)).toList.map
      fun (n, j) ↦ (n.toString, j)),
    ("modules", Json.mkObj modules.toList)]

/-- The arguments of the command line. -/
structure Args where
  /-- Where the JSON goes; standard output if `none`. -/
  out : Option System.FilePath := none
  /-- The module to load. -/
  module : Name := ourRoot
  /-- The roots. -/
  roots : Array Name := #[]

/-- Read the command line. -/
partial def parseArgs (a : Args) : List String → IO Args
  | "--out" :: f :: rest => parseArgs { a with out := some f } rest
  | "--import" :: m :: rest => parseArgs { a with module := m.toName } rest
  | "--roots" :: f :: rest => do
    let ls ← IO.FS.lines f
    let ns := ls.filterMap fun l ↦ if l.trimAscii.isEmpty then none else some l.trimAscii.toString.toName
    parseArgs { a with roots := a.roots ++ ns } rest
  | n :: rest => parseArgs { a with roots := a.roots.push n.toName } rest
  | [] => pure a

end ArgumentExport

open ArgumentExport in
/-- Load the built library and write the export. Run from the folder `lean/`, under `lake env`. -/
unsafe def main (args : List String) : IO UInt32 := do
  let a ← parseArgs {} args
  if a.roots.isEmpty then
    IO.eprintln "usage: lake env lean --run ArgumentExport.lean [--out FILE] [--import MODULE] \
      [--roots FILE] NAME…"
    return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := a.module }] {} (leakEnv := true) (loadExts := true)
  let ctx : Core.Context := {
    fileName := "<argument>", fileMap := default, maxHeartbeats := 0,
    options := ({} : Options).setBool `pp.fieldNotation.generalized true }
  let run : M Json := export_ a.roots
  let (j, _) ← ((run.run' {}).run' {}).toIO ctx { env }
  let text := j.compress
  match a.out with
  | some f => IO.FS.writeFile f text
  | none => IO.println text
  return 0
