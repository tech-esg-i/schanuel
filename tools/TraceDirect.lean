import Lean.Environment
import Lean.Util.FoldConsts
import Lean.Util.Path

/-! Compare two compiled declarations without importing Finish. Count only
project declarations, including their types and proof terms. A name used by
both roots counts once in the shared column. This is a size diagnostic only. -/
open Lean

-- Preserve the short module labels used in the evidence tables.
private def reportName (n : Name) : String :=
  if n.toString.startsWith "Affine." then (n.toString.drop 7).toString else n.toString

private def reachableProject (decls : Std.HashMap Name ConstantInfo) (root : Name) :
    IO (Std.HashSet Name) := do
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[root]
  seen := seen.insert root
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    i := i + 1
    let some ci := decls.get? n | throw <| IO.userError s!"missing declaration {n}"
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep && decls.contains dep then
        seen := seen.insert dep
        todo := todo.push dep
  return seen

def main (args : List String) : IO Unit := do
  let compareFlat := args.headD "" == "flat"
  let compareAux := args.headD "" == "aux"
  initSearchPath (← findSysroot)
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut owners : Std.HashMap Name Name := {}
  let mut mods := if compareAux then [`Affine.Terminal, `Affine.AuxEnd] else if compareFlat then [`Affine.Terminal, `Affine.FlatEnd] else [`Affine.SingleTest, `Affine.Terminal]
  let mut loaded : Std.HashSet Name := {}
  while !mods.isEmpty do
    let cur := mods.head!
    mods := mods.tail!
    if loaded.contains cur then continue
    loaded := loaded.insert cur
    IO.println s!"Module {reportName cur}"
    let mFile ← findOLean cur
    let mut fnames := #[mFile]
    let sFile := OLeanLevel.server.adjustFileName mFile
    if (← sFile.pathExists) then
      fnames := fnames.push sFile
      let pFile := OLeanLevel.private.adjustFileName mFile
      if (← pFile.pathExists) then
        fnames := fnames.push pFile
    let parts ← readModuleDataParts fnames
    let some (mod, _) := parts.back? | throw <| IO.userError "empty module"
    for imp in mod.imports do
      if (`OAI).isPrefixOf imp.module || (`Affine).isPrefixOf imp.module ||
          !(imp.module.toString.contains ".") && imp.module != `Init && imp.module != `Mathlib && imp.module != `Lean then
        mods := imp.module :: mods
    for name in mod.constNames, ci in mod.constants do
      decls := decls.insert name ci
      owners := owners.insert name cur
  IO.println s!"{loaded.size} project modules examined"
  for n in ["OAI.NumberTheory.Transcendence.Schanuel.Conjecture.holds",
            "OAI.NumberTheory.Transcendence.Schanuel.NoCounterexample.holds",
            "OAI.NumberTheory.Transcendence.Schanuel.ArithmeticPlane.NoApproxData.holds"] do
    if (decls.get? n.toName).isSome then
      throw <| IO.userError s!"unexpected imported declaration {n}"
  let leftSet ← reachableProject decls (if compareFlat || compareAux then `Schanuel.Terminal.statement else `Schanuel.SingleTest.statement)
  let rightSet ← reachableProject decls (if compareAux then `Schanuel.AuxEnd.statement else if compareFlat then `Schanuel.FlatEnd.statement else `Schanuel.Terminal.statement)
  let mut counts : Std.HashMap Name (Nat × Nat × Nat) := {}
  for n in leftSet do
    let m := owners[n]!
    let (left, shared, right) := counts.getD m (0, 0, 0)
    if rightSet.contains n then
      counts := counts.insert m (left, shared + 1, right)
    else
      counts := counts.insert m (left + 1, shared, right)
  for n in rightSet do
    if leftSet.contains n then continue
    let m := owners[n]!
    let (left, shared, right) := counts.getD m (0, 0, 0)
    counts := counts.insert m (left, shared, right + 1)
  for m in loaded do
    let (left, shared, right) := counts.getD m (0, 0, 0)
    IO.println s!"Counts {reportName m} {left} {shared} {right}"
  IO.println s!"Totals {leftSet.size} {rightSet.size}"
