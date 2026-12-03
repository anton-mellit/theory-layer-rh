import Lean
open Lean

/-! Checks 4 and 5 of scripts/check.py on the built environment of `Main`:
4. `RH.Foundations.Claims` is a structure of type `Prop`, declared in the module `Foundations`;
5. `Main` declares exactly one constant, the theorem `RH.claims`, of type exactly `RH.Foundations.Claims`;
Run: lake env lean --run scripts/Check.lean -/

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Main }] {} (trustLevel := 1024) (loadExts := true)
  let mut bad : Array String := #[]
  let claims := `RH.Foundations.Claims
  -- 4. the claims
  match env.find? claims with
  | some (.inductInfo i) =>
    unless i.type == .sort .zero && i.ctors.length == 1 && !i.isRec do
      bad := bad.push s!"{claims} is not a structure of type Prop"
  | _ => bad := bad.push s!"{claims} is not a structure"
  match env.getModuleIdxFor? claims with
  | some idx =>
    let dm := env.header.moduleNames[idx.toNat]!
    unless dm == `Foundations do bad := bad.push s!"{claims} is declared in {dm}, not in Foundations"
  | none => bad := bad.push s!"{claims} not found"
  -- 5. Main declares exactly RH.claims : RH.Foundations.Claims
  match env.header.moduleNames.idxOf? `Main with
  | none => bad := bad.push "module Main not found"
  | some i =>
    let decls := env.header.moduleData[i]!.constants.filter fun ci => !ci.name.isInternal
    let thms := decls.filter (·.isTheorem)
    unless (thms.map (·.name)) == #[`RH.claims] do
      bad := bad.push s!"Main must declare exactly the theorem RH.claims; it declares {thms.map (·.name)}"
    let others := decls.filter (!·.isTheorem)
    unless others.isEmpty do bad := bad.push s!"Main declares other constants: {others.map (·.name)}"
  match env.find? `RH.claims with
  | some ci =>
    unless ci.type == .const claims [] do bad := bad.push s!"RH.claims has type {ci.type}, not {claims}"
  | none => bad := bad.push "RH.claims not found"
  for b in bad do IO.println b
  IO.println s!"problems: {bad.size}"
  return (if bad.isEmpty then 0 else 1)
