import Lean
import STG
import STG.Extensions.CyclicRepresentation
import STG.Extensions.SpectralInterface
import STG.Extensions.CyclicSpectralBridge

open Lean

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

#eval show CoreM Unit from do
  let env ← getEnv
  let modNames := env.header.moduleNames
  let modData := env.header.moduleData
  let mut checked : Nat := 0
  let mut usedAxioms : NameSet := {}
  for idx in [:modNames.size] do
    let modName := modNames[idx]!
    if (`STG).isPrefixOf modName then
      let data := modData[idx]!
      for cinfo in data.constants do
        match cinfo with
        | .thmInfo _ =>
          let declName := cinfo.name
          let axioms ← collectAxioms declName
          for ax in axioms do
            if !allowedAxioms.contains ax then
              throwError s!"[AUDIT FAILED] {declName} (in {modName}) depends on disallowed axiom: {ax}"
            usedAxioms := usedAxioms.insert ax
          checked := checked + 1
        | _ => pure ()
  if checked == 0 then
    throwError "[AUDIT FAILED] No STG theorems found in environment!"
  IO.println s!"[AUDIT PASS] Verified {checked} theorems/lemmas across STG core & extensions."
  IO.println s!"[AUDIT PASS] Transitive axioms used: {usedAxioms.toList}"
