import RamseySeven
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- This file deliberately uses ordinary imports outside the module system.
   The audit needs private declarations as well as the exported interface. -/
open Lean

set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut sawPrivate := false
  let mut sawTangent := false
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if modName.getRoot == `RamseySeven then
      modules := modules + 1
      for info in data.constants do
        if modName == `RamseySeven.Obstruction && isPrivateName info.name &&
            (info.name matches .str _ "impossible") then
          sawPrivate := true
        if modName == `RamseySeven.Sampling.Degree && isPrivateName info.name &&
            (info.name matches .str _ "tangent") then
          sawTangent := true
        for ax in ← collectAxioms info.name do
          unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
            throwError "{modName}.{info.name} depends on forbidden axiom {ax}"
  unless modules == 297 do
    throwError "expected 297 library modules, found {modules}"
  unless sawPrivate do
    throwError "private declaration Obstruction.impossible missing from the audit"
  unless sawTangent do
    throwError "private declaration Sampling.Degree.tangent missing from the audit"
