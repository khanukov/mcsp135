import Lean.Replay
open Lean

-- Replay compiled declarations into a fresh Init + Std environment, without using
-- project elaboration tactics. Check proof roots and reject local axioms.
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Init},{module := `Std}] {} 0
  let full ← importModules #[{module := `Single}] {} 0
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut omitted := 0
  for (name, ci) in full.constants.toList do
    if base.contains name then continue
    let some idx := full.getModuleIdxFor? name | continue
    let mod := full.header.moduleNames[idx.toNat]!
    unless mod == `Single do throw (IO.userError s!"Unexpected dependency {mod}")
    if ci.isPartial || ci.isUnsafe then
      omitted := omitted + 1
    else
      if let .axiomInfo _ := ci then throw (IO.userError s!"Unexpected axiom {name}")
      decls := decls.insert name ci
  let checked ← Lean.Environment.replay decls base
  for name in [`MCSP.endToEnd, `MCSP.endToEndSmall, `MCSP.verified, `MCSP.verifiedSmall, `MCSP.fixedWidths,
               `MCSP.Gates.encodedDecoder, `MCSP.Gates.randomAccess, `MCSP.Binary.ioTheorem, `MCSP.Driver.machineSpec] do
    unless checked.contains name && !base.contains name do
      throw (IO.userError s!"Missing theorem {name}")
  IO.println s!"Kernel replay passed for {decls.size} safe declarations. Excluded {omitted} unsafe or partial declarations."
