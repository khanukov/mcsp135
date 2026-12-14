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
  -- The nested List F recursor is present only in the kernel index after
  -- addDeclCore in Lean 4.19. Compare it there with the same equality test
  -- as Replay.checkPostponedRecursors. The kernel regenerates it from F.
  let aux := `MCSP.Logic.F.rec_1
  let checked ← Lean.Environment.replay (decls.erase aux) base
  match checked.toKernelEnv.find? aux, decls[aux]? with
  | some (.recInfo i), some (.recInfo j) =>
    unless i == j do throw (IO.userError s!"Invalid kernel recursor {aux}")
  | _,_ => throw (IO.userError s!"Missing kernel recursor {aux}")
  for name in [`MCSP.Timed.causal, `MCSP.Timed.trafficCap,
               `MCSP.binarySearchMachine, `MCSP.Snapshot.lossless, `MCSP.Snapshot.compactDump,
               `MCSP.bitSearchBound, `MCSP.costedSearch, `MCSP.compiledSearch, `MCSP.compiledSmall, `MCSP.gateVerifier,
               `MCSP.Logic.lowerPoly, `MCSP.Logic.circuitSpec, `MCSP.Logic.Tape.circuitRun,
               `MCSP.Logic.Emit.builds, `MCSP.CircuitMachine.complete, `MCSP.Timed.simulate,
               `MCSP.endToEnd, `MCSP.endToEndSmall, `MCSP.verified, `MCSP.verifiedSmall, `MCSP.fixedWidths,
               `MCSP.Gates.encodedDecoder, `MCSP.Gates.randomAccess, `MCSP.Binary.ioTheorem, `MCSP.Driver.machineSpec] do
    unless checked.contains name && !base.contains name do
      throw (IO.userError s!"Missing theorem {name}")
  IO.println s!"Kernel replay passed for {decls.size} safe declarations. Excluded {omitted} unsafe or partial declarations."
