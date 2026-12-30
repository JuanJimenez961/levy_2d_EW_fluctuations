import NonlinearEW
import Lean.Util.CollectAxioms
open Lean Elab Command

/- Check every distinct project declaration, including private theorems.
    The per-module column counts theorem entries as listed by each module.
    Generated lemmas can occur in several lists. Count each name once in
    the declaration, theorem and private theorem totals.
    Run from lean/ using lake env lean /path/to/AllAxioms.lean after lake build. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut declared := 0
  let mut hiddenThms := 0
  let mut modules := 0
  let mut bad := 0
  let mut seen : NameSet := {}
  let mut repeated : NameSet := {}
  let mut entries := 0
  let mut theoremEntries := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.getRoot != `NonlinearEW then continue
    modules := modules + 1
    let mut perMod := 0
    for name in data.constNames do
      let some info := env.find? name | throwError "Missing declaration {name}"
      entries := entries + 1
      if info.isTheorem then
        theoremEntries := theoremEntries + 1
        perMod := perMod + 1
      if seen.contains name then
        repeated := repeated.insert name
        continue
      seen := seen.insert name
      declared := declared + 1
      if info.isAxiom then
        logError m!"Local axiom {name}"
        bad := bad + 1
      let axs ← Lean.collectAxioms name
      let extra := axs.filter fun a => !#[`propext, `Classical.choice, `Quot.sound].contains a
      unless extra.isEmpty do
        bad := bad + 1
        logError m!"Unexpected axioms for {name}: {extra}"
      if !info.isTheorem then continue
      if isPrivateName name then hiddenThms := hiddenThms + 1
      count := count + 1
    IO.println s!"{mod}\t{perMod}"
  let summary := s!"MODULES {modules}  DECLARATIONS {declared}  THEOREMS {count}"
  let detail := s!"  PRIVATE_THEOREMS {hiddenThms}  MODULE_ENTRIES {entries}  THEOREM_ENTRIES {theoremEntries}"
  IO.println (summary ++ detail ++ s!"  REPEATED_NAMES {repeated.size}  UNEXPECTED {bad}")
  if count == 0 || modules == 0 then throwError "Missing library modules or theorems"
