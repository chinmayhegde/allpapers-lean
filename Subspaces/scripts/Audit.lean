import Papers
import Lean

open Lean
-- Use the kernel environment, including generated helpers and private declarations.
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  let mut roots := #[]
  for modName in env.header.moduleNames, md in env.header.moduleData do
    if (`Papers).isPrefixOf modName then
      let mut count := 0
      for c in md.constants do
        -- Compiler-only unsafe specializations are not kernel proofs.
        if c.isUnsafe then continue
        roots := roots.push c.name
        count := count + 1
      IO.println s!"AUDIT {modName} {count}"
      total := total + count
  let (_, deps) := ((roots.forM CollectAxioms.collect).run env).run {}
  for a in deps.axioms do
    unless allowed.contains a do
      throwError "Forbidden dependency {a}"
  if total == 0 then throwError "Project is missing"
  IO.println s!"Checked {total} declarations including generated helpers. Axioms {deps.axioms}"
