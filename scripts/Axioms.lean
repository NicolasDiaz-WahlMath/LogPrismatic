/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
import LogPrismatic
import Batteries.Tactic.OpenPrivate

/-!
Fails if a declaration of the general log prismatic theory uses an axiom other than `propext`, `Classical.choice` and
`Quot.sound`. Run with `lake env lean scripts/Axioms.lean` after `lake build`, in the folder of the package.

All declarations are checked in one pass, which keeps the results for the imported libraries. The function `collectAxioms`
starts afresh for every declaration, which takes minutes here.
-/

open Lean Elab Command

open private Lean.CollectAxioms.runM Lean.CollectAxioms.collectAndGet from Lean.Util.CollectAxioms

run_cmd do
  let env := (← getEnv).setExporting false
  let mut names : Array Name := #[]
  for (name, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`LogPrismatic).isPrefixOf name then names := names ++ data.constNames
  let results := Lean.CollectAxioms.runM env (names.mapM Lean.CollectAxioms.collectAndGet)
  for c in names, r in results do
    for a in r.axioms ++ r.unresolved do
      unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        logError m!"{c} uses {a}"
  if names.isEmpty || names.size != results.size then logError "not all declarations were checked"
  logInfo m!"checked {names.size} declarations"
