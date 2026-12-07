import Bohr135Final
import SharpCayley
import Lean

open Lean

-- Exact type checks for the main and supporting theorems
example : BidiscBohr.Original.MainStatement :=
  Bohr135.Final.bohr135_main_statement

example : (4192 : ℝ) / 13843 ≤ Optim.BohrRadius.bohrRadius :=
  Bohr135.Final.bohr135_degree10_lower_bound

run_meta do
  let env ← getEnv
  let targets : List Name := [
    `Bohr135.Final.bohr135_main_statement,
    `Bohr135.Final.bohr135_degree10_lower_bound,
    `Bohr135.Final.bohr135_page12_positive_equality,
    `Bohr135.Final.bohr135_page12_stability,
    `BidiscBohr.Strict.original_equality_iff,
    `BidiscBohr.SmallWitness.explicit_witness_303,
    `BidiscBohr.Anchor.Center.explicit_upper_150,
    `BidiscBohr.Witness.sharp_explicit_schur
  ]
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for t in targets do
    match env.find? t with
    | none => throwError "FINAL_AUDIT_MISSING: {t}"
    | some cinfo =>
      if cinfo.isUnsafe then
        throwError "FINAL_AUDIT_UNSAFE: {t}"
    let axioms ← Lean.collectAxioms t
    let bad := axioms.toList.filter (fun a => !allowed.contains a)
    if !bad.isEmpty then
      throwError "FINAL_AUDIT_FORBIDDEN_AXIOMS in {t}: {bad}"
    IO.println s!"AUDIT_PASS {t}: axioms = {axioms.toList}"
  IO.println "FINAL_AUDIT_PASSED"
