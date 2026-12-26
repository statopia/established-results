import Lean
import ProverJobs.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d.Vocabulary
import ProverJobs.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d.Base

namespace PaperProofTasks.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem label14_local_disagreement_band_b8890873 : ∀ {X : Type*} [MeasurableSpace X] (Q : Measure X) [IsProbabilityMeasure Q]
    (f w : X → ℝ) (hf : Measurable f)
    (eps b t q s0 c2 gamma : ℝ)
    (hEps : 0 ≤ eps) (hError : ∀ x : X, |w x - f x| ≤ eps)
    (hb : 0 < b) (hs0 : 0 < s0) (hc2 : 0 < c2) (hGamma : 0 < gamma)
    (hLower : t - 2 * b - eps ≤ q) (hUpper : q ≤ t + 2 * b + eps),
    let B : ℝ := 2 * eps + 2 * b
    let F : ℝ → ℝ := fun u => Q.real {x : X | f x ≤ u}
    2 * B ≤ s0 →
    (∀ s : ℝ, s ∈ Set.Icc (-s0) s0 → |F (t + s) - F t| ≤ c2 * Real.rpow |s| gamma) →
    Q.real (symmDiff {x : X | q ≤ w x} {x : X | t ≤ f x}) ≤
      c2 * (1 + Real.rpow 2 gamma) * Real.rpow B gamma := by
  /- @proof-region region.target-node.session.dd81432a120f151e begin -/
  intro X m Q hQ f w hf eps b t q s0 c2 gamma hEps hError hb hs0 hc2 hGamma hLower hUpper
  intro B F hRadius hCDF
  have hB : 0 < B := by
    dsimp [B]
    linarith
  let A : Set X := {x | f x ≤ t + B}
  let L : Set X := {x | f x ≤ t - 2 * B}
  have hLA : L ⊆ A := by
    intro x hx
    change f x ≤ t - 2 * B at hx
    change f x ≤ t + B
    linarith
  have hLm : MeasurableSet L := measurableSet_le hf measurable_const
  have hsub : symmDiff {x : X | q ≤ w x} {x : X | t ≤ f x} ⊆ A \ L := by
    intro x hx
    change (f x ≤ t + B) ∧ ¬ (f x ≤ t - 2 * B)
    have hErr := abs_le.mp (hError x)
    rcases Set.mem_symmDiff.mp hx with hx | hx
    · have hw : q ≤ w x := hx.1
      have hft : f x < t := lt_of_not_ge hx.2
      have hflo : t - B ≤ f x := by
        dsimp [B]
        linarith [hErr.2]
      constructor <;> linarith
    · have hft : t ≤ f x := hx.1
      have hw : w x < q := lt_of_not_ge hx.2
      have hfhi : f x < t + B := by
        dsimp [B]
        linarith [hErr.1]
      constructor <;> linarith
  have hp := hCDF B (show B ∈ Set.Icc (-s0) s0 by
    constructor <;> linarith)
  have hn := hCDF (-(2 * B)) (show -(2 * B) ∈ Set.Icc (-s0) s0 by
    constructor <;> linarith)
  have htwo : 0 ≤ 2 * B := by linarith
  have hshift : t + -(2 * B) = t - 2 * B := by ring
  rw [abs_of_nonneg hB.le] at hp
  rw [hshift, abs_neg, abs_of_nonneg htwo] at hn
  have hp' := (le_abs_self (F (t + B) - F t)).trans hp
  have hn' : F t - F (t - 2 * B) ≤ c2 * Real.rpow (2 * B) gamma := by
    linarith [(neg_le_abs (F (t - 2 * B) - F t)).trans hn]
  have hpow : Real.rpow (2 * B) gamma = Real.rpow 2 gamma * Real.rpow B gamma :=
    Real.mul_rpow (by norm_num) hB.le
  calc
    Q.real (symmDiff {x : X | q ≤ w x} {x : X | t ≤ f x}) ≤ Q.real (A \ L) :=
      measureReal_mono hsub
    _ = F (t + B) - F (t - 2 * B) := measureReal_diff hLA hLm
    _ ≤ c2 * Real.rpow B gamma + c2 * Real.rpow (2 * B) gamma := by linarith
    _ = c2 * (1 + Real.rpow 2 gamma) * Real.rpow B gamma := by rw [hpow]; ring
  /- @proof-region region.target-node.session.dd81432a120f151e end -/

end Statlib.Imported

