import Lean
import ProverJobs.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.Vocabulary
import ProverJobs.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.Base

namespace PaperProofTasks.job_ded1accf_045a_4b84_9e35_341f92f2dbe6

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

set_option autoImplicit false in
theorem huber_normalized_moment_budget_b4eb8ee6 : ∀ {Omega : Type*} [MeasurableSpace Omega] (mu : Measure Omega)
    [IsProbabilityMeasure mu] {n : ℕ} [NeZero n]
    (eps : Fin n → Omega → ℝ) (heps : ∀ i : Fin n, Measurable (eps i))
    (delta t tau0 : ℝ) (hdelta : 0 < delta) (ht : 0 < t) (htau0 : 0 < tau0)
    (hnu : huberNu mu eps delta ≤ ENNReal.ofReal tau0),
    let p : ℝ := min (1 + delta) 2
    let tau : ℝ := tau0 * Real.rpow ((n : ℝ) / t) (1 / p)
    let Q : Fin n → Omega → ℝ := fun i w => Real.rpow |eps i w / tau| p
    (∀ i : Fin n, Integrable (Q i) mu) ∧
      (∑ i : Fin n, (∫ w, Q i w ∂mu)) ≤ t := by
  /- @proof-region region.target-node.session.2f9f9cafbd857373 begin -/
  classical
  intro Omega _ mu _ n _ eps heps delta t tau0 hdelta ht htau0 hnu p tau Q
  have hp : 0 < p := lt_min (by linarith) (by norm_num)
  have hn : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  let e : Fin n → Omega → Fin n × Omega := fun i w => (i, w)
  have he (i : Fin n) : Measurable (e i) := by fun_prop
  let nu : Measure (Fin n × Omega) := (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.map (e i) mu
  have hnu_univ : nu Set.univ = 1 := by
    have hm (i : Fin n) : (Measure.map (e i) mu) Set.univ = 1 := by
      rw [Measure.map_apply (he i) MeasurableSet.univ, Set.preimage_univ, measure_univ]
    simpa [nu, Measure.smul_apply, Measure.finset_sum_apply, hm] using
      ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top n)
  letI : IsProbabilityMeasure nu := ⟨hnu_univ⟩
  let Z : Fin n × Omega → ℝ := Function.uncurry eps
  have hZ : Measurable Z := by
    apply measurable_uncurry_of_continuous_of_measurable _ heps
    intro w
    fun_prop
  have hslice (f : Fin n × Omega → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ x, f x ∂nu) = (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, ∫⁻ w, f (e i w) ∂mu := by
    dsimp only [nu]
    rw [lintegral_smul_measure, lintegral_finset_sum_measure]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact lintegral_map hf (he i)
  let M : ℝ → ℝ≥0∞ := fun s => (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n,
    ∫⁻ w, ENNReal.ofReal (|eps i w| ^ s) ∂mu
  have hLp (s : ℝ) (hs : 0 ≤ s) : eLpNorm' Z s nu = M s ^ (1 / s) := by
    have hf : Measurable (fun x => ENNReal.ofReal (|Z x| ^ s)) := by fun_prop
    have heq (x : Fin n × Omega) : ‖Z x‖ₑ ^ s = ENNReal.ofReal (|Z x| ^ s) := by
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs]
    simp only [eLpNorm', heq, hslice _ hf]
    rfl
  have hmin : min (M (1 + delta) ^ (1 / (1 + delta))) (M 2 ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal tau0 := by
    have htwo : (1 : ℝ) + 1 = 2 := by norm_num
    simpa only [huberNu, huberMeanMoment, M, htwo] using hnu
  have hnorm : eLpNorm' Z p nu ≤ ENNReal.ofReal tau0 := by
    rcases min_le_iff.mp hmin with h | h
    · calc
        eLpNorm' Z p nu ≤ eLpNorm' Z (1 + delta) nu :=
          eLpNorm'_le_eLpNorm'_of_exponent_le hp (min_le_left _ _) nu hZ.aestronglyMeasurable
        _ ≤ ENNReal.ofReal tau0 := by rwa [hLp _ (by linarith)]
    · calc
        eLpNorm' Z p nu ≤ eLpNorm' Z 2 nu :=
          eLpNorm'_le_eLpNorm'_of_exponent_le hp (min_le_right _ _) nu hZ.aestronglyMeasurable
        _ ≤ ENNReal.ofReal tau0 := by
          rw [hLp 2 (by norm_num)]
          exact h
  have hM : M p ≤ ENNReal.ofReal (tau0 ^ p) := by
    have h := ENNReal.rpow_le_rpow hnorm hp.le
    rw [hLp p hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg htau0.le hp.le] at h
    exact h
  let F : Fin n → Omega → ℝ := fun i w => |eps i w| ^ p
  let A : Fin n → ℝ≥0∞ := fun i => ∫⁻ w, ENNReal.ofReal (F i w) ∂mu
  have hsum : (∑ i, A i) ≤ ENNReal.ofReal (tau0 ^ p) * (n : ℝ≥0∞) := by
    apply (ENNReal.mul_inv_le_iff hn (ENNReal.natCast_ne_top n)).mp
    rw [mul_comm]
    exact hM
  have hA (i : Fin n) : A i < ⊤ := by
    calc
      A i ≤ ∑ j, A j := Finset.single_le_sum (fun j _ => zero_le (A j)) (Finset.mem_univ i)
      _ ≤ ENNReal.ofReal (tau0 ^ p) * (n : ℝ≥0∞) := hsum
      _ < ⊤ := (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top n)).lt_top
  have hFmeas (i : Fin n) : Measurable (F i) := by fun_prop
  have hFnonneg (i : Fin n) : 0 ≤ᶠ[ae mu] F i :=
    Filter.Eventually.of_forall fun w => Real.rpow_nonneg (abs_nonneg (eps i w)) p
  have hFint (i : Fin n) : Integrable (F i) mu :=
    ⟨(hFmeas i).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (hFnonneg i)).mpr (hA i)⟩
  have hreal : (∑ i, ∫ w, F i w ∂mu) ≤ tau0 ^ p * (n : ℝ) := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top n)) hsum
    rw [ENNReal.toReal_sum (fun i _ => (hA i).ne), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg htau0.le p), ENNReal.toReal_natCast] at h
    simpa only [integral_eq_lintegral_of_nonneg_ae (hFnonneg _) (hFmeas _).aestronglyMeasurable, A] using h
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hnt : 0 < (n : ℝ) / t := div_pos hnR ht
  have htau : 0 < tau := mul_pos htau0 (Real.rpow_pos_of_pos hnt _)
  have htaup : tau ^ p = tau0 ^ p * ((n : ℝ) / t) := by
    change (tau0 * (((n : ℝ) / t) ^ (1 / p))) ^ p = _
    rw [Real.mul_rpow htau0.le (Real.rpow_nonneg hnt.le _), ← Real.rpow_mul hnt.le,
      one_div_mul_cancel hp.ne', Real.rpow_one]
  have hQ (i : Fin n) : Q i = fun w => F i w / tau ^ p := by
    funext w
    change |eps i w / tau| ^ p = |eps i w| ^ p / tau ^ p
    rw [abs_div, abs_of_pos htau, Real.div_rpow (abs_nonneg _) htau.le]
  refine ⟨fun i => hQ i ▸ (hFint i).div_const (tau ^ p), ?_⟩
  simp only [hQ, integral_div, ← Finset.sum_div]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos htau p)).mpr
  calc
    (∑ i, ∫ w, F i w ∂mu) ≤ tau0 ^ p * (n : ℝ) := hreal
    _ = t * tau ^ p := by rw [htaup]; field_simp
  /- @proof-region region.target-node.session.2f9f9cafbd857373 end -/

end Statlib.Imported

