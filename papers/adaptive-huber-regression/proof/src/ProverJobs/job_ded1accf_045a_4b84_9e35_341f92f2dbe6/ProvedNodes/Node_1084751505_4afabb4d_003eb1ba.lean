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
theorem huber_count_tail_4afabb4d : ∀ {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) [IsProbabilityMeasure mu] (n : ℕ) [NeZero n]
    (eps : Fin n → Omega → ℝ)
    (hMeas : ∀ i : Fin n, Measurable (eps i)) (hIndep : iIndepFun eps mu)
    (tau t p : ℝ) (hTau : 0 < tau) (hT : 0 < t) (hPlo : 1 < p) (hPhi : p ≤ 2)
    (hInt : ∀ i : Fin n, Integrable (fun w : Omega => Real.rpow |eps i w / tau| p) mu)
    (hMoment : (∑ i : Fin n, (∫ w : Omega, Real.rpow |eps i w / tau| p ∂mu)) ≤ t),
    mu.real {w : Omega | 9 * t / (n : ℝ) < (n : ℝ)⁻¹ *
      ∑ i : Fin n, ({v : Omega | tau / 2 < |eps i v|} : Set Omega).indicator
        (fun _ : Omega => (1 : ℝ)) w} ≤ Real.exp (-t) := by
  /- @proof-region region.target-node.session.671408f7e7db7f2b begin -/
  intro Omega _ mu _ n _ eps hMeas hIndep tau t p hTau hT hPlo hPhi hInt hMoment
  let S : Set ℝ := {z | tau / 2 < |z|}
  let J : ℝ → ℝ := S.indicator (fun _ => 1)
  let I : Fin n → Omega → ℝ := fun i w => J (eps i w)
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_id.abs
  have hJ : Measurable J := measurable_const.indicator hS
  have hI : ∀ i, Measurable (I i) := fun i => hJ.comp (hMeas i)
  have hCases : ∀ i w, I i w = 0 ∨ I i w = 1 := by
    intro i w
    by_cases h : eps i w ∈ S
    · right
      simp [I, J, Set.indicator_of_mem h]
    · left
      simp [I, J, Set.indicator_of_notMem h]
  have hI0 : ∀ i w, 0 ≤ I i w := by
    intro i w
    rcases hCases i w with h | h <;> rw [h] <;> norm_num
  have hI1 : ∀ i w, I i w ≤ 1 := by
    intro i w
    rcases hCases i w with h | h <;> rw [h] <;> norm_num
  have hIInt : ∀ i, Integrable (I i) mu := by
    intro i
    apply (integrable_const (1 : ℝ)).mono' (hI i).aestronglyMeasurable
    exact Eventually.of_forall fun w => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hI0 i w)] using hI1 i w
  have hp0 : 0 ≤ p := by linarith
  have hPow : (2 : ℝ) ^ p ≤ 4 := by
    calc
      (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hPhi
      _ = 4 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hRow : ∀ i w, I i w ≤ 4 * |eps i w / tau| ^ p := by
    intro i w
    by_cases h : eps i w ∈ S
    · have hv : 1 ≤ 2 * |eps i w / tau| := by
        change tau / 2 < |eps i w| at h
        rw [abs_div, abs_of_pos hTau]
        have hd : (1 : ℝ) / 2 ≤ |eps i w| / tau :=
          (le_div_iff₀ hTau).2 (by linarith)
        linarith
      have hm : (1 : ℝ) ≤ (2 * |eps i w / tau|) ^ p := by
        simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hv hp0
      rw [Real.mul_rpow (by norm_num) (abs_nonneg _)] at hm
      calc
        I i w = 1 := by simp [I, J, Set.indicator_of_mem h]
        _ ≤ (2 : ℝ) ^ p * |eps i w / tau| ^ p := hm
        _ ≤ 4 * |eps i w / tau| ^ p :=
          mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg (abs_nonneg _) _)
    · have hz : I i w = 0 := by simp [I, J, Set.indicator_of_notMem h]
      rw [hz]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _)
  have hMean0 : ∀ i, 0 ≤ ∫ w, I i w ∂mu := fun i => integral_nonneg (hI0 i)
  have hMean : (∑ i, ∫ w, I i w ∂mu) ≤ 4 * t := by
    calc
      (∑ i, ∫ w, I i w ∂mu) ≤ ∑ i, 4 * ∫ w, |eps i w / tau| ^ p ∂mu := by
        apply Finset.sum_le_sum
        intro i _
        rw [← integral_const_mul]
        exact integral_mono (hIInt i) ((hInt i).const_mul 4) (hRow i)
      _ = 4 * ∑ i, ∫ w, |eps i w / tau| ^ p ∂mu := by rw [Finset.mul_sum]
      _ ≤ 4 * t := mul_le_mul_of_nonneg_left hMoment (by norm_num)
  let C : Omega → ℝ := fun w => ∑ i, I i w
  let F : ℝ → ℝ := fun z => Real.exp (J z)
  have hF : Measurable F := hJ.exp
  have hFactor : (∫ w, Real.exp (C w) ∂mu) = ∏ i, ∫ w, Real.exp (I i w) ∂mu := by
    have hf := hIndep.integral_prod_comp (f := fun _ => F)
      (fun i => (hMeas i).aemeasurable) (fun _ => hF.aestronglyMeasurable)
    simpa only [C, Real.exp_sum, Finset.prod_apply, Function.comp_apply, F, I] using hf
  have hExpI : ∀ i w, Real.exp (I i w) = 1 + (Real.exp 1 - 1) * I i w := by
    intro i w
    rcases hCases i w with h | h <;> rw [h]
    · simp [Real.exp_zero]
    · ring
  have hCoef2 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_three]
  have hBoundRow : ∀ i, (∫ w, Real.exp (I i w) ∂mu) ≤
      Real.exp (2 * ∫ w, I i w ∂mu) := by
    intro i
    calc
      (∫ w, Real.exp (I i w) ∂mu) = 1 + (Real.exp 1 - 1) * ∫ w, I i w ∂mu := by
        simp only [hExpI]
        rw [integral_add (integrable_const (1 : ℝ)) ((hIInt i).const_mul _),
          integral_const_mul, integral_const, measureReal_univ_eq_one, one_smul]
      _ ≤ 1 + 2 * ∫ w, I i w ∂mu :=
        by linarith [mul_le_mul_of_nonneg_right hCoef2 (hMean0 i)]
      _ ≤ Real.exp (2 * ∫ w, I i w ∂mu) := by
        rw [add_comm]
        exact Real.add_one_le_exp _
  have hMGF : (∫ w, Real.exp (C w) ∂mu) ≤ Real.exp (8 * t) := by
    rw [hFactor]
    calc
      (∏ i, ∫ w, Real.exp (I i w) ∂mu) ≤ ∏ i, Real.exp (2 * ∫ w, I i w ∂mu) :=
        Finset.prod_le_prod (fun i _ => integral_nonneg fun _ => Real.exp_nonneg _) (fun i _ => hBoundRow i)
      _ = Real.exp (2 * ∑ i, ∫ w, I i w ∂mu) := by rw [Finset.mul_sum, Real.exp_sum]
      _ ≤ Real.exp (8 * t) := Real.exp_le_exp.mpr (by linarith [hMean])
  have hC : Measurable C := Finset.measurable_sum _ (fun i _ => hI i)
  have hCInt : Integrable (fun w => Real.exp (C w)) mu := by
    apply (integrable_const (Real.exp (n : ℝ))).mono' hC.exp.aestronglyMeasurable
    exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_exp.mpr
      calc
        C w ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hI1 i w)
        _ = (n : ℝ) := by simp
  let E : Set Omega := {w | 9 * t < C w}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hC
  have hMarkov : mu.real E * Real.exp (9 * t) ≤ Real.exp (8 * t) := by
    calc
      mu.real E * Real.exp (9 * t) = ∫ w, E.indicator (fun _ => Real.exp (9 * t)) w ∂mu := by
        rw [integral_indicator hE, setIntegral_const]
        rfl
      _ ≤ ∫ w, Real.exp (C w) ∂mu := by
        apply integral_mono ((integrable_const (Real.exp (9 * t))).indicator hE) hCInt
        intro w
        by_cases hw : w ∈ E
        · rw [Set.indicator_of_mem hw]
          exact Real.exp_le_exp.mpr (le_of_lt hw)
        · rw [Set.indicator_of_notMem hw]
          exact Real.exp_nonneg _
      _ ≤ Real.exp (8 * t) := hMGF
  have hTail : mu.real E ≤ Real.exp (-t) := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (9 * t))
    rw [← Real.exp_add, show -t + 9 * t = 8 * t by ring]
    exact hMarkov
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hIndicator (i : Fin n) (w : Omega) :
      ({v : Omega | tau / 2 < |eps i v|} : Set Omega).indicator (fun _ => (1 : ℝ)) w = I i w := by
    by_cases hw : eps i w ∈ S
    · have hw' : w ∈ ({v : Omega | tau / 2 < |eps i v|} : Set Omega) := hw
      simp [I, J, Set.indicator_of_mem hw, Set.indicator_of_mem hw']
    · have hw' : w ∉ ({v : Omega | tau / 2 < |eps i v|} : Set Omega) := hw
      simp [I, J, Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
  convert hTail using 2
  ext w
  change (9 * t / (n : ℝ) < (n : ℝ)⁻¹ * ∑ i,
    ({v : Omega | tau / 2 < |eps i v|} : Set Omega).indicator (fun _ => (1 : ℝ)) w) ↔ 9 * t < C w
  simp only [hIndicator, inv_mul_eq_div, C]
  constructor <;> intro hw
  · have hh := (div_lt_iff₀ hn).mp hw
    convert hh using 1 <;> field_simp
  · apply (div_lt_iff₀ hn).2
    convert hw using 1 <;> field_simp
  /- @proof-region region.target-node.session.671408f7e7db7f2b end -/

end Statlib.Imported

