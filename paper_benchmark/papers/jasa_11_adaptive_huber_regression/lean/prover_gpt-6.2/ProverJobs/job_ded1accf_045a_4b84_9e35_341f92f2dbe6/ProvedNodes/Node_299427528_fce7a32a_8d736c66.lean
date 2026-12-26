import Lean
import ProverJobs.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.Vocabulary
import ProverJobs.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.Base
import ProverJobs.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.ProvedNodes.Node_820069103_e17070b3_7e226893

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
theorem huber_score_tail_fce7a32a : ∀ {Omega : Type*} [MeasurableSpace Omega] (mu : Measure Omega)
    [IsProbabilityMeasure mu] (n d : ℕ) [NeZero n] [NeZero d]
    (rows : Fin n → Fin d → ℝ) (eps : Fin n → Omega → ℝ)
    (t tau L p : ℝ)
    (hIndep : iIndepFun eps mu)
    (hMeas : ∀ i : Fin n, Measurable (eps i))
    (hInt : ∀ i : Fin n, Integrable (eps i) mu)
    (hMean : ∀ i : Fin n, (∫ w : Omega, eps i w ∂mu) = 0)
    (ht : 0 < t) (hTau : 0 < tau) (hL : 0 < L)
    (hpLower : 1 < p) (hpUpper : p ≤ 2)
    (hRows : ∀ (i : Fin n) (j : Fin d), |rows i j| ≤ L)
    (hMomentInt : ∀ i : Fin n, Integrable (fun w : Omega => Real.rpow |eps i w / tau| p) mu)
    (hBudget : (∑ i : Fin n, (∫ w : Omega, Real.rpow |eps i w / tau| p ∂mu)) ≤ t),
    let score (j : Fin d) (w : Omega) : ℝ :=
      (n : ℝ)⁻¹ * ∑ i : Fin n, (rows i j / L) * max (-1) (min 1 (eps i w / tau))
    let E1 : Set Omega := {w : Omega | ∀ j : Fin d, |score j w| ≤ 2 * t / (n : ℝ)}
    mu.real E1ᶜ ≤ 2 * (d : ℝ) * Real.exp (-t) := by
  /- @proof-region region.target-node.session.3bc1589e97a58b7a begin -/
  intro Omega _ mu _ n d _ _ rows eps t tau L p hIndep hMeas hInt hMean ht hTau hL
    hpLower hpUpper hRows hMomentInt hBudget
  dsimp only
  let clip (u : ℝ) : ℝ := max (-1) (min 1 u)
  let m (i : Fin n) : ℝ := ∫ w : Omega, Real.rpow |eps i w / tau| p ∂mu
  have hclip (u : ℝ) : |clip u| ≤ 1 := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hcoeff (i : Fin n) (j : Fin d) : |rows i j / L| ≤ 1 := by
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL, one_mul]
    exact hRows i j
  have htail (a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 1) :
      mu.real {w : Omega | 2 * t < ∑ i : Fin n, a i * clip (eps i w / tau)} ≤
        Real.exp (-t) := by
    let f (i : Fin n) (z : ℝ) : ℝ := Real.exp (a i * clip (z / tau))
    let S (w : Omega) : ℝ := ∑ i : Fin n, a i * clip (eps i w / tau)
    have hclipMeas : Measurable clip := by
      unfold clip
      fun_prop
    have hfMeas (i : Fin n) : Measurable (f i) := by
      unfold f
      fun_prop
    have hterm (i : Fin n) (z : ℝ) : a i * clip (z / tau) ≤ 1 := by
      calc
        a i * clip (z / tau) ≤ |a i * clip (z / tau)| := le_abs_self _
        _ = |a i| * |clip (z / tau)| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul (ha i) (hclip _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul _
    have hfInt (i : Fin n) : Integrable (fun w => f i (eps i w)) mu := by
      apply Integrable.of_bound ((hfMeas i).comp (hMeas i)).aestronglyMeasurable (Real.exp 1)
      filter_upwards [] with w
      change ‖Real.exp (a i * clip (eps i w / tau))‖ ≤ Real.exp 1
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (hterm i (eps i w))
    have hfBound (i : Fin n) : (∫ w, f i (eps i w) ∂mu) ≤ Real.exp (m i) := by
      have hlin : Integrable (fun w => (a i / tau) * eps i w) mu :=
        (hInt i).const_mul _
      have hsum : Integrable (fun w => 1 + (a i / tau) * eps i w +
          Real.rpow |eps i w / tau| p) mu :=
        ((integrable_const (1 : ℝ)).add hlin).add (hMomentInt i)
      calc
        (∫ w, f i (eps i w) ∂mu) ≤
            ∫ w, (1 + (a i / tau) * eps i w + Real.rpow |eps i w / tau| p) ∂mu := by
          apply integral_mono (hfInt i) hsum
          intro w
          have he := huber_clipped_exp_envelope_e17070b3 p (a i) (eps i w / tau)
            hpLower hpUpper (ha i)
          have hmul : a i * (eps i w / tau) = (a i / tau) * eps i w := by ring
          rw [hmul] at he
          exact he
        _ = 1 + m i := by
          have hadd : Integrable (fun w => 1 + (a i / tau) * eps i w) mu :=
            (integrable_const (1 : ℝ)).add hlin
          rw [integral_add hadd (hMomentInt i),
            integral_add (integrable_const (1 : ℝ)) hlin, integral_const_mul, hMean i]
          simp [m]
        _ ≤ Real.exp (m i) := by simpa [add_comm] using Real.add_one_le_exp (m i)
    have hSMeas : Measurable S := by
      apply Finset.measurable_sum
      intro i hi
      exact measurable_const.mul (hclipMeas.comp ((hMeas i).div_const tau))
    have hSInt : Integrable (fun w => Real.exp (S w)) mu := by
      apply Integrable.of_bound (Real.continuous_exp.measurable.comp hSMeas).aestronglyMeasurable
        (Real.exp (n : ℝ))
      filter_upwards [] with w
      change ‖Real.exp (S w)‖ ≤ Real.exp (n : ℝ)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      calc
        S w ≤ ∑ i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hterm i (eps i w)
        _ = (n : ℝ) := by simp
    have hSBound : (∫ w, Real.exp (S w) ∂mu) ≤ Real.exp t := by
      calc
        (∫ w, Real.exp (S w) ∂mu) = ∫ w, (∏ i : Fin n, f i (eps i w)) ∂mu := by
          congr 1
          funext w
          exact Real.exp_sum Finset.univ (fun i => a i * clip (eps i w / tau))
        _ = ∏ i : Fin n, ∫ w, f i (eps i w) ∂mu :=
          hIndep.integral_fun_prod_comp (fun i => (hMeas i).aemeasurable)
            (fun i => (hfMeas i).aestronglyMeasurable)
        _ ≤ ∏ i : Fin n, Real.exp (m i) :=
          Finset.prod_le_prod (fun i _ => integral_nonneg (fun w => (Real.exp_pos _).le))
            (fun i _ => hfBound i)
        _ = Real.exp (∑ i : Fin n, m i) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp t := Real.exp_le_exp.mpr hBudget
    change mu.real {w | 2 * t < S w} ≤ _
    have hsub : {w | 2 * t < S w} ⊆ {w | Real.exp (2 * t) ≤ Real.exp (S w)} := by
      intro w hw
      exact Real.exp_le_exp.mpr (le_of_lt hw)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun w : Omega => (Real.exp_pos (S w)).le) hSInt (Real.exp (2 * t))
    have hmul : Real.exp (2 * t) * mu.real {w | 2 * t < S w} ≤ Real.exp t :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
        (hmarkov.trans hSBound)
    have hid : Real.exp (2 * t) * Real.exp (-t) = Real.exp t := by
      rw [← Real.exp_add]
      congr 1
      ring
    exact le_of_mul_le_mul_left (hmul.trans_eq hid.symm) (Real.exp_pos _)
  let A (j : Fin d) : Set Omega := {w | 2 * t < ∑ i : Fin n, (rows i j / L) * clip (eps i w / tau)}
  let B (j : Fin d) : Set Omega := {w | 2 * t < ∑ i : Fin n, -(rows i j / L) * clip (eps i w / tau)}
  have hA (j : Fin d) : mu.real (A j) ≤ Real.exp (-t) :=
    htail (fun i => rows i j / L) (fun i => hcoeff i j)
  have hB (j : Fin d) : mu.real (B j) ≤ Real.exp (-t) :=
    htail (fun i => -(rows i j / L)) (fun i => by simpa only [abs_neg] using hcoeff i j)
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hcover : {w : Omega | ∀ j : Fin d,
      |(n : ℝ)⁻¹ * ∑ i : Fin n, (rows i j / L) * clip (eps i w / tau)| ≤
        2 * t / (n : ℝ)}ᶜ ⊆ ⋃ j, A j ∪ B j := by
    intro w hw
    change ¬ (∀ j : Fin d, |(n : ℝ)⁻¹ * ∑ i : Fin n,
      (rows i j / L) * clip (eps i w / tau)| ≤ 2 * t / (n : ℝ)) at hw
    push_neg at hw
    obtain ⟨j, hj⟩ := hw
    apply Set.mem_iUnion.mpr
    use j
    let s : ℝ := ∑ i : Fin n, (rows i j / L) * clip (eps i w / tau)
    change 2 * t / (n : ℝ) < |(n : ℝ)⁻¹ * s| at hj
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn), mul_comm ((n : ℝ)⁻¹), ← div_eq_mul_inv,
      div_lt_div_iff_of_pos_right hn] at hj
    rcases lt_abs.mp hj with hj | hj
    · exact Or.inl hj
    · apply Or.inr
      change 2 * t < ∑ i : Fin n, -(rows i j / L) * clip (eps i w / tau)
      simpa only [neg_mul, Finset.sum_neg_distrib] using hj
  calc
    _ ≤ mu.real (⋃ j, A j ∪ B j) := measureReal_mono hcover
    _ ≤ ∑ j : Fin d, mu.real (A j ∪ B j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ j : Fin d, (Real.exp (-t) + Real.exp (-t)) :=
      Finset.sum_le_sum fun j _ => (measureReal_union_le _ _).trans (add_le_add (hA j) (hB j))
    _ = 2 * (d : ℝ) * Real.exp (-t) := by simp; ring
  /- @proof-region region.target-node.session.3bc1589e97a58b7a end -/

end Statlib.Imported

