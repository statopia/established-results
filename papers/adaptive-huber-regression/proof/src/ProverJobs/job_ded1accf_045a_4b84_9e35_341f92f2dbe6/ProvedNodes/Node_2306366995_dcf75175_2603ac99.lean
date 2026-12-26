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
theorem huber_empirical_differential_dcf75175 : ∀ (n d : ℕ) [NeZero n] [NeZero d]
    (rows : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (tau : ℝ) (hTau : 0 < tau),
    let F : (Fin d → ℝ) → ℝ := huberEmpiricalLoss tau rows y
    let psi : ℝ → ℝ := fun z => max (-tau) (min tau z)
    let G : (Fin d → ℝ) → Fin d → ℝ := fun b j =>
      -((n : ℝ)⁻¹) * ∑ i : Fin n, psi (y i - huberDot (rows i) b) * rows i j
    ConvexOn ℝ Set.univ F ∧
      ∀ b : Fin d → ℝ, ∃ D : (Fin d → ℝ) →L[ℝ] ℝ,
        HasFDerivAt F D b ∧ ∀ h : Fin d → ℝ, D h = huberDot (G b) h := by
  /- @proof-region region.target-node.session.7156070dc9d2fd99 begin -/
  intro n d _ _ rows y tau hTau
  dsimp only
  have hsq (z : ℝ) : HasDerivAt (fun v : ℝ => v ^ 2 / 2) z z := by
    convert ((hasDerivAt_id z).pow 2).div_const (2 : ℝ) using 1 <;>
      simp [id] <;> ring
  have hzero : HasDerivAt (fun v : ℝ => (max v 0) ^ 2 / 2) 0 0 := by
    have hp : HasDerivWithinAt (fun v : ℝ => (max v 0) ^ 2 / 2) 0
        (Set.Ici 0) 0 := by
      apply (hsq 0).hasDerivWithinAt.congr_of_mem
      · intro v hv
        rw [max_eq_left hv]
      · exact (le_rfl : (0 : ℝ) ≤ 0)
    have hm : HasDerivWithinAt (fun v : ℝ => (max v 0) ^ 2 / 2) 0
        (Set.Iic 0) 0 := by
      apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem
      · intro v hv
        rw [max_eq_right hv]
        norm_num
      · exact (le_rfl : (0 : ℝ) ≤ 0)
    have hu : Set.Ici (0 : ℝ) ∪ Set.Iic 0 = Set.univ := by
      ext v
      simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, Set.mem_univ, iff_true]
      exact le_total 0 v
    have h := hp.union hm
    rw [hu] at h
    exact hasDerivWithinAt_univ.mp h
  have hpart (z : ℝ) : HasDerivAt (fun v : ℝ => (max v 0) ^ 2 / 2) (max z 0) z := by
    rcases lt_trichotomy z 0 with hn | he | hp
    · rw [max_eq_right hn.le]
      apply (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [eventually_lt_nhds hn] with v hv
      rw [max_eq_right hv.le]
      norm_num
    · subst z
      simpa using hzero
    · rw [max_eq_left hp.le]
      apply (hsq z).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hp] with v hv
      rw [max_eq_left hv.le]
  have hre (z : ℝ) :
      huberLoss tau z = z ^ 2 / 2 - (max (z - tau) 0) ^ 2 / 2 -
        (max (-z - tau) 0) ^ 2 / 2 := by
    by_cases hp : tau < z
    · have hz : 0 ≤ z := by linarith
      rw [huberLoss, abs_of_nonneg hz, if_neg (not_le.mpr hp),
        max_eq_left (by linarith : 0 ≤ z - tau),
        max_eq_right (by linarith : -z - tau ≤ 0)]
      ring
    · by_cases hn : z < -tau
      · have hz : z ≤ 0 := by linarith
        rw [huberLoss, abs_of_nonpos hz, if_neg (by linarith : ¬ -z ≤ tau),
          max_eq_right (by linarith : z - tau ≤ 0),
          max_eq_left (by linarith : 0 ≤ -z - tau)]
        ring
      · have h₁ := le_of_not_gt hp
        have h₂ := le_of_not_gt hn
        rw [huberLoss, if_pos (abs_le.mpr ⟨h₂, h₁⟩),
          max_eq_right (by linarith : z - tau ≤ 0),
          max_eq_right (by linarith : -z - tau ≤ 0)]
        ring
  have hclip (z : ℝ) : z - max (z - tau) 0 + max (-z - tau) 0 =
      max (-tau) (min tau z) := by
    by_cases hp : tau < z
    · rw [max_eq_left (by linarith : 0 ≤ z - tau),
        max_eq_right (by linarith : -z - tau ≤ 0), min_eq_left hp.le,
        max_eq_right (by linarith : -tau ≤ tau)]
      ring
    · have h₁ := le_of_not_gt hp
      rw [max_eq_right (by linarith : z - tau ≤ 0), min_eq_right h₁]
      by_cases hn : z < -tau
      · rw [max_eq_left (by linarith : 0 ≤ -z - tau), max_eq_left hn.le]
        ring
      · rw [max_eq_right (by linarith [le_of_not_gt hn] : -z - tau ≤ 0),
          max_eq_right (le_of_not_gt hn)]
        ring
  have hs (z : ℝ) : HasDerivAt (huberLoss tau) (max (-tau) (min tau z)) z := by
    have hp := (hpart (z - tau)).comp z ((hasDerivAt_id z).sub_const tau)
    have hinner : HasDerivAt (fun v : ℝ => -v - tau) (-1 : ℝ) z := by
      simpa [id] using (((hasDerivAt_id z).const_sub (0 : ℝ)).sub_const tau)
    have hm := (hpart (-z - tau)).comp z hinner
    have hm' : HasDerivAt (fun v : ℝ => (max (-v - tau) 0) ^ 2 / 2)
        (-max (-z - tau) 0) z := by
      simpa [Function.comp_def, id] using hm
    have hp' : HasDerivAt (fun v : ℝ => (max (v - tau) 0) ^ 2 / 2)
        (max (z - tau) 0) z := by
      simpa [Function.comp_def, id] using hp
    rw [← hclip]
    convert ((hsq z).sub hp').sub hm' using 1
    · funext v
      exact hre v
    · ring
  have hc : ConvexOn ℝ Set.univ (huberLoss tau) := by
    apply MonotoneOn.convexOn_of_deriv convex_univ
    · exact (continuous_iff_continuousAt.mpr fun z => (hs z).continuousAt).continuousOn
    · exact (show Differentiable ℝ (huberLoss tau) from
        fun z => (hs z).differentiableAt).differentiableOn
    · intro u _ v _ huv
      rw [(hs u).deriv, (hs v).deriv]
      exact max_le_max le_rfl (min_le_min le_rfl huv)
  let L (i : Fin n) : (Fin d → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin d, rows i j • ContinuousLinearMap.proj j
  have hL (i : Fin n) (b : Fin d → ℝ) : L i b = huberDot (rows i) b := by
    simp only [L, huberDot, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
  let r (i : Fin n) (b : Fin d → ℝ) := y i - L i b
  have hr (i : Fin n) (b : Fin d → ℝ) : r i b = y i - huberDot (rows i) b := by
    change y i - L i b = y i - huberDot (rows i) b
    rw [hL]
  have hn : 0 ≤ (n : ℝ)⁻¹ := by positivity
  constructor
  · change ConvexOn ℝ Set.univ (huberEmpiricalLoss tau rows y)
    have hsum : ConvexOn ℝ Set.univ (fun b : Fin d → ℝ =>
        ∑ i : Fin n, huberLoss tau (r i b)) := by
      refine ⟨convex_univ, ?_⟩
      intro p _ q _ a c ha hc' hac
      have haff (i : Fin n) : r i (a • p + c • q) = a • r i p + c • r i q := by
        simp only [r, map_add, map_smul, smul_eq_mul]
        linear_combination -(y i) * hac
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [haff]
      exact hc.2 (Set.mem_univ (r i p)) (Set.mem_univ (r i q)) ha hc' hac
    simpa only [huberEmpiricalLoss, hr, smul_eq_mul] using hsum.smul hn
  · intro b
    let A (i : Fin n) : (Fin d → ℝ) →L[ℝ] ℝ :=
      max (-tau) (min tau (r i b)) • (-L i)
    have hd (i : Fin n) : HasFDerivAt (fun v => huberLoss tau (r i v)) (A i) b :=
      (hs (r i b)).comp_hasFDerivAt b ((L i).hasFDerivAt.const_sub (y i))
    have hsum : HasFDerivAt (fun v => ∑ i : Fin n, huberLoss tau (r i v))
        (∑ i : Fin n, A i) b :=
      HasFDerivAt.fun_sum (fun i _ => hd i)
    refine ⟨(n : ℝ)⁻¹ • (∑ i : Fin n, A i), ?_, ?_⟩
    · simpa only [huberEmpiricalLoss, hr] using hsum.const_mul ((n : ℝ)⁻¹)
    · intro h
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.neg_apply, smul_eq_mul, A, hL, huberDot]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))]
      apply Finset.sum_congr rfl
      intro i _
      rw [hr i b, ← mul_assoc, mul_neg, ← neg_mul, Finset.mul_sum]
      simp only [huberDot]
      apply Finset.sum_congr rfl
      intro j _
      ring
  /- @proof-region region.target-node.session.7156070dc9d2fd99 end -/

end Statlib.Imported

