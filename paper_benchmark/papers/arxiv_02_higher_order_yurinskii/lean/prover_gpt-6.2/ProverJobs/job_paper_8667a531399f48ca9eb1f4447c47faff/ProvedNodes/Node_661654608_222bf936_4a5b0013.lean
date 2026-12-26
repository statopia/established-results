import Lean
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Vocabulary
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Base
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.ProvedNodes.Node_1443474781_7b75d2ea_b8a99d97
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.ExternalNodes.Node_4e38c0b212aeaf238af1

namespace PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem yurinskii_centered_hermite_bound_222bf936 : ∀ (d : ℕ) (hd : 0 < d) (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (eta sigma : ℝ) (heta : 0 < eta) (hsigma : 0 < sigma)
    (k : ℕ) (c : (Fin d → ℕ) → ℝ),
    let f : (Fin d → ℝ) → ℝ := yurinskiiSmooth A p eta sigma
    let e : Fin d → Fin d → ℝ := fun j i => if i = j then 1 else 0
    let D : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun a =>
      (List.finRange d).foldr
        (fun j F x => iteratedDeriv (a j) (fun t : ℝ => F (x + t • e j)) 0) f
    (∀ a : Fin d → ℕ, Continuous (D a) ∧ Measurable (D a) ∧
      ∀ x : Fin d → ℝ,
        |D a x| ≤ (1 / sigma) ^ yurinskiiDegree a *
          Real.sqrt (yurinskiiMultiFactorial a : ℝ)) ∧
    (∀ w : Fin d → ℝ,
      |∑ ell ∈ Finset.Icc 1 k, ∑ a ∈ yurinskiiMultiIndices d ell,
        (c a / (yurinskiiMultiFactorial a : ℝ)) * D a w| ≤
        (1 / 2 : ℝ) * Real.sqrt
          (∑ ell ∈ Finset.Icc 1 k, ∑ a ∈ yurinskiiMultiIndices d ell,
            (c a) ^ (2 : ℕ) * (1 / sigma) ^ (2 * ell) /
              (yurinskiiMultiFactorial a : ℝ))) := by
  /- @proof-region region.target-node.session.3e534668bb73f528 begin -/
  classical
  intro d hd A hA p hp eta sigma heta hsigma k c f e D
  let g := yurinskiiCutoff A p eta
  let μ := yurinskiiStdGaussian d
  let H : ℕ → ℝ → ℝ := fun j t =>
    (-1 : ℝ) ^ j * Real.exp (t ^ (2 : ℕ) / 2) *
      iteratedDeriv j (fun u : ℝ => Real.exp (-(u ^ (2 : ℕ)) / 2)) t
  let P : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun a z => ∏ i : Fin d, H (a i) (z i)
  have horth (a b : Fin d → ℕ) :
      (∫ z, P a z * P b z ∂μ) =
        (yurinskiiMultiFactorial a : ℝ) * (if a = b then 1 else 0) :=
    ext_hermite_orthogonality_samworth_and_shah_2026_4e38c0b2 d hd a b
  have hg (x : Fin d → ℝ) : 0 ≤ g x ∧ g x ≤ 1 := by
    dsimp [g, yurinskiiCutoff]
    split
    · norm_num
    · exact ⟨le_max_right _ _, max_le (sub_le_self _ (by positivity)) zero_le_one⟩
  have hfact (a : Fin d → ℕ) : 0 < (yurinskiiMultiFactorial a : ℝ) := by
    unfold yurinskiiMultiFactorial
    positivity
  have hgmeas : Measurable g := by
    have hn : Continuous (yurinskiiNormP (d := d) p) := by
      by_cases ht : p = ⊤
      · simpa [yurinskiiNormP, ht] using (continuous_norm : Continuous fun x : Fin d → ℝ => ‖x‖)
      · have hc (j : Fin d) : Continuous fun x : Fin d → ℝ => Real.rpow |x j| p.toReal :=
          (Real.continuous_rpow_const ENNReal.toReal_nonneg).comp (by fun_prop)
        have hs : Continuous fun x : Fin d → ℝ => ∑ j : Fin d, Real.rpow |x j| p.toReal := by
          fun_prop
        change Continuous (fun x : Fin d → ℝ => yurinskiiNormP p x)
        simpa only [yurinskiiNormP, if_neg ht, Function.comp_def] using
          (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p.toReal)).comp hs
    let B := yurinskiiEnlargement A p eta
    have hm : Measurable (fun x => yurinskiiDistP p x B) := by
      apply measurable_of_Iio
      intro t
      have heq : (fun x => yurinskiiDistP p x B) ⁻¹' Set.Iio t =
          ⋃ y : B, {x | ENNReal.ofReal (yurinskiiNormP p (x - y.val)) < t} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iio, yurinskiiDistP, iInf_lt_iff,
          Set.mem_iUnion, Set.mem_setOf_eq]
      rw [heq]
      apply IsOpen.measurableSet
      apply isOpen_iUnion
      intro y
      exact isOpen_lt (ENNReal.continuous_ofReal.comp (hn.comp (by fun_prop))) continuous_const
    change Measurable (fun x => if yurinskiiDistP p x B = ⊤ then 0
      else max (1 - (yurinskiiDistP p x B).toReal / eta) 0)
    have htop : MeasurableSet {x | yurinskiiDistP p x B = ⊤} :=
      hm (measurableSet_singleton (⊤ : ℝ≥0∞))
    have hreal := ENNReal.measurable_toReal.comp hm
    exact Measurable.ite htop measurable_const
      ((measurable_const.sub (hreal.div_const eta)).max measurable_const)
  have hjet (a : Fin d → ℕ) : Continuous (D a) ∧
      ∀ x, D a x = (1 / sigma) ^ yurinskiiDegree a *
        ∫ z, g (x + sigma • z) * P a z ∂μ :=
    yurinskii_gaussian_fold_hermite_identity_7b75d2ea d hd g hgmeas hg sigma hsigma a
  have hp2 (a : Fin d → ℕ) : MemLp (P a) 2 μ := by
    have hi : Integrable (fun z => P a z * P a z) μ := by
      by_contra h
      have hh := horth a a
      rw [integral_undef h, if_pos rfl, mul_one] at hh
      exact (ne_of_gt (hfact a)) hh.symm
    have hc (j : ℕ) : Continuous (H j) := by
      have hs : ContDiff ℝ ⊤ (fun u : ℝ => Real.exp (-(u ^ (2 : ℕ)) / 2)) := by fun_prop
      exact (continuous_const.mul (by fun_prop)).mul
        (hs.continuous_iteratedDeriv j le_top)
    have hpc : Continuous (P a) := by
      exact continuous_finset_prod _ (fun j _ => (hc (a j)).comp (by fun_prop))
    exact (memLp_two_iff_integrable_sq hpc.measurable.aestronglyMeasurable).2
      (by simpa only [pow_two] using hi)
  letI : IsProbabilityMeasure μ := by
    dsimp [μ, yurinskiiStdGaussian]
    infer_instance
  have hCS (U V : (Fin d → ℝ) → ℝ) (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
      |∫ z, U z * V z ∂μ| ≤
        Real.sqrt (∫ z, U z ^ 2 ∂μ) * Real.sqrt (∫ z, V z ^ 2 ∂μ) := by
    calc
      _ ≤ ∫ z, ‖U z‖ * ‖V z‖ ∂μ := by
        simpa only [Real.norm_eq_abs, abs_mul] using
          (norm_integral_le_integral_norm (μ := μ) (fun z => U z * V z))
      _ ≤ _ := by
        have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
          (show MemLp U (ENNReal.ofReal 2) μ from by simpa using hU)
          (show MemLp V (ENNReal.ofReal 2) μ from by simpa using hV)
        simpa only [Real.sqrt_eq_rpow, ← Nat.cast_ofNat (R := ℝ) (n := 2),
          Real.rpow_natCast, Real.norm_eq_abs, sq_abs] using h
  have hbounded (U : (Fin d → ℝ) → ℝ) (hU : Measurable U) (M : ℝ)
      (hM : 0 ≤ M) (hb : ∀ z, |U z| ≤ M) :
      MemLp U 2 μ ∧ Real.sqrt (∫ z, U z ^ 2 ∂μ) ≤ M := by
    refine ⟨MemLp.of_bound hU.aestronglyMeasurable M (Filter.Eventually.of_forall ?_), ?_⟩
    · simpa only [Real.norm_eq_abs] using hb
    have hint : (∫ z, U z ^ 2 ∂μ) ≤ M ^ 2 := by
      calc
        _ ≤ ∫ _ : Fin d → ℝ, M ^ 2 ∂μ := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            (integrable_const _)
          exact Filter.Eventually.of_forall fun z => by
            have h := abs_le.mp (hb z)
            have hz : 0 ≤ U z + M := by linarith [h.1]
            nlinarith [mul_nonneg (sub_nonneg.mpr h.2) hz]
        _ = _ := by rw [integral_const, measureReal_univ_eq_one, one_smul]
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg hM] using Real.sqrt_le_sqrt hint
  have hG (x : Fin d → ℝ) : Measurable (fun z => g (x + sigma • z)) :=
    hgmeas.comp (by fun_prop)
  constructor
  · intro a
    refine ⟨(hjet a).1, (hjet a).1.measurable, ?_⟩
    intro x
    have hb := hbounded _ (hG x) 1 zero_le_one (fun z => by
      rw [abs_of_nonneg (hg _).1]
      exact (hg _).2)
    have hh := hCS _ _ hb.1 (hp2 a)
    have hsq : (∫ z, P a z ^ 2 ∂μ) = (yurinskiiMultiFactorial a : ℝ) := by
      simpa [pow_two] using horth a a
    rw [hsq] at hh
    rw [(hjet a).2 x, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / sigma) ^ yurinskiiDegree a)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hh.trans (by simpa using mul_le_mul_of_nonneg_right hb.2 (Real.sqrt_nonneg _))
  · intro w
    let S := Finset.Icc 1 k
    let T := yurinskiiMultiIndices d
    let q : ℕ → (Fin d → ℕ) → ℝ := fun l a =>
      (c a / (yurinskiiMultiFactorial a : ℝ)) * (1 / sigma) ^ l
    let J : (Fin d → ℝ) → ℝ := fun z => ∑ l ∈ S, ∑ a ∈ T l, q l a * P a z
    let U : (Fin d → ℝ) → ℝ := fun z => g (w + sigma • z) - 1 / 2
    have hdeg (l : ℕ) (a : Fin d → ℕ) (ha : a ∈ T l) : yurinskiiDegree a = l :=
      (Finset.mem_filter.mp ha).2
    have hzero (a : Fin d → ℕ) (ha : a ≠ 0) : (∫ z, P a z ∂μ) = 0 := by
      have hz (z : Fin d → ℝ) : P 0 z = 1 := by
        have hH (t : ℝ) : H 0 t = 1 := by
          dsimp only [H]
          rw [iteratedDeriv_zero, pow_zero, one_mul, ← Real.exp_add]
          convert Real.exp_zero using 1
          ring
        simp [P, hH]
      simpa only [hz, mul_one, if_neg ha, mul_zero] using horth a 0
    have hposdeg (l : ℕ) (hl : l ∈ S) (a : Fin d → ℕ) (ha : a ∈ T l) : a ≠ 0 := by
      intro he
      have hh := hdeg l a ha
      rw [he] at hh
      have h0 : yurinskiiDegree (0 : Fin d → ℕ) = 0 := by simp [yurinskiiDegree]
      rw [h0] at hh
      have hl' := (Finset.mem_Icc.mp hl).1
      omega
    have hJ : MemLp J 2 μ :=
      memLp_finset_sum S (fun l _ => memLp_finset_sum (T l) (fun a _ => (hp2 a).const_mul _))
    have hU := hbounded U ((hG w).sub measurable_const) (1 / 2) (by positivity)
      (fun z => by
        apply abs_le.mpr
        have hh := hg (w + sigma • z)
        change -(1 / 2 : ℝ) ≤ g (w + sigma • z) - 1 / 2 ∧
          g (w + sigma • z) - 1 / 2 ≤ 1 / 2
        constructor <;> linarith [hh.1, hh.2])
    have hlin (V : (Fin d → ℝ) → ℝ) (hV : MemLp V 2 μ) :
        (∫ z, V z * J z ∂μ) = ∑ l ∈ S, ∑ a ∈ T l, q l a * ∫ z, V z * P a z ∂μ := by
      have hi (l : ℕ) (a : Fin d → ℕ) : Integrable (fun z => V z * (q l a * P a z)) μ :=
        hV.integrable_mul ((hp2 a).const_mul (q l a))
      change (∫ z, V z * (∑ l ∈ S, ∑ a ∈ T l, q l a * P a z) ∂μ) = _
      simp only [Finset.mul_sum]
      rw [integral_finset_sum S (fun l _ => integrable_finset_sum (T l) (fun a _ => hi l a))]
      apply Finset.sum_congr rfl
      intro l _
      rw [integral_finset_sum (T l) (fun a _ => hi l a)]
      apply Finset.sum_congr rfl
      intro a _
      simp only [← integral_const_mul]
      congr 1
      funext z
      ring
    have hdiag (l : ℕ) (hl : l ∈ S) (a : Fin d → ℕ) (ha : a ∈ T l) :
        (∫ z, J z * P a z ∂μ) = q l a * (yurinskiiMultiFactorial a : ℝ) := by
      simp only [mul_comm (J _) (P a _)]
      rw [hlin (P a) (hp2 a)]
      simp only [horth]
      rw [Finset.sum_eq_single_of_mem l hl]
      · rw [Finset.sum_eq_single_of_mem a ha]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
      · intro m _ hm
        apply Finset.sum_eq_zero
        intro b hb
        have hne : a ≠ b := by
          intro he
          exact hm ((hdeg m b hb).symm.trans (he ▸ hdeg l a ha))
        simp [hne]
    have hvar : (∫ z, J z ^ 2 ∂μ) =
        ∑ l ∈ S, ∑ a ∈ T l, c a ^ (2 : ℕ) * (1 / sigma) ^ (2 * l) /
          (yurinskiiMultiFactorial a : ℝ) := by
      simp only [pow_two (J _)]
      rw [hlin J hJ]
      apply Finset.sum_congr rfl
      intro l hl
      apply Finset.sum_congr rfl
      intro a ha
      rw [hdiag l hl a ha, pow_mul]
      dsimp only [q]
      field_simp [ne_of_gt (hfact a), ne_of_gt hsigma]
      ring
    have hcenter (l : ℕ) (hl : l ∈ S) (a : Fin d → ℕ) (ha : a ∈ T l) :
        (∫ z, U z * P a z ∂μ) = ∫ z, g (w + sigma • z) * P a z ∂μ := by
      have hgw := (hbounded _ (hG w) 1 zero_le_one (fun z => by
        rw [abs_of_nonneg (hg _).1]
        exact (hg _).2)).1
      have hi : Integrable (fun z => g (w + sigma • z) * P a z) μ :=
        hgw.integrable_mul (hp2 a)
      have hi' : Integrable (fun z => (1 / 2 : ℝ) * P a z) μ :=
        ((hp2 a).const_mul _).integrable (by norm_num)
      simp only [U, sub_mul]
      rw [integral_sub hi hi', integral_const_mul, hzero a (hposdeg l hl a ha), mul_zero, sub_zero]
    have hval : (∫ z, U z * J z ∂μ) =
        ∑ l ∈ S, ∑ a ∈ T l, (c a / (yurinskiiMultiFactorial a : ℝ)) * D a w := by
      rw [hlin U hU.1]
      apply Finset.sum_congr rfl
      intro l hl
      apply Finset.sum_congr rfl
      intro a ha
      rw [hcenter l hl a ha, (hjet a).2 w, hdeg l a ha]
      exact mul_assoc _ _ _
    rw [← hval, ← hvar]
    exact (hCS U J hU.1 hJ).trans (mul_le_mul_of_nonneg_right hU.2 (Real.sqrt_nonneg _))
  /- @proof-region region.target-node.session.3e534668bb73f528 end -/

end Statlib.Imported

