import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v

set_option autoImplicit false in
theorem logistic_bounded_iterated_derivatives_a253d926 : ∀ (m : ℕ) (ell : ℝ) (hell : 0 < ell),
    let F : (Fin m → ℝ) → ℝ :=
      fun x => (1 + ∑ j : Fin m, Real.exp (x j / ell))⁻¹
    ContDiff ℝ 3 F ∧
      ∀ k : ℕ, k ≤ 3 → ∃ C : ℝ, 0 ≤ C ∧
        ∀ x : Fin m → ℝ, ‖iteratedFDeriv ℝ k F x‖ ≤ C := by
  /- @proof-region region.target-node.session.515a7d3e5ecb56aa begin -/
  intro m ell hell
  let E := Fin m → ℝ
  let S : E → ℝ := fun x => 1 + ∑ j : Fin m, Real.exp (x j / ell)
  let F : E → ℝ := fun x => (S x)⁻¹
  change ContDiff ℝ 3 F ∧ ∀ k : ℕ, k ≤ 3 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : E, ‖iteratedFDeriv ℝ k F x‖ ≤ C
  have hS : ∀ x, 1 ≤ S x := by
    intro x
    dsimp [S]
    have h : 0 ≤ ∑ j : Fin m, Real.exp (x j / ell) :=
      Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
    linarith
  have hpos : ∀ x, 0 < S x := fun x => lt_of_lt_of_le zero_lt_one (hS x)
  have hSm : ContDiff ℝ 3 S := by
    dsimp [S]
    fun_prop
  have hFm : ContDiff ℝ 3 F := hSm.inv (fun x => (hpos x).ne')
  refine ⟨hFm, ?_⟩
  intro k hk
  let P := ℝ × E
  let Q : P → ℝ := fun p => p.1 ^ 2 + ∑ j : Fin m, p.2 j ^ 2
  let D : P × E → ℝ := fun z =>
    z.1.1 ^ 2 + (∑ j : Fin m, z.1.2 j ^ 2 * Real.exp (z.2 j / ell)) +
      (1 - Q z.1) ^ 2
  have hDm : ContDiff ℝ 3 D := by
    dsimp [D, Q, P, E]
    fun_prop
  have hDpos : ∀ z, 0 < D z := by
    intro z
    have hterm : ∀ j : Fin m, 0 ≤ z.1.2 j ^ 2 * Real.exp (z.2 j / ell) :=
      fun j => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hsum : 0 ≤ ∑ j : Fin m, z.1.2 j ^ 2 * Real.exp (z.2 j / ell) :=
      Finset.sum_nonneg fun j _ => hterm j
    by_contra! hz
    have h1 : z.1.1 ^ 2 = 0 := by
      dsimp [D] at hz
      linarith [sq_nonneg z.1.1, sq_nonneg (1 - Q z.1)]
    have h2 : (∑ j : Fin m, z.1.2 j ^ 2 * Real.exp (z.2 j / ell)) = 0 := by
      dsimp [D] at hz
      linarith [sq_nonneg z.1.1, sq_nonneg (1 - Q z.1)]
    have h3 : ∀ j : Fin m, z.1.2 j ^ 2 = 0 := by
      intro j
      have hj : z.1.2 j ^ 2 * Real.exp (z.2 j / ell) ≤
          ∑ i : Fin m, z.1.2 i ^ 2 * Real.exp (z.2 i / ell) :=
        Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ j)
      rw [h2] at hj
      exact (mul_eq_zero.mp (le_antisymm hj (hterm j))).resolve_right (Real.exp_pos _).ne'
    have hq : Q z.1 = 0 := by simp [Q, h1, h3]
    change z.1.1 ^ 2 + (∑ j : Fin m, z.1.2 j ^ 2 * Real.exp (z.2 j / ell)) +
      (1 - Q z.1) ^ 2 ≤ 0 at hz
    rw [h1, h2, hq] at hz
    norm_num at hz
  let H : P × E → ℝ := fun z => z.1.1 ^ 2 * (D z)⁻¹
  have hH : ContDiff ℝ 3 H := by
    have ha : ContDiff ℝ 3 (fun z : P × E => z.1.1 ^ 2) := by
      dsimp [P, E]
      fun_prop
    exact ha.mul (hDm.inv fun z => (hDpos z).ne')
  let p : E → P := fun x =>
    (Real.sqrt (F x), fun j => Real.sqrt (F x * Real.exp (x j / ell)))
  have hFpos (x : E) : 0 < F x := inv_pos.mpr (hpos x)
  have hp0 (x : E) : (p x).1 ^ 2 = F x := Real.sq_sqrt (hFpos x).le
  have hpj (x : E) (j : Fin m) : (p x).2 j ^ 2 = F x * Real.exp (x j / ell) :=
    Real.sq_sqrt (mul_nonneg (hFpos x).le (Real.exp_pos _).le)
  have hQ (x : E) : Q (p x) = 1 := by
    simp only [Q, hp0, hpj, ← Finset.mul_sum]
    rw [← mul_one_add]
    change (S x)⁻¹ * S x = 1
    simp [(hpos x).ne']
  have htranslate (x y : E) : H (p x, y) = F (y + x) := by
    have hd : D (p x, y) = F x * S (y + x) := by
      simp only [D, hp0, hpj, hQ, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
      simp only [S]
      rw [mul_add, mul_one, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      change F x * Real.exp (x j / ell) * Real.exp (y j / ell) =
        F x * Real.exp ((y j + x j) / ell)
      rw [add_div, Real.exp_add]
      ring
    change (p x).1 ^ 2 * (D (p x, y))⁻¹ = (S (y + x))⁻¹
    rw [hp0, hd]
    field_simp [(hFpos x).ne', (hpos (y + x)).ne']
  have hpball (x : E) : (p x, (0 : E)) ∈ Metric.closedBall (0 : P × E) 1 := by
    have hp₁ : (p x).1 ^ 2 ≤ 1 := by
      have hs : 0 ≤ ∑ j : Fin m, (p x).2 j ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      have h := hQ x
      dsimp only [Q] at h
      linarith
    have hp₂ (j : Fin m) : (p x).2 j ^ 2 ≤ 1 := by
      have hs : (p x).2 j ^ 2 ≤ ∑ i : Fin m, (p x).2 i ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg ((p x).2 i)) (Finset.mem_univ j)
      have h := hQ x
      dsimp only [Q] at h
      linarith [sq_nonneg (p x).1]
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, norm_zero]
    refine ⟨?_, zero_le_one⟩
    rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [Real.sqrt_nonneg (F x)]
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [hp₂ j, Real.sqrt_nonneg (F x * Real.exp (x j / ell))]
  have hk' : (k : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk
  have hbdd : BddAbove ((fun z : P × E => ‖iteratedFDeriv ℝ k H z‖) ''
      Metric.closedBall (0 : P × E) 1) :=
    (ProperSpace.isCompact_closedBall (0 : P × E) 1).bddAbove_image
      (hH.continuous_iteratedFDeriv hk').norm.continuousOn
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  let J : E →L[ℝ] P × E := ContinuousLinearMap.inr ℝ P E
  let a : P × E := (p x, 0)
  let G : P × E → ℝ := fun z => H (z + a)
  have hG : ContDiff ℝ 3 G := by
    change ContDiff ℝ 3 (H ∘ fun z => z + a)
    apply hH.comp
    fun_prop
  have heq : (fun y => F (y + x)) = G ∘ J := by
    funext y
    change F (y + x) = H (J y + a)
    simp only [J, a, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero]
    exact (htranslate x y).symm
  have hder : iteratedFDeriv ℝ k F x =
      (iteratedFDeriv ℝ k H a).compContinuousLinearMap (fun _ => J) := by
    calc
      iteratedFDeriv ℝ k F x = iteratedFDeriv ℝ k (fun y => F (y + x)) 0 := by
        rw [iteratedFDeriv_comp_add_right, zero_add]
      _ = (iteratedFDeriv ℝ k G (J 0)).compContinuousLinearMap (fun _ => J) := by
        rw [heq, J.iteratedFDeriv_comp_right hG 0 hk']
      _ = _ := by
        rw [map_zero]
        change (iteratedFDeriv ℝ k (fun z => H (z + a)) 0).compContinuousLinearMap
          (fun _ => J) = _
        rw [iteratedFDeriv_comp_add_right, zero_add]
  have hbound : ‖iteratedFDeriv ℝ k H a‖ ≤ max C 0 :=
    (hC (Set.mem_image_of_mem _ (hpball x))).trans (le_max_left _ _)
  rw [hder]
  apply ContinuousMultilinearMap.opNorm_le_bound (le_max_right _ _)
  intro v
  change ‖iteratedFDeriv ℝ k H a (fun i => J (v i))‖ ≤ max C 0 * ∏ i, ‖v i‖
  have hv (i : Fin k) : ‖J (v i)‖ = ‖v i‖ := by
    simp [J, ContinuousLinearMap.inr_apply, Prod.norm_def, norm_nonneg]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k H a‖ * ∏ i, ‖J (v i)‖ :=
      (iteratedFDeriv ℝ k H a).le_opNorm _
    _ ≤ _ := by
      simp only [hv]
      exact mul_le_mul_of_nonneg_right hbound (Finset.prod_nonneg fun i _ => norm_nonneg _)
  /- @proof-region region.target-node.session.515a7d3e5ecb56aa end -/

end Statlib.Imported

