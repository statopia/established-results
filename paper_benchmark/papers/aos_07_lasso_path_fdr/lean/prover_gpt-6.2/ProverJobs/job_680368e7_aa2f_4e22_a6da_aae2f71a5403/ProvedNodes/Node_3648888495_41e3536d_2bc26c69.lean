import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem gaussian_design_fixed_unit_small_ball_41e3536d : ∃ C : ℝ, 1 ≤ C ∧
      ∀ (n p : ℕ), 0 < n →
        ∀ (u : LassoVec p), (∑ j : Fin p, u j ^ 2) = 1 →
          ∀ (b : ℝ), 0 < b →
            let M : Measure (LassoDesign n p) :=
              Measure.pi (fun _ : Fin n =>
                Measure.pi (fun _ : Fin p => gaussianReal 0 ((n : ℝ≥0)⁻¹)))
            M.real {X : LassoDesign n p |
              Real.sqrt (∑ i : Fin n, (∑ j : Fin p, X i j * u j) ^ 2) < 2 * b} ≤
              (C * b) ^ n := by
  /- @proof-region region.target-node.session.99ad0012740e17c4 begin -/
  classical
  refine ⟨2 * Real.exp (1 / 2), ?_, ?_⟩
  · have h := Real.add_one_le_exp (1 / 2 : ℝ)
    linarith
  intro n p hn u hu b hb M
  let v : ℝ≥0 := (n : ℝ≥0)⁻¹
  let R : Measure (LassoVec p) := Measure.pi (fun _ : Fin p => gaussianReal 0 v)
  let f : LassoVec p → ℝ := fun x => ∑ j : Fin p, x j * u j
  let F : LassoDesign n p → LassoVec n := fun X i => f (X i)
  let N : Measure (LassoVec n) := Measure.pi (fun _ : Fin n => gaussianReal 0 v)
  have hf : Measurable f := by
    dsimp [f]
    fun_prop
  have hrow : Measure.map f R = gaussianReal 0 v := by
    haveI : IsProbabilityMeasure R := by dsimp [R]; infer_instance
    letI : IsProbabilityMeasure (Measure.map f R) := Measure.isProbabilityMeasure_map hf.aemeasurable
    apply Measure.ext_of_charFun
    funext t
    have hm : Measurable (fun y : ℝ => Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) := by
      fun_prop
    rw [charFun_apply_real, integral_map hf.aemeasurable hm.aestronglyMeasurable]
    let g : Fin p → ℝ → ℂ := fun j x =>
      Complex.exp (((t * u j : ℝ) : ℂ) * (x : ℂ) * Complex.I)
    have hprod (x : LassoVec p) :
        Complex.exp ((t : ℂ) * (f x : ℂ) * Complex.I) = ∏ j, g j (x j) := by
      dsimp [f, g]
      rw [← Complex.exp_sum]
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      ring
    simp_rw [hprod]
    change (∫ x, ∏ j, g j (x j) ∂Measure.pi (fun _ : Fin p => gaussianReal 0 v)) = _
    rw [integral_fintype_prod_eq_prod]
    have hg (j : Fin p) : (∫ x, g j x ∂gaussianReal 0 v) =
        charFun (gaussianReal 0 v) (t * u j) := by
      rw [charFun_apply_real]
    simp_rw [hg, charFun_gaussianReal]
    rw [← Complex.exp_sum]
    congr 1
    have hcast : (∑ j : Fin p, (u j : ℂ) ^ 2) = 1 := by exact_mod_cast hu
    calc
      _ = (-(v : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 * ∑ j : Fin p, (u j : ℂ) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        push_cast
        ring
      _ = _ := by rw [hcast]; push_cast; ring
  have hF : MeasurePreserving F M N := by
    change MeasurePreserving (fun X i => f (X i))
      (Measure.pi (fun _ : Fin n => R)) (Measure.pi (fun _ : Fin n => gaussianReal 0 v))
    exact measurePreserving_pi _ _ (fun _ => ⟨hf, hrow⟩)
  let S : Set (LassoVec n) := {y | Real.sqrt (∑ i : Fin n, y i ^ 2) < 2 * b}
  have hS : MeasurableSet S := by
    apply measurableSet_lt _ measurable_const
    change Measurable (fun y : LassoVec n => Real.sqrt (∑ i : Fin n, y i ^ 2))
    fun_prop
  have hpre : M.real (F ⁻¹' S) = N.real S := by
    simp only [Measure.real, ← hF.map_eq, Measure.map_apply hF.measurable hS]
  change M.real (F ⁻¹' S) ≤ _
  rw [hpre]
  haveI : IsProbabilityMeasure N := by dsimp [N]; infer_instance
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hv : (v : ℝ) = (n : ℝ)⁻¹ := by simp [v, NNReal.coe_inv, NNReal.coe_natCast]
  have hvR : 0 < (v : ℝ) := by rw [hv]; positivity
  have hv0 : v ≠ 0 := by exact_mod_cast hvR.ne'
  let t : ℝ := 1 / (8 * (v : ℝ) * b ^ 2)
  have ht : 0 < t := by dsimp [t]; positivity
  have htB : t * (2 * b) ^ 2 = (n : ℝ) / 2 := by
    dsimp [t]
    rw [hv]
    field_simp
    <;> ring
  let g : ℝ → ℝ := fun x => Real.exp (1 / 2 - t * x ^ 2)
  let G : LassoVec n → ℝ := fun y => ∏ i : Fin n, g (y i)
  have hG (y : LassoVec n) :
      G y = Real.exp ((n : ℝ) / 2 - t * ∑ i : Fin n, y i ^ 2) := by
    dsimp [G, g]
    rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [div_eq_mul_inv]
  have hiG : Integrable G N := by
    have hmG : Measurable G := by
      have heq : G = fun y => Real.exp ((n : ℝ) / 2 - t * ∑ i : Fin n, y i ^ 2) :=
        funext hG
      rw [heq]
      fun_prop
    apply Integrable.of_bound hmG.aestronglyMeasurable (Real.exp ((n : ℝ) / 2))
    filter_upwards [] with y
    rw [hG, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have hnon : 0 ≤ ∑ i : Fin n, y i ^ 2 := by positivity
    linarith [mul_nonneg ht.le hnon]
  have hpoint : S.indicator (fun _ => (1 : ℝ)) ≤ G := by
    intro y
    by_cases hy : y ∈ S
    · simp [hy, hG]
      have hys : Real.sqrt (∑ i : Fin n, y i ^ 2) < 2 * b := hy
      have hnon : 0 ≤ ∑ i : Fin n, y i ^ 2 := by positivity
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hys.le 2
      rw [Real.sq_sqrt hnon] at hsq
      have hle := mul_le_mul_of_nonneg_left hsq ht.le
      linarith [htB]
    · simp [hy, hG, (Real.exp_pos _).le]
  have hprob : N.real S ≤ ∫ y, G y ∂N := by
    have hi := integral_mono ((integrable_const (μ := N) (1 : ℝ)).indicator hS) hiG hpoint
    simpa [integral_indicator hS, integral_const, Measure.real,
      Measure.restrict_apply MeasurableSet.univ] using hi
  have hfactor : (∫ x, g x ∂gaussianReal 0 v) ≤ 2 * Real.exp (1 / 2) * b := by
    let d : ℝ := 1 / (2 * (v : ℝ)) + t
    let A : ℝ := 2 * Real.pi * (v : ℝ)
    have hA : 0 < A := by dsimp [A]; positivity [Real.pi_pos]
    have hd : 0 < d := by dsimp [d]; positivity
    have htd : t ≤ d := by
      have h : 0 ≤ 1 / (2 * (v : ℝ)) := by positivity
      dsimp [d]
      linarith
    have heq (x : ℝ) : gaussianPDFReal 0 v x • g x =
        ((Real.sqrt A)⁻¹ * Real.exp (1 / 2)) * Real.exp (-d * x ^ 2) := by
      simp only [gaussianPDFReal_def, sub_zero, g, smul_eq_mul]
      dsimp [A, d]
      calc
        _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
            Real.exp (-(x ^ 2) / (2 * (v : ℝ)) + (1 / 2 - t * x ^ 2)) := by
          rw [Real.exp_add]
          ring
        _ = _ := by
          have harg : -(x ^ 2) / (2 * (v : ℝ)) + (1 / 2 - t * x ^ 2) =
              1 / 2 + (-(1 / (2 * (v : ℝ)) + t) * x ^ 2) := by ring
          rw [harg, Real.exp_add]
          ring
    rw [integral_gaussianReal_eq_integral_smul hv0]
    simp_rw [heq]
    rw [integral_const_mul, integral_gaussian]
    have hAt : A * (2 * b) ^ 2 * t = Real.pi := by
      dsimp [A, t]
      field_simp
      <;> ring
    have hs : Real.sqrt (Real.pi / d) ≤ Real.sqrt A * (2 * b) := by
      apply (Real.sqrt_le_left (by positivity)).2
      rw [mul_pow, Real.sq_sqrt hA.le]
      apply (div_le_iff₀ hd).2
      rw [← hAt]
      exact mul_le_mul_of_nonneg_left htd (by positivity)
    calc
      _ ≤ ((Real.sqrt A)⁻¹ * Real.exp (1 / 2)) * (Real.sqrt A * (2 * b)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by
        have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.2 hA).ne'
        field_simp
        <;> ring
  have hfac0 : 0 ≤ ∫ x, g x ∂gaussianReal 0 v := by
    apply integral_nonneg
    intro x
    exact (Real.exp_pos _).le
  refine hprob.trans ?_
  change (∫ y : LassoVec n, ∏ i : Fin n, g (y i)
    ∂Measure.pi (fun _ : Fin n => gaussianReal 0 v)) ≤ _
  rw [integral_fintype_prod_eq_pow, Fintype.card_fin]
  exact pow_le_pow_left₀ hfac0 hfactor n
  /- @proof-region region.target-node.session.99ad0012740e17c4 end -/

end

end Statlib.Imported

