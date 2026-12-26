import Lean
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Vocabulary
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Base

import Statlib.StatFoundation.RandomVariable.Gaussian.Stein
import Statlib.StatFoundation.RandomVariable.Gaussian.Standard

namespace PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem statopia_math_node_3681997683_9ed13eb1 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (r : ℕ) (G : Ω → Fin r → ℝ)
    (hG : HasLaw G (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r) P)
    (z : Fin r → ℝ) (phi : (Fin r → ℝ) → ℝ),
    (ContDiff ℝ 1 phi →
      (∃ M : ℝ, ∀ x : Fin r → ℝ, |phi x| ≤ M ∧ ‖fderiv ℝ phi x‖ ≤ M) →
      (∫ (ω : Ω), dotProduct (G ω) z * phi (G ω) ∂P) =
        (∫ (ω : Ω), fderiv ℝ phi (G ω) z ∂P)) ∧
    (ContDiff ℝ 2 phi →
      (∃ M : ℝ, ∀ x : Fin r → ℝ,
        |phi x| ≤ M ∧ ‖fderiv ℝ phi x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 phi x‖ ≤ M) →
      (∫ (ω : Ω), (dotProduct (G ω) z ^ 2 - dotProduct z z) * phi (G ω) ∂P) =
        (∫ (ω : Ω), iteratedFDeriv ℝ 2 phi (G ω) (fun _ : Fin 2 => z) ∂P)) := by
  /- @proof-region region.external.9ade8a4405d83eb058fe1c8894009294 begin -/
  classical
  intro Ω _ P r G hG z phi
  let μ := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r
  haveI : IsProbabilityMeasure μ := by
    unfold μ Statlib.StatFoundation.RandomVariable.Gaussian.standardPi
    infer_instance
  have ibp : ∀ (f : (Fin r → ℝ) → ℝ), ContDiff ℝ 1 f →
      (∃ M : ℝ, ∀ x, |f x| ≤ M ∧ ‖fderiv ℝ f x‖ ≤ M) →
      (∫ x, dotProduct x z * f x ∂μ) = ∫ x, fderiv ℝ f x z ∂μ := by
    intro f hf hfB
    obtain ⟨M, hM⟩ := hfB
    let C : NNReal := ⟨M, le_trans (abs_nonneg _) (hM 0).1⟩
    have hlip : LipschitzWith C f :=
      lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by decide)) fun x => (hM x).2
    have hdf := hf.continuous_fderiv (by decide)
    have hcoord (j : Fin r) :
        (∫ x, fderiv ℝ f x (Pi.single j 1) ∂μ) = ∫ x, f x * x j ∂μ := by
      simpa only [fun x => (((hf.differentiable (by decide) x).hasFDerivAt).hasLineDerivAt
        (Pi.single j 1)).lineDeriv] using
        Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_integration_by_parts_coord j f C hlip
    have hI (j : Fin r) : Integrable (fun x : Fin r → ℝ => f x * x j) μ := by
      have hj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j).integrable_comp
        (Statlib.StatFoundation.RandomVariable.Gaussian.integrable_id_standardPi r)
      have hc := hf.continuous
      refine (hj.norm.const_mul M).mono' (show Continuous (fun x => f x * x j) from by fun_prop).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hM x).1 (norm_nonneg _)
    have hD (j : Fin r) : Integrable (fun x => fderiv ℝ f x (Pi.single j 1)) μ := by
      refine Integrable.of_bound (show Continuous (fun x => fderiv ℝ f x (Pi.single j 1)) from by fun_prop).aestronglyMeasurable
        (M * ‖(Pi.single j 1 : Fin r → ℝ)‖) (Filter.Eventually.of_forall fun x => ?_)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hM x).2 (norm_nonneg _))
    have hz : (∑ j : Fin r, z j • (Pi.single j (1 : ℝ) : Fin r → ℝ)) = z := by
      ext i
      change (∑ j : Fin r, z j • (Pi.single j (1 : ℝ) : Fin r → ℝ)) i = z i
      simp [Finset.sum_apply, Pi.single_apply]
    have hsum (x : Fin r → ℝ) : fderiv ℝ f x z =
        ∑ j : Fin r, z j * fderiv ℝ f x (Pi.single j 1) := by
      conv_lhs => rw [← hz]
      simp [map_sum]
    calc
      _ = ∫ x, ∑ j : Fin r, z j * (f x * x j) ∂μ := by
        congr 1
        funext x
        simp only [dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin r, ∫ x, z j * (f x * x j) ∂μ :=
        integral_finset_sum _ fun j _ => (hI j).const_mul _
      _ = ∑ j : Fin r, ∫ x, z j * fderiv ℝ f x (Pi.single j 1) ∂μ := by
        simp only [integral_const_mul, hcoord]
      _ = ∫ x, ∑ j : Fin r, z j * fderiv ℝ f x (Pi.single j 1) ∂μ :=
        (integral_finset_sum _ fun j _ => (hD j).const_mul _).symm
      _ = _ := by simp only [← hsum]
  constructor
  · intro hf hb
    have hc := hf.continuous
    have h₁ : Continuous (fun x : Fin r → ℝ => dotProduct x z * phi x) := by
      unfold dotProduct
      fun_prop
    have hd := hf.continuous_fderiv (by decide)
    have h₂ : Continuous (fun x : Fin r → ℝ => fderiv ℝ phi x z) := by fun_prop
    calc
      _ = ∫ x, dotProduct x z * phi x ∂μ := hG.integral_comp h₁.aestronglyMeasurable
      _ = ∫ x, fderiv ℝ phi x z ∂μ := ibp phi hf hb
      _ = _ := (hG.integral_comp h₂.aestronglyMeasurable).symm
  · intro hf hb
    obtain ⟨M, hM⟩ := hb
    have hM₀ : 0 ≤ M := le_trans (abs_nonneg _) (hM 0).1
    have hc := hf.continuous
    have hf₁ : ContDiff ℝ 1 phi := hf.of_le (by decide)
    let d : (Fin r → ℝ) → ℝ := fun x => fderiv ℝ phi x z
    have hfd : ContDiff ℝ 1 (fderiv ℝ phi) := hf.fderiv_right (by decide)
    have hd : ContDiff ℝ 1 d := by unfold d; fun_prop
    have hdd (x : Fin r → ℝ) (w : Fin r → ℝ) :
        fderiv ℝ d x w = iteratedFDeriv ℝ 2 phi x (Fin.cons w (fun _ : Fin 1 => z)) := by
      have h := ((hfd.differentiable (by decide) x).hasFDerivAt.clm_apply
        (hasFDerivAt_const z x)).fderiv
      have h' := congrArg (fun A : (Fin r → ℝ) →L[ℝ] ℝ => A w) h
      rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
      simpa [d] using h'
    have hBdd : ∃ B : ℝ, ∀ x, |d x| ≤ B ∧ ‖fderiv ℝ d x‖ ≤ B := by
      refine ⟨M * ‖z‖, fun x => ⟨?_, ?_⟩⟩
      · rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hM x).2.1 (norm_nonneg _))
      · apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM₀ (norm_nonneg _))
        intro w
        rw [hdd]
        have hh := (iteratedFDeriv ℝ 2 phi x).le_opNorm (Fin.cons w (fun _ : Fin 1 => z))
        have hh' : ‖iteratedFDeriv ℝ 2 phi x (Fin.cons w (fun _ : Fin 1 => z))‖ ≤
            ‖iteratedFDeriv ℝ 2 phi x‖ * (‖w‖ * ‖z‖) := by
          simpa [Fin.prod_univ_succ] using hh
        calc
          _ ≤ M * (‖w‖ * ‖z‖) := hh'.trans
            (mul_le_mul_of_nonneg_right (hM x).2.2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
          _ = _ := by ring
    have hddz (x : Fin r → ℝ) :
        fderiv ℝ d x z = iteratedFDeriv ℝ 2 phi x (fun _ : Fin 2 => z) := by
      rw [hdd]
      congr 1
      funext i
      fin_cases i <;> rfl
    have hstep := ibp d hd hBdd
    let L : (Fin r → ℝ) →L[ℝ] ℝ :=
      ∑ j : Fin r, z j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j
    have hL (x : Fin r → ℝ) : L x = dotProduct x z := by
      simp [L, dotProduct, mul_comm]
    have hiL : Integrable (fun x => L x) μ := L.integrable_comp
      (Statlib.StatFoundation.RandomVariable.Gaussian.integrable_id_standardPi r)
    have hiL₂ : Integrable (fun x => (L x)^2) μ := by
      refine ((Statlib.StatFoundation.RandomVariable.Gaussian.integrable_exp_norm_standardPi_of_nonneg
        r 1 (by norm_num)).const_mul (2 * ‖L‖^2)).mono'
        (show Continuous (fun x => (L x)^2) from by fun_prop).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      have hx : ‖x‖ ^ 2 ≤ 2 * Real.exp ‖x‖ := by
        have he := Real.pow_div_factorial_le_exp ‖x‖ (norm_nonneg x) 2
        norm_num at he
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), one_mul]
      calc
        _ = ‖L x‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
        _ ≤ (‖L‖ * ‖x‖)^2 := by
          gcongr
          exact L.le_opNorm x
        _ = ‖x‖^2 * ‖L‖^2 := by ring
        _ ≤ _ := by calc
          _ ≤ (2 * Real.exp ‖x‖) * ‖L‖^2 :=
            mul_le_mul_of_nonneg_right hx (sq_nonneg _)
          _ = _ := by ring
    let ψ (t : ℝ) (x : Fin r → ℝ) := Real.sin (t * L x) * phi x
    have hψ (t : ℝ) : ContDiff ℝ 1 (ψ t) := by
      have hL₁ : ContDiff ℝ 1 L := L.contDiff
      unfold ψ
      fun_prop
    have hψD (t : ℝ) (x : Fin r → ℝ) :
        fderiv ℝ (ψ t) x =
          Real.sin (t * L x) • fderiv ℝ phi x + (phi x * Real.cos (t * L x) * t) • L := by
      have hh := (Real.hasDerivAt_sin (t * L x)).comp_hasFDerivAt x
        ((L.hasFDerivAt (x := x)).const_mul t)
      have hh' := (hh.mul (hf₁.differentiable (by decide) x).hasFDerivAt).fderiv
      simpa [ψ, Function.comp_def, smul_smul, mul_assoc] using hh'
    have hψB (t : ℝ) : ∃ B : ℝ, ∀ x, |ψ t x| ≤ B ∧ ‖fderiv ℝ (ψ t) x‖ ≤ B := by
      refine ⟨M + M * |t| * ‖L‖, fun x => ⟨?_, ?_⟩⟩
      · have hh : |ψ t x| ≤ M := by
          change |Real.sin (t * L x) * phi x| ≤ M
          rw [abs_mul]
          simpa using mul_le_mul (Real.abs_sin_le_one _) (hM x).1 (abs_nonneg _) zero_le_one
        exact hh.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hM₀ (abs_nonneg _)) (norm_nonneg _)))
      · rw [hψD]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
          simpa using mul_le_mul (Real.abs_sin_le_one _) (hM x).2.1 (norm_nonneg _) zero_le_one
        · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul]
          have hh : |phi x| * |Real.cos (t * L x)| ≤ M := by
            simpa using mul_le_mul (hM x).1 (Real.abs_cos_le_one _) (abs_nonneg _) hM₀
          gcongr
    have hψI (t : ℝ) :
        (∫ x, L x * (Real.sin (t * L x) * phi x) ∂μ) =
          ∫ x, Real.sin (t * L x) * d x + (phi x * Real.cos (t * L x) * t) * L z ∂μ := by
      have hh := ibp (ψ t) (hψ t) (hψB t)
      simp only [← hL, hψD, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul] at hh
      exact hh
    have hparam : ∀ (F D : ℝ → (Fin r → ℝ) → ℝ) (B : (Fin r → ℝ) → ℝ),
        (∀ t, Continuous (F t)) → Integrable (F 0) μ → Continuous (D 0) →
        Integrable B μ → (∀ (t : ℝ), |t| ≤ 1 → ∀ x, ‖D t x‖ ≤ B x) →
        (∀ t x, HasDerivAt (fun s => F s x) (D t x) t) →
        HasDerivAt (fun t => ∫ x, F t x ∂μ) (∫ x, D 0 x ∂μ) 0 := by
      intro F D B hF hF₀ hD hB hbound hderiv
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.Ioo (-1 : ℝ) 1)
        (Ioo_mem_nhds (by norm_num) (by norm_num))
        (Filter.Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
        hF₀ hD.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x t ht =>
          hbound t (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) x) hB
        (Filter.Eventually.of_forall fun x t _ => hderiv t x)).2
    have hsin (t : ℝ) (x : Fin r → ℝ) :
        HasDerivAt (fun s : ℝ => Real.sin (s * L x)) (Real.cos (t * L x) * L x) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin (t * L x)).comp t ((hasDerivAt_id t).mul_const (L x))
    have hcos (t : ℝ) (x : Fin r → ℝ) :
        HasDerivAt (fun s : ℝ => Real.cos (s * L x)) (-Real.sin (t * L x) * L x) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_cos (t * L x)).comp t ((hasDerivAt_id t).mul_const (L x))
    let A (t : ℝ) (x : Fin r → ℝ) := L x * (Real.sin (t * L x) * phi x)
    let A' (t : ℝ) (x : Fin r → ℝ) := L x * ((Real.cos (t * L x) * L x) * phi x)
    have hconsL : Continuous (fun x : Fin r → ℝ => L x) := L.continuous
    have hA : HasDerivAt (fun t => ∫ x, A t x ∂μ) (∫ x, A' 0 x ∂μ) 0 := by
      apply hparam A A' (fun x => (L x)^2 * M)
      · intro t
        unfold A
        fun_prop
      · simp [A]
      · unfold A'
        fun_prop
      · exact hiL₂.mul_const M
      · intro t _ x
        have hcosB := Real.abs_cos_le_one (t * L x)
        simp only [A', Real.norm_eq_abs, abs_mul]
        calc
          _ = |Real.cos (t * L x)| * (|L x| ^ 2 * |phi x|) := by ring
          _ ≤ 1 * (|L x| ^ 2 * M) :=
            mul_le_mul hcosB (mul_le_mul_of_nonneg_left (hM x).1 (sq_nonneg _))
              (mul_nonneg (sq_nonneg _) (abs_nonneg _)) zero_le_one
          _ = _ := by rw [one_mul, sq_abs]
      · intro t x
        exact ((hsin t x).mul_const (phi x)).const_mul (L x)
    let B (t : ℝ) (x : Fin r → ℝ) :=
      Real.sin (t * L x) * d x + (phi x * Real.cos (t * L x) * t) * L z
    let B' (t : ℝ) (x : Fin r → ℝ) :=
      (Real.cos (t * L x) * L x) * d x +
        ((phi x * (-Real.sin (t * L x) * L x)) * t + phi x * Real.cos (t * L x) * 1) * L z
    have hdc := hd.continuous
    have hB : HasDerivAt (fun t => ∫ x, B t x ∂μ) (∫ x, B' 0 x ∂μ) 0 := by
      apply hparam B B' (fun x => ‖L x‖ * (M * ‖z‖) + (M * ‖L x‖ + M) * ‖L z‖)
      · intro t
        unfold B
        fun_prop
      · simp [B]
      · unfold B'
        fun_prop
      · exact (hiL.norm.mul_const _).add (((hiL.norm.const_mul M).add (integrable_const M)).mul_const _)
      · intro t ht x
        have hdB : |d x| ≤ M * ‖z‖ := by
          rw [← Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hM x).2.1 (norm_nonneg _))
        have hsB := Real.abs_sin_le_one (t * L x)
        have hcB := Real.abs_cos_le_one (t * L x)
        unfold B'
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · simp only [norm_mul, Real.norm_eq_abs]
          calc
            _ ≤ (1 * |L x|) * (M * ‖z‖) := by gcongr
            _ = _ := by rw [one_mul]
        · rw [norm_mul]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · simp only [norm_mul, norm_neg, Real.norm_eq_abs]
            calc
              _ ≤ (M * (1 * |L x|)) * 1 := by gcongr; exact (hM x).1
              _ = _ := by rw [one_mul, mul_one]
          · simp only [norm_mul, Real.norm_eq_abs, abs_one, mul_one]
            simpa using mul_le_mul (hM x).1 hcB (abs_nonneg _) hM₀
      · intro t x
        exact ((hsin t x).mul_const (d x)).add
          ((((hcos t x).const_mul (phi x)).mul (hasDerivAt_id t)).mul_const (L z))
    have hAB : (fun t => ∫ x, A t x ∂μ) = (fun t => ∫ x, B t x ∂μ) := funext hψI
    rw [hAB] at hA
    have hmain : (∫ x, L x ^ 2 * phi x ∂μ) = ∫ x, L x * d x + phi x * L z ∂μ := by
      simpa [A', B', pow_two, mul_assoc] using hA.unique hB
    have hIconst : Integrable (fun x => phi x * L z) μ := by
      refine Integrable.of_bound (show Continuous (fun x => phi x * L z) from by fun_prop).aestronglyMeasurable
        (M * ‖L z‖) (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs (phi x)]
      exact mul_le_mul_of_nonneg_right (hM x).1 (norm_nonneg _)
    have hId : Integrable (fun x => L x * d x) μ := by
      obtain ⟨B, hBd⟩ := hBdd
      refine (hiL.norm.mul_const B).mono'
        (show Continuous (fun x => L x * d x) from by fun_prop).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs (d x)]
      exact mul_le_mul_of_nonneg_left (hBd x).1 (norm_nonneg _)
    have hIquad : Integrable (fun x => L x ^ 2 * phi x) μ := by
      refine (hiL₂.mul_const M).mono'
        (show Continuous (fun x => L x ^ 2 * phi x) from by fun_prop).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hM x).1 (sq_nonneg _)
    rw [integral_add hId hIconst] at hmain
    have hsecond : (∫ x, (L x ^ 2 - L z) * phi x ∂μ) = ∫ x, fderiv ℝ d x z ∂μ := by
      simp only [← hL] at hstep
      calc
        _ = (∫ x, L x ^ 2 * phi x ∂μ) - (∫ x, phi x * L z ∂μ) := by
          simp only [sub_mul, mul_comm (L z), integral_sub hIquad hIconst]
        _ = ∫ x, L x * d x ∂μ := by rw [hmain]; ring
        _ = _ := hstep
    have hcont₁ : Continuous (fun x => (L x ^ 2 - L z) * phi x) := by fun_prop
    have hdc' := hd.continuous_fderiv (by decide)
    have hcont₂ : Continuous (fun x => fderiv ℝ d x z) := by fun_prop
    have hh : (∫ ω, (L (G ω) ^ 2 - L z) * phi (G ω) ∂P) =
        ∫ ω, fderiv ℝ d (G ω) z ∂P := by
      calc
        _ = ∫ x, (L x ^ 2 - L z) * phi x ∂μ := hG.integral_comp hcont₁.aestronglyMeasurable
        _ = ∫ x, fderiv ℝ d x z ∂μ := hsecond
        _ = _ := (hG.integral_comp hcont₂.aestronglyMeasurable).symm
    simpa only [hL, hddz] using hh
  /- @proof-region region.external.9ade8a4405d83eb058fe1c8894009294 end -/

end Statlib.Imported

