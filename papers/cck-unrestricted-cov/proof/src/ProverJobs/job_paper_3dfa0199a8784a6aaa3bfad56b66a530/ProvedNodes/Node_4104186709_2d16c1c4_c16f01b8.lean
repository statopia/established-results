import Statlib.StatFoundation.RandomVariable.Gaussian.Stein
import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_1325763312_e46c0c32_70c8b716
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_3078311485_a0f6f74d_0e7e4b56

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
theorem gaussian_face_score_envelope_2d16c1c4 : ∃ K : ℝ, 0 < K ∧
      ∀ (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r)
        (R : Matrix (Fin m) (Fin r) ℝ)
        (hR : ∀ j : Fin m, (∑ k : Fin r, (R j k) ^ (2 : ℕ)) = 1)
        (ell t : ℝ) (hell : 0 < ell) (ht : 0 < t),
        let sigma : ℝ := Real.sqrt t
        let a : ℝ := ell + sigma
        let gamma : Measure (EuclideanSpace ℝ (Fin r)) :=
          Measure.map (MeasurableEquiv.toLp 2 (Fin r → ℝ))
            (Measure.pi (fun _ : Fin r => gaussianReal 0 1))
        let T : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin m → ℝ) :=
          sigma • (R.mulVecLin.comp
            (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).toLinearMap).toContinuousLinearMap
        let F (u : Fin m → ℝ) : ℝ := (1 + ∑ k : Fin m, Real.exp (u k / ell))⁻¹
        let U (x : Fin m → ℝ) : ℝ := -(∫ y, F (x + T y) ∂gamma)
        let e (j : Fin m) : Fin m → ℝ := Pi.single j (1 : ℝ)
        let p (x : Fin m → ℝ) (j : Fin m) : ℝ := fderiv ℝ U x (e j)
        let H (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
          fun j k => iteratedFDeriv ℝ 2 U x ![e j, e k]
        ContDiff ℝ 2 U ∧
          ∀ (x : Fin m → ℝ) (j : Fin m),
            0 < p x j ∧
              (∑ k : Fin r, ((H x * R) j k) ^ (2 : ℕ)) ^ (2 : ℕ) ≤
                (p x j) ^ (3 : ℕ) * K * (a ^ (5 : ℕ))⁻¹ *
                  Real.exp (-|x j| / (2 * a)) := by
  /- @proof-region region.target-node.session.c9ef2775537e3f8e begin -/
  suffices h : ∃ C : ℝ, 0 < C ∧ ∀ (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r)
      (R : Matrix (Fin m) (Fin r) ℝ)
      (hR : ∀ j : Fin m, (∑ k : Fin r, (R j k)^2) = 1)
      (ell t : ℝ) (hell : 0 < ell) (ht : 0 < t),
      let sigma := Real.sqrt t
      let a := ell + sigma
      let gamma : Measure (EuclideanSpace ℝ (Fin r)) :=
        Measure.map (MeasurableEquiv.toLp 2 (Fin r → ℝ))
          (Measure.pi (fun _ : Fin r => gaussianReal 0 1))
      let T : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin m → ℝ) :=
        sigma • (R.mulVecLin.comp
          (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).toLinearMap).toContinuousLinearMap
      let F (u : Fin m → ℝ) : ℝ := (1 + ∑ k : Fin m, Real.exp (u k / ell))⁻¹
      let U (x : Fin m → ℝ) : ℝ := -(∫ y, F (x + T y) ∂gamma)
      let e (j : Fin m) : Fin m → ℝ := Pi.single j (1 : ℝ)
      let p (x : Fin m → ℝ) (j : Fin m) : ℝ := fderiv ℝ U x (e j)
      let H (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
        fun j k => iteratedFDeriv ℝ 2 U x ![e j, e k]
      ContDiff ℝ 2 U ∧ ∀ x j, 0 < p x j ∧
        (∑ k : Fin r, ((H x * R) j k)^2)^2 * (a^5 * Real.exp (|x j| / (2*a))) ≤
          (p x j)^3 * C by
    obtain ⟨C, hC, h⟩ := h
    refine ⟨C, hC, ?_⟩
    intro m r hm hr R hR ell t hell ht sigma a gamma T F U e p H
    obtain ⟨hs, hb⟩ := h m r hm hr R hR ell t hell ht
    refine ⟨hs, fun x j => ⟨(hb x j).1, ?_⟩⟩
    have ha : 0 < a := add_pos_of_pos_of_nonneg hell (Real.sqrt_nonneg _)
    have hd : 0 < a ^ 5 * Real.exp (|x j| / (2*a)) :=
      mul_pos (pow_pos ha _) (Real.exp_pos _)
    have hh := (le_div_iff₀ hd).2 (hb x j).2
    rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg] at hh
    simpa only [mul_assoc, neg_div] using hh
  obtain ⟨C, hC, hproj⟩ := gaussian_weighted_projection_envelope_a0f6f74d
  refine ⟨32 * C + 2 * 6^4 * (2 * Real.exp (1/8)), by positivity, ?_⟩
  intro m r hm hr R hR ell t hell ht sigma a gamma T F U e p H
  have hsigma : 0 < sigma := Real.sqrt_pos.2 ht
  have ha : 0 < a := add_pos hell hsigma
  let W (z : Fin m → ℝ) (j : Fin m) : ℝ := F z * (F z * Real.exp (z j / ell)) / ell
  have hp (z : Fin m → ℝ) (j : Fin m) : p z j = (∫ y, W (z + T y) j ∂gamma) ∧ 0 < p z j :=
    (weighted_face_curvature_e46c0c32 m r hm hr ell hell T z).1 j
  have hrow (z : Fin m → ℝ) (j : Fin m) :
      (∑ k : Fin m, |((Matrix.diagonal (p z))⁻¹ * H z) j k|) ≤ 3 / ell :=
    (weighted_face_curvature_e46c0c32 m r hm hr ell hell T z).2.1 j
  have hell0 : ell ≠ 0 := ne_of_gt hell
  have hden (z : Fin m → ℝ) : 0 < 1 + ∑ k : Fin m, Real.exp (z k / ell) := by
    have hn : 0 ≤ ∑ k : Fin m, Real.exp (z k / ell) := Finset.sum_nonneg (fun _ _ => Real.exp_nonneg _)
    linarith
  have hdenj (z : Fin m → ℝ) (j : Fin m) :
      1 + Real.exp (z j / ell) ≤ 1 + ∑ k : Fin m, Real.exp (z k / ell) := by
    gcongr
    exact Finset.single_le_sum (fun k _ => Real.exp_nonneg (z k / ell)) (Finset.mem_univ j)
  have hFpos (z : Fin m → ℝ) : 0 < F z := inv_pos.mpr (hden z)
  have hWpos (z : Fin m → ℝ) (j : Fin m) : 0 < W z j :=
    div_pos (mul_pos (hFpos z) (mul_pos (hFpos z) (Real.exp_pos _))) hell
  have hWexp (z : Fin m → ℝ) (j : Fin m) :
      W z j ≤ ell⁻¹ * Real.exp (-|z j| / ell) := by
    have hd := hden z
    have hj := hdenj z j
    have he := Real.exp_pos (z j / ell)
    dsimp only [W, F]
    rw [div_eq_mul_inv, ← mul_assoc, ← pow_two, mul_comm _ ell⁻¹]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hell.le)
    rw [inv_pow, mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ (pow_pos hd _)).2
    by_cases hz : 0 ≤ z j
    · rw [abs_of_nonneg hz, neg_div, Real.exp_neg]
      apply (le_inv_mul_iff₀ he).2
      rw [← pow_two]
      exact pow_le_pow_left₀ he.le (by linarith) _
    · rw [abs_of_neg (lt_of_not_ge hz), neg_neg]
      have h1 : 1 ≤ (1 + ∑ k : Fin m, Real.exp (z k / ell)) ^ 2 := by
        simpa using pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num)
          (show 1 ≤ 1 + ∑ k : Fin m, Real.exp (z k / ell) by linarith) 2
      simpa using mul_le_mul_of_nonneg_left h1 he.le
  have hWbound (z : Fin m → ℝ) (j : Fin m) : W z j ≤ ell⁻¹ := by
    have hb : Real.exp (-|z j| / ell) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) hell.le)
    calc
      W z j ≤ ell⁻¹ * Real.exp (-|z j| / ell) := hWexp z j
      _ ≤ ell⁻¹ * 1 := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hell.le)
      _ = _ := mul_one _
  have hFbound (z : Fin m → ℝ) : F z ≤ 1 := by
    change (1 + ∑ k : Fin m, Real.exp (z k / ell))⁻¹ ≤ 1
    rw [← one_div]
    apply (div_le_iff₀ (hden z)).2
    simpa only [one_mul] using le_add_of_nonneg_right
      (Finset.sum_nonneg (fun k (_ : k ∈ (Finset.univ : Finset (Fin m))) => Real.exp_nonneg (z k / ell)))
  let L (k : Fin m) : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  let D (z : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
    ∑ k, (Real.exp (z k / ell) / ell) • L k
  let DF (z : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ := -(F z)^2 • D z
  have hExp (z : Fin m → ℝ) (k : Fin m) :
      HasFDerivAt (fun u : Fin m → ℝ => Real.exp (u k / ell))
        ((Real.exp (z k / ell) / ell) • L k) z := by
    simpa only [div_eq_mul_inv, smul_smul, L] using
      ((L k).hasFDerivAt.mul_const ell⁻¹ (x := z)).exp
  have hDF (z : Fin m → ℝ) : HasFDerivAt F (DF z) z := by
    have hd : HasFDerivAt (fun u : Fin m → ℝ => 1 + ∑ k, Real.exp (u k / ell)) (D z) z :=
      (HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ => hExp z k)).const_add 1
    simpa only [F, DF, inv_pow] using (hasDerivAt_inv (ne_of_gt (hden z))).comp_hasFDerivAt z hd
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun z => (hDF z).continuousAt)
  have hDc : Continuous D := by
    unfold D
    fun_prop
  have hDFc : Continuous DF := by
    unfold DF
    fun_prop
  let DW (j : Fin m) (z : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ :=
    ell⁻¹ • (F z • (F z • ((Real.exp (z j / ell) / ell) • L j) +
      Real.exp (z j / ell) • DF z) + (F z * Real.exp (z j / ell)) • DF z)
  have hDW (j : Fin m) (z : Fin m → ℝ) : HasFDerivAt (fun u => W u j) (DW j z) z := by
    simpa only [W, DW, div_eq_mul_inv] using
      ((hDF z).fun_mul ((hDF z).fun_mul (hExp z j))).mul_const ell⁻¹
  have hDWc (j : Fin m) : Continuous (DW j) := by
    unfold DW
    fun_prop
  have hL (k : Fin m) : ‖L k‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    simpa only [one_mul] using norm_le_pi_norm z k
  have hPi (z : Fin m → ℝ) (k : Fin m) : F z * Real.exp (z k / ell) ≤ 1 := by
    change (1 + ∑ k : Fin m, Real.exp (z k / ell))⁻¹ * Real.exp (z k / ell) ≤ 1
    rw [mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ (hden z)).2
    linarith [hdenj z k]
  have hCoeff (z : Fin m → ℝ) (k : Fin m) : (F z)^2 * Real.exp (z k / ell) ≤ 1 := by
    rw [pow_two, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hPi z k) (hFpos z).le).trans (by simpa using hFbound z)
  have hDFb (z : Fin m → ℝ) : ‖DF z‖ ≤ (m : ℝ) * ell⁻¹ := by
    have hid : DF z = ∑ k : Fin m, (-(F z)^2 * (Real.exp (z k / ell) / ell)) • L k := by
      simp only [DF, D, Finset.smul_sum, smul_smul]
    rw [hid]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _k : Fin m, ell⁻¹ := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_nonneg (sq_nonneg _), abs_of_nonneg (div_nonneg (Real.exp_nonneg _) hell.le)]
        calc
          _ ≤ (F z)^2 * (Real.exp (z k / ell) / ell) * 1 :=
            mul_le_mul_of_nonneg_left (hL k) (by positivity)
          _ ≤ ell⁻¹ := by
            rw [mul_one, div_eq_mul_inv, ← mul_assoc]
            simpa only [one_mul] using mul_le_mul_of_nonneg_right (hCoeff z k) (inv_nonneg.mpr hell.le)
      _ = _ := by simp
  have hDWb (j : Fin m) (z : Fin m → ℝ) : ‖DW j z‖ ≤ (1 + 2 * (m : ℝ)) * ell⁻¹ ^ 2 := by
    have hid : DW j z = ell⁻¹ • (((F z)^2 * Real.exp (z j / ell) / ell) • L j +
        (F z * Real.exp (z j / ell)) • DF z + (F z * Real.exp (z j / ell)) • DF z) := by
      ext v
      simp only [DW, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
      ring
    rw [hid, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hell)]
    have hfirst : ‖((F z)^2 * Real.exp (z j / ell) / ell) • L j‖ ≤ ell⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (F z)^2 * Real.exp (z j / ell) / ell)]
      calc
        _ ≤ ((F z)^2 * Real.exp (z j / ell) / ell) * 1 :=
          mul_le_mul_of_nonneg_left (hL j) (by positivity)
        _ ≤ _ := by
          rw [mul_one, div_eq_mul_inv]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hCoeff z j) (inv_nonneg.mpr hell.le)
    have hsecond : ‖(F z * Real.exp (z j / ell)) • DF z‖ ≤ (m : ℝ) * ell⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (hFpos z) (Real.exp_pos _))]
      simpa only [one_mul] using mul_le_mul (hPi z j) (hDFb z) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    calc
      _ ≤ ell⁻¹ * ((ell⁻¹ + (m : ℝ) * ell⁻¹) + (m : ℝ) * ell⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hell.le)
        exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hfirst hsecond)) hsecond)
      _ = _ := by ring
  letI : IsProbabilityMeasure gamma :=
    Measure.isProbabilityMeasure_map (MeasurableEquiv.toLp 2 (Fin r → ℝ)).measurable.aemeasurable
  have hconv (g : (Fin m → ℝ) → ℝ) (G : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ)
      (b d : ℝ) (hg : ∀ z, HasFDerivAt g (G z) z) (hGc : Continuous G)
      (hb : ∀ z, ‖g z‖ ≤ b) (hd : ∀ z, ‖G z‖ ≤ d) :
      (∀ z, HasFDerivAt (fun x => ∫ y, g (x + T y) ∂gamma)
        (∫ y, G (z + T y) ∂gamma) z) ∧
      ContDiff ℝ 1 (fun x => ∫ y, g (x + T y) ∂gamma) := by
    have hgc : Continuous g := continuous_iff_continuousAt.mpr (fun z => (hg z).continuousAt)
    have hm0 (z : Fin m → ℝ) : AEStronglyMeasurable (fun y => g (z + T y)) gamma := by
      exact (hgc.comp (by fun_prop)).aestronglyMeasurable
    have hm1 (z : Fin m → ℝ) : AEStronglyMeasurable (fun y => G (z + T y)) gamma := by
      exact (hGc.comp (by fun_prop)).aestronglyMeasurable
    have hdif (z : Fin m → ℝ) : HasFDerivAt (fun x => ∫ y, g (x + T y) ∂gamma)
        (∫ y, G (z + T y) ∂gamma) z := by
      have hloc (y : EuclideanSpace ℝ (Fin r)) (q : Fin m → ℝ) :
          HasFDerivAt (fun x => g (x + T y)) (G (q + T y)) q := by
        convert (hg (q + T y)).comp q ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).hasFDerivAt.add_const (T y)) using 1
      exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
        (F' := fun q y => G (q + T y))
        (bound := fun _ => d) Filter.univ_mem (Filter.Eventually.of_forall hm0)
        ((integrable_const b).mono' (hm0 z) (Filter.Eventually.of_forall fun y => hb _)) (hm1 z)
        (Filter.Eventually.of_forall fun y q _ => hd _) (integrable_const d)
        (Filter.Eventually.of_forall fun y q _ => hloc y q)
    refine ⟨hdif, ?_⟩
    apply (contDiff_succ_iff_fderiv (n := 0)).mpr
    refine ⟨fun z => (hdif z).differentiableAt, by simp, ?_⟩
    have hEq : fderiv ℝ (fun x => ∫ y, g (x + T y) ∂gamma) = fun z => ∫ y, G (z + T y) ∂gamma :=
      funext fun z => (hdif z).fderiv
    rw [hEq]
    apply contDiff_zero.mpr
    apply continuous_iff_continuousAt.mpr
    intro z
    exact continuousAt_of_dominated (Filter.Eventually.of_forall hm1)
      (Filter.Eventually.of_forall fun q => Filter.Eventually.of_forall fun y => hd (q + T y))
      (integrable_const d) (Filter.Eventually.of_forall fun y => (hGc.comp (by fun_prop)).continuousAt)
  have hWconv (j : Fin m) := hconv (fun z => W z j) (DW j) ell⁻¹
    ((1 + 2 * (m : ℝ)) * ell⁻¹ ^ 2) (hDW j) (hDWc j)
    (fun z => by simpa only [Real.norm_eq_abs, abs_of_pos (hWpos z j)] using hWbound z j) (hDWb j)
  have hU : ContDiff ℝ 2 U := by
    have h1 := (hconv F DF 1 ((m : ℝ) * ell⁻¹) hDF hDFc
      (fun z => by simpa only [Real.norm_eq_abs, abs_of_pos (hFpos z)] using hFbound z) hDFb).2.neg
    apply (contDiff_succ_iff_fderiv_apply (n := 1)).mpr
    refine ⟨h1.differentiable (by decide), by simp, fun v => ?_⟩
    have hbasis : (∑ k : Fin m, v k • e k) = v := by
      ext k
      simp [e, Pi.single_apply, Finset.sum_apply]
    have hEq : (fun z => fderiv ℝ U z v) = fun z => ∑ k : Fin m, v k * p z k := by
      funext z
      conv_lhs => rw [← hbasis]
      simp [p]
    rw [hEq]
    apply ContDiff.sum
    intro k _
    have hk : ContDiff ℝ 1 (fun z => p z k) := by
      rw [show (fun z => p z k) = fun z => ∫ y, W (z + T y) k ∂gamma from funext fun z => (hp z k).1]
      exact (hWconv k).2
    exact contDiff_const.mul hk
  refine ⟨hU, ?_⟩
  intro x j
  refine ⟨(hp x j).2, ?_⟩
  let B (k : Fin m) : EuclideanSpace ℝ (Fin r) := (MeasurableEquiv.toLp 2 (Fin r → ℝ)) (R k)
  let A : EuclideanSpace ℝ (Fin r) := (MeasurableEquiv.toLp 2 (Fin r → ℝ)) (fun k => (H x * R) j k)
  have hB (k : Fin m) : ‖B k‖ = 1 := by
    have heq : ‖B k‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [B, Real.norm_eq_abs, sq_abs] using hR k
    nlinarith [norm_nonneg (B k)]
  have hA : ‖A‖ ^ 2 = ∑ k : Fin r, ((H x * R) j k)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [A, Real.norm_eq_abs, sq_abs]
  have hT (y : EuclideanSpace ℝ (Fin r)) (k : Fin m) : (T y) k = sigma * inner ℝ (B k) y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change sigma * (∑ l : Fin r, R k l * y.ofLp l) = sigma * (∑ l : Fin r, y.ofLp l * star (R k l))
    simp [mul_comm]
  have hsmallrow : ‖A‖ ≤ p x j * (3 / ell) := by
    have hsum : A = ∑ k : Fin m, H x j k • B k := by
      ext l
      simp [A, B, Matrix.mul_apply]
    have hb := hrow x j
    have hpj := (hp x j).2
    let q : Fin m → ℝ := fun k => (p x k)⁻¹
    have hq : p x * q = 1 := by
      funext k
      exact mul_inv_cancel₀ (ne_of_gt (hp x k).2)
    have hu : IsUnit (p x) := ⟨⟨p x, q, hq, by simpa only [mul_comm] using hq⟩, rfl⟩
    have hi : Ring.inverse (p x) = q := by
      calc
        _ = (q * p x) * Ring.inverse (p x) := by rw [mul_comm q, hq, one_mul]
        _ = q := by rw [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
    simp only [Matrix.inv_diagonal, Matrix.diagonal_mul, hi, q,
      abs_mul, abs_of_pos (inv_pos.mpr hpj), ← Finset.mul_sum] at hb
    rw [hsum]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul, hB, Real.norm_eq_abs, mul_one]
    exact (inv_mul_le_iff₀ hpj).1 hb
  let s (y : EuclideanSpace ℝ (Fin r)) := inner ℝ (B j) y
  let J := Real.exp (|x j| / (2*a))
  have hJ : 0 < J := Real.exp_pos _
  have hwc : Continuous (fun y => W (x + T y) j) := by
    apply Continuous.comp (g := fun z => W z j) _ (by fun_prop)
    exact continuous_iff_continuousAt.mpr (fun z => (hDW j z).continuousAt)
  have hwi : Integrable (fun y => W (x + T y) j) gamma :=
    (integrable_const ell⁻¹).mono' hwc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (hWpos _ _)]
        exact hWbound _ _)
  have hmajor (y : EuclideanSpace ℝ (Fin r)) :
      J * W (x + T y) j ≤ ell⁻¹ * Real.exp (-|x j + sigma * s y| / (2*ell)) *
        Real.exp (|s y| / 2) := by
    have h1 : |x j| ≤ |x j + sigma * s y| + sigma * |s y| := by
      simpa only [add_sub_cancel_right, abs_mul, abs_of_pos hsigma] using
        (abs_sub (x j + sigma * s y) (sigma * s y))
    have h2 : |x j| / (2*a) ≤ |x j + sigma * s y| / (2*ell) + |s y| / 2 := by
      have hb : |x j + sigma * s y| / (2*a) ≤ |x j + sigma * s y| / (2*ell) := by
        gcongr
        dsimp [a]
        linarith
      have hc : sigma * |s y| / (2*a) ≤ |s y| / 2 := by
        apply (div_le_iff₀ (by positivity : 0 < 2*a)).2
        have hle : sigma ≤ a := by dsimp [a]; linarith
        linarith [mul_le_mul_of_nonneg_right hle (abs_nonneg (s y))]
      calc
        _ ≤ (|x j + sigma * s y| + sigma * |s y|) / (2*a) := by gcongr
        _ ≤ _ := by rw [add_div]; linarith
    have hz : (x + T y) j = x j + sigma * s y := congrArg (x j + ·) (hT y j)
    calc
      _ ≤ J * (ell⁻¹ * Real.exp (-|x j + sigma * s y| / ell)) :=
        mul_le_mul_of_nonneg_left (by rw [← hz]; exact hWexp _ _) hJ.le
      _ = ell⁻¹ * Real.exp (|x j| / (2*a) + -|x j + sigma * s y| / ell) := by
        rw [Real.exp_add]; simp only [J]; ring
      _ ≤ _ := by
        rw [mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hell.le)
        apply Real.exp_le_exp.mpr
        rw [show -|x j + sigma * s y| / ell = 2 * (-|x j + sigma * s y| / (2*ell)) by ring]
        rw [neg_div]
        linarith
  have hcoords (b : EuclideanSpace ℝ (Fin r)) (y : EuclideanSpace ℝ (Fin r)) :
      inner ℝ b y = ∑ k : Fin r, b.ofLp k * y.ofLp k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ k : Fin r, y.ofLp k * star (b.ofLp k)) = _
    simp [mul_comm]
  have hsc (b : EuclideanSpace ℝ (Fin r)) : Continuous (fun y => inner ℝ b y) := by fun_prop
  let E := MeasurableEquiv.toLp 2 (Fin r → ℝ)
  let mu := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r
  have hgamma : gamma = Measure.map E mu := rfl
  have hgauss (b : EuclideanSpace ℝ (Fin r)) (hb : ‖b‖ = 1) :
      Measure.map (fun y => inner ℝ b y) gamma = gaussianReal 0 1 := by
    rw [hgamma, Measure.map_map (hsc b).measurable E.measurable]
    have hfun : (fun y => inner ℝ b y) ∘ E = fun z => ∑ k : Fin r, b.ofLp k * z k := by
      funext z
      exact hcoords b (E z)
    rw [hfun, Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_projection_gaussian r (by omega)]
    congr 1
    apply NNReal.eq
    push_cast
    have he := EuclideanSpace.norm_sq_eq b
    simp only [hb, one_pow, Real.norm_eq_abs, sq_abs] at he
    exact he.symm
  rw [← hA, ← pow_mul]
  norm_num
  by_cases hcase : sigma ≤ ell
  · have ham : a ≤ 2 * ell := by dsimp [a]; linarith
    have hmgi (c : ℝ) : Integrable (fun y => Real.exp (c * s y)) gamma := by
      have hf : AEStronglyMeasurable (fun q : ℝ => Real.exp (c*q)) (Measure.map s gamma) :=
        (show Continuous (fun q : ℝ => Real.exp (c*q)) by fun_prop).aestronglyMeasurable
      apply (integrable_map_measure hf (hsc (B j)).measurable.aemeasurable).1
      rw [show Measure.map s gamma = gaussianReal 0 1 from hgauss (B j) (hB j)]
      exact integrable_exp_mul_gaussianReal c
    have hmg (c : ℝ) : (∫ y, Real.exp (c * s y) ∂gamma) = Real.exp (c^2/2) := by
      have hf : AEStronglyMeasurable (fun q : ℝ => Real.exp (c*q)) (Measure.map s gamma) :=
        (show Continuous (fun q : ℝ => Real.exp (c*q)) by fun_prop).aestronglyMeasurable
      rw [← integral_map (hsc (B j)).measurable.aemeasurable hf,
        show Measure.map s gamma = gaussianReal 0 1 from hgauss (B j) (hB j)]
      have hh := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) c
      simpa [mgf] using hh
    have hmass : J * p x j ≤ ell⁻¹ * (2 * Real.exp (1/8)) := by
      rw [(hp x j).1, ← integral_const_mul]
      calc
        _ ≤ ∫ y, ell⁻¹ * (Real.exp ((1/2)*s y) + Real.exp ((-1/2)*s y)) ∂gamma := by
          apply integral_mono (hwi.const_mul J) (((hmgi (1/2)).add (hmgi (-1/2))).const_mul ell⁻¹)
          intro y
          refine (hmajor y).trans ?_
          have he : Real.exp (-|x j + sigma * s y| / (2*ell)) ≤ 1 := by
            rw [← Real.exp_zero, Real.exp_le_exp]
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (by positivity)
          have hex : Real.exp (|s y| / 2) ≤ Real.exp ((1/2)*s y) + Real.exp ((-1/2)*s y) := by
            rcases le_or_gt 0 (s y) with h|h
            · rw [abs_of_nonneg h, show s y / 2 = (1/2)*s y by ring]
              exact le_add_of_nonneg_right (Real.exp_nonneg _)
            · rw [abs_of_neg h, show -s y / 2 = (-1/2)*s y by ring]
              exact le_add_of_nonneg_left (Real.exp_nonneg _)
          calc
            _ ≤ (ell⁻¹ * 1) * Real.exp (|s y|/2) := by gcongr
            _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hex (inv_nonneg.mpr hell.le)
        _ = _ := by
          rw [integral_const_mul, integral_add (hmgi (1/2)) (hmgi (-1/2)), hmg, hmg]
          rw [show ((1:ℝ)/2)^2/2 = 1/8 by norm_num, show ((-1:ℝ)/2)^2/2 = 1/8 by norm_num]
          ring
    have hpj := (hp x j).2
    have hpB : (J * p x j) * a ≤ 2 * (2 * Real.exp (1/8)) := by
      calc
        _ ≤ (ell⁻¹ * (2 * Real.exp (1/8))) * (2 * ell) := by gcongr
        _ = _ := by field_simp
    have hnB : ‖A‖ * a ≤ p x j * 6 := by
      calc
        _ ≤ (p x j * (3 / ell)) * (2 * ell) := by gcongr
        _ = _ := by field_simp <;> ring
    calc
      ‖A‖^4 * (a^5 * J) = (‖A‖ * a)^4 * ((J * p x j) * a) / p x j := by
        field_simp
      _ ≤ (p x j * 6)^4 * (2 * (2 * Real.exp (1/8))) / p x j := by gcongr
      _ = (p x j)^3 * (2 * 6^4 * (2 * Real.exp (1/8))) := by
        field_simp <;> ring
      _ ≤ _ := by gcongr; linarith
  · have ham : a ≤ 2 * sigma := by dsimp [a]; linarith [lt_of_not_ge hcase]
    have hpj := (hp x j).2
    by_cases hz : A = 0
    · rw [hz, norm_zero]
      norm_num
      positivity
    let v : EuclideanSpace ℝ (Fin r) := ‖A‖⁻¹ • A
    have hn : 0 < ‖A‖ := norm_pos_iff.mpr hz
    have hv : ‖v‖ = 1 := by
      change ‖‖A‖⁻¹ • A‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ (ne_of_gt hn)]
    let Q (y : EuclideanSpace ℝ (Fin r)) : ℝ := inner ℝ v y
    have h4 := hproj r hr (x j) ell sigma (B j) v hell hsigma (hB j) hv
    have hi4 : Integrable (fun y => J * (W (x + T y) j * (Q y)^4)) gamma := by
      apply h4.1.mono' ((continuous_const.mul (hwc.mul ((hsc v).pow 4))).aestronglyMeasurable)
      filter_upwards [] with y
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc
        _ = (J * W (x + T y) j) * Q y ^ 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hmajor y) (by positivity)
    have hm4 : (∫ y, J * (W (x + T y) j * (Q y)^4) ∂gamma) ≤ C / sigma := by
      refine (integral_mono hi4 h4.1 (fun y => ?_)).trans h4.2
      calc
        _ = (J * W (x + T y) j) * Q y ^ 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hmajor y) (by positivity)
    have hiw4 : Integrable (fun y => W (x + T y) j * (Q y)^4) gamma := by
      convert hi4.const_mul J⁻¹ using 1
      funext y
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hJ), one_mul]
    have hpi : HasFDerivAt (fun z => p z j) (∫ y, DW j (x + T y) ∂gamma) x := by
      have hh : (fun z => p z j) = fun z => ∫ y, W (z + T y) j ∂gamma :=
        funext fun z => (hp z j).1
      rw [hh]
      exact (hWconv j).1 x
    let dp : (Fin m → ℝ) →L[ℝ] ℝ := ∫ y, DW j (x + T y) ∂gamma
    have hdp (k : Fin m) : dp (e k) = H x j k := by
      have hf := (hU.fderiv_right (m := 1) (by decide)).differentiable (by decide) x
      have he := ((ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
      change fderiv ℝ (fun z => p z j) x = _ at he
      rw [hpi.fderiv] at he
      change dp = _ at he
      rw [he]
      change _ = iteratedFDeriv ℝ (1+1) U x ![e j, e k]
      rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]
      change fderiv ℝ (fderiv ℝ U) x (e k) (e j) = fderiv ℝ (fderiv ℝ U) x (e j) (e k)
      exact (hU.contDiffAt.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq _ _
    have hdint : Integrable (fun y => DW j (x + T y)) gamma :=
      (integrable_const ((1 + 2 * (m : ℝ)) * ell⁻¹ ^ 2)).mono'
        ((hDWc j).comp (show Continuous (fun y => x + T y) by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => hDWb j (x + T y))
    have hnorm : dp (T v) = sigma * ‖A‖ := by
      have hbasis : (∑ k : Fin m, (T v) k • e k) = T v := by
        ext k
        simp [e, Pi.single_apply, Finset.sum_apply]
      have hsum : A = ∑ k : Fin m, H x j k • B k := by
        ext l
        simp [A, B, Matrix.mul_apply]
      calc
        _ = ∑ k : Fin m, (T v) k * H x j k := by
          conv_lhs => rw [← hbasis]
          simp [hdp]
        _ = sigma * inner ℝ A v := by
          rw [hsum, sum_inner, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [hT, real_inner_smul_left]
          ring
        _ = _ := by
          change sigma * inner ℝ A (‖A‖⁻¹ • A) = _
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp
    have hqi (l : Fin r) : Integrable (fun y : EuclideanSpace ℝ (Fin r) => y.ofLp l) gamma := by
      have hm : AEStronglyMeasurable (fun y => y.ofLp l : EuclideanSpace ℝ (Fin r) → ℝ) gamma := by
        exact (show Continuous (fun y : EuclideanSpace ℝ (Fin r) => y.ofLp l) by fun_prop).aestronglyMeasurable
      let b : EuclideanSpace ℝ (Fin r) := E (Pi.single l 1)
      have hb : ‖b‖ = 1 := by
        change ‖WithLp.toLp 2 (Pi.single l 1 : Fin r → ℝ)‖ = 1
        rw [PiLp.norm_toLp_single]
        norm_num
      have heq : (fun y : EuclideanSpace ℝ (Fin r) => inner ℝ b y) = fun y => y.ofLp l := by
        funext y
        rw [hcoords]
        simp [b, E, Pi.single_apply, Finset.sum_ite_eq']
      have hgau := hgauss b hb
      rw [heq] at hgau
      apply (integrable_map_measure (g := id) (by fun_prop) hm.aemeasurable).1
      rw [hgau]
      exact ProbabilityTheory.IsGaussian.integrable_id
    let P : (Fin r → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
      (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toLinearMap.toContinuousLinearMap
    have hPE (z : Fin r → ℝ) : P z = E z := rfl
    let g (z : Fin r → ℝ) := W (x + T (P z)) j
    let G (z : Fin r → ℝ) := (DW j (x + T (P z))).comp (T.comp P)
    have hg (z : Fin r → ℝ) : HasFDerivAt g (G z) z :=
      (hDW j _).comp z ((T.comp P).hasFDerivAt.const_add x)
    let cb : ℝ := ((1 + 2 * (m : ℝ)) * ell⁻¹ ^ 2) * ‖T.comp P‖
    have hcb : 0 ≤ cb := by dsimp only [cb]; positivity
    have hGb (z : Fin r → ℝ) : ‖G z‖ ≤ cb :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hDWb j _) (norm_nonneg _))
    have hlip : LipschitzWith (⟨cb, hcb⟩ : NNReal) g := by
      apply lipschitzWith_of_nnnorm_fderiv_le (fun z => (hg z).differentiableAt)
      intro z
      rw [(hg z).fderiv]
      exact hGb z
    have hscoreCoord (l : Fin r) :
        (∫ y, DW j (x + T y) (T (P (Pi.single l 1))) ∂gamma) =
          ∫ y, W (x + T y) j * y.ofLp l ∂gamma := by
      have hc1 : Continuous (fun y => DW j (x + T y) (T (P (Pi.single l 1)))) := by
        exact ((ContinuousLinearMap.apply ℝ ℝ (T (P (Pi.single l 1)))).continuous.comp
          ((hDWc j).comp (by fun_prop)))
      have hc2 : Continuous (fun y : EuclideanSpace ℝ (Fin r) => W (x + T y) j * y.ofLp l) := by
        exact hwc.mul (by fun_prop)
      rw [hgamma, integral_map E.measurable.aemeasurable hc1.aestronglyMeasurable,
        integral_map E.measurable.aemeasurable hc2.aestronglyMeasurable]
      have heq := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_integration_by_parts_coord l g ⟨cb,hcb⟩ hlip
      have hline (z : Fin r → ℝ) : lineDeriv ℝ g z (Pi.single l 1) = G z (Pi.single l 1) :=
        ((hg z).hasLineDerivAt _).lineDeriv
      simp only [hline] at heq
      simpa only [G, g, ContinuousLinearMap.comp_apply, hPE] using heq
    have hiq (l : Fin r) : Integrable (fun y => W (x + T y) j * y.ofLp l) gamma :=
      (hqi l).bdd_mul hwc.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (hWpos _ _)]
        exact hWbound _ _)
    have hvect : (∑ l : Fin r, v.ofLp l • T (P (Pi.single l 1))) = T v := by
      have he : (∑ l : Fin r, v.ofLp l • (Pi.single l 1 : Fin r → ℝ)) = v.ofLp := by
        ext l
        simp [Pi.single_apply, Finset.sum_apply]
      calc
        _ = (T.comp P) (∑ l : Fin r, v.ofLp l • (Pi.single l 1 : Fin r → ℝ)) := by simp
        _ = T v := by rw [he]; rfl
    have hscore : (∫ y, W (x + T y) j * Q y ∂gamma) = sigma * ‖A‖ := by
      calc
        _ = ∫ y, ∑ l : Fin r, v.ofLp l * (W (x + T y) j * y.ofLp l) ∂gamma := by
          apply integral_congr_ae
          filter_upwards [] with y
          change W (x + T y) j * inner ℝ v y = _
          rw [hcoords, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          ring
        _ = ∑ l : Fin r, v.ofLp l * (∫ y, W (x + T y) j * y.ofLp l ∂gamma) := by
          rw [integral_finset_sum _ (fun l _ => (hiq l).const_mul (v.ofLp l))]
          simp only [integral_const_mul]
        _ = ∑ l : Fin r, v.ofLp l * dp (T (P (Pi.single l 1))) := by
          apply Finset.sum_congr rfl
          intro l _
          rw [← hscoreCoord l]
          exact congrArg (v.ofLp l * ·) ((ContinuousLinearMap.apply ℝ ℝ _).integral_comp_comm hdint)
        _ = dp (T v) := by rw [← hvect]; simp
        _ = _ := hnorm
    have hi1 : Integrable (fun y => W (x + T y) j * Q y) gamma := by
      have hsum : Integrable (fun y => ∑ l : Fin r, v.ofLp l * (W (x + T y) j * y.ofLp l)) gamma := by
        exact integrable_finset_sum _ (fun l _ => (hiq l).const_mul (v.ofLp l))
      apply hsum.congr
      filter_upwards [] with y
      change _ = W (x + T y) j * inner ℝ v y
      rw [hcoords, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    have hmoment : sigma ^ 4 * ‖A‖ ^ 4 ≤ (p x j)^3 * (∫ y, W (x + T y) j * (Q y)^4 ∂gamma) := by
      let c := sigma * ‖A‖ / p x j
      have hc : c * p x j = sigma * ‖A‖ := div_mul_cancel₀ _ (ne_of_gt hpj)
      have hpoint (q : ℝ) : 4 * c^3 * q ≤ q^4 + 3 * c^4 := by
        have hnn : 0 ≤ (q - c)^2 * ((q + c)^2 + 2*c^2) := by positivity
        nlinarith only [hnn]
      have hle : (∫ y, (4*c^3) * (W (x + T y) j * Q y) ∂gamma) ≤
          ∫ y, W (x + T y) j * (Q y)^4 + (3*c^4) * W (x + T y) j ∂gamma := by
        apply integral_mono (hi1.const_mul _) (hiw4.add (hwi.const_mul _))
        intro y
        have hh := mul_le_mul_of_nonneg_left (hpoint (Q y)) (hWpos (x + T y) j).le
        change (4*c^3) * (W (x + T y) j * Q y) ≤ W (x + T y) j * (Q y)^4 + (3*c^4) * W (x + T y) j
        linarith only [hh]
      rw [integral_add hiw4 (hwi.const_mul _), integral_const_mul, integral_const_mul,
        hscore, ← (hp x j).1, ← hc] at hle
      have hfinal : c^4 * p x j ≤ ∫ y, W (x + T y) j * (Q y)^4 ∂gamma := by
        linarith only [hle]
      calc
        _ = (sigma * ‖A‖)^4 := by ring
        _ = (p x j)^3 * (c^4 * p x j) := by rw [← hc]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hfinal (pow_nonneg hpj.le _)
    have hbound : (‖A‖^4 * (sigma^5 * J)) ≤ (p x j)^3 * C := by
      have hh := mul_le_mul_of_nonneg_right hmoment (show 0 ≤ sigma * J by positivity)
      rw [integral_const_mul] at hm4
      have hmc := mul_le_mul_of_nonneg_left hm4 (show 0 ≤ (p x j)^3 * sigma by positivity)
      have hcancel : (p x j)^3 * sigma * (C / sigma) = (p x j)^3 * C := by field_simp
      rw [hcancel] at hmc
      calc
        _ = (sigma ^ 4 * ‖A‖ ^ 4) * (sigma * J) := by ring
        _ ≤ ((p x j)^3 * (∫ y, W (x + T y) j * (Q y)^4 ∂gamma)) * (sigma * J) := hh
        _ = (p x j)^3 * sigma * (J * (∫ y, W (x + T y) j * (Q y)^4 ∂gamma)) := by ring
        _ ≤ _ := hmc
    calc
      _ ≤ ‖A‖^4 * ((2 * sigma)^5 * J) := by gcongr
      _ = 32 * (‖A‖^4 * (sigma^5 * J)) := by ring
      _ ≤ 32 * ((p x j)^3 * C) := by gcongr
      _ ≤ _ := by
        rw [show 32 * ((p x j)^3 * C) = (p x j)^3 * (32 * C) by ring]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (pow_nonneg hpj.le _)
  /- @proof-region region.target-node.session.c9ef2775537e3f8e end -/

end Statlib.Imported

