import Statlib.StatFoundation.Convergence.CentralLimitTheorem.Multivariate
import Lean
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Vocabulary
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Base
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.ProvedNodes.Node_4028855137_3e76aba4_b8fde6da

namespace PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1
open Proposition1

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1

set_option autoImplicit false in
theorem support_transport_c9f7282b : ∀ {Ω ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
    (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (n p : ℕ) (delta : ℝ) (xi : Fin n → Ω → Fin p → ℝ)
    (W : Ω → Fin p → ℝ) (Z : ΩG → Fin p → ℝ)
    (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (hn : 0 < n) (hp : 0 < p) (hdelta : 0 ≤ delta)
    (hxi_meas : ∀ i : Fin n, Measurable (xi i))
    (hxi_indep : iIndepFun xi P)
    (hxi_center : ∀ i : Fin n, (∫ omega, xi i omega ∂P) = 0)
    (hxi_bound : ∀ i : Fin n, ∀ᵐ omega ∂P, ‖xi i omega‖ ≤ delta)
    (hW_meas : Measurable W)
    (hW_sum : W =ᵐ[P] (fun omega => ∑ i : Fin n, xi i omega))
    (hW_cov : ∀ j k : Fin p,
      Sigma j k = covariance (fun omega => W omega j) (fun omega => W omega k) P)
    (hSigma_diag : ∀ j : Fin p, Sigma j j = 1)
    (hZ_meas : Measurable Z) (hZ_gauss : IsGaussian (Measure.map Z Q))
    (hZ_center : (∫ omega, Z omega ∂Q) = 0)
    (hZ_cov : ∀ j k : Fin p,
      covariance (fun omega => Z omega j) (fun omega => Z omega k) Q = Sigma j k)
    (s3 s4 : ℝ) (hMom : relativeMoments P xi Sigma s3 s4)
    (r : ℕ) (Gamma : Matrix (Fin p) (Fin r) ℝ)
    (hGamma_rank : Gamma.rank = r) (hGamma_factor : Sigma = Gamma * Gamma.transpose),
    let zeta0 : Fin n → Ω → Support r := fun i omega => toSupport Gamma (xi i omega)
    let G : ΩG → Support r := fun omega => toSupport Gamma (Z omega)
    let coord := EuclideanSpace.equiv (Fin r) ℝ
    let face : Fin (p + p) → Support r → ℝ :=
      fun j x => ∑ k : Fin r, signedNormal Gamma j k * coord x k
    let faceNorm : Support r → ℝ := fun x => ‖fun j : Fin (p + p) => face j x‖
    let project : Support r → Fin p → ℝ := fun x => Matrix.mulVec Gamma (coord x)
    let second : Fin n → Matrix (Fin r) (Fin r) ℝ :=
      fun i k l => ∫ omega, coord (zeta0 i omega) k * coord (zeta0 i omega) l ∂P
    0 < r ∧
    (∀ j : Fin (p + p), ‖coord.symm (signedNormal Gamma j)‖ = 1) ∧
    (∀ i : Fin n, Measurable (zeta0 i)) ∧
    iIndepFun zeta0 P ∧
    (∀ i : Fin n, (∫ omega, zeta0 i omega ∂P) = 0) ∧
    (∑ i : Fin n, second i) = (1 : Matrix (Fin r) (Fin r) ℝ) ∧
    (∀ i : Fin n, ∀ᵐ omega ∂P, faceNorm (zeta0 i omega) ≤ delta) ∧
    Measurable G ∧
    Measure.map G Q =
      Measure.map coord.symm (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r) ∧
    (∀ᵐ omega ∂P, project (∑ i : Fin n, zeta0 i omega) = W omega) ∧
    (∀ᵐ omega ∂Q, project (G omega) = Z omega) ∧
    (∀ j : Fin (p + p),
      let Tj : Matrix (Fin r) (Fin r) ℝ := fun k l =>
        ∑ i : Fin n, ∫ omega,
          coord (zeta0 i omega) k * coord (zeta0 i omega) l * face j (zeta0 i omega) ∂P
      let Qj : Matrix (Fin r) (Fin r) ℝ := fun k l =>
        ∑ i : Fin n, ∫ omega,
          coord (zeta0 i omega) k * coord (zeta0 i omega) l * (face j (zeta0 i omega))^2 ∂P
      let Qtj : Matrix (Fin r) (Fin r) ℝ := fun k l =>
        ∑ i : Fin n, second i k l * (∫ omega, (face j (zeta0 i omega))^2 ∂P)
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin r)) Tj‖ ≤ s3 ∧
      Matrix.PosSemidef (s4 • (1 : Matrix (Fin r) (Fin r) ℝ) - Qj) ∧
      Matrix.PosSemidef (s4 • (1 : Matrix (Fin r) (Fin r) ℝ) - Qtj)) := by
  /- @proof-region region.target-node.session.0d04088ad6ff6616 begin -/
  classical
  intro Ω ΩG mΩ mΩG P Q hP hQ n p delta xi W Z Sigma hn hp hdelta
    hxi_meas hxi_indep hxi_center hxi_bound hW_meas hW_sum hW_cov hSigma_diag
    hZ_meas hZ_gauss hZ_center hZ_cov s3 s4 hMom r Gamma hGamma_rank hGamma_factor
    zeta0 G coord face faceNorm project second
  have hrow (j : Fin p) : ∑ k : Fin r, Gamma j k ^ 2 = 1 := by
    have h := hSigma_diag j
    rw [hGamma_factor, Matrix.mul_apply] at h
    simpa [pow_two] using h
  have hr : 0 < r := by
    by_contra h
    have hzero : r = 0 := by omega
    subst r
    have h := hrow ⟨0, hp⟩
    simp at h
  have hunit (j : Fin (p + p)) : ‖coord.symm (signedNormal Gamma j)‖ = 1 := by
    have hs : ‖coord.symm (signedNormal Gamma j)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Fin.addCases ?_ ?_ j
      · intro k
        simpa [coord, signedNormal, Real.norm_eq_abs, sq_abs] using hrow k
      · intro k
        change (∑ l, ‖(coord.symm (signedNormal Gamma (Fin.natAdd p k))).ofLp l‖ ^ 2) = 1
        rw [signedNormal, Fin.addCases_right]
        simpa [coord, Real.norm_eq_abs, sq_abs] using hrow k
    nlinarith [norm_nonneg (coord.symm (signedNormal Gamma j))]
  let B : Matrix (Fin r) (Fin p) ℝ := (Gamma.transpose * Gamma)⁻¹ * Gamma.transpose
  have hgram_rank : (Gamma.transpose * Gamma).rank = r :=
    (Matrix.rank_transpose_mul_self Gamma).trans hGamma_rank
  have hgram_unit : IsUnit (Gamma.transpose * Gamma) := by
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    change Function.Surjective (Gamma.transpose * Gamma).mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    change (Gamma.transpose * Gamma).rank = Module.finrank ℝ (Fin r → ℝ)
    rw [hgram_rank]
    simp
  have hleft : B * Gamma = 1 := by
    dsimp only [B]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hgram_unit)]
  have hright : Gamma.transpose * B.transpose = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose hleft
  have hwhite : B * Sigma * B.transpose = 1 := by
    rw [hGamma_factor, ← Matrix.mul_assoc B Gamma Gamma.transpose, hleft,
      Matrix.mul_assoc, hright, mul_one]
  let F : (Fin p → ℝ) →L[ℝ] Support r :=
    (((WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toLinearMap).comp B.mulVecLin).toContinuousLinearMap
  have hF (x : Fin p → ℝ) : F x = toSupport Gamma x := by
    change coord.symm (B.mulVec x) = toSupport Gamma x
    simp only [toSupport, B, coord, Matrix.mulVec_mulVec]
  have hFmeas : Measurable (toSupport Gamma) := by
    have he : (toSupport Gamma : (Fin p → ℝ) → Support r) = F := funext fun x => (hF x).symm
    rw [he]
    exact F.continuous.measurable
  have hzmeas : ∀ i, Measurable (zeta0 i) := fun i => hFmeas.comp (hxi_meas i)
  have hzindep : iIndepFun zeta0 P := hxi_indep.comp (fun _ => toSupport Gamma) (fun _ => hFmeas)
  have hGmeas : Measurable G := hFmeas.comp hZ_meas
  have hxi_lp (i : Fin n) : MemLp (xi i) 2 P :=
    MemLp.of_bound (hxi_meas i).aestronglyMeasurable delta (hxi_bound i)
  have hxi_coord_lp (i : Fin n) (j : Fin p) : MemLp (fun omega => xi i omega j) 2 P :=
    (hxi_lp i).continuousLinearMap_comp
      (ContinuousLinearMap.proj j : (Fin p → ℝ) →L[ℝ] ℝ)
  have hxi_coord_center (i : Fin n) (j : Fin p) : (∫ omega, xi i omega j ∂P) = 0 := by
    change (∫ omega, (ContinuousLinearMap.proj (R := ℝ) j) (xi i omega) ∂P) = 0
    rw [ContinuousLinearMap.integral_comp_comm _ ((hxi_lp i).integrable (by norm_num)),
      hxi_center i, map_zero]
  have hcoord (x : Fin p → ℝ) : coord (toSupport Gamma x) = B.mulVec x := by
    change coord ((EuclideanSpace.equiv (Fin r) ℝ).symm _) = _
    simp only [coord, ContinuousLinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, B]
  have hproject (x : Fin p → ℝ) : project (toSupport Gamma x) = (Gamma * B).mulVec x := by
    change Gamma.mulVec (coord (toSupport Gamma x)) = _
    rw [hcoord, Matrix.mulVec_mulVec]
  have hxi_second (j k : Fin p) :
      (∑ i : Fin n, ∫ omega, xi i omega j * xi i omega k ∂P) = Sigma j k := by
    let X (i : Fin n) (omega : Ω) := xi i omega j
    let Y (i : Fin n) (omega : Ω) := xi i omega k
    have hx : (fun omega => W omega j) =ᵐ[P] (∑ i, X i) := by
      filter_upwards [hW_sum] with omega h
      simpa [X] using congrFun h j
    have hy : (fun omega => W omega k) =ᵐ[P] (∑ i, Y i) := by
      filter_upwards [hW_sum] with omega h
      simpa [Y] using congrFun h k
    rw [hW_cov]
    have he : covariance (fun omega => W omega j) (fun omega => W omega k) P =
        covariance (∑ i, X i) (∑ i, Y i) P := by
      unfold covariance
      have ex := integral_congr_ae hx
      have ey := integral_congr_ae hy
      rw [ex, ey]
      apply integral_congr_ae
      filter_upwards [hx, hy] with omega h1 h2
      rw [h1, h2]
    rw [he, covariance_sum_sum (fun i => hxi_coord_lp i j) (fun i => hxi_coord_lp i k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [covariance_eq_sub (hxi_coord_lp i j) (hxi_coord_lp i k),
        hxi_coord_center i j, zero_mul, sub_zero]
      rfl
    · intro l _ hl
      have hi := (hxi_indep.indepFun hl.symm).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) j).continuous.measurable
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) k).continuous.measurable
      exact hi.covariance_eq_zero (hxi_coord_lp i j) (hxi_coord_lp l k)
    · simp
  have htransport :
      (∀ (X : Ω → Fin p → ℝ), MemLp X 2 P → (∫ omega, X omega ∂P) = 0 →
        ∀ (d : ℕ) (A : Matrix (Fin d) (Fin p) ℝ),
          ((fun j k => ∫ omega, (A.mulVec (X omega)) j * (A.mulVec (X omega)) k ∂P) :
            Matrix (Fin d) (Fin d) ℝ) =
            A * Matrix.of (fun j k => ∫ omega, X omega j * X omega k ∂P) * A.transpose) ∧
      (∀ (X : ΩG → Fin p → ℝ), MemLp X 2 Q → (∫ omega, X omega ∂Q) = 0 →
        ∀ (d : ℕ) (A : Matrix (Fin d) (Fin p) ℝ),
          ((fun j k => ∫ omega, (A.mulVec (X omega)) j * (A.mulVec (X omega)) k ∂Q) :
            Matrix (Fin d) (Fin d) ℝ) =
            A * Matrix.of (fun j k => ∫ omega, X omega j * X omega k ∂Q) * A.transpose) := by
    constructor <;> intro X hX hX0 d A
    case' left => let μ := P
    case' right => let μ := Q
    all_goals
      let Ac : (Fin p → ℝ) →L[ℝ] (Fin d → ℝ) := A.mulVecLin.toContinuousLinearMap
      have hAX : MemLp (fun omega => Ac (X omega)) 2 μ := hX.continuousLinearMap_comp Ac
      have hAX0 : (∫ omega, Ac (X omega) ∂μ) = 0 := by
        rw [Ac.integral_comp_comm (hX.integrable (by norm_num)), hX0, map_zero]
      have hp' {m : ℕ} (f : _ → Fin m → ℝ) (hf : MemLp f 2 μ) (j : Fin m) :
          MemLp (fun omega => f omega j) 2 μ :=
        hf.continuousLinearMap_comp (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ)
      have hm {m : ℕ} (f : _ → Fin m → ℝ) (hf : MemLp f 2 μ)
          (hf0 : (∫ omega, f omega ∂μ) = 0) (j k : Fin m) :
          covariance (fun omega => f omega j) (fun omega => f omega k) μ =
            ∫ omega, f omega j * f omega k ∂μ := by
        have hj : (∫ omega, f omega j ∂μ) = 0 := by
          change (∫ omega, (ContinuousLinearMap.proj (R := ℝ) j) (f omega) ∂μ) = 0
          rw [ContinuousLinearMap.integral_comp_comm _ (hf.integrable (by norm_num)), hf0, map_zero]
        rw [covariance_eq_sub (hp' f hf j) (hp' f hf k), hj, zero_mul, sub_zero]
        rfl
      funext j k
      change (∫ omega, (Ac (X omega)) j * (Ac (X omega)) k ∂μ) =
        (A * Matrix.of (fun a b => ∫ omega, X omega a * X omega b ∂μ) * A.transpose) j k
      rw [← hm _ hAX hAX0]
      let U (a : Fin p) := fun omega => A j a * X omega a
      let V (a : Fin p) := fun omega => A k a * X omega a
      have hu : (fun omega => Ac (X omega) j) = ∑ a, U a := by
        funext omega
        change (∑ a, A j a * X omega a) = _
        simp [U, Finset.sum_apply]
      have hv : (fun omega => Ac (X omega) k) = ∑ a, V a := by
        funext omega
        change (∑ a, A k a * X omega a) = _
        simp [V, Finset.sum_apply]
      rw [hu, hv, covariance_sum_sum (fun a => (hp' X hX a).const_mul (A j a))
        (fun a => (hp' X hX a).const_mul (A k a))]
      simp only [covariance_const_mul_left, covariance_const_mul_right, hm X hX hX0,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have htransport_xi {d : ℕ} (A : Matrix (Fin d) (Fin p) ℝ) :
      (∑ i : Fin n, (fun j k => ∫ omega, (A.mulVec (xi i omega)) j *
          (A.mulVec (xi i omega)) k ∂P) : Matrix (Fin d) (Fin d) ℝ) = A * Sigma * A.transpose := by
    have hM : (∑ i : Fin n, (fun j k => ∫ omega, xi i omega j * xi i omega k ∂P) :
        Matrix (Fin p) (Fin p) ℝ) = Sigma := by
      ext j k
      rw [Matrix.sum_apply]
      exact hxi_second j k
    rw [← hM, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => htransport.1 (xi i) (hxi_lp i) (hxi_center i) d A
  let R : Matrix (Fin p) (Fin p) ℝ := 1 - Gamma * B
  have hR : R * Gamma = 0 := by
    simp only [R, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hleft, Matrix.mul_one, sub_self]
  have hRS : R * Sigma * R.transpose = 0 := by
    rw [hGamma_factor, ← Matrix.mul_assoc R, hR, Matrix.zero_mul, Matrix.zero_mul]
  have hresidual (x : Fin p → ℝ) (hx : R.mulVec x = 0) : (Gamma * B).mulVec x = x := by
    have he : x - (Gamma * B).mulVec x = 0 := by
      simpa only [R, Matrix.sub_mulVec, Matrix.one_mulVec] using hx
    exact (sub_eq_zero.mp he).symm
  let Rc : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ) := R.mulVecLin.toContinuousLinearMap
  have hprojxi : ∀ i, ∀ᵐ omega ∂P, (Gamma * B).mulVec (xi i omega) = xi i omega := by
    have hz (j : Fin p) : (∑ i : Fin n, ∫ omega,
        (R.mulVec (xi i omega)) j * (R.mulVec (xi i omega)) j ∂P) = 0 := by
      have h := congrFun (congrFun ((htransport_xi R).trans hRS) j) j
      rw [Matrix.sum_apply] at h
      exact h
    have hzero (i : Fin n) (j : Fin p) : ∀ᵐ omega ∂P, (R.mulVec (xi i omega)) j = 0 := by
      have hS : (∫ omega, (R.mulVec (xi i omega)) j * (R.mulVec (xi i omega)) j ∂P) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
          integral_nonneg (fun omega => mul_self_nonneg ((R.mulVec (xi l omega)) j)))).1 (hz j) i (by simp)
      have hlp : MemLp (fun omega => (R.mulVec (xi i omega)) j) 2 P :=
        (hxi_lp i).continuousLinearMap_comp
          ((ContinuousLinearMap.proj j : (Fin p → ℝ) →L[ℝ] ℝ).comp Rc)
      have hae := (integral_eq_zero_iff_of_nonneg
        (fun omega => mul_self_nonneg ((R.mulVec (xi i omega)) j)) (hlp.integrable_mul hlp)).1 hS
      filter_upwards [hae] with omega h
      exact (mul_eq_zero.mp h).elim id id
    intro i
    filter_upwards [ae_all_iff.mpr (hzero i)] with omega h
    exact hresidual _ (funext h)
  have hZlp : MemLp Z 2 Q := by
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hZ_meas.aemeasurable).mp
      (IsGaussian.memLp_id (Measure.map Z Q) 2 (by simp))
  have hZsecond : Matrix.of (fun j k => ∫ omega, Z omega j * Z omega k ∂Q) = Sigma := by
    let L (j : Fin p) : (Fin p → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hm (j : Fin p) : (∫ omega, Z omega j ∂Q) = 0 := by
      change (∫ omega, L j (Z omega) ∂Q) = 0
      rw [(L j).integral_comp_comm (hZlp.integrable (by norm_num)), hZ_center, map_zero]
    ext j k
    have h := hZ_cov j k
    have hlp (a : Fin p) : MemLp (fun omega => Z omega a) 2 Q :=
      hZlp.continuousLinearMap_comp (L a)
    rw [covariance_eq_sub (hlp j) (hlp k), hm j, zero_mul, sub_zero] at h
    exact h
  have hZtransport {d : ℕ} (A : Matrix (Fin d) (Fin p) ℝ) :
      Matrix.of (fun j k => ∫ omega, (A.mulVec (Z omega)) j *
        (A.mulVec (Z omega)) k ∂Q) = A * Sigma * A.transpose := by
    rw [← hZsecond]
    exact htransport.2 Z hZlp hZ_center d A
  refine ⟨hr, hunit, hzmeas, hzindep, ?_, ?_, ?_, hGmeas, ?_, ?_, ?_, ?_⟩
  · intro i
    change (∫ omega, toSupport Gamma (xi i omega) ∂P) = 0
    simp_rw [← hF]
    rw [F.integral_comp_comm ((hxi_lp i).integrable (by norm_num)), hxi_center i, map_zero]
  · calc
      (∑ i : Fin n, second i) = ∑ i : Fin n, (fun k l => ∫ omega,
        (B.mulVec (xi i omega)) k * (B.mulVec (xi i omega)) l ∂P) := by
          apply Finset.sum_congr rfl
          intro i _
          funext k l
          change (∫ omega, coord (toSupport Gamma (xi i omega)) k *
            coord (toSupport Gamma (xi i omega)) l ∂P) = _
          simp only [hcoord]
      _ = B * Sigma * B.transpose := htransport_xi B
      _ = 1 := hwhite
  · intro i
    filter_upwards [hprojxi i, hxi_bound i] with omega hproj hbound
    have hx : project (zeta0 i omega) = xi i omega := (hproject _).trans hproj
    change ‖fun j => face j (zeta0 i omega)‖ ≤ delta
    apply (pi_norm_le_iff_of_nonneg hdelta).2
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro k
      change ‖∑ l, signedNormal Gamma (Fin.castAdd p k) l * coord (zeta0 i omega) l‖ ≤ delta
      rw [signedNormal, Fin.addCases_left]
      change ‖project (zeta0 i omega) k‖ ≤ delta
      rw [hx]
      exact (norm_le_pi_norm (xi i omega) k).trans hbound
    · intro k
      change ‖∑ l, signedNormal Gamma (Fin.natAdd p k) l * coord (zeta0 i omega) l‖ ≤ delta
      rw [signedNormal, Fin.addCases_right]
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, norm_neg]
      change ‖project (zeta0 i omega) k‖ ≤ delta
      rw [hx]
      exact (norm_le_pi_norm (xi i omega) k).trans hbound
  · let μ : Measure (Support r) := Measure.map G Q
    let ν : Measure (Support r) := Measure.map coord.symm
      (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r)
    have hGcomp : (G : ΩG → Support r) = F ∘ Z := funext fun omega => (hF (Z omega)).symm
    haveI : IsGaussian μ := by
      change IsGaussian (Measure.map G Q)
      rw [hGcomp, ← Measure.map_map F.continuous.measurable hZ_meas]
      exact isGaussian_map F
    haveI : IsProbabilityMeasure (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r) :=
      Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.standardPi_probability r
    haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map coord.symm.continuous.measurable.aemeasurable
    have hGlp : MemLp G 2 Q := by
      rw [hGcomp]
      exact hZlp.continuousLinearMap_comp F
    have hGmean : (∫ omega, G omega ∂Q) = 0 := by
      rw [hGcomp]
      change (∫ omega, F (Z omega) ∂Q) = 0
      rw [F.integral_comp_comm (hZlp.integrable (by norm_num)), hZ_center, map_zero]
    have hGsecond (j k : Fin r) :
        (∫ omega, coord (G omega) j * coord (G omega) k ∂Q) =
          (1 : Matrix (Fin r) (Fin r) ℝ) j k := by
      change (∫ omega, coord (toSupport Gamma (Z omega)) j *
        coord (toSupport Gamma (Z omega)) k ∂Q) = _
      simp only [hcoord]
      exact congrFun (congrFun ((hZtransport B).trans hwhite) j) k
    have hcoord_lp (j : Fin r) : MemLp (fun omega => coord (G omega) j) 2 Q :=
      hGlp.continuousLinearMap_comp ((ContinuousLinearMap.proj j : (Fin r → ℝ) →L[ℝ] ℝ).comp
        coord.toContinuousLinearMap)
    have hproj (x : Support r) : Measure.map (innerSL ℝ x) μ = Measure.map (innerSL ℝ x) ν := by
      let J : Support r →L[ℝ] ℝ := innerSL ℝ x
      let c : Fin r → ℝ := coord x
      have hc (y : Support r) : J y = ∑ j, c j * coord y j := by
        change (innerSL ℝ x) y = _
        rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
        change (∑ j, coord y j * star (coord x j)) = _
        simp [c, mul_comm]
      have hm : (∫ y, J y ∂μ) = 0 := by
        rw [integral_map hGmeas.aemeasurable J.continuous.measurable.aestronglyMeasurable,
          J.integral_comp_comm (hGlp.integrable (by norm_num)), hGmean, map_zero]
      have hs (j k : Fin r) : Integrable (fun omega =>
          (c j * coord (G omega) j) * (c k * coord (G omega) k)) Q :=
        ((hcoord_lp j).const_mul (c j)).integrable_mul ((hcoord_lp k).const_mul (c k))
      have hsval (j k : Fin r) : (∫ omega,
          (c j * coord (G omega) j) * (c k * coord (G omega) k) ∂Q) =
          c j * c k * (1 : Matrix (Fin r) (Fin r) ℝ) j k := by
        calc
          _ = ∫ omega, (c j * c k) * (coord (G omega) j * coord (G omega) k) ∂Q := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun _ => by ring
          _ = _ := by rw [integral_const_mul, hGsecond]
      have hv : Var[⇑J; μ] = ∑ j, c j ^ 2 := by
        rw [variance_map J.continuous.measurable.aemeasurable hGmeas.aemeasurable]
        have hLp : MemLp (J ∘ G) 2 Q := hGlp.continuousLinearMap_comp J
        have hm' : (∫ omega, (J ∘ G) omega ∂Q) = 0 := by
          change (∫ omega, J (G omega) ∂Q) = 0
          rw [J.integral_comp_comm (hGlp.integrable (by norm_num)), hGmean, map_zero]
        rw [variance_eq_sub hLp, hm', zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
        change (∫ omega, J (G omega) ^ 2 ∂Q) = _
        simp only [hc, pow_two, Finset.sum_mul, Finset.mul_sum]
        rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun k _ => hs k j))]
        apply Finset.sum_congr rfl
        intro j _
        rw [integral_finset_sum _ (fun k _ => hs k j)]
        simp [hsval, Matrix.one_apply, pow_two]
      change Measure.map J μ = Measure.map J ν
      rw [IsGaussian.map_eq_gaussianReal J, hm, hv, Real.toNNReal_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg (c j))]
      symm
      exact Statlib.StatFoundation.Convergence.standardPi_projection_law_real r hr x
    change μ = ν
    apply Measure.ext_of_charFun
    funext x
    have h := congrArg (fun ρ : Measure ℝ => charFun ρ 1) (hproj x)
    simpa only [Statlib.StatFoundation.Convergence.CramerWold.charFun_map_innerSL, one_smul] using h
  · have heach : ∀ᵐ omega ∂P, ∀ i, (Gamma * B).mulVec (xi i omega) = xi i omega := by
      exact ae_all_iff.mpr hprojxi
    filter_upwards [heach, hW_sum] with omega hxi hW
    let D : Support r →ₗ[ℝ] Fin p → ℝ := Gamma.mulVecLin.comp coord.toLinearEquiv.toLinearMap
    change D (∑ i, zeta0 i omega) = W omega
    rw [map_sum, hW]
    exact Finset.sum_congr rfl (fun i _ => (hproject _).trans (hxi i))
  · have hz (j : Fin p) : ∀ᵐ omega ∂Q, (R.mulVec (Z omega)) j = 0 := by
      have h := congrFun (congrFun ((hZtransport R).trans hRS) j) j
      have hlp : MemLp (fun omega => (R.mulVec (Z omega)) j) 2 Q :=
        hZlp.continuousLinearMap_comp
          ((ContinuousLinearMap.proj j : (Fin p → ℝ) →L[ℝ] ℝ).comp Rc)
      have hae := (integral_eq_zero_iff_of_nonneg
        (fun omega => mul_self_nonneg ((R.mulVec (Z omega)) j)) (hlp.integrable_mul hlp)).1 h
      filter_upwards [hae] with omega he
      exact (mul_eq_zero.mp he).elim id id
    filter_upwards [ae_all_iff.mpr hz] with omega h
    exact (hproject _).trans (hresidual _ (funext h))
  · exact support_relative_moment_transport_3e76aba4 P n p r xi delta Sigma Gamma s3 s4
      hdelta hxi_meas hxi_bound hMom hwhite hprojxi
  /- @proof-region region.target-node.session.0d04088ad6ff6616 end -/

end

end Statlib.Imported

