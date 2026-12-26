import Lean
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Vocabulary
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Base
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ProvedNodes.Node_1725025250_96f7eb0f_904b64d9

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
theorem covariance_support_d36ec21d : ∀ {Ω : Type*} {ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
    (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (n p : ℕ) (delta : ℝ) (xi : Fin n → Ω → Fin p → ℝ)
    (W : Ω → Fin p → ℝ) (Z : ΩG → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (hn : 0 < n) (hp : 0 < p) (hdelta : 0 ≤ delta)
    (hxi_meas : ∀ i : Fin n, Measurable (xi i)) (hxi_indep : iIndepFun xi P)
    (hxi_centered : ∀ i : Fin n, (∫ ω, xi i ω ∂P) = 0)
    (hxi_bound : ∀ i : Fin n, ∀ᵐ ω ∂P, ‖xi i ω‖ ≤ delta)
    (hW_meas : Measurable W) (hW_sum : W =ᵐ[P] (fun ω : Ω => ∑ i : Fin n, xi i ω))
    (hSigma : ∀ j k : Fin p, Sigma j k = covariance (fun ω => W ω j) (fun ω => W ω k) P)
    (hSigma_diag : ∀ j : Fin p, Sigma j j = 1)
    (hZ_meas : Measurable Z) (hZ_gaussian : IsGaussian (Measure.map Z Q))
    (hZ_centered : (∫ ω, Z ω ∂Q) = 0)
    (hZ_cov : ∀ j k : Fin p, covariance (fun ω => Z ω j) (fun ω => Z ω k) Q = Sigma j k),
    ∃ (r : ℕ) (Gamma : Matrix (Fin p) (Fin r) ℝ) (zeta : Fin n → Ω → Fin r → ℝ),
      1 ≤ r ∧ r ≤ p ∧ r = Sigma.rank ∧
      Function.Injective Gamma.mulVec ∧ Sigma = Gamma * Gamma.transpose ∧
      (∀ i : Fin n, Measurable (zeta i)) ∧ iIndepFun zeta P ∧
      (∀ i : Fin n, (∫ ω, zeta i ω ∂P) = 0) ∧
      (∀ i : Fin n, xi i =ᵐ[P] (fun ω : Ω => Gamma.mulVec (zeta i ω))) ∧
      (W =ᵐ[P] (fun ω : Ω => Gamma.mulVec (∑ i : Fin n, zeta i ω))) ∧
      (∀ j k : Fin r,
        (∑ i : Fin n, (∫ ω, zeta i ω j * zeta i ω k ∂P)) =
          (1 : Matrix (Fin r) (Fin r) ℝ) j k) ∧
      (let normals : Fin (2 * p) → Fin r → ℝ := fun a =>
        Fin.addCases (motive := fun _ => Fin r → ℝ)
          (fun j : Fin p => Gamma j) (fun j : Fin p => -Gamma j) (Fin.cast (two_mul p) a)
       let faceNorm : (Fin r → ℝ) → ℝ := fun x =>
         ⨆ a : Fin (2 * p), |dotProduct (normals a) x|
       (∀ a : Fin (2 * p), dotProduct (normals a) (normals a) = 1) ∧
       (∀ x : Fin r → ℝ, faceNorm x = ‖Gamma.mulVec x‖) ∧
       (∀ i : Fin n, ∀ᵐ ω ∂P, faceNorm (zeta i ω) ≤ delta)) ∧
      (∀ {ΩStd : Type*} [MeasurableSpace ΩStd] (R : Measure ΩStd) [IsProbabilityMeasure R]
        (G : ΩStd → Fin r → ℝ),
        Measurable G → IsGaussian (Measure.map G R) → MeasureTheory.integral R G = 0 →
        (∀ j k : Fin r, covariance (fun ω => G ω j) (fun ω => G ω k) R =
          (1 : Matrix (Fin r) (Fin r) ℝ) j k) →
        Measure.map (fun ω : ΩStd => Gamma.mulVec (G ω)) R = Measure.map Z Q) := by
  /- @proof-region region.target-node.session.87a104296455a545 begin -/
  classical
  intro Ω ΩG _ _ P Q _ _ n p delta xi W Z Sigma hn hp hdelta hxi_meas hxi_indep
    hxi_centered hxi_bound hW_meas hW_sum hSigma hSigma_diag hZ_meas hZ_gaussian
    hZ_centered hZ_cov
  let L (j : Fin p) : (Fin p → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hLp (i : Fin n) : MemLp (xi i) 2 P :=
    MemLp.of_bound (hxi_meas i).aestronglyMeasurable delta (hxi_bound i)
  have hcoord (i : Fin n) (j : Fin p) : MemLp (fun ω => xi i ω j) 2 P := by
    apply MemLp.of_bound ((L j).measurable.comp (hxi_meas i)).aestronglyMeasurable delta
    filter_upwards [hxi_bound i] with ω hω
    exact (norm_le_pi_norm (xi i ω) j).trans hω
  have hcenter (i : Fin n) (j : Fin p) : (∫ ω, xi i ω j ∂P) = 0 := by
    change (∫ ω, L j (xi i ω) ∂P) = 0
    rw [(L j).integral_comp_comm ((hLp i).integrable (by norm_num)), hxi_centered i, map_zero]
  have hsumCoord (j : Fin p) : (fun ω => W ω j) =ᵐ[P]
      (∑ i : Fin n, fun ω => xi i ω j) := by
    filter_upwards [hW_sum] with ω hω
    simpa only [Finset.sum_apply] using congrFun hω j
  have hcovCongr {f f' g g' : Ω → ℝ} (hf : f =ᵐ[P] f') (hg : g =ᵐ[P] g') :
      covariance f g P = covariance f' g' P := by
    unfold covariance
    rw [integral_congr_ae hf, integral_congr_ae hg]
    apply integral_congr_ae
    filter_upwards [hf, hg] with ω hω hω'
    rw [hω, hω']
  have hsecond (j k : Fin p) : Sigma j k =
      ∑ i : Fin n, ∫ ω, xi i ω j * xi i ω k ∂P := by
    rw [hSigma, hcovCongr (hsumCoord j) (hsumCoord k),
      covariance_sum_left (fun i => hcoord i j) (by exact memLp_finset_sum' Finset.univ (fun i _ => hcoord i k))]
    apply Finset.sum_congr rfl
    intro i _
    rw [covariance_sum_right (fun l => hcoord l k) (hcoord i j), Finset.sum_eq_single i]
    · rw [covariance_eq_sub (hcoord i j) (hcoord i k), hcenter i j, zero_mul, sub_zero]
      rfl
    · intro l _ hli
      exact ((hxi_indep.indepFun hli.symm).comp (L j).measurable (L k).measurable).covariance_eq_zero
        (hcoord i j) (hcoord l k)
    · simp
  have hprod (i : Fin n) (j k : Fin p) :
      Integrable (fun ω => xi i ω j * xi i ω k) P := (hcoord i j).integrable_mul (hcoord i k)
  have hlinLp (i : Fin n) (u : Fin p → ℝ) : MemLp (fun ω => dotProduct u (xi i ω)) 2 P :=
    memLp_finset_sum Finset.univ (fun j _ => (hcoord i j).const_mul (u j))
  have hbilin (u v : Fin p → ℝ) :
      (∑ i : Fin n, ∫ ω, dotProduct u (xi i ω) * dotProduct v (xi i ω) ∂P) =
        dotProduct u (Sigma.mulVec v) := by
    have hexpand (i : Fin n) :
        (∫ ω, dotProduct u (xi i ω) * dotProduct v (xi i ω) ∂P) =
          ∑ j : Fin p, ∑ k : Fin p, (u j * v k) * ∫ ω, xi i ω j * xi i ω k ∂P := by
      have hpoint (ω : Ω) : dotProduct u (xi i ω) * dotProduct v (xi i ω) =
          ∑ j : Fin p, ∑ k : Fin p, (u j * v k) * (xi i ω j * xi i ω k) := by
        simp only [dotProduct]
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        ring
      simp only [hpoint]
      rw [integral_finset_sum _ (fun j _ =>
        integrable_finset_sum _ (fun k _ => (hprod i j k).const_mul (u j * v k)))]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_finset_sum _ (fun k _ => (hprod i j k).const_mul (u j * v k))]
      simp only [integral_const_mul]
    simp only [hexpand]
    rw [Finset.sum_comm]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, hsecond]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hpsd : Sigma.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext j k
      change star (Sigma k j) = Sigma j k
      simp only [star_trivial, hsecond, mul_comm]
    · intro u
      have hu : star u = u := by ext j; simp
      rw [hu, ← hbilin]
      exact Finset.sum_nonneg (fun i _ => integral_nonneg (fun ω => mul_self_nonneg _))
  obtain ⟨Gamma, hGamma_inj, hGamma⟩ := pos_semidef_rank_factor_96f7eb0f p Sigma hpsd
  let r := Sigma.rank
  have hrle : r ≤ p := Matrix.rank_le_width Sigma
  have hrpos : 1 ≤ r := by
    by_contra h
    have hr : r = 0 := by omega
    haveI : IsEmpty (Fin r) := ⟨fun i => by have := i.isLt; omega⟩
    let j : Fin p := ⟨0, hp⟩
    have hj := hSigma_diag j
    rw [hGamma, Matrix.mul_apply, Finset.sum_of_isEmpty] at hj
    norm_num at hj
  obtain ⟨b, hb⟩ := (Matrix.toLin' Gamma).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hGamma_inj)
  let B : Matrix (Fin r) (Fin p) ℝ := Matrix.toLin'.symm b
  have hB : Matrix.toLin' B = b := LinearEquiv.apply_symm_apply _ _
  have hBG : B * Gamma = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, hB, hb]
  let D : Matrix (Fin p) (Fin p) ℝ := 1 - Gamma * B
  have hDG : D * Gamma = 0 := by
    simp only [D, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hBG, Matrix.mul_one, sub_self]
  have htrans (A C : Matrix (Fin p) (Fin p) ℝ) (j k : Fin p) :
      dotProduct (A j) (Sigma.mulVec (C k)) = (A * Sigma * C.transpose) j k := by
    rw [Matrix.dotProduct_mulVec]
    rfl
  have hDz (i : Fin n) (j : Fin p) : (fun ω => D.mulVec (xi i ω) j) =ᵐ[P] 0 := by
    have hz : (∑ i : Fin n, ∫ ω, dotProduct (D j) (xi i ω) * dotProduct (D j) (xi i ω) ∂P) = 0 := by
      rw [hbilin, htrans]
      have hDS : D * Sigma = 0 := by rw [hGamma, ← Matrix.mul_assoc, hDG, Matrix.zero_mul]
      simp [hDS]
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l (_ : l ∈ (Finset.univ : Finset (Fin n))) =>
        integral_nonneg (fun ω => mul_self_nonneg (dotProduct (D j) (xi l ω))))).mp hz i (Finset.mem_univ i)
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun ω => mul_self_nonneg (dotProduct (D j) (xi i ω)))
      ((hlinLp i (D j)).integrable_mul (hlinLp i (D j)))).mp hz'
    filter_upwards [hae] with ω hω
    exact mul_self_eq_zero.mp hω
  let BC : (Fin p → ℝ) →L[ℝ] (Fin r → ℝ) := b.toContinuousLinearMap
  let zeta (i : Fin n) (ω : Ω) : Fin r → ℝ := B.mulVec (xi i ω)
  have hBC (x : Fin p → ℝ) : BC x = B.mulVec x := by
    rw [← Matrix.toLin'_apply, hB]
    rfl
  have hzm (i : Fin n) : Measurable (zeta i) := by
    simpa only [zeta, ← hBC] using BC.measurable.comp (hxi_meas i)
  have hzi : iIndepFun zeta P := by
    simpa only [zeta, ← hBC] using hxi_indep.comp (fun _ => BC) (fun _ => BC.measurable)
  have hzc (i : Fin n) : (∫ ω, zeta i ω ∂P) = 0 := by
    simp only [zeta, ← hBC, BC.integral_comp_comm ((hLp i).integrable (by norm_num)),
      hxi_centered, map_zero]
  have hrep (i : Fin n) : xi i =ᵐ[P] (fun ω => Gamma.mulVec (zeta i ω)) := by
    have hi := ae_all_iff.mpr (hDz i)
    filter_upwards [hi] with ω hω
    have hz : D.mulVec (xi i ω) = 0 := funext hω
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, sub_eq_zero] at hz
    exact hz
  have hWrep : W =ᵐ[P] (fun ω => Gamma.mulVec (∑ i, zeta i ω)) := by
    filter_upwards [hW_sum, ae_all_iff.mpr hrep] with ω hω hi
    rw [hω, ← Matrix.toLin'_apply, map_sum]
    exact Finset.sum_congr rfl (fun i _ => hi i)
  have hzsecond (j k : Fin r) :
      (∑ i : Fin n, ∫ ω, zeta i ω j * zeta i ω k ∂P) = (1 : Matrix (Fin r) (Fin r) ℝ) j k := by
    change (∑ i : Fin n, ∫ ω, dotProduct (B j) (xi i ω) * dotProduct (B k) (xi i ω) ∂P) = _
    have hentry : dotProduct (B j) (Sigma.mulVec (B k)) = (B * Sigma * B.transpose) j k := by
      rw [Matrix.dotProduct_mulVec]
      rfl
    rw [hbilin, hentry]
    have hBS : B * Sigma * B.transpose = 1 := by
      rw [hGamma, ← Matrix.mul_assoc B Gamma Gamma.transpose, hBG, Matrix.one_mul,
        ← Matrix.transpose_mul, hBG]
      simp
    rw [hBS]
  refine ⟨r, Gamma, zeta, hrpos, hrle, rfl, hGamma_inj, hGamma, hzm, hzi, hzc, hrep, hWrep, hzsecond, ?_, ?_⟩
  · dsimp only
    let e := finCongr (two_mul p)
    let N : Fin (2 * p) → Fin r → ℝ := fun a =>
      Fin.addCases (motive := fun _ => Fin r → ℝ) (fun j => Gamma j) (fun j => -Gamma j) (e a)
    let F (x : Fin r → ℝ) := ⨆ a : Fin (2 * p), |dotProduct (N a) x|
    change (∀ a, dotProduct (N a) (N a) = 1) ∧
      (∀ x, F x = ‖Gamma.mulVec x‖) ∧ (∀ i, ∀ᵐ ω ∂P, F (zeta i ω) ≤ delta)
    have hleft (j : Fin p) : N (e.symm (Fin.castAdd p j)) = Gamma j := by
      unfold N
      rw [e.apply_symm_apply, Fin.addCases_left]
    have hright (j : Fin p) : N (e.symm (Fin.natAdd p j)) = -Gamma j := by
      unfold N
      rw [e.apply_symm_apply, Fin.addCases_right]
    have hrow (a : Fin (2 * p)) : (∃ j, N a = Gamma j) ∨ (∃ j, N a = -Gamma j) := by
      rw [← e.symm_apply_apply a]
      exact Fin.addCases (motive := fun b =>
        (∃ j, N (e.symm b) = Gamma j) ∨ (∃ j, N (e.symm b) = -Gamma j))
        (fun j => Or.inl ⟨j, hleft j⟩) (fun j => Or.inr ⟨j, hright j⟩) (e a)
    have hunit (j : Fin p) : dotProduct (Gamma j) (Gamma j) = 1 := by
      have hj := hSigma_diag j
      rw [hGamma] at hj
      exact hj
    haveI : Nonempty (Fin (2 * p)) := ⟨⟨0, by omega⟩⟩
    have hF (x : Fin r → ℝ) : F x = ‖Gamma.mulVec x‖ := by
      have hle (a : Fin (2 * p)) : |dotProduct (N a) x| ≤ F x :=
        le_ciSup (Finite.bddAbove_range (fun b => |dotProduct (N b) x|)) a
      apply le_antisymm
      · apply ciSup_le
        intro a
        rcases hrow a with ⟨j, hj⟩ | ⟨j, hj⟩
        · rw [hj]
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm (Gamma.mulVec x) j
        · rw [hj, neg_dotProduct, abs_neg]
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm (Gamma.mulVec x) j
      · have hnonneg : 0 ≤ F x := (abs_nonneg _).trans (hle ⟨0, by omega⟩)
        apply (pi_norm_le_iff_of_nonneg hnonneg).mpr
        intro j
        simpa only [hleft, Real.norm_eq_abs] using hle (e.symm (Fin.castAdd p j))
    refine ⟨?_, hF, ?_⟩
    · intro a
      rcases hrow a with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hj, hunit]
      · rw [hj, neg_dotProduct, dotProduct_neg, neg_neg, hunit]
    · intro i
      filter_upwards [hrep i, hxi_bound i] with ω hω hbnd
      rwa [hF, ← hω]
  · intro ΩStd _ R _ G hGm hGg hGc hGcov
    let A : (Fin r → ℝ) →L[ℝ] (Fin p → ℝ) := (Matrix.toLin' Gamma).toContinuousLinearMap
    let Y : ΩStd → Fin p → ℝ := fun ω => A (G ω)
    have hYm : Measurable Y := A.measurable.comp hGm
    letI : IsGaussian (Measure.map G R) := hGg
    letI : IsGaussian (Measure.map Z Q) := hZ_gaussian
    have hGlp : MemLp G 2 R :=
      (memLp_map_measure_iff measurable_id.aestronglyMeasurable hGm.aemeasurable).mp
        IsGaussian.memLp_two_id
    have hYc : MeasureTheory.integral R Y = 0 := by
      change MeasureTheory.integral R (fun ω => A (G ω)) = 0
      rw [A.integral_comp_comm (hGlp.integrable (by norm_num)), hGc, map_zero]
    have hYcov (j k : Fin p) :
        covariance (fun ω => Y ω j) (fun ω => Y ω k) R = Sigma j k := by
      have hc (l : Fin r) : MemLp (fun ω => G ω l) 2 R :=
        hGlp.continuousLinearMap_comp (ContinuousLinearMap.proj l : (Fin r → ℝ) →L[ℝ] ℝ)
      have hrowLp (a : Fin p) (l : Fin r) : MemLp (fun ω => Gamma a l * G ω l) 2 R :=
        (hc l).const_mul _
      change covariance (fun ω => ∑ l : Fin r, Gamma j l * G ω l)
        (fun ω => ∑ l : Fin r, Gamma k l * G ω l) R = _
      rw [covariance_fun_sum_left (hrowLp j) (memLp_finset_sum _ (fun l _ => hrowLp k l))]
      rw [hGamma, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro l _
      rw [covariance_fun_sum_right (hrowLp k) (hrowLp j l)]
      simp only [covariance_const_mul_left, covariance_const_mul_right, hGcov, Matrix.one_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact mul_comm _ _
    haveI : IsGaussian (Measure.map Y R) := by
      rw [show Measure.map Y R = Measure.map A (Measure.map G R) from
        (Measure.map_map A.measurable hGm).symm]
      exact isGaussian_map A
    show Measure.map Y R = Measure.map Z Q
    apply IsGaussian.ext_covarianceBilinDual
    · rw [integral_map hYm.aemeasurable measurable_id.aestronglyMeasurable,
        integral_map hZ_meas.aemeasurable measurable_id.aestronglyMeasurable]
      exact hYc.trans hZ_centered.symm
    · let K := covarianceBilinDual (Measure.map Y R)
      let J := covarianceBilinDual (Measure.map Z Q)
      change K = J
      have he (j k : Fin p) : K (L j) (L k) = J (L j) (L k) := by
        change covarianceBilinDual (Measure.map Y R) (L j) (L k) =
          covarianceBilinDual (Measure.map Z Q) (L j) (L k)
        rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
          covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
          covariance_map (L j).measurable.aestronglyMeasurable (L k).measurable.aestronglyMeasurable hYm.aemeasurable,
          covariance_map (L j).measurable.aestronglyMeasurable (L k).measurable.aestronglyMeasurable hZ_meas.aemeasurable]
        exact (hYcov j k).trans (hZ_cov j k).symm
      let e (j : Fin p) : Fin p → ℝ := fun k => if j = k then 1 else 0
      have hdecomp (U : StrongDual ℝ (Fin p → ℝ)) : U = ∑ j : Fin p, U (e j) • L j := by
        apply ContinuousLinearMap.ext
        intro x
        have hx : x = ∑ j : Fin p, x j • e j := by
          funext k
          simp only [Finset.sum_apply, e, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        calc
          U x = U (∑ j : Fin p, x j • e j) := congrArg U hx
          _ = _ := by
            simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
              smul_eq_mul]
            exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
      apply ContinuousLinearMap.ext
      intro U
      apply ContinuousLinearMap.ext
      intro V
      have hpoint (j : Fin p) : K (L j) V = J (L j) V := by
        rw [hdecomp V]
        simp only [map_sum, map_smul, he]
      rw [hdecomp U]
      simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, hpoint]
  /- @proof-region region.target-node.session.87a104296455a545 end -/

end Statlib.Imported

