import Lean
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Vocabulary
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Base
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.ProvedNodes.Node_2331495249_6176e38c_7658e59e
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.ProvedNodes.Node_3816194808_baeb58e1_2c396c0d

namespace PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants
open EndpointConstants

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants

set_option autoImplicit false in
theorem fisher_gaussian_garbling_a9b5a271 : ∀ {X : Type*} [MeasurableSpace X] {p : ℕ}
    (P0 : Measure X) [IsProbabilityMeasure P0]
    (score : X → Vec p) (hscore : Measurable score)
    (hscoreL2 : MemLp score 2 P0)
    (hcenter : ∀ j : Fin p, (∫ x, score x j ∂P0) = 0)
    (hFisher : (fisher P0 score).PosDef)
    (part : PositivePartition P0) (lam : ℝ) (hlam : 0 < lam),
    let a : ℝ := lam / (1 + lam)
    let Y : Vec p → Measure (Vec p) := fun h =>
      Measure.map (fun z : Fin p → ℝ => WithLp.toLp 2 z)
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (fun j : Fin p => h j) (a • (fisher P0 score)⁻¹))
    ∃ Q : Kernel (Vec p) (CountSpace part.size), IsMarkovKernel Q ∧
      ∀ h : Vec p, (Y h).bind (fun y => Q y) = gaussianCount part score lam h := by
  /- @proof-region region.target-node.session.14a671615c1cc085 begin -/
  classical
  intro X mX p P0 prob score hscore hscoreL2 hcenter hFisher part lam hlam
  let B : Matrix (Fin part.size) (Fin p) ℝ := fun i j =>
    ∫ x in part.label ⁻¹' {i}, score x j ∂P0
  let pi : Fin part.size → ℝ := cellProb part
  let S : Matrix (Fin part.size) (Fin part.size) ℝ :=
    Matrix.diagonal pi - Matrix.vecMulVec pi pi
  let C := S - B * (fisher P0 score)⁻¹ * B.transpose
  have hscoreInt (j : Fin p) : Integrable (fun x => score x j) P0 := by
    let L : Vec p →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin p => ℝ) j
    have hL : MemLp (L ∘ score) 1 P0 :=
      (L.comp_memLp' hscoreL2).mono_exponent (by norm_num)
    exact hL.integrable (by norm_num)
  have hshift (h : Vec p) (i : Fin part.size) :
      cellShift part score h i = B.mulVec (fun j => h j) i := by
    unfold cellShift scoreEval
    rw [integral_finset_sum]
    · simp only [integral_const_mul, Matrix.mulVec, dotProduct, B, mul_comm]
    · intro j _
      exact (hscoreInt j).integrableOn.const_mul (h j)
  have hcov : (∑ i, pi i) = 1 ∧ (∀ j, (∑ i, B i j) = 0) ∧ C.PosSemidef :=
    partition_residual_covariance_psd_baeb58e1 P0 score hscore hscoreL2 hcenter hFisher part
  obtain ⟨hpi, hB, hC⟩ := hcov
  have hBsum (v : Fin p → ℝ) : (∑ i, B.mulVec v i) = 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hB, zero_mul, Finset.sum_const_zero]
  let R : (Fin part.size → ℝ) → (Fin part.size → ℝ) :=
    fun v i => v i - pi i * ∑ j, v j
  have hR (v : Fin part.size → ℝ) : (∑ i, R v i) = 0 := by
    simp only [R, Finset.sum_sub_distrib, ← Finset.sum_mul, hpi, one_mul, sub_self]
  let E := Fin part.size → ℝ
  let V : Measure E := Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure 0 C
  have hGaussProb {n : ℕ} (m : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
      (hM : M.PosSemidef) : IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m M) := by
    have ht : M.transpose = M := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
    have he : ((1 / 2 : ℝ) • (M + M.transpose)) = M := by
      rw [ht]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    have hsym : ((1 / 2 : ℝ) • (M + M.transpose)).PosSemidef := by
      rw [he]
      exact hM
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [dif_pos hsym]
    have hmap : Measurable (fun y : Fin n → ℝ => m + hsym.sqrt.mulVec y) := by
      have hlin : Measurable (fun y : Fin n → ℝ => hsym.sqrt.mulVec y) := by
        change Measurable (fun (y : Fin n → ℝ) i => ∑ j, hsym.sqrt i j * y j)
        fun_prop
      exact measurable_const.add hlin
    exact Measure.isProbabilityMeasure_map hmap.aemeasurable
  haveI hV : IsProbabilityMeasure V := hGaussProb 0 C hC
  let F₀ : Vec p × E → E := fun z i =>
    Real.sqrt (1 + lam) * B.mulVec (fun j => z.1 j) i + Real.sqrt lam * R z.2 i
  have hFsum (z : Vec p × E) : (∑ i, F₀ z i) = 0 := by
    simp only [F₀, Finset.sum_add_distrib, ← Finset.mul_sum, hBsum, hR, mul_zero, add_zero]
  let F : Vec p × E → CountSpace part.size := fun z => ⟨F₀ z, hFsum z⟩
  have hF₀ : Measurable F₀ := by
    change Measurable (fun (z : Vec p × E) i =>
      Real.sqrt (1 + lam) * B.mulVec (fun j => z.1 j) i + Real.sqrt lam * R z.2 i)
    simp only [Matrix.mulVec, dotProduct, R]
    fun_prop
  have hF : Measurable F := hF₀.subtype_mk
  let Q : Kernel (Vec p) (CountSpace part.size) :=
    (Kernel.id.prod (Kernel.const (Vec p) V)).map F
  have hQ : IsMarkovKernel Q :=
    Kernel.IsMarkovKernel.map _ hF
  dsimp only
  refine ⟨Q, hQ, ?_⟩
  intro h
  let U := Fin p → ℝ
  let toVec : U → Vec p := WithLp.toLp 2
  have htoVec : Measurable toVec := WithLp.measurable_toLp 2 U
  let A : Matrix (Fin p) (Fin p) ℝ := (lam / (1 + lam)) • (fisher P0 score)⁻¹
  have hA : A.PosSemidef := hFisher.inv.posSemidef.smul
    (div_nonneg hlam.le (by linarith : 0 ≤ 1 + lam))
  let G : Measure U := Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    (fun j => h j) A
  haveI hG : IsProbabilityMeasure G := hGaussProb _ _ hA
  change (Measure.map toVec G).bind (fun y => Q y) = gaussianCount part score lam h
  have hbind (μ : Measure (Vec p)) : μ.bind (fun y => Q y) = Measure.map F (μ.prod V) := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.measurable Q).aemeasurable,
      Measure.map_apply hF hs, Measure.prod_apply (hF hs)]
    congr 1
    funext y
    change ((Kernel.id.prod (Kernel.const (Vec p) V)).map F) y s = _
    rw [Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_apply hF hs]
    have hmk : Measurable (Prod.mk y : E → Vec p × E) := by fun_prop
    rw [Measure.map_apply hmk (hF hs)]
  rw [hbind]
  let η : Measure E := Measure.pi (fun i : Fin part.size =>
    gaussianReal 0 ⟨pi i, (part.positive i).le⟩)
  let K : U × E → E := fun z i =>
    Real.sqrt (1 + lam) * B.mulVec z.1 i + Real.sqrt lam * R z.2 i
  let H : E → E := fun z => K ((fun j => h j), z)
  have hK : Measurable K := by
    change Measurable (fun (z : U × E) i =>
      Real.sqrt (1 + lam) * B.mulVec z.1 i + Real.sqrt lam * R z.2 i)
    simp only [Matrix.mulVec, dotProduct, R]
    fun_prop
  have hH : Measurable H := hK.comp (by fun_prop)
  have hmapid : Measurable (id : E → E) := measurable_id
  have hsub : MeasurableEmbedding (Subtype.val : CountSpace part.size → E) := by
    apply MeasurableEmbedding.subtype_coe
    have he : Measurable (fun v : E => ∑ i, v i) := by fun_prop
    exact he (measurableSet_singleton 0)
  have hraw : Measure.map K (G.prod V) = Measure.map H η := by
    let e : E ≃ᵐ Vec part.size := MeasurableEquiv.toLp 2 E
    have hinner (v : E) (t : Vec part.size) :
        inner ℝ (e v) t = dotProduct (fun i => t i) v := by
      rw [PiLp.inner_apply]
      rfl
    have hpull {W : Type} [MeasurableSpace W] (μ : Measure W)
        (f : W → E) (hf : Measurable f) (t : Vec part.size) :
        charFun (Measure.map e (Measure.map f μ)) t =
          ∫ w, Complex.exp (Complex.I * Complex.ofReal (dotProduct (fun i => t i) (f w))) ∂μ := by
      rw [Measure.map_map e.measurable hf, charFun_apply]
      have hm : Measurable (fun v : Vec part.size =>
          Complex.exp (Complex.ofReal (inner ℝ v t) * Complex.I)) := by fun_prop
      rw [integral_map (e.measurable.comp hf).aemeasurable hm.aestronglyMeasurable]
      simp only [Function.comp_apply, hinner, mul_comm Complex.I]
    have hm : Measure.map e (Measure.map K (G.prod V)) =
        Measure.map e (Measure.map H η) := by
      haveI : IsFiniteMeasure η := by
        dsimp [η]
        infer_instance
      apply Measure.ext_of_charFun
      funext t
      rw [hpull _ K hK, hpull _ H hH]
      let t₀ : E := fun i => t i
      let w : E := fun i => t₀ i - dotProduct t₀ pi
      let d : U := B.transpose.mulVec t₀
      let u : U := Real.sqrt (1 + lam) • d
      let v : E := Real.sqrt lam • w
      let m : U := fun j => h j
      have hdu (x : U) : dotProduct t₀ (B.mulVec x) = dotProduct d x := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hwR (y : E) : dotProduct t₀ (R y) = dotProduct w y := by
        simp only [dotProduct, R, w, mul_sub, sub_mul, Finset.sum_sub_distrib]
        simp only [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
      have htest (z : U × E) :
          dotProduct t₀ (K z) = dotProduct u z.1 + dotProduct v z.2 := by
        change dotProduct t₀
          (Real.sqrt (1 + lam) • B.mulVec z.1 + Real.sqrt lam • R z.2) = _
        have hu : dotProduct u z.1 = Real.sqrt (1 + lam) • dotProduct d z.1 :=
          smul_dotProduct (Real.sqrt (1 + lam)) d z.1
        have hv : dotProduct v z.2 = Real.sqrt lam • dotProduct w z.2 :=
          smul_dotProduct (Real.sqrt lam) w z.2
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hdu, hwR, hu, hv]
      let expTest {ι : Type} [Fintype ι] (q : ι → ℝ) (x : ι → ℝ) :=
        Complex.exp (Complex.I * Complex.ofReal (dotProduct q x))
      have hsplit (z : U × E) : expTest t₀ (K z) = expTest u z.1 * expTest v z.2 := by
        simp only [expTest, htest, Complex.ofReal_add, mul_add, Complex.exp_add]
      change (∫ z, expTest t₀ (K z) ∂G.prod V) = ∫ y, expTest t₀ (H y) ∂η
      simp only [hsplit]
      rw [integral_prod_mul]
      change (∫ x, expTest u x ∂G) * (∫ y, expTest v y ∂V) = _
      have hg : (∫ x, expTest u x ∂G) = Complex.exp
          (Complex.I * Complex.ofReal (dotProduct u m) -
            (1 / 2 : ℂ) * Complex.ofReal (dotProduct u (A.mulVec u))) :=
        gaussian_vector_dot_exp_6176e38c p m u A hA
      have hv : (∫ y, expTest v y ∂V) = Complex.exp
          (Complex.I * Complex.ofReal (dotProduct v (0 : E)) -
            (1 / 2 : ℂ) * Complex.ofReal (dotProduct v (C.mulVec v))) :=
        gaussian_vector_dot_exp_6176e38c part.size 0 v C hC
      rw [hg, hv]
      have hη (q : E) : (∫ y, expTest q y ∂η) = Complex.exp
          (-(1 / 2 : ℂ) * Complex.ofReal (∑ i, pi i * q i ^ 2)) := by
        have hq (y : E) : inner ℝ (e y) (e q) = dotProduct q y := hinner y (e q)
        calc
          (∫ y, expTest q y ∂η) = charFun (Measure.map e η) (e q) := by
            rw [charFun_apply, e.measurableEmbedding.integral_map]
            simp only [hq, expTest, mul_comm Complex.I]
          _ = ∏ i, charFun (gaussianReal 0 ⟨pi i, (part.positive i).le⟩) (q i) := by
            exact charFun_pi (e q)
          _ = _ := by
            rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
            apply Finset.prod_congr rfl
            intro i _
            rw [charFun_gaussianReal]
            simp only [NNReal.coe_mk, Complex.ofReal_mul, Complex.ofReal_pow,
              Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
            congr 1
            ring
      have hcan (y : E) : expTest t₀ (H y) = expTest u m * expTest v y :=
        hsplit (m, y)
      simp only [hcan, integral_const_mul, hη]
      have hwd : B.transpose.mulVec w = d := by
        funext j
        simp only [w, d, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_sub,
          Finset.sum_sub_distrib, ← Finset.sum_mul, hB, zero_mul, sub_zero]
      have hwp : dotProduct pi w = 0 := by
        change (∑ i, pi i * (t₀ i - dotProduct t₀ pi)) = 0
        rw [dotProduct_comm t₀ pi]
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpi, one_mul]
        exact sub_self _
      have hS : dotProduct w (S.mulVec w) = ∑ i, pi i * w i ^ 2 := by
        unfold S
        rw [Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, hwp, MulOpposite.op_zero, zero_smul, sub_zero]
        change (∑ i, w i * (Matrix.diagonal pi).mulVec w i) = _
        simp only [Matrix.mulVec_diagonal]
        apply Finset.sum_congr rfl
        intro i _
        ring
      let Iinv := (fisher P0 score)⁻¹
      have hcross : dotProduct w ((B * Iinv * B.transpose).mulVec w) =
          dotProduct d (Iinv.mulVec d) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hwd,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hwd]
      have hCq : dotProduct w (C.mulVec w) =
          (∑ i, pi i * w i ^ 2) - dotProduct d (Iinv.mulVec d) := by
        change dotProduct w ((S - B * Iinv * B.transpose).mulVec w) = _
        rw [Matrix.sub_mulVec, dotProduct_sub, hS, hcross]
      have hscale {ι : Type} [Fintype ι] (r : ℝ) (b : ι → ℝ) (M : Matrix ι ι ℝ) :
          dotProduct (r • b) (M.mulVec (r • b)) = r ^ 2 * dotProduct b (M.mulVec b) := by
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
        simp only [smul_eq_mul]
        ring
      have hobsQ : dotProduct u (A.mulVec u) = lam * dotProduct d (Iinv.mulVec d) := by
        change dotProduct (Real.sqrt (1 + lam) • d) (A.mulVec (Real.sqrt (1 + lam) • d)) = _
        rw [hscale, Real.sq_sqrt (by linarith : 0 ≤ 1 + lam)]
        change (1 + lam) * dotProduct d (((lam / (1 + lam)) • Iinv).mulVec d) = _
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        field_simp [show 1 + lam ≠ 0 by linarith]
      have hresQ : dotProduct v (C.mulVec v) = lam * dotProduct w (C.mulVec w) := by
        change dotProduct (Real.sqrt lam • w) (C.mulVec (Real.sqrt lam • w)) = _
        rw [hscale, Real.sq_sqrt hlam.le]
      have hetaQ : (∑ i, pi i * v i ^ 2) = lam * ∑ i, pi i * w i ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        change pi i * (Real.sqrt lam * w i) ^ 2 = lam * (pi i * w i ^ 2)
        rw [mul_pow, Real.sq_sqrt hlam.le]
        ring
      have hQtest : dotProduct u (A.mulVec u) + dotProduct v (C.mulVec v) =
          ∑ i, pi i * v i ^ 2 := by
        rw [hobsQ, hresQ, hCq, hetaQ]
        ring
      simp only [dotProduct_zero, Complex.ofReal_zero, mul_zero, zero_sub, expTest, ← Complex.exp_add]
      rw [← hQtest, Complex.ofReal_add]
      congr 1
      ring
    have h := congrArg (Measure.comap e) hm
    simpa only [e.measurableEmbedding.comap_map] using h
  have htransport : Measure.map F₀ ((Measure.map toVec G).prod V) =
      Measure.map K (G.prod V) := by
    nth_rw 1 [← Measure.map_id (μ := V)]
    rw [Measure.map_prod_map G V htoVec hmapid, Measure.map_map hF₀ (htoVec.prodMap hmapid)]
    rfl
  unfold gaussianCount
  rw [← hsub.comap_map (Measure.map F ((Measure.map toVec G).prod V)),
    Measure.map_map hsub.measurable hF]
  change Measure.comap Subtype.val (Measure.map F₀ ((Measure.map toVec G).prod V)) = _
  rw [htransport, hraw]
  congr 2
  funext v i
  simp only [H, K, hshift, R, pi]
  /- @proof-region region.target-node.session.14a671615c1cc085 end -/

end Statlib.Imported

