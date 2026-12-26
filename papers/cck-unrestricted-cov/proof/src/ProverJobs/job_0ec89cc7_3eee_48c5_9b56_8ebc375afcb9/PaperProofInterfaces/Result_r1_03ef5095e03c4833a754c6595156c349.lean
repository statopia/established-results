import Lean
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.ExternalNodes.Node_8d600f2007f342dd8379
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Vocabulary
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.ProvedNodes
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Base

namespace PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1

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

theorem paper_d580405c9d8446b2b739fbd63d9071e1 :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
      ∀ {Ω : Type*} {ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
        (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
        (n p : ℕ) (delta : ℝ) (xi : Fin n → Ω → Fin p → ℝ)
        (W : Ω → Fin p → ℝ) (Z : ΩG → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ),
        0 < n → 0 < p → 0 ≤ delta →
        (∀ i : Fin n, Measurable (xi i)) → iIndepFun xi P →
        (∀ i : Fin n, (∫ omega, xi i omega ∂P) = 0) →
        (∀ i : Fin n, ∀ᵐ omega ∂P, ‖xi i omega‖ ≤ delta) →
        Measurable W → (W =ᵐ[P] (fun omega => ∑ i : Fin n, xi i omega)) →
        (∀ j k : Fin p, Sigma j k = covariance (fun omega => W omega j) (fun omega => W omega k) P) →
        (∀ j : Fin p, Sigma j j = 1) →
        Measurable Z → IsGaussian (Measure.map Z Q) →
        (∫ omega, Z omega ∂Q) = 0 →
        (∀ j k : Fin p, covariance (fun omega => Z omega j) (fun omega => Z omega k) Q = Sigma j k) →
        ∀ (s3 s4 : ℝ), relativeMoments P xi Sigma s3 s4 →
        ∀ (r : ℕ) (Gamma : Matrix (Fin p) (Fin r) ℝ),
          r = Sigma.rank → Gamma.rank = r → Sigma = Gamma * Gamma.transpose →
          ∀ (h : ℝ), A * delta ≤ h → ∀ (a : Fin (p + p) → ℝ),
            let zeta0 : Fin n → Ω → Support r := fun i omega => toSupport Gamma (xi i omega)
            let G : ΩG → Support r := fun omega => toSupport Gamma (Z omega)
            let F := smoother Gamma a h
            let K3 := thirdTensor P zeta0
            let kap := kappa P Q W Z
            let P0 := slepianMean P Q zeta0 G F
            let R0 := initialRemainder P Q zeta0 G F
            let cubic0 := slepianMean P Q zeta0 G (cubicContract F K3)
            (∀ v : ℝ, 0 < v → v < 1 →
              HasDerivAt P0 (-(Real.sqrt (1 - v) / 4) * cubic0 v + R0 v) v ∧
              |cubic0 v| ≤ C * s3 * kap / h^2 ∧
              |R0 v| ≤ C * s4 * kap / h^3) ∧
            (∀ eps : ℝ, 0 ≤ eps →
              let Pa := dropoutMean P Q zeta0 G F eps
              let R4 := seededRemainder P Q zeta0 G F eps
              let cubic4 := dropoutMean P Q zeta0 G (cubicContract F K3) eps
              let term := fun t : ℝ => t * cubic4 t / (3 * (1 + eps)^((3 : ℝ) / 2))
              ∀ t : ℝ, 0 < t → t < 1 →
                HasDerivAt Pa (-term t + R4 t) t ∧
                (eps = L p * h^2 → eps < 1 / 4 →
                  |term t| ≤ C * s3 * kap * L p * t / (t + eps) ∧
                  |R4 t| ≤ C * s4 * kap * L p / (h * (t + eps))))
:= by
  /- @proof-region region.root.4fc267cd1db6 begin -/
  obtain ⟨C0, hC0, hS⟩ := slepian_moment_bounds_4c908dc0.{u_1, u_2}
  obtain ⟨A1, C1, hA1, hC1, hD⟩ := seeded_moment_bounds_2807bf02.{u_1, u_2}
  let A : ℝ := 4 + A1
  let C : ℝ := C0 + C1
  refine ⟨A, C, by dsimp [A]; positivity, by dsimp [C]; positivity, ?_⟩
  intro Ω ΩG _ _ P Q _ _ n p delta xi W Z Sigma hn hp hdelta hxi hi hc hb hW hsum hcov hdiag hZ hZgauss hZcenter hZcov s3 s4 hMom r Gamma hrank hRank hfac h hhA a
  intro X G F K3 kap P0 R0 cubic0
  have hSupport := support_transport_c9f7282b P Q n p delta xi W Z Sigma hn hp hdelta
    hxi hi hc hb hW hsum hcov hdiag hZ hZgauss hZcenter hZcov s3 s4 hMom r Gamma hRank hfac
  dsimp only at hSupport
  obtain ⟨hr, hu, hX, hIndep, hCentered, hSecond, hEnv, hG, hLaw, hProjW, hProjZ, hM⟩ := hSupport
  have hdpos : 0 < delta := by
    by_contra! hneg
    have hd0 : delta = 0 := le_antisymm hneg hdelta
    have hz (i : Fin n) : ∀ᵐ w ∂P, xi i w = 0 := by
      filter_upwards [hb i] with w hw
      exact norm_le_zero_iff.mp (hd0 ▸ hw)
    have hzall : ∀ᵐ w ∂P, ∀ i : Fin n, xi i w = 0 := by
      exact ae_all_iff.mpr hz
    have hW0 : W =ᵐ[P] 0 := by
      filter_upwards [hsum, hzall] with w hw hzero
      simpa [hzero] using hw
    let j : Fin p := ⟨0, hp⟩
    have hj : (fun w => W w j) =ᵐ[P] (fun _ => (0 : ℝ)) := by
      filter_upwards [hW0] with w hw
      exact congrFun hw j
    have hzero : covariance (fun w => W w j) (fun w => W w j) P = 0 := by
      have hmean : (∫ w, W w j ∂P) = 0 := by simpa using integral_congr_ae hj
      unfold covariance
      rw [hmean]
      calc
        _ = ∫ _w : Ω, (0 : ℝ) ∂P := by
          apply integral_congr_ae
          filter_upwards [hj] with w hw
          simp [hw]
        _ = 0 := by simp
    exact zero_ne_one (hzero.symm.trans ((hcov j j).symm.trans (hdiag j)))
  have hh : 0 < h := lt_of_lt_of_le (mul_pos (by dsimp [A]; positivity) hdpos) hhA
  have hh2 : 2 * delta ≤ h := le_trans (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hdelta) hhA
  have hh1 : A1 * delta ≤ h := le_trans (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hdelta) hhA
  have hs3 : 0 ≤ s3 := hMom.1
  have hs4 : 0 ≤ s4 := hMom.2.1
  have hkap : 0 ≤ kap := by
    dsimp [kap, kappa]
    exact le_min (Real.sqrt_nonneg _) (by
      have hnon : 0 ≤ ∫ w, ‖W w‖ ∂P := integral_nonneg fun _ => norm_nonneg _
      linarith [le_max_left (∫ w, ‖W w‖ ∂P) (∫ g, ‖Z g‖ ∂Q)])
  let coord := EuclideanSpace.equiv (Fin r) ℝ
  let face := fun (j : Fin (p + p)) (x : Support r) =>
    ∑ k : Fin r, signedNormal Gamma j k * coord x k
  let proj := fun (x : Support r) => Gamma.mulVec (coord x)
  have hface (j : Fin p) (x : Support r) : face (Fin.castAdd p j) x = proj x j := by
    simp only [face, signedNormal, Fin.addCases_left, proj, Matrix.mulVec, dotProduct]
  let u : Fin p → Support r := fun j => coord.symm (Gamma j)
  have hUnit (j : Fin p) : ‖u j‖ = 1 := by
    simpa only [signedNormal, Fin.addCases_left] using hu (Fin.castAdd p j)
  have hAbs (i : Fin n) : ∀ᵐ w ∂P, ∀ j, |face j (X i w)| ≤ delta := by
    filter_upwards [hEnv i] with w hw
    intro j
    exact (norm_le_pi_norm (fun j => face j (X i w)) j).trans hw
  have hProjEnv (i : Fin n) : ∀ᵐ w ∂P, ‖proj (X i w)‖ ≤ delta := by
    filter_upwards [hAbs i] with w hw
    apply (pi_norm_le_iff_of_nonneg hdelta).mpr
    intro j
    rw [← hface]
    exact hw (Fin.castAdd p j)
  have hSecondEntry (k l : Fin r) :
      (∑ i : Fin n, ∫ w, coord (X i w) k * coord (X i w) l ∂P) =
        (1 : Matrix (Fin r) (Fin r) ℝ) k l := by
    simpa only [Matrix.sum_apply] using congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => M k l) hSecond
  have hkapEq : kappa P Q (fun w => proj (∑ i, X i w)) (fun g => proj (G g)) = kap := by
    have hWint : (∫ w, ‖proj (∑ i, X i w)‖ ∂P) = ∫ w, ‖W w‖ ∂P := by
      apply integral_congr_ae
      filter_upwards [hProjW] with w hw using congrArg norm hw
    have hZint : (∫ g, ‖proj (G g)‖ ∂Q) = ∫ g, ‖Z g‖ ∂Q := by
      apply integral_congr_ae
      filter_upwards [hProjZ] with g hg using congrArg norm hg
    unfold kappa
    rw [hWint, hZint]
    rfl
  let B : (Fin p → ℝ) →L[ℝ] Support r := coord.symm.toContinuousLinearMap.comp
    ((((Gamma.transpose * Gamma)⁻¹ * Gamma.transpose).mulVecLin).toContinuousLinearMap)
  have hB (z : Fin p → ℝ) : B z = toSupport Gamma z := by
    change coord.symm (((Gamma.transpose * Gamma)⁻¹ * Gamma.transpose).mulVec z) = _
    simp only [toSupport, coord, Matrix.mulVec_mulVec]
  have hGcomp : G = B ∘ Z := funext fun w => (hB (Z w)).symm
  have hGaussian : IsGaussian (Measure.map G Q) := by
    rw [hGcomp, ← Measure.map_map B.continuous.measurable hZ]
    exact isGaussian_map B
  have hCoordLaw : Measure.map (fun g => coord (G g)) Q =
      Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r := by
    rw [show (fun g => coord (G g)) = coord ∘ G from rfl,
      ← Measure.map_map coord.continuous.measurable hG, hLaw,
      Measure.map_map coord.continuous.measurable coord.symm.continuous.measurable]
    simp [Function.comp_def]
  have hZlp : MemLp Z 2 Q := by
    have hI : MemLp id 2 (Measure.map Z Q) := IsGaussian.memLp_id _ _ (by norm_num)
    exact (memLp_map_measure_iff hI.aestronglyMeasurable hZ.aemeasurable).mp hI
  have hGCentered : (∫ g, G g ∂Q) = 0 := by
    rw [hGcomp]
    change (∫ g, B (Z g) ∂Q) = 0
    rw [B.integral_comp_comm (hZlp.integrable (by norm_num)), hZcenter, map_zero]
  let D : Matrix (Fin r) (Fin p) ℝ := (Gamma.transpose * Gamma)⁻¹ * Gamma.transpose
  have hDcoord (g : ΩG) : coord (G g) = D.mulVec (Z g) := by
    rw [hGcomp]
    change coord (coord.symm (D.mulVec (Z g))) = _
    exact coord.apply_symm_apply _
  have hDleft : D * Gamma = 1 := by
    have hgram : IsUnit (Gamma.transpose * Gamma) := by
      apply Matrix.mulVec_surjective_iff_isUnit.mp
      change Function.Surjective (Gamma.transpose * Gamma).mulVecLin
      apply LinearMap.range_eq_top.mp
      apply Submodule.eq_top_of_finrank_eq
      change (Gamma.transpose * Gamma).rank = Module.finrank ℝ (Fin r → ℝ)
      rw [Matrix.rank_transpose_mul_self, hRank]
      simp
    dsimp only [D]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hgram)]
  have hDright : Gamma.transpose * D.transpose = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose hDleft
  have hWhite : D * Sigma * D.transpose = 1 := by
    rw [hfac, ← Matrix.mul_assoc D Gamma Gamma.transpose, hDleft, Matrix.one_mul,
      hDright]
  have hGCov (k l : Fin r) :
      covariance (fun g => coord (G g) k) (fun g => coord (G g) l) Q =
        (1 : Matrix (Fin r) (Fin r) ℝ) k l := by
    have hZcoord (j : Fin p) : MemLp (fun g => Z g j) 2 Q :=
      hZlp.continuousLinearMap_comp (ContinuousLinearMap.proj j : (Fin p → ℝ) →L[ℝ] ℝ)
    have hEq (j : Fin r) : (fun g => coord (G g) j) =
        ∑ i : Fin p, D j i • (fun g => Z g i) := by
      funext g
      rw [hDcoord]
      simp [Matrix.mulVec, dotProduct]
    rw [hEq k, hEq l, covariance_sum_sum (fun i => (hZcoord i).const_smul (D k i))
      (fun i => (hZcoord i).const_smul (D l i))]
    simp only [covariance_smul_left, covariance_smul_right, hZcov]
    rw [← hWhite, Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hSpan : Submodule.span ℝ (Set.range u) = ⊤ := by
    have hRange : Gamma.vecMulLinear.range = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [← Matrix.mulVecLin_transpose]
      change Gamma.transpose.rank = Module.finrank ℝ (Fin r → ℝ)
      rw [Matrix.rank_transpose, hRank]
      simp
    change Submodule.span ℝ (Set.range (coord.symm ∘ Gamma.row)) = ⊤
    rw [Set.range_comp]
    change Submodule.span ℝ (coord.symm.toLinearEquiv.toLinearMap '' Set.range Gamma.row) = ⊤
    rw [← Submodule.map_span, ← range_vecMulLinear, hRange, Submodule.map_top, LinearEquiv.range]
  have hF := smoother_bounded_derivatives_2b3d8d77 p r Gamma a h hh
  let extFaceNorm := @PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation.faceNorm
  have hExtEnv (i : Fin n) : ∀ᵐ w ∂P, extFaceNorm u (X i w) ≤ delta := by
    filter_upwards [hProjEnv i] with w hw
    unfold extFaceNorm PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation.faceNorm
    have hinner (j : Fin p) : inner ℝ (u j) (X i w) = proj (X i w) j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [u, coord, proj, Matrix.mulVec, dotProduct, mul_comm]
    haveI : Nonempty (Fin (p + p)) := ⟨Fin.castAdd p ⟨0, hp⟩⟩
    apply ciSup_le
    intro j
    induction j using Fin.addCases with
    | left j =>
      simpa [PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation.signedNormals,
        hinner, ← Real.norm_eq_abs] using (norm_le_pi_norm (proj (X i w)) j).trans hw
    | right j =>
      change |inner ℝ (Fin.addCases u (fun j => -u j) (Fin.natAdd p j)) (X i w)| ≤ delta
      rw [Fin.addCases_right]
      simpa [hinner, ← Real.norm_eq_abs] using (norm_le_pi_norm (proj (X i w)) j).trans hw
  have hExt := PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.paper_6301158a2c3c46ba91347a7aea3da575
    P Q n p r delta u X G hn hp hdelta hUnit hSpan hX hIndep hCentered
    (fun k l => by rw [← Matrix.one_apply]; exact hSecondEntry k l) hExtEnv hG hCoordLaw
  have hfullMask (f : Finset (Fin n) → ℝ) :
      PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation.maskAverage 1 f = f Finset.univ := by
    unfold PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation.maskAverage
    rw [Finset.sum_eq_single Finset.univ]
    · simp [PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation.maskWeight]
    · intro b _ hb
      have hm : ∃ i : Fin n, i ∉ b := by
        by_contra! hh
        exact hb (Finset.eq_univ_iff_forall.mpr hh)
      obtain ⟨i, hi⟩ := hm
      unfold PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation.maskWeight
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
    · simp
  let mu := fun i : Fin n => Measure.map (X i) P
  let nu := fun i : Fin n => (P.prod Q).prod ((mu i).prod (mu i))
  have hMuBound (i : Fin n) : ∀ᵐ z ∂mu i, ‖z‖ ≤ ‖B‖ * delta := by
    have hset : MeasurableSet {z : Support r | ‖z‖ ≤ ‖B‖ * delta} :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    exact (ae_map_iff (hX i).aemeasurable hset).2 (by
      filter_upwards [hb i] with w hw
      change ‖toSupport Gamma (xi i w)‖ ≤ _
      rw [← hB]
      exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))
  have hEvalCont : Continuous (fun (q : Support r × (Fin 4 → Support r)) =>
        iteratedFDeriv ℝ 4 F q.1 q.2) := by
    have hcont := hF.1.continuous_iteratedFDeriv (m := 4) (by norm_num)
    fun_prop
  have hD4Mean (i : Fin n) (H : Ω × ΩG → Support r) (hH : Measurable H)
      (d scale : ℝ) (m : Support r × Support r → Fin 4 → Support r) (hm : Continuous m)
      (hmB : ∀ z : Support r × Support r, ∀ j, ‖m z j‖ ≤ max ‖z.1‖ ‖z.2‖) :
      Continuous (fun s : ℝ => ∫ x, iteratedFDeriv ℝ 4 F
        (scale • (H x.1 + (s * d) • x.2.1)) (m x.2) ∂nu i) ∧
      ∀ s : ℝ, Integrable (fun x => iteratedFDeriv ℝ 4 F
        (scale • (H x.1 + (s * d) • x.2.1)) (m x.2)) (nu i) := by
    haveI : IsProbabilityMeasure (mu i) := Measure.isProbabilityMeasure_map (hX i).aemeasurable
    obtain ⟨b, hb0, hb⟩ := hF.2 4 (by decide) (by decide)
    let J := fun (s : ℝ) (x : (Ω × ΩG) × (Support r × Support r)) =>
      iteratedFDeriv ℝ 4 F (scale • (H x.1 + (s * d) • x.2.1)) (m x.2)
    change Continuous (fun s => ∫ x, J s x ∂nu i) ∧ ∀ s, Integrable (J s) (nu i)
    have hMeas (s : ℝ) : AEStronglyMeasurable (J s) (nu i) := by
      have hpair : Measurable (fun x : (Ω × ΩG) × (Support r × Support r) =>
        (scale • (H x.1 + (s * d) • x.2.1), m x.2)) := by fun_prop
      exact (hEvalCont.measurable.comp hpair).aestronglyMeasurable
    have hbd (s : ℝ) : ∀ᵐ x ∂nu i, ‖J s x‖ ≤ b * (‖B‖ * delta)^4 := by
      have hz := (Measure.quasiMeasurePreserving_snd (μ := P.prod Q)
        (ν := (mu i).prod (mu i))).ae ((Measure.quasiMeasurePreserving_fst
          (μ := mu i) (ν := mu i)).ae (hMuBound i))
      have hz' := (Measure.quasiMeasurePreserving_snd (μ := P.prod Q)
        (ν := (mu i).prod (mu i))).ae ((Measure.quasiMeasurePreserving_snd
          (μ := mu i) (ν := mu i)).ae (hMuBound i))
      filter_upwards [hz, hz'] with x hx hx'
      unfold J
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      have hm' (j : Fin 4) : ‖m x.2 j‖ ≤ ‖B‖ * delta :=
        (hmB x.2 j).trans (max_le hx hx')
      calc
        _ ≤ b * ∏ j : Fin 4, ‖m x.2 j‖ := mul_le_mul_of_nonneg_right (hb _) (by positivity)
        _ ≤ b * ∏ _j : Fin 4, (‖B‖ * delta) :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hm' j)) hb0
        _ = _ := by simp [Finset.prod_const]
    refine ⟨?_, fun s => (integrable_const _).mono' (hMeas s) (hbd s)⟩
    rw [← continuousOn_univ]
    refine continuousOn_of_dominated (μ := nu i) (F := J) (s := Set.univ)
      (bound := fun _ => b * (‖B‖ * delta)^4) (fun s _ => hMeas s) (fun s _ => hbd s)
      (integrable_const _) ?_
    filter_upwards with x
    apply Continuous.continuousOn
    change Continuous (fun s => (fun q => iteratedFDeriv ℝ 4 F q.1 q.2)
      (scale • (H x.1 + (s * d) • x.2.1), m x.2))
    exact hEvalCont.comp (by fun_prop)
  have hFourthMean (i : Fin n) (H : Ω × ΩG → Support r) (hH : Measurable H)
      (d scale : ℝ) (ka kb kc : ℝ → ℝ) (ha : Continuous ka) (hb : Continuous kb) (hc : Continuous kc) :
      Continuous (fun s : ℝ => ∫ x, fourthContract F (scale • (H x.1 + (s * d) • x.2.1))
        x.2.1 x.2.2 (ka s) (kb s) (kc s) ∂nu i) := by
    let mA : Support r × Support r → Fin 4 → Support r := fun q => ![q.1, q.1, q.1, q.1]
    let mB : Support r × Support r → Fin 4 → Support r := fun q => ![q.2, q.2, q.1, q.1]
    let mC : Support r × Support r → Fin 4 → Support r := fun q => ![q.2, q.2, q.2, q.1]
    have hA := hD4Mean i H hH d scale mA (by
      apply continuous_pi
      intro j; fin_cases j <;> simp [mA] <;> fun_prop) (by
      intro q j; fin_cases j <;> simp [mA, le_max_left])
    have hB := hD4Mean i H hH d scale mB (by
      apply continuous_pi
      intro j; fin_cases j <;> simp [mB] <;> fun_prop) (by
      intro q j; fin_cases j <;> simp [mB, le_max_left, le_max_right])
    have hC := hD4Mean i H hH d scale mC (by
      apply continuous_pi
      intro j; fin_cases j <;> simp [mC] <;> fun_prop) (by
      intro q j; fin_cases j <;> simp [mC, le_max_left, le_max_right])
    let J := fun (m : Support r × Support r → Fin 4 → Support r) (s : ℝ)
        (x : (Ω × ΩG) × (Support r × Support r)) =>
      iteratedFDeriv ℝ 4 F (scale • (H x.1 + (s * d) • x.2.1)) (m x.2)
    have heq : (fun s : ℝ => ∫ x, fourthContract F (scale • (H x.1 + (s * d) • x.2.1))
        x.2.1 x.2.2 (ka s) (kb s) (kc s) ∂nu i) =
        fun s => ka s * (∫ x, J mA s x ∂nu i) + kb s * (∫ x, J mB s x ∂nu i) +
          kc s * (∫ x, J mC s x ∂nu i) := by
      funext s
      change (∫ x, ka s * J mA s x + kb s * J mB s x + kc s * J mC s x ∂nu i) = _
      have hAB : (∫ x, ka s * J mA s x + kb s * J mB s x ∂nu i) =
          (∫ x, ka s * J mA s x ∂nu i) + ∫ x, kb s * J mB s x ∂nu i :=
        integral_add ((hA.2 s).const_mul (ka s)) ((hB.2 s).const_mul (kb s))
      calc
        _ = (∫ x, ka s * J mA s x + kb s * J mB s x ∂nu i) +
            ∫ x, kc s * J mC s x ∂nu i :=
          integral_add (((hA.2 s).const_mul (ka s)).add ((hB.2 s).const_mul (kb s))) ((hC.2 s).const_mul (kc s))
        _ = _ := by rw [hAB]; simp only [integral_const_mul]
    rw [heq]
    exact ((ha.mul hA.1).add (hb.mul hB.1)).add (hc.mul hC.1)
  have hDerS (v : ℝ) (hv : 0 < v) (hv1 : v < 1) :
      HasDerivAt P0 (-(Real.sqrt (1 - v) / 4) * cubic0 v + R0 v) v := by
    exact open PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation in by
      let gamma : ℝ → ℝ := fun t => Real.sqrt (1 - t)
      have hpos (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < gamma t :=
        Real.sqrt_pos.2 (sub_pos.2 ht.2)
      have hg (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
          HasDerivAt gamma (-(1 / (2 * gamma t))) t := by
        simpa [gamma] using (Real.hasDerivAt_sqrt (ne_of_gt (sub_pos.2 ht.2))).comp t
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
      have hSmooth : ContDiffOn ℝ 1 gamma (Set.Ioo 0 1) := by
        intro t ht
        apply ContDiffAt.contDiffWithinAt
        exact (Real.contDiffAt_sqrt (ne_of_gt (sub_pos.2 ht.2))).comp t
          ((contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ => (1 : ℝ)) t).sub contDiffAt_id)
      have hret (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : retention gamma t = 1 := by
        change (1 - t) / Real.sqrt (1 - t)^2 = 1
        rw [Real.sq_sqrt (sub_nonneg.2 ht.2.le), div_self (ne_of_gt (sub_pos.2 ht.2))]
      have htime : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨hv, hv1⟩
      have hq : deriv (q3 gamma) v / 6 = -(gamma v / 4) := by
        have he := ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).mul (hg v htime)
        have hder : HasDerivAt (q3 gamma)
            (-1 * gamma v + (1 - v) * (-(1 / (2 * gamma v)))) v := by
          simpa [q3] using he
        rw [hder.deriv]
        have hsq : gamma v ^ 2 = 1 - v := Real.sq_sqrt (sub_nonneg.2 hv1.le)
        field_simp [ne_of_gt (hpos v htime)]
        linarith
      have hder := hExt 0 (by norm_num) gamma hSmooth hpos (fun t ht => (hret t ht).le)
        F hF.1 (fun k hk hk' => let ⟨b, _, hb⟩ := hF.2 k hk hk'; ⟨b, hb⟩) v htime
      rw [hq] at hder
      have hpath (f : Proposition1.Support r → ℝ) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
          pathMean P Q X G gamma 0 f t = slepianMean P Q X G f t := by
        unfold pathMean
        rw [hret t ht, hfullMask]
        simp [path, slepianMean, slepian, gamma,
          PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation.maskedSummand]
      have hfun : pathMean P Q X G gamma 0 F =ᶠ[nhds v] P0 := by
        filter_upwards [Ioo_mem_nhds hv hv1] with t ht using hpath F t ht
      apply hfun.hasDerivAt_iff.mp
      rw [hpath _ v htime] at hder
      have hcubic : PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation.cubicContract F (PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation.thirdTensor P X) =
          Proposition1.cubicContract F K3 := by
        rfl
      rw [hcubic] at hder
      have heta : (1 - v) * deriv gamma v / gamma v = -(1 / 2 : ℝ) := by
        rw [(hg v htime).deriv]
        have hsq : gamma v ^ 2 = 1 - v := Real.sq_sqrt (sub_nonneg.2 hv1.le)
        rw [← hsq]
        field_simp [ne_of_gt (hpos v htime)]
      have hrem : remainder P Q X G gamma 0 F v = R0 v := by
        unfold remainder
        simp only [hret v htime, hfullMask]
        have hkA (s : ℝ) : kernelA gamma v s = -((1 - v) * (1 - s)^2 / 4) := by
          unfold kernelA
          change gamma v ^ 2 * (1 - s)^2 *
            (((1 - v) * deriv gamma v / gamma v) - 1 +
              (1 + 2 * ((1 - v) * deriv gamma v / gamma v)) * s) / 6 = _
          rw [heta, show gamma v ^ 2 = 1 - v from Real.sq_sqrt (sub_nonneg.2 hv1.le)]
          ring
        have hkB (s : ℝ) : kernelB v s = (1 - v) * (1 - s) / 2 := rfl
        have hkC : kernelC gamma v = (1 - v) / 4 := by
          unfold kernelC
          change (1 - v) * (1 - ((1 - v) * deriv gamma v / gamma v)) / 6 = _
          rw [heta]
          ring
        simp only [hkA, hkB, hkC]
        have hDeleted (i : Fin n) (x : Ω × ΩG) :
            deletedPath X G gamma 0 v Finset.univ i x = slepian X G v x - gamma v • X i x.1 := by
          simp [deletedPath, path, slepian, gamma,
            PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation.maskedSummand]
        simp only [hDeleted]
        let H : Fin n → Ω × ΩG → Proposition1.Support r :=
          fun i x => slepian X G v x - gamma v • X i x.1
        have hHm (i : Fin n) : Measurable (H i) := by
          have hx : Measurable (X i) := hX i
          have hg' : Measurable G := hG
          have hall (j : Fin n) : Measurable (X j) := hX j
          dsimp [H, slepian]
          fun_prop
        let ka : ℝ → ℝ := fun s => -((1 - v) * (1 - s)^2 / 4)
        let kb : ℝ → ℝ := fun s => (1 - v) * (1 - s) / 2
        let kc : ℝ → ℝ := fun _ => (1 - v) / 4
        let J (i : Fin n) (s : ℝ) := ∫ x,
          Proposition1.fourthContract F ((1 : ℝ) • (H i x.1 + (s * gamma v) • x.2.1))
            x.2.1 x.2.2 (ka s) (kb s) (kc s) ∂nu i
        have hJ (i : Fin n) : Continuous (J i) :=
          hFourthMean i (H i) (hHm i) (gamma v) 1 ka kb kc
            (by dsimp [ka]; fun_prop) (by dsimp [kb]; fun_prop) (by dsimp [kc]; fun_prop)
        have hj : (∫ s in (0 : ℝ)..1, ∑ i, J i s) = ∑ i, ∫ s in (0 : ℝ)..1, J i s :=
          intervalIntegral.integral_finset_sum (fun i _ => (hJ i).intervalIntegrable 0 1)
        change _ = initialRemainder P Q X G F v
        simpa only [J, one_smul, initialRemainder, fourthIntegral] using hj
      rwa [hrem] at hder
  have hDerD (eps : ℝ) (heps : 0 ≤ eps) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
      HasDerivAt (dropoutMean P Q X G F eps)
        (-(t * dropoutMean P Q X G (cubicContract F K3) eps t /
          (3 * (1 + eps)^((3 : ℝ) / 2))) + seededRemainder P Q X G F eps t) t := by
    exact open PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation in by
      let gamma : ℝ → ℝ := fun v => 1 + v
      let c := Real.sqrt (1 + eps)
      have hcpos : 0 < c := Real.sqrt_pos.2 (by linarith)
      let f := smoother Gamma (c • a) (c * h)
      have hfs := smoother_bounded_derivatives_2b3d8d77 p r Gamma (c • a) (c * h) (mul_pos hcpos hh)
      have hgamma : ContDiff ℝ 1 gamma := by dsimp [gamma]; fun_prop
      have hpos (v : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) 1) : 0 < gamma v := by
        dsimp [gamma]
        linarith [hv.1]
      have hret (v : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) 1) : retention gamma v ≤ 1 := by
        change (1 - v) / (1 + v)^2 ≤ 1
        apply (div_le_iff₀ (pow_pos (hpos v hv) _)).2
        nlinarith [hv.1, sq_nonneg v]
      have htime : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht, ht1⟩
      have hg : HasDerivAt gamma 1 t := by
        simpa [gamma] using (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
      have hq : deriv (q3 gamma) t / 6 = -t / 3 := by
        have hder : HasDerivAt (q3 gamma) (-1 * gamma t + (1 - t) * 1) t := by
          simpa [q3] using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul hg
        rw [hder.deriv]
        dsimp [gamma]
        ring
      have hder := hExt eps heps gamma hgamma.contDiffOn hpos hret f hfs.1
        (fun k hk hk' => let ⟨b, _, hb⟩ := hfs.2 k hk hk'; ⟨b, hb⟩) t htime
      rw [hq] at hder
      let S : Proposition1.Support r →L[ℝ] Proposition1.Support r := c⁻¹ • ContinuousLinearMap.id ℝ _
      have hscale : f = F ∘ S := by
        funext x
        change smoother Gamma (c • a) (c * h) x = smoother Gamma a h (c⁻¹ • x)
        unfold smoother
        congr 1
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        have hh0 := ne_of_gt hh
        have hc0 := ne_of_gt hcpos
        simp only [map_smul, Pi.smul_apply, smul_eq_mul]
        have hsum : (∑ k : Fin r, signedNormal Gamma j k *
            (c⁻¹ * coord x k)) = c⁻¹ * ∑ k : Fin r, signedNormal Gamma j k * coord x k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by ring)
        rw [hsum]
        field_simp [hc0, hh0]
        <;> ring
      have hScaleD (k : ℕ) (hk : k ≤ 4) (x : Proposition1.Support r)
          (m : Fin k → Proposition1.Support r) :
          iteratedFDeriv ℝ k f x m = c⁻¹ ^ k * iteratedFDeriv ℝ k F (c⁻¹ • x) m := by
        rw [hscale, S.iteratedFDeriv_comp_right hF.1 x (by exact_mod_cast hk)]
        change (iteratedFDeriv ℝ k F (c⁻¹ • x)) (fun j => c⁻¹ • m j) = _
        rw [ContinuousMultilinearMap.map_smul_univ]
        simp [Finset.prod_const, smul_eq_mul]
      have hCubicScale (x : Proposition1.Support r) :
          PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation.cubicContract f
            (PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation.thirdTensor P X) x =
            c⁻¹ ^ 3 * Proposition1.cubicContract F K3 (c⁻¹ • x) := by
        change Proposition1.cubicContract f K3 x = _
        simp only [Proposition1.cubicContract, hScaleD 3 (by decide), Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ =>
          Finset.sum_congr rfl (fun l _ => by ring)))
      have hpath (g : Proposition1.Support r → ℝ) (v : ℝ) :
          pathMean P Q X G gamma eps (fun x => g (c⁻¹ • x)) v = dropoutMean P Q X G g eps v := by
        rfl
      have hPathF : pathMean P Q X G gamma eps f = dropoutMean P Q X G F eps := by
        rw [hscale]
        exact funext (hpath F)
      have hPathC : pathMean P Q X G gamma eps
          (PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation.cubicContract f
            (PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation.thirdTensor P X)) t =
          c⁻¹ ^ 3 * dropoutMean P Q X G (Proposition1.cubicContract F K3) eps t := by
        rw [← hpath, show _ = (fun x => c⁻¹ ^ 3 * Proposition1.cubicContract F K3 (c⁻¹ • x)) from funext hCubicScale]
        unfold pathMean PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation.maskAverage
        simp only [integral_const_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun b _ => by ring)
      have hc3 : c ^ 3 = (1 + eps)^((3 : ℝ) / 2) := by
        dsimp [c]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ 1 + eps)]
        congr 1
        norm_num
      have hterm : (-t / 3) * (c⁻¹ ^ 3 * dropoutMean P Q X G (Proposition1.cubicContract F K3) eps t) =
          -(t * dropoutMean P Q X G (Proposition1.cubicContract F K3) eps t /
            (3 * (1 + eps)^((3 : ℝ) / 2))) := by
        rw [← hc3]
        simp only [inv_pow]
        ring
      rw [hPathF, hPathC, hterm] at hder
      have hRem : remainder P Q X G gamma eps f t = seededRemainder P Q X G F eps t := by
        have heta : (1 - t) * deriv gamma t / gamma t = (1 - t) / (1 + t) := by
          rw [hg.deriv, mul_one]
        have hg0 : (1 : ℝ) + t ≠ 0 := by linarith
        have hkA (s : ℝ) : kernelA gamma t s =
            (1 + t) * (1 - s)^2 * ((3 - t) * s - 2 * t) / 6 := by
          unfold kernelA
          change gamma t ^ 2 * (1 - s)^2 *
            (((1 - t) * deriv gamma t / gamma t) - 1 +
              (1 + 2 * ((1 - t) * deriv gamma t / gamma t)) * s) / 6 = _
          rw [heta]
          dsimp [gamma]
          field_simp [hg0]
          <;> ring
        have hkC : kernelC gamma t = t * (1 - t) / (3 * (1 + t)) := by
          unfold kernelC
          change (1 - t) * (1 - ((1 - t) * deriv gamma t / gamma t)) / 6 = _
          rw [heta]
          field_simp [hg0]
          <;> ring
        have hFourth (x z z' : Proposition1.Support r) (ka kb kc : ℝ) :
            PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation.fourthContract
              f x z z' ka kb kc = c⁻¹ ^ 4 * Proposition1.fourthContract F (c⁻¹ • x) z z' ka kb kc := by
          change Proposition1.fourthContract f x z z' ka kb kc = _
          simp only [Proposition1.fourthContract, hScaleD 4 (by decide)]
          ring
        have hc4 : c⁻¹ ^ 4 = ((1 + eps)^2)⁻¹ := by
          have hs : c ^ 2 = 1 + eps := Real.sq_sqrt (by linarith)
          rw [inv_pow, show c ^ 4 = (c ^ 2)^2 by ring, hs]
        unfold remainder
        simp only [hkA, hkC, hFourth, hc4, integral_const_mul]
        let H (b : Finset (Fin n)) (i : Fin n) (x : Ω × ΩG) :=
          dropoutRaw X G eps t b x - (1 + t) • Proposition1.maskedSummand X b i x.1
        have hHm (b : Finset (Fin n)) (i : Fin n) : Measurable (H b i) := by
          have hg' : Measurable G := hG
          have hm (j : Fin n) : Measurable (Proposition1.maskedSummand X b j) := by
            by_cases hj : j ∈ b
            · have hm' : Proposition1.maskedSummand X b j = X j := by
                funext x; simp only [Proposition1.maskedSummand, if_pos hj]
              rw [hm']
              exact hX j
            · have hm' : Proposition1.maskedSummand X b j = (fun _ => 0) := by
                funext x; simp only [Proposition1.maskedSummand, if_neg hj]
              rw [hm']
              exact measurable_const
          dsimp [H, dropoutRaw]
          fun_prop
        let ka : ℝ → ℝ := fun s => (1 + t) * (1 - s)^2 * ((3 - t) * s - 2 * t) / 6
        let kb : ℝ → ℝ := fun s => (1 - t) * (1 - s) / 2
        let kc : ℝ → ℝ := fun _ => t * (1 - t) / (3 * (1 + t))
        let J (b : Finset (Fin n)) (i : Fin n) (s : ℝ) := ∫ x,
          Proposition1.fourthContract F (c⁻¹ • (H b i x.1 + (s * (1 + t)) • x.2.1))
            x.2.1 x.2.2 (ka s) (kb s) (kc s) ∂nu i
        have hJ (b : Finset (Fin n)) (i : Fin n) : Continuous (J b i) :=
          hFourthMean i (H b i) (hHm b i) (1 + t) c⁻¹ ka kb kc
            (by dsimp [ka]; fun_prop) (by dsimp [kb]; fun_prop) (by dsimp [kc]; fun_prop)
        let w := fun b : Finset (Fin n) => Proposition1.maskWeight t b
        let d := ((1 + eps)^2)⁻¹
        change (∫ s in (0 : ℝ)..1, ∑ i : Fin n, ∑ b : Finset (Fin n), w b * (d * J b i s)) =
          d * ∑ b : Finset (Fin n), w b * ∑ i : Fin n, ∫ s in (0 : ℝ)..1, J b i s
        simp_rw [show ∀ w a : ℝ, w * (d * a) = d * (w * a) from fun _ _ => by ring,
          ← Finset.mul_sum]
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hSwap (s : ℝ) : (∑ i : Fin n, ∑ b : Finset (Fin n), w b * J b i s) =
            ∑ b : Finset (Fin n), ∑ i : Fin n, w b * J b i s := Finset.sum_comm
        simp_rw [hSwap]
        have hCont (b : Finset (Fin n)) : Continuous (fun s => ∑ i : Fin n, w b * J b i s) := by
          fun_prop
        rw [intervalIntegral.integral_finset_sum (fun b _ => (hCont b).intervalIntegrable 0 1)]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        simp_rw [← Finset.mul_sum, intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_finset_sum (fun i _ => (hJ b i).intervalIntegrable 0 1)]
      rwa [hRem] at hder
  have hM' := fun j => (hM j).2.2
  have hM4eq (j : Fin (p + p)) :
      (∑ i : Fin n, (∫ w, (face j (X i w))^2 ∂P) •
        (fun k l => ∫ w, coord (X i w) k * coord (X i w) l ∂P : Matrix (Fin r) (Fin r) ℝ)) =
      (fun k l => ∑ i : Fin n, (∫ w, coord (X i w) k * coord (X i w) l ∂P) *
        (∫ w, (face j (X i w))^2 ∂P)) := by
    funext k l
    change ((∑ i : Fin n, (∫ w, (face j (X i w))^2 ∂P) •
      (fun k l => ∫ w, coord (X i w) k * coord (X i w) l ∂P : Matrix (Fin r) (Fin r) ℝ)) :
        Matrix (Fin r) (Fin r) ℝ) k l = _
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact mul_comm _ _
  have hL : 0 ≤ L p := by
    apply Real.log_nonneg
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have he : 1 ≤ Real.exp 1 := by
      simpa using Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num)
    nlinarith
  constructor
  · intro v hv hv1
    have hbS := hS P Q n p r hn hp hr delta hdelta Gamma hRank hUnit X hX hIndep hCentered
      G hG hGaussian hGCentered hAbs hSecond hGCov s3 s4 hs3 hs4 (fun j =>
        ⟨(hM j).1, (hM j).2.1, by
          change (s4 • (1 : Matrix (Fin r) (Fin r) ℝ) - (∑ i : Fin n,
            (∫ w, (face j (X i w))^2 ∂P) •
            (fun k l => ∫ w, coord (X i w) k * coord (X i w) l ∂P : Matrix (Fin r) (Fin r) ℝ) :
              Matrix (Fin r) (Fin r) ℝ)).PosSemidef
          rw [hM4eq j]
          exact hM' j⟩) a h hh hh2 v hv hv1
    dsimp only at hbS
    change |cubic0 v| ≤ C0 * s3 * kappa P Q (fun w => proj (∑ i, X i w))
      (fun g => proj (G g)) / h^2 ∧ |R0 v| ≤ C0 * s4 * kappa P Q
      (fun w => proj (∑ i, X i w)) (fun g => proj (G g)) / h^3 at hbS
    rw [hkapEq] at hbS
    have hle : C0 ≤ C := by dsimp [C]; linarith
    exact ⟨hDerS v hv hv1, hbS.1.trans (by gcongr), hbS.2.trans (by gcongr)⟩
  · intro eps heps Pa R4 cubic4 term t ht ht1
    refine ⟨hDerD eps heps t ht ht1, ?_⟩
    intro hepsEq hepsSmall
    have hbD := hD P Q n p r delta Gamma X G hn hp hr hdelta hRank hUnit hX hIndep hCentered
      hSecondEntry hProjEnv hG hGaussian hGCentered hGCov s3 s4 hs3 hs4 hM a h t eps
      hh ht ht1 heps hh1 hepsEq hepsSmall
    dsimp only at hbD
    change |term t| ≤ C1 * s3 * kappa P Q (fun w => proj (∑ i, X i w))
      (fun g => proj (G g)) * L p * t / (t + eps) ∧ |R4 t| ≤ C1 * s4 * kappa P Q
      (fun w => proj (∑ i, X i w)) (fun g => proj (G g)) * L p / (h * (t + eps)) at hbD
    rw [hkapEq] at hbD
    have hle : C1 ≤ C := by dsimp [C]; linarith
    have htpos : 0 < t + eps := by linarith
    exact ⟨hbD.1.trans (by gcongr), hbD.2.trans (by gcongr)⟩
  /- @proof-region region.root.4fc267cd1db6 end -/

end

end Statlib.Imported

