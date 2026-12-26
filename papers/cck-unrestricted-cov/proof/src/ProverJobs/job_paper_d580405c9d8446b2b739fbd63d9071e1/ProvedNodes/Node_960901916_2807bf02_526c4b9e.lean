import Lean
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Vocabulary
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Base
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.ProvedNodes.Node_2316068704_2c556cdf_1c9a2396
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.ProvedNodes.Node_2839482363_b72e0a44_37efa151
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.ProvedNodes.Node_3332641923_7d0239f5_b7686e58
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.ExternalNodes.Node_d495b29104be40339950
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.ExternalNodes.Node_460860d7034b40d6b176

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
theorem seeded_moment_bounds_2807bf02 : ∃ A1 C1 : ℝ, 0 < A1 ∧ 0 < C1 ∧
      ∀ {Ω : Type*} {ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
        (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
        (n p r : ℕ) (delta : ℝ) (Gamma : Matrix (Fin p) (Fin r) ℝ)
        (X : Fin n → Ω → Support r) (G : ΩG → Support r),
        0 < n → 0 < p → 0 < r → 0 ≤ delta → Gamma.rank = r →
        let coord := EuclideanSpace.equiv (Fin r) ℝ
        (∀ j : Fin p, ‖coord.symm (Gamma j)‖ = 1) →
        let project : Support r → Fin p → ℝ := fun x => Gamma.mulVec (coord x)
        let face : Fin (p + p) → Support r → ℝ := fun j x =>
          ∑ k : Fin r, signedNormal Gamma j k * coord x k
        (∀ i : Fin n, Measurable (X i)) → iIndepFun X P →
        (∀ i : Fin n, (∫ omega, X i omega ∂P) = 0) →
        (∀ k l : Fin r,
          (∑ i : Fin n, ∫ omega, coord (X i omega) k * coord (X i omega) l ∂P) =
            (1 : Matrix (Fin r) (Fin r) ℝ) k l) →
        (∀ i : Fin n, ∀ᵐ omega ∂P, ‖project (X i omega)‖ ≤ delta) →
        Measurable G → IsGaussian (Measure.map G Q) →
        (∫ g, G g ∂Q) = 0 →
        (∀ k l : Fin r,
          covariance (fun g => coord (G g) k) (fun g => coord (G g) l) Q =
            (1 : Matrix (Fin r) (Fin r) ℝ) k l) →
        let T : Fin (p + p) → Matrix (Fin r) (Fin r) ℝ := fun j k l =>
          ∑ i : Fin n, ∫ omega,
            coord (X i omega) k * coord (X i omega) l * face j (X i omega) ∂P
        let M4 : Fin (p + p) → Matrix (Fin r) (Fin r) ℝ := fun j k l =>
          ∑ i : Fin n, ∫ omega,
            coord (X i omega) k * coord (X i omega) l * face j (X i omega) ^ 2 ∂P
        let M4ind : Fin (p + p) → Matrix (Fin r) (Fin r) ℝ := fun j k l =>
          ∑ i : Fin n,
            (∫ omega, coord (X i omega) k * coord (X i omega) l ∂P) *
            (∫ omega, face j (X i omega) ^ 2 ∂P)
        ∀ (s3 s4 : ℝ), 0 ≤ s3 → 0 ≤ s4 →
          (∀ j : Fin (p + p),
            ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin r)) (T j)‖ ≤ s3 ∧
            (s4 • (1 : Matrix (Fin r) (Fin r) ℝ) - M4 j).PosSemidef ∧
            (s4 • (1 : Matrix (Fin r) (Fin r) ℝ) - M4ind j).PosSemidef) →
          ∀ (a : Fin (p + p) → ℝ) (h t eps : ℝ),
            0 < h → 0 < t → t < 1 → 0 ≤ eps → A1 * delta ≤ h →
            eps = L p * h^2 → eps < 1 / 4 →
            let S : Ω → Support r := fun omega => ∑ i : Fin n, X i omega
            let kap := kappa P Q (fun omega => project (S omega)) (fun g => project (G g))
            let F := smoother Gamma a h
            let K3 := thirdTensor P X
            
            
            let cubic := dropoutMean P Q X G (cubicContract F K3) eps t
            let term := t * cubic / (3 * (1 + eps)^((3 : ℝ) / 2))
            let R := seededRemainder P Q X G F eps t
            |term| ≤ C1 * s3 * kap * L p * t / (t + eps) ∧
            |R| ≤ C1 * s4 * kap * L p / (h * (t + eps)) := by
  /- @proof-region region.target-node.session.5715c95ebf82014a begin -/
  obtain ⟨C0, hC0, hShell⟩ := dropout_base_shell_2c556cdf
  obtain ⟨A, C, hA, hC, hPaired⟩ :=
    PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.paper_fc010abe39464249a2995b3bed299544.{0}
      C0 hC0 4 (by norm_num)
  refine ⟨max A 2, 16 * C, lt_of_lt_of_le (by norm_num) (le_max_right A 2),
    mul_pos (by norm_num) hC, ?_⟩
  intro Ω ΩG mΩ mΩG P Q hP hQ n p r delta Gamma X G hn hp hr hd hRank
  dsimp only
  intro hu hX hind hmean hcov hbound hG hGauss hGmean hGcov s3 s4 hs3 hs4 hmom
  intro a h t eps hh ht ht1 heps hband heps_eq heps_lt
  have hLp : 1 ≤ L p := by
    have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    unfold L
    rw [Real.log_mul (Real.exp_ne_zero _) (by linarith : (p : ℝ) ≠ 0), Real.log_exp]
    have := Real.log_nonneg hpR
    linarith
  have hvar : 0 < t + eps := by linarith
  let sigma := Real.sqrt ((t + eps) / 2)
  have hsigma : 0 < sigma := Real.sqrt_pos.2 (by linarith)
  have hsigma2 : sigma ^ 2 = (t + eps) / 2 := Real.sq_sqrt (by linarith)
  have hsigma1 : sigma ≤ 1 := by nlinarith
  have htwo : 2 * delta ≤ h :=
    (mul_le_mul_of_nonneg_right (le_max_right A 2) hd).trans hband
  have hAband : A * delta ≤ h :=
    (mul_le_mul_of_nonneg_right (le_max_left A 2) hd).trans hband
  have hseed : delta * Real.sqrt (L p) ≤ sigma := by
    have hroot : (Real.sqrt (L p)) ^ 2 = L p := Real.sq_sqrt (by linarith)
    have hleft : 0 ≤ delta * Real.sqrt (L p) := mul_nonneg hd (Real.sqrt_nonneg _)
    have hprod := mul_nonneg (sub_nonneg.2 htwo) (show 0 ≤ h + 2 * delta by positivity)
    have hsq : (delta * Real.sqrt (L p)) ^ 2 ≤ sigma ^ 2 := by
      rw [mul_pow, hroot, hsigma2, heps_eq]
      have hmul := mul_le_mul_of_nonneg_left (show 4 * delta ^ 2 ≤ h ^ 2 by nlinarith) (show 0 ≤ L p by linarith)
      nlinarith [mul_nonneg (show 0 ≤ L p by linarith) (sq_nonneg delta)]
    nlinarith [mul_nonneg (sub_nonneg.2 (show 0 ≤ delta * Real.sqrt (L p) by exact hleft)) hsigma.le]
  classical
  have hInj : Function.Injective Gamma.mulVec := by
    apply (LinearMap.ker_eq_bot (f := Gamma.mulVecLin)).1
    apply Submodule.finrank_eq_zero.1
    have hdim := LinearMap.finrank_range_add_finrank_ker Gamma.mulVecLin
    change Module.finrank ℝ ↥Gamma.mulVecLin.range = r at hRank
    rw [hRank] at hdim
    simpa using hdim
  let coord := EuclideanSpace.equiv (Fin r) ℝ
  have hdelta : 0 < delta := by
    by_contra hnpos
    have h0 : delta ≤ 0 := le_of_not_gt hnpos
    have hz (i : Fin n) : ∀ᵐ w ∂P, X i w = 0 := by
      filter_upwards [hbound i] with w hw
      have hz' := norm_le_zero_iff.mp (hw.trans h0)
      apply coord.injective
      apply hInj
      simpa only [map_zero, Matrix.mulVec_zero] using hz'
    let k : Fin r := ⟨0, hr⟩
    have hzero (i : Fin n) : (∫ w, coord (X i w) k * coord (X i w) k ∂P) = 0 := by
      calc
        _ = ∫ _ : Ω, (0 : ℝ) ∂P := by
          apply integral_congr_ae
          filter_upwards [hz i] with w hw
          simp [hw]
        _ = 0 := by simp
    have hk := hcov k k
    change (∑ i : Fin n, ∫ w, coord (X i w) k * coord (X i w) k ∂P) = _ at hk
    simpa [hzero, Matrix.one_apply_eq] using hk
  have hunit : ∀ j : Fin (p + p), ‖coord.symm (signedNormal Gamma j)‖ = 1 := by
    intro j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simpa [signedNormal, coord] using hu k
    · unfold signedNormal
      rw [Fin.addCases_right, map_neg, norm_neg]
      exact hu k
  let liftX : Ω → (Fin n → Support r) := fun ω i => X i ω
  let P0 := Measure.map liftX P
  let Q0 := Measure.map G Q
  let X0 : Fin n → (Fin n → Support r) → Support r := fun i x => x i
  have hmLift : Measurable liftX := measurable_pi_iff.2 hX
  haveI : IsProbabilityMeasure P0 := by
    constructor
    rw [Measure.map_apply hmLift MeasurableSet.univ]
    simp
  haveI : IsProbabilityMeasure Q0 := by
    constructor
    rw [Measure.map_apply hG MeasurableSet.univ]
    simp
  have hmX0 : ∀ i, Measurable (X0 i) := measurable_pi_apply
  have hmapX (i : Fin n) : Measure.map (X0 i) P0 = Measure.map (X i) P :=
    Measure.map_map (hmX0 i) hmLift
  have hiX0 : iIndepFun X0 P0 := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmX0 i).aemeasurable)).2
    change Measure.map id P0 = _
    simp only [Measure.map_id, hmapX]
    exact (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable)).1 hind
  have hiP (f : (Fin n → Support r) → ℝ) (hf : Measurable f) :
      (∫ x, f x ∂P0) = ∫ ω, f (liftX ω) ∂P :=
    integral_map hmLift.aemeasurable hf.aestronglyMeasurable
  have hmXmean (i : Fin n) : (∫ x, X0 i x ∂P0) = 0 :=
    (integral_map hmLift.aemeasurable (hmX0 i).aestronglyMeasurable).trans (hmean i)
  have hmGmean : (∫ x : Support r, x ∂Q0) = 0 :=
    (integral_map hG.aemeasurable measurable_id.aestronglyMeasurable).trans hGmean
  have huSq (j : Fin p) : (∑ k : Fin r, Gamma j k ^ 2) = 1 := by
    have hj := EuclideanSpace.norm_sq_eq (coord.symm (Gamma j))
    rw [hu j] at hj
    simpa [coord, Real.norm_eq_abs, sq_abs] using hj.symm
  let project : Support r →L[ℝ] (Fin p → ℝ) :=
    Gamma.mulVecLin.toContinuousLinearMap.comp coord.toContinuousLinearMap
  have hcoord (k : Fin r) : Measurable (fun x : Support r => coord x k) :=
    (measurable_pi_apply k).comp coord.toContinuousLinearMap.measurable
  have hcov0 (k l : Fin r) :
      (∑ i : Fin n, ∫ x, coord (X0 i x) k * coord (X0 i x) l ∂P0) =
        (1 : Matrix (Fin r) (Fin r) ℝ) k l := by
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) (hcov k l)
    exact hiP (fun x => coord (X0 i x) k * coord (X0 i x) l)
      (((hcoord k).comp (hmX0 i)).mul ((hcoord l).comp (hmX0 i)))
  have hbound0 (i : Fin n) : ∀ᵐ x ∂P0, ‖project (X0 i x)‖ ≤ delta :=
    (ae_map_iff hmLift.aemeasurable
      (measurableSet_le (project.measurable.comp (hmX0 i)).norm measurable_const)).2 (hbound i)
  have hmGcov (k l : Fin r) :
      covariance (fun x : Support r => coord x k) (fun x => coord x l) Q0 =
        (1 : Matrix (Fin r) (Fin r) ℝ) k l :=
    (covariance_map (hcoord k).aestronglyMeasurable (hcoord l).aestronglyMeasurable
      hG.aemeasurable).trans (hGcov k l)
  have hmGauss : IsGaussian (Measure.map id Q0) := by
    rw [Measure.map_id]
    exact hGauss
  letI : MeasurableSpace (Finset (Fin n)) := ⊤
  let M : Measure (Finset (Fin n)) :=
    ∑ b : Finset (Fin n), ENNReal.ofReal (maskWeight t b) • Measure.dirac b
  let B := (Finset (Fin n) × (Fin n → Support r)) × Support r
  let PB : Measure B := (M.prod P0).prod Q0
  let V : B → Support r := fun x =>
    (1 + t) • (∑ i, maskedSummand X0 x.1.1 i x.1.2) + sigma • x.2
  let kap := kappa P Q (fun w => project (∑ i, X i w)) (fun g => project (G g))
  have hkapEq : kappa P0 Q0 (fun x => project (∑ i, X0 i x)) (fun g => project g) = kap := by
    have hS : Measurable (fun x => ‖project (∑ i, X0 i x)‖) :=
      (project.measurable.comp (Finset.measurable_sum Finset.univ (fun i _ => hmX0 i))).norm
    have hqI : (∫ g, ‖project g‖ ∂Q0) = ∫ g, ‖project (G g)‖ ∂Q :=
      integral_map hG.aemeasurable project.measurable.norm.aestronglyMeasurable
    have hpI : (∫ x, ‖project (∑ i, X0 i x)‖ ∂P0) = ∫ w, ‖project (∑ i, X i w)‖ ∂P :=
      hiP _ hS
    change min _ (1 + max (∫ x, ‖project (∑ i, X0 i x)‖ ∂P0) (∫ g, ‖project g‖ ∂Q0)) =
      min (Real.sqrt (L p)) (1 + max (∫ w, ‖project (∑ i, X i w)‖ ∂P) (∫ g, ‖project (G g)‖ ∂Q))
    rw [hpI, hqI]
  obtain ⟨hMP, hkap, hBshell⟩ := hShell P0 Q0 n p r delta Gamma X0 id hn hp hr hd hRank huSq
    hmX0 hiX0 hmXmean hcov0 hbound0 measurable_id hmGauss hmGmean hmGcov
    t eps ht ht1 heps (by linarith)
  letI : IsProbabilityMeasure M := hMP
  have hk1 : 1 ≤ kap := hkapEq ▸ hkap
  have hbShell (a' : Fin (p + p) → ℝ) (w : ℝ) (hw : 0 < w) :
      PB.real {x | (∀ j : Fin (p+p), ∑ k, signedNormal Gamma j k * coord (V x) k ≤ a' j + w) ∧
        ¬ (∀ j : Fin (p+p), ∑ k, signedNormal Gamma j k * coord (V x) k ≤ a' j + -w)} ≤
        C0 * kap * (w + delta) := by
    rw [← hkapEq]
    exact hBshell a' w hw
  obtain ⟨left, hleft⟩ := LinearMap.exists_leftInverse_of_injective project.toLinearMap
    ((LinearMap.ker_eq_bot (f := project.toLinearMap)).2 (hInj.comp coord.injective))
  let leftC := left.toContinuousLinearMap
  have hEucl (x : Support r) : ‖x‖ ≤ ‖leftC‖ * ‖project x‖ := by
    have hx : leftC (project x) = x :=
      congrArg (fun L' : Support r →ₗ[ℝ] Support r => L' x) hleft
    simpa only [hx] using leftC.le_opNorm (project x)
  let E := Fin n → Support r
  let W := (B × (E × E)) × Support r
  let PW : Measure W := (PB.prod (P0.prod P0)).prod Q0
  letI : IsProbabilityMeasure PB := by dsimp only [PB]; infer_instance
  letI : IsProbabilityMeasure PW := by dsimp only [PW]; infer_instance
  let b0 : W → B := fun x => x.1.1
  let q1 : W → Support r := Prod.snd
  let z0 : Fin n → W → Support r := fun i x => X0 i (b0 x).1.2
  have hb0 : Measurable b0 := measurable_fst.comp measurable_fst
  have hq1 : Measurable q1 := measurable_snd
  have hmapB : Measure.map b0 PW = PB := by
    rw [show b0 = Prod.fst ∘ Prod.fst from rfl, ← Measure.map_map measurable_fst measurable_fst]
    change Measure.map Prod.fst (Measure.map Prod.fst ((PB.prod (P0.prod P0)).prod Q0)) = PB
    rw [Measure.map_fst_prod, IsProbabilityMeasure.measure_univ, one_smul,
      Measure.map_fst_prod, IsProbabilityMeasure.measure_univ, one_smul]
  have hmapG1 : Measure.map q1 PW = Q0 := by
    change Measure.map Prod.snd ((PB.prod (P0.prod P0)).prod Q0) = Q0
    rw [Measure.map_snd_prod, IsProbabilityMeasure.measure_univ, one_smul]
  have htuple : Measure.map (fun x : W => (b0 x).1.2) PW = P0 := by
    rw [show (fun x : W => (b0 x).1.2) = (Prod.snd ∘ Prod.fst) ∘ b0 from rfl,
      ← Measure.map_map (measurable_snd.comp measurable_fst) hb0, hmapB,
      ← Measure.map_map measurable_snd measurable_fst]
    change Measure.map Prod.snd (Measure.map Prod.fst ((M.prod P0).prod Q0)) = P0
    rw [Measure.map_fst_prod, IsProbabilityMeasure.measure_univ, one_smul,
      Measure.map_snd_prod, IsProbabilityMeasure.measure_univ, one_smul]
  have hmz0 (i : Fin n) : Measurable (z0 i) :=
    (hmX0 i).comp (measurable_snd.comp (measurable_fst.comp hb0))
  have hbz0 (i : Fin n) : ∀ᵐ x ∂PW, ‖project (z0 i x)‖ ≤ delta := by
    refine ae_of_ae_map (f := fun x : W => (b0 x).1.2)
      (p := fun y => ‖project (X0 i y)‖ ≤ delta)
      (measurable_snd.comp (measurable_fst.comp hb0)).aemeasurable ?_
    rw [htuple]
    exact hbound0 i
  have hLp0 (i : Fin n) : MemLp (z0 i) 2 PW := by
    apply MemLp.of_bound (hmz0 i).aestronglyMeasurable (‖leftC‖ * delta)
    filter_upwards [hbz0 i] with x hx
    exact (hEucl _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  let refN := @PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives.signedNormal p r
  let refF := @PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives.faceNorm p r
  let refPoly := @PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives.polyhedron p r
  have hrefN : refN Gamma = signedNormal Gamma := by rfl
  have hrefPoly (a' : Fin (p+p) → ℝ) (w : ℝ) : refPoly Gamma a' w =
      {x | ∀ j : Fin (p+p), ∑ k, signedNormal Gamma j k * coord x k ≤ a' j + w} := by rfl
  have hrefF (x : Support r) : refF Gamma x = ‖project x‖ := by
    unfold refF PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives.faceNorm
    haveI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    haveI : Nonempty (Fin (p + p)) := ⟨⟨0, by omega⟩⟩
    let f : Fin (p+p) → ℝ := fun j => ∑ k, signedNormal Gamma j k * coord x k
    change ‖f‖ = ‖project x‖
    have hpos (j : Fin p) : f (Fin.castAdd p j) = project x j := by
      change (∑ k, signedNormal Gamma (Fin.castAdd p j) k * coord x k) = _
      simp only [signedNormal, Fin.addCases_left]
      rfl
    have hneg (j : Fin p) : f (Fin.natAdd p j) = -(project x j) := by
      change (∑ k, signedNormal Gamma (Fin.natAdd p j) k * coord x k) = _
      simp only [signedNormal, Fin.addCases_right, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      rfl
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonempty f).2
      intro j
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · rw [hpos]
        exact (pi_norm_le_iff_of_nonempty (project x)).1 le_rfl k
      · rw [hneg, norm_neg]
        exact (pi_norm_le_iff_of_nonempty (project x)).1 le_rfl k
    · apply (pi_norm_le_iff_of_nonempty (project x)).2
      intro j
      rw [← hpos]
      exact (pi_norm_le_iff_of_nonempty f).1 le_rfl (Fin.castAdd p j)
  let V0 : W → Support r := V ∘ b0
  have hmV : Measurable V := by
    have hb (i : Fin n) : MeasurableSet {x : B | i ∈ x.1.1} := by
      have hmask : @MeasurableSet (Finset (Fin n)) ⊤ {b | i ∈ b} := trivial
      exact hmask.preimage (measurable_fst.comp measurable_fst)
    have hmi (i : Fin n) : Measurable (fun x : B => maskedSummand X0 x.1.1 i x.1.2) := by
      exact ((hmX0 i).comp (measurable_snd.comp measurable_fst)).ite (hb i) measurable_const
    exact (measurable_const.smul (Finset.measurable_sum Finset.univ (fun i _ => hmi i))).add
      (measurable_const.smul measurable_snd)
  have hmV0 : Measurable V0 := hmV.comp hb0
  have hiq : IndepFun b0 q1 PW :=
    indepFun_prod (μ := PB.prod (P0.prod P0)) (ν := Q0) measurable_fst measurable_id
  have hmapz (i : Fin n) : Measure.map (z0 i) PW = Measure.map (X0 i) P0 := by
    calc
      _ = Measure.map (X0 i) (Measure.map (fun x : W => (b0 x).1.2) PW) :=
        (Measure.map_map (hmX0 i) (measurable_snd.comp (measurable_fst.comp hb0))).symm
      _ = _ := by rw [htuple]
  have hindz : iIndepFun z0 PW := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmz0 i).aemeasurable)).2
    change Measure.map (fun x : W => (b0 x).1.2) PW = _
    rw [htuple]
    simp only [hmapz]
    have hpi := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmX0 i).aemeasurable)).1 hiX0
    change Measure.map id P0 = _ at hpi
    rwa [Measure.map_id] at hpi
  have hmeanZ (i : Fin n) : (∫ x, z0 i x ∂PW) = 0 := by
    calc
      _ = ∫ y, X0 i y ∂Measure.map (fun x : W => (b0 x).1.2) PW :=
        (integral_map (measurable_snd.comp (measurable_fst.comp hb0)).aemeasurable
          (hmX0 i).aestronglyMeasurable).symm
      _ = 0 := by rw [htuple]; exact hmXmean i
  have hcovZ (k l : Fin r) : (∑ i : Fin n, ∫ x, coord (z0 i x) k * coord (z0 i x) l ∂PW) =
      (1 : Matrix (Fin r) (Fin r) ℝ) k l := by
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans (hcov0 k l)
    have hme : Measurable (fun x => coord (X0 i x) k * coord (X0 i x) l) :=
      ((hcoord k).comp (hmX0 i)).mul ((hcoord l).comp (hmX0 i))
    calc
      _ = ∫ x, coord (X0 i x) k * coord (X0 i x) l ∂Measure.map (fun x : W => (b0 x).1.2) PW :=
        (integral_map (measurable_snd.comp (measurable_fst.comp hb0)).aemeasurable hme.aestronglyMeasurable).symm
      _ = _ := by rw [htuple]
  have hGauss1 : IsGaussian (Measure.map q1 PW) := by
    rw [hmapG1]
    exact hGauss
  have hGmean1 : (∫ x, q1 x ∂PW) = 0 := by
    calc
      _ = ∫ x : Support r, x ∂Measure.map q1 PW :=
        (integral_map hq1.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = 0 := hmapG1.symm ▸ hmGmean
  have hGcov1 (k l : Fin r) : covariance (fun x => coord (q1 x) k) (fun x => coord (q1 x) l) PW =
      (1 : Matrix (Fin r) (Fin r) ℝ) k l := by
    calc
      _ = covariance (fun x : Support r => coord x k) (fun x : Support r => coord x l) (Measure.map q1 PW) :=
        (covariance_map (hcoord k).aestronglyMeasurable (hcoord l).aestronglyMeasurable hq1.aemeasurable).symm
      _ = _ := by rw [hmapG1]; exact hmGcov k l
  let baseField := MeasurableSpace.comap b0 (inferInstance : MeasurableSpace B)
  have hbaseField := (measurable_iff_comap_le (f := b0)).mp hb0
  have hHq : Indep baseField (MeasurableSpace.comap q1 inferInstance) PW := hiq
  have hPolyMeas (a' : Fin (p+p) → ℝ) (w : ℝ) : MeasurableSet (refPoly Gamma a' w) := by
    rw [hrefPoly]
    have heq : {x : Support r | ∀ j : Fin (p+p), ∑ k, signedNormal Gamma j k * coord x k ≤ a' j + w} =
        ⋂ j : Fin (p+p), {x | ∑ k, signedNormal Gamma j k * coord x k ≤ a' j + w} := by
      ext x
      simp
    rw [heq]
    exact MeasurableSet.iInter (fun j => measurableSet_le
      (Finset.measurable_sum Finset.univ (fun k _ => measurable_const.mul (hcoord k))) measurable_const)
  have hShellW (a' : Fin (p+p) → ℝ) (w : ℝ) (hw : 0 < w) :
      PW.real (V0 ⁻¹' (refPoly Gamma a' w \ refPoly Gamma a' (-w))) ≤ C0 * kap * (w + delta) := by
    let D := refPoly Gamma a' w \ refPoly Gamma a' (-w)
    have hD : MeasurableSet (V ⁻¹' D) := ((hPolyMeas a' w).diff (hPolyMeas a' (-w))).preimage hmV
    calc
      _ = PB.real (V ⁻¹' D) := by
        unfold Measure.real
        rw [← hmapB, Measure.map_apply hb0 hD]
        rfl
      _ ≤ _ := by simpa only [D, hrefPoly] using hbShell a' w hw
  have hmVbase : @Measurable W (Support r) baseField inferInstance V0 := by
    have hbMeas : @Measurable W B baseField inferInstance b0 :=
      measurable_iff_comap_le.mpr le_rfl
    exact hmV.comp hbMeas
  have hbRef (i : Fin n) : ∀ᵐ x ∂PW, refF Gamma (z0 i x) ≤ delta := by
    simp only [hrefF]
    exact hbz0 i
  have hApply := @hPaired W Prod.instMeasurableSpace PW (by infer_instance) n p r delta Gamma z0 hn hp hdelta hRank hunit hmz0 hindz hLp0
    hmeanZ hbRef hcovZ baseField V0 q1 kap sigma hbaseField hmVbase hk1 hShellW hq1
    hGauss1 hGmean1 hGcov1 hHq hseed hsigma1
  let c := Real.sqrt (1 + eps)
  have hc : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hc2 : c ^ 2 = 1 + eps := Real.sq_sqrt (by linarith)
  have hc1 : 1 ≤ c := by nlinarith
  have hch : 0 < c * h := mul_pos hc hh
  have hAc : A * delta ≤ c * h := by
    calc
      _ ≤ h := hAband
      _ = 1 * h := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hc1 hh.le
  letI : MeasurableSpace W := Prod.instMeasurableSpace
  let pairC : W → E × E := fun x => x.1.2
  have hmPairC : @Measurable W (E × E) Prod.instMeasurableSpace inferInstance pairC :=
    measurable_snd.comp measurable_fst
  have hmapPair : Measure.map pairC PW = P0.prod P0 := by
    change Measure.map (Prod.snd ∘ Prod.fst) PW = _
    rw [← Measure.map_map measurable_snd measurable_fst]
    change Measure.map Prod.snd (Measure.map Prod.fst ((PB.prod (P0.prod P0)).prod Q0)) = _
    rw [Measure.map_fst_prod, IsProbabilityMeasure.measure_univ, one_smul,
      Measure.map_snd_prod, IsProbabilityMeasure.measure_univ, one_smul]
  let copy (j : Fin 2) (i : Fin n) (x : W) : Support r :=
    X0 i (if j = 0 then (pairC x).1 else (pairC x).2)
  let copyAt (j : Fin 2) (i : Fin n) (z : E × E) : Support r := X0 i (if j = 0 then z.1 else z.2)
  have hmCopyAt (j : Fin 2) (i : Fin n) : Measurable (copyAt j i) := by
    by_cases hj : j = 0
    · simpa only [copyAt, if_pos hj] using (hmX0 i).comp (measurable_fst : Measurable (Prod.fst : E × E → E))
    · simpa only [copyAt, if_neg hj] using (hmX0 i).comp (measurable_snd : Measurable (Prod.snd : E × E → E))
  have hmCopy (j : Fin 2) (i : Fin n) : Measurable (copy j i) := (hmCopyAt j i).comp hmPairC
  have hmargCopy (j : Fin 2) (i : Fin n) : Measure.map (copy j i) PW = Measure.map (X i) P := by
    calc
      _ = Measure.map (copyAt j i) (Measure.map pairC PW) :=
        (Measure.map_map (hmCopyAt j i) hmPairC).symm
      _ = Measure.map (X0 i) P0 := by
        rw [hmapPair]
        by_cases hj : j = 0
        · change Measure.map (fun x : E × E => X0 i (if j = 0 then x.1 else x.2)) (P0.prod P0) = _
          simp only [if_pos hj]
          change Measure.map (X0 i ∘ Prod.fst) (P0.prod P0) = _
          rw [← Measure.map_map (hmX0 i) measurable_fst, Measure.map_fst_prod,
            IsProbabilityMeasure.measure_univ, one_smul]
        · change Measure.map (fun x : E × E => X0 i (if j = 0 then x.1 else x.2)) (P0.prod P0) = _
          simp only [if_neg hj]
          change Measure.map (X0 i ∘ Prod.snd) (P0.prod P0) = _
          rw [← Measure.map_map (hmX0 i) measurable_snd, Measure.map_snd_prod,
            IsProbabilityMeasure.measure_univ, one_smul]
      _ = _ := hmapX i
  have hbCopy (j : Fin 2) (i : Fin n) : ∀ᵐ x ∂PW, ‖project (copy j i x)‖ ≤ delta := by
    have hms := measurableSet_le project.measurable.norm (measurable_const (a := delta))
    have hae : ∀ᵐ x ∂Measure.map (X i) P, ‖project x‖ ≤ delta :=
      (ae_map_iff (hX i).aemeasurable hms).2 (hbound i)
    exact ae_of_ae_map (hmCopy j i).aemeasurable (hmargCopy j i ▸ hae)
  have hLpCopy (j : Fin 2) (i : Fin n) : MemLp (copy j i) 2 PW := by
    apply MemLp.of_bound (hmCopy j i).aestronglyMeasurable (‖leftC‖ * delta)
    filter_upwards [hbCopy j i] with x hx
    exact (hEucl _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  let refCI := @PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives.condIndepFields W Prod.instMeasurableSpace
  have hCopyIndep : IndepFun pairC b0 PW := by
    have hInner : IndepFun (Prod.snd : B × (E × E) → E × E) Prod.fst (PB.prod (P0.prod P0)) :=
      (indepFun_prod (μ := PB) (ν := P0.prod P0) measurable_id measurable_id).symm
    apply (indepFun_iff_map_prod_eq_prod_map_map hmPairC.aemeasurable hb0.aemeasurable).2
    have hmapOuter : Measure.map (Prod.fst : W → B × (E × E)) PW = PB.prod (P0.prod P0) := by
      change Measure.map Prod.fst ((PB.prod (P0.prod P0)).prod Q0) = _
      rw [Measure.map_fst_prod, IsProbabilityMeasure.measure_univ, one_smul]
    have hme : Measurable (fun x : B × (E × E) => (x.2, x.1)) :=
      measurable_snd.prodMk measurable_fst
    calc
      _ = Measure.map (fun x : B × (E × E) => (x.2, x.1)) (Measure.map (Prod.fst : W → B × (E × E)) PW) :=
        (Measure.map_map hme measurable_fst).symm
      _ = _ := by
        rw [hmapOuter, hmapPair, hmapB]
        have hi := (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable measurable_fst.aemeasurable).1 hInner
        rw [Measure.map_snd_prod, Measure.map_fst_prod, IsProbabilityMeasure.measure_univ,
          IsProbabilityMeasure.measure_univ, one_smul, one_smul] at hi
        exact hi
  have hCondCopy (f : E × E → ℝ) (hf : Measurable f) :
      PW[fun x => f (pairC x) | baseField] =ᵐ[PW] fun _ => ∫ z, f z ∂(P0.prod P0) := by
    have hm1 := (measurable_iff_comap_le (f := pairC)).mp hmPairC
    have hm2 : @Measurable W (E × E) (MeasurableSpace.comap pairC inferInstance) inferInstance pairC :=
      measurable_iff_comap_le.mpr le_rfl
    have hcond := condExp_indep_eq hm1 hbaseField (hf.comp hm2).stronglyMeasurable hCopyIndep
    have hi : (∫ x, f (pairC x) ∂PW) = ∫ z, f z ∂(P0.prod P0) := by
      calc
        _ = ∫ z, f z ∂Measure.map pairC PW := (integral_map hmPairC.aemeasurable hf.aestronglyMeasurable).symm
        _ = _ := by rw [hmapPair]
    change PW[fun x => f (pairC x) | baseField] =ᵐ[PW] (fun _ => ∫ x, f (pairC x) ∂PW) at hcond
    rwa [hi] at hcond
  let fullLeft := MeasurableSpace.comap (Prod.fst : W → B × (E × E)) inferInstance
  letI : MeasurableSpace W := Prod.instMeasurableSpace
  have hmFullLeft : Measurable (Prod.fst : W → B × (E × E)) := measurable_fst
  have hFullLeft := measurable_iff_comap_le.mp hmFullLeft
  have hFullInd : Indep fullLeft (MeasurableSpace.comap q1 inferInstance) PW :=
    indepFun_prod (μ := PB.prod (P0.prod P0)) (ν := Q0) measurable_id measurable_id
  have hSubLeft : baseField ≤ fullLeft := by
    change MeasurableSpace.comap (Prod.fst ∘ (Prod.fst : W → B × (E × E))) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp
      (measurable_fst : Measurable (Prod.fst : B × (E × E) → B)))
  have hFullCI : refCI PW baseField fullLeft (MeasurableSpace.comap q1 inferInstance) := by
    unfold refCI PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives.condIndepFields
    intro S T hS hT
    let f : W → ℝ := S.indicator (fun _ => 1)
    let g : W → ℝ := T.indicator (fun _ => 1)
    have hfg : (S ∩ T).indicator (fun _ => (1 : ℝ)) = f * g := by
      funext x
      by_cases hs : x ∈ S <;> by_cases ht' : x ∈ T <;> simp [f, g, hs, ht']
    rw [hfg]
    change PW[f * g | baseField] =ᵐ[PW] (fun x => PW[f | baseField] x * PW[g | baseField] x)
    have hmf : @Measurable W ℝ fullLeft inferInstance f := measurable_const.indicator hS
    have hmg : @Measurable W ℝ (MeasurableSpace.comap q1 inferInstance) inferInstance g :=
      measurable_const.indicator hT
    have hqle := measurable_iff_comap_le.mp hq1
    have hgi : Integrable g PW := (integrable_const (1 : ℝ)).indicator (hqle T hT)
    have hfgi : Integrable (f * g) PW := by
      rw [← hfg]
      exact (integrable_const (1 : ℝ)).indicator ((hFullLeft S hS).inter (hqle T hT))
    let m := ∫ x, g x ∂PW
    have hFullG : PW[g | fullLeft] =ᵐ[PW] fun _ => m :=
      condExp_indep_eq hqle hFullLeft hmg.stronglyMeasurable hFullInd.symm
    have hBaseG : PW[g | baseField] =ᵐ[PW] fun _ => m :=
      condExp_indep_eq hqle hbaseField hmg.stronglyMeasurable hHq.symm
    have hFullFG : PW[f * g | fullLeft] =ᵐ[PW] m • f := by
      refine (condExp_mul_of_stronglyMeasurable_left hmf.stronglyMeasurable hfgi hgi).trans ?_
      filter_upwards [hFullG] with x hx
      change f x * PW[g | fullLeft] x = m * f x
      rw [hx]
      exact mul_comm _ _
    refine (condExp_condExp_of_le (f := f * g) hSubLeft hFullLeft).symm.trans ?_
    refine (condExp_congr_ae hFullFG).trans ((condExp_smul m f baseField).trans ?_)
    filter_upwards [hBaseG] with x hx
    change m * PW[f | baseField] x = PW[f | baseField] x * PW[g | baseField] x
    rw [hx]
    exact mul_comm _ _
  let face := fun j (x : Support r) => ∑ k : Fin r, signedNormal Gamma j k * coord x k
  let refFace := @PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives.face p r
  have hFaceEq : refFace Gamma = face := rfl
  have hmFace (j : Fin (p+p)) : Measurable (face j) :=
    Finset.measurable_sum Finset.univ (fun k _ => measurable_const.mul (hcoord k))
  let CS := @PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives.condSecond W Prod.instMeasurableSpace n r
  have hPairInt (f : E × E → ℝ) (hf : Measurable f) :
      (∫ x, f (pairC x) ∂PW) = ∫ z, f z ∂(P0.prod P0) := by
    calc
      _ = ∫ z, f z ∂Measure.map pairC PW := (integral_map hmPairC.aemeasurable hf.aestronglyMeasurable).symm
      _ = _ := by rw [hmapPair]
  have hCopyInt (q : Fin 2) (i : Fin n) (f : Support r → ℝ) (hf : Measurable f) :
      (∫ x, f (copy q i x) ∂PW) = ∫ ω, f (X i ω) ∂P := by
    calc
      _ = ∫ z, f z ∂Measure.map (copy q i) PW :=
        (integral_map (hmCopy q i).aemeasurable hf.aestronglyMeasurable).symm
      _ = _ := by
        rw [hmargCopy]
        exact integral_map (hX i).aemeasurable hf.aestronglyMeasurable
  have hCopyFactor (q q' : Fin 2) (hne : q ≠ q') (i : Fin n) (f g : Support r → ℝ)
      (hf : Measurable f) (hg : Measurable g) :
      (∫ x, f (copy q i x) * g (copy q' i x) ∂PW) =
        (∫ ω, f (X i ω) ∂P) * (∫ ω, g (X i ω) ∂P) := by
    have hq : q = 0 ∨ q' = 0 := by
      omega
    have hpf : (∫ w, f (X0 i w) ∂P0) = ∫ ω, f (X i ω) ∂P := hiP _ (hf.comp (hmX0 i))
    have hpg : (∫ w, g (X0 i w) ∂P0) = ∫ ω, g (X i ω) ∂P := hiP _ (hg.comp (hmX0 i))
    calc
      _ = ∫ z, f (copyAt q i z) * g (copyAt q' i z) ∂(P0.prod P0) :=
        hPairInt _ ((hf.comp (hmCopyAt q i)).mul (hg.comp (hmCopyAt q' i)))
      _ = _ := by
        cases hq with
        | inl hq =>
          subst q
          have hb : q' ≠ 0 := Ne.symm hne
          simp only [copyAt, if_pos (show (0 : Fin 2) = 0 from rfl), if_true, if_neg hb]
          rw [integral_prod_mul (fun w => f (X0 i w)) (fun w => g (X0 i w)), hpf, hpg]
        | inr hq =>
          subst q'
          simp only [copyAt, if_pos (show (0 : Fin 2) = 0 from rfl), if_true, if_neg hne]
          calc
            _ = ∫ z : E × E, g (X0 i z.1) * f (X0 i z.2) ∂(P0.prod P0) := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall (fun _ => mul_comm _ _)
            _ = _ := by
              rw [integral_prod_mul (fun w => g (X0 i w)) (fun w => f (X0 i w)), hpf, hpg, mul_comm]
  have hCondMatrix (q : Fin 2) (w : Fin n → E × E → ℝ) (hmw : ∀ i, Measurable (w i)) :
      CS PW baseField (copy q) (fun i x => w i (pairC x)) =ᵐ[PW]
        (fun _ => fun k l : Fin r => ∑ i : Fin n,
          ∫ x, coord (copy q i x) k * coord (copy q i x) l * w i (pairC x) ∂PW) := by
    have he (k l : Fin r) (i : Fin n) :
        PW[fun x => coord (copy q i x) k * coord (copy q i x) l * w i (pairC x) | baseField] =ᵐ[PW]
          (fun _ => ∫ x, coord (copy q i x) k * coord (copy q i x) l * w i (pairC x) ∂PW) := by
      let f : E × E → ℝ := fun x => coord (copyAt q i x) k * coord (copyAt q i x) l * w i x
      have hmf : Measurable f := (((hcoord k).comp (hmCopyAt q i)).mul
        ((hcoord l).comp (hmCopyAt q i))).mul (hmw i)
      exact (hCondCopy f hmf).trans (Filter.Eventually.of_forall (fun _ => (hPairInt f hmf).symm))
    have hall := ae_all_iff.mpr (fun k : Fin r => ae_all_iff.mpr (fun l : Fin r => ae_all_iff.mpr (he k l)))
    filter_upwards [hall] with x hx
    ext k l
    unfold CS PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives.condSecond
    exact Finset.sum_congr rfl (fun i _ => hx k l i)
  have hCS1 (q : Fin 2) : CS PW baseField (copy q) (fun _ _ => 1) =ᵐ[PW]
      fun _ => (1 : Matrix (Fin r) (Fin r) ℝ) := by
    refine (hCondMatrix q (fun _ _ => 1) (fun _ => measurable_const)).trans ?_
    apply Filter.Eventually.of_forall
    intro x
    ext k l
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans (hcov k l)
    simp only [mul_one]
    exact hCopyInt q i _ ((hcoord k).mul (hcoord l))
  let T3 : Fin (p+p) → Matrix (Fin r) (Fin r) ℝ := fun j k l =>
    ∑ i : Fin n, ∫ ω, coord (X i ω) k * coord (X i ω) l * face j (X i ω) ∂P
  let T4 : Fin (p+p) → Matrix (Fin r) (Fin r) ℝ := fun j k l =>
    ∑ i : Fin n, ∫ ω, coord (X i ω) k * coord (X i ω) l * face j (X i ω) ^ 2 ∂P
  let T4' : Fin (p+p) → Matrix (Fin r) (Fin r) ℝ := fun j k l =>
    ∑ i : Fin n, (∫ ω, coord (X i ω) k * coord (X i ω) l ∂P) * (∫ ω, face j (X i ω) ^ 2 ∂P)
  have hCS3 (q : Fin 2) (j : Fin (p+p)) :
      CS PW baseField (copy q) (fun i x => face j (copy q i x)) =ᵐ[PW] fun _ => T3 j := by
    refine (hCondMatrix q (fun i x => face j (copyAt q i x)) (fun i => (hmFace j).comp (hmCopyAt q i))).trans ?_
    apply Filter.Eventually.of_forall
    intro x
    ext k l
    exact Finset.sum_congr rfl (fun i _ => hCopyInt q i _ (((hcoord k).mul (hcoord l)).mul (hmFace j)))
  have hCS4 (q q' : Fin 2) (j : Fin (p+p)) :
      CS PW baseField (copy q) (fun i x => face j (copy q' i x) ^ 2) =ᵐ[PW]
        fun _ => if q = q' then T4 j else T4' j := by
    refine (hCondMatrix q (fun i x => face j (copyAt q' i x) ^ 2)
      (fun i => ((hmFace j).comp (hmCopyAt q' i)).pow_const _)).trans ?_
    apply Filter.Eventually.of_forall
    intro x
    by_cases hq : q = q'
    · subst q'
      simp only [if_true]
      ext k l
      exact Finset.sum_congr rfl (fun i _ => hCopyInt q i _ (((hcoord k).mul (hcoord l)).mul ((hmFace j).pow_const _)))
    · simp only [if_neg hq]
      ext k l
      exact Finset.sum_congr rfl (fun i _ => hCopyFactor q q' hq i _ _ ((hcoord k).mul (hcoord l)) ((hmFace j).pow_const _))
  let maskVec : Fin n → B → Support r := fun i x => maskedSummand X0 x.1.1 i x.1.2
  have hmMask (i : Fin n) : Measurable (maskVec i) := by
    have hmask : @MeasurableSet (Finset (Fin n)) ⊤ {b | i ∈ b} := trivial
    exact ((hmX0 i).comp (measurable_snd.comp measurable_fst)).ite
      (hmask.preimage (measurable_fst.comp measurable_fst)) measurable_const
  let disp (s : ℝ) (i : Fin n) (x : W) : Support r :=
    (s * (1+t)) • copy 0 i x - (1+t) • maskVec i (b0 x)
  have hDisp (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
      ∀ᵐ x ∂PW, ‖project (disp s i x)‖ ≤ 4 * delta := by
    filter_upwards [hbCopy 0 i, hbz0 i] with x hcx hzx
    have hmask : ‖project (maskVec i (b0 x))‖ ≤ delta := by
      by_cases hi : i ∈ (b0 x).1.1
      · simpa only [maskVec, maskedSummand, if_pos hi, z0] using hzx
      · simp [maskVec, maskedSummand, hi, hd]
    have hγ : 0 ≤ 1 + t := by linarith
    have hsγ : 0 ≤ s * (1+t) := mul_nonneg hs.1 hγ
    have hm : s * (1+t) ≤ 1+t := by simpa using mul_le_mul_of_nonneg_right hs.2 hγ
    calc
      _ ≤ (s * (1+t)) * ‖project (copy 0 i x)‖ + (1+t) * ‖project (maskVec i (b0 x))‖ := by
        simpa only [disp, map_sub, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsγ, abs_of_nonneg hγ]
          using norm_sub_le ((s * (1+t)) • project (copy 0 i x)) ((1+t) • project (maskVec i (b0 x)))
      _ ≤ (s * (1+t)) * delta + (1+t) * delta :=
        add_le_add (mul_le_mul_of_nonneg_left hcx hsγ) (mul_le_mul_of_nonneg_left hmask hγ)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hm hd, mul_nonneg (sub_nonneg.mpr ht1.le) hd]
  have hFullCI_for {D : Type} [MeasurableSpace D] (d : B × (E × E) → D) (hmd : Measurable d) :
      refCI PW baseField (MeasurableSpace.comap (d ∘ Prod.fst) inferInstance)
        (MeasurableSpace.comap q1 inferInstance) := by
    unfold refCI PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives.condIndepFields at hFullCI ⊢
    intro S T hS hT
    have hle : MeasurableSpace.comap (d ∘ (Prod.fst : W → B × (E × E))) inferInstance ≤ fullLeft := by
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp hmd)
    exact hFullCI S T (hle S hS) hT
  let raw := fun x => V0 x + sigma • q1 x
  let aC := fun j : Fin (p+p) => c * a j
  let fC := smoother Gamma aC (c*h)
  have hrefSmooth : PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives.smoother Gamma aC (c*h) = fC := by
    funext x
    unfold fC smoother PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives.smoother
    first | rfl | simp [one_div, hFaceEq]
  have hrefL : PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives.L p = L p := by
    unfold L PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives.L
    first | rfl | rw [Real.log_mul (Real.exp_ne_zero _) (by positivity : (p : ℝ) ≠ 0), Real.log_exp]
  let ps := @PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives.pairedSum W Prod.instMeasurableSpace n r
  have hInput (s : ℕ) (hs : s = 1 ∨ s = 2) (q : Fin 2) (d : Fin s → Fin 2)
      (v : Fin n → B × (E × E) → Support r) (hmv : ∀ i, Measurable (v i))
      (hv : ∀ i, ∀ᵐ x ∂PW, ‖project (v i x.1)‖ ≤ 4 * delta) := by
    let u : Fin n → W → Support r := fun i x => v i x.1
    let dirs := fun i (j : Fin s) => copy (d j) i
    have hCI : refCI PW baseField
        (MeasurableSpace.comap (fun x : W => fun i => (copy q i x, fun j : Fin s => dirs i j x, u i x)) inferInstance)
        (MeasurableSpace.comap q1 inferInstance) := by
      let g : B × (E × E) → (Fin n → Support r × (Fin s → Support r) × Support r) :=
        fun x i => (copyAt q i x.2, fun j => copyAt (d j) i x.2, v i x)
      have hmg : Measurable g := measurable_pi_lambda _ (fun i =>
        ((hmCopyAt q i).comp measurable_snd).prodMk
          ((measurable_pi_lambda _ (fun j => (hmCopyAt (d j) i).comp measurable_snd)).prodMk (hmv i)))
      exact hFullCI_for g hmg
    have hMom : ∀ᵐ x ∂PW, ((1 : Matrix (Fin r) (Fin r) ℝ) - CS PW baseField (copy q) (fun _ _ => 1) x).PosSemidef ∧
        (∀ (i : Fin n) (j : Fin s), refF Gamma (dirs i j x) ≤ delta) ∧ ∀ i, refF Gamma (u i x) ≤ 4 * delta := by
      have hb := ae_all_iff.mpr (fun i : Fin n => ae_all_iff.mpr (fun j : Fin s => hbCopy (d j) i))
      filter_upwards [hCS1 q, hb, ae_all_iff.mpr hv] with x hx1 hx2 hx3
      refine ⟨?_, fun i j => ?_, fun i => ?_⟩
      · rw [hx1, sub_self]
        exact Matrix.PosSemidef.zero
      · rw [hrefF]
        exact hx2 i j
      · rw [hrefF]
        exact hx3 i
    exact hApply s hs (copy q) dirs u (fun i => ⟨hmCopy q i, hLpCopy q i⟩)
      (fun i j => hmCopy (d j) i) (fun i => (hmv i).comp hmFullLeft) hCI hMom aC (c*h) hAc
  have hThird : |ps PW fC raw (copy 0) (fun i (_ : Fin 1) => copy 0 i) (fun _ _ => 0)| ≤
      C / sigma^2 * s3 * kap * L p := by
    have hb := hInput 1 (Or.inl rfl) 0 (fun _ => 0) (fun _ _ => 0) (fun _ => measurable_const)
      (fun _ => Filter.Eventually.of_forall (fun _ => by simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hd))
    have hm := hb.2.1 rfl s3 hs3 (Filter.Eventually.of_forall (fun _ _ => rfl))
    have hmat := ae_all_iff.mpr (hCS3 0)
    specialize hm (by
      filter_upwards [hmat] with x hx j d
      change PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives.opNorm
        (CS PW baseField (copy 0) (fun i y => face j (copy 0 i y)) x) ≤ s3
      rw [hx j]
      exact (hmom j).1)
    dsimp only at hm
    rw [hrefSmooth, hrefL] at hm
    norm_num only [Nat.cast_one, sub_self, zpow_zero, Real.rpow_zero, mul_one] at hm
    exact hm
  let dispAt (s : ℝ) (i : Fin n) (x : B × (E × E)) : Support r :=
    (s * (1+t)) • copyAt 0 i x.2 - (1+t) • maskVec i x.1
  have hFourth (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (q : Fin 2) (d : Fin 2 → Fin 2) :
      |ps PW fC raw (copy q) (fun i j => copy (d j) i) (disp s)| ≤
        C / sigma^2 * s4 * (c*h)⁻¹ * kap * L p := by
    have hb := hInput 2 (Or.inr rfl) q d (dispAt s)
      (fun i => (measurable_const.smul ((hmCopyAt 0 i).comp measurable_snd)).sub
        (measurable_const.smul ((hmMask i).comp measurable_fst))) (hDisp s hs)
    have hmat := ae_all_iff.mpr (fun j : Fin (p+p) => ae_all_iff.mpr (fun l : Fin 2 => hCS4 q (d l) j))
    have hm := hb.2.2 rfl s4 hs4 (by
      filter_upwards [hmat] with x hx j l
      change (s4 • (1 : Matrix (Fin r) (Fin r) ℝ) -
        CS PW baseField (copy q) (fun i y => face j (copy (d l) i y) ^ 2) x).PosSemidef
      rw [hx j l]
      split_ifs
      · exact (hmom j).2.1
      · exact (hmom j).2.2)
    dsimp only at hm
    rw [hrefSmooth, hrefL] at hm
    have hpow : (1 - (↑(2 : ℕ) : ℤ)) = -1 := by norm_num
    simp only [hpow, zpow_neg_one] at hm
    exact hm
  let F := smoother Gamma a h
  have hmpos : 0 < p + p := by omega
  have hlogF : ContDiff ℝ 4 F ∧ (∀ q : ℕ, q ≤ 4 → ∃ D : ℝ, ∀ x, ‖iteratedFDeriv ℝ q F x‖ ≤ D) :=
    (logistic_partition_weights_b72e0a44 r (p+p) hmpos (fun j => coord.symm (signedNormal Gamma j)) hunit a h hh).2
  have hlogC : ContDiff ℝ 4 fC ∧ (∀ q : ℕ, q ≤ 4 → ∃ D : ℝ, ∀ x, ‖iteratedFDeriv ℝ q fC x‖ ≤ D) :=
    (logistic_partition_weights_b72e0a44 r (p+p) hmpos (fun j => coord.symm (signedNormal Gamma j)) hunit aC (c*h) hch).2
  let scaling : Support r →L[ℝ] Support r := c⁻¹ • ContinuousLinearMap.id ℝ (Support r)
  have hfScale : fC = F ∘ scaling := by
    funext x
    unfold fC F smoother aC
    change (1 + ∑ j, Real.exp ((face j x - c * a j) / (c*h)))⁻¹ =
      (1 + ∑ j, Real.exp ((face j (c⁻¹ • x) - a j) / h))⁻¹
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    have hface : face j (c⁻¹ • x) = c⁻¹ * face j x := by
      simp only [face, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hface]
    field_simp [hc.ne', hh.ne']
  have hDerivScale (q : ℕ) (hq : q ≤ 4) (x : Support r) (z : Fin q → Support r) :
      iteratedFDeriv ℝ q fC x z = c⁻¹ ^ q * iteratedFDeriv ℝ q F (c⁻¹ • x) z := by
    rw [hfScale, scaling.iteratedFDeriv_comp_right hlogF.1 x (by exact_mod_cast hq)]
    change iteratedFDeriv ℝ q F (c⁻¹ • x) (fun k => c⁻¹ • z k) = _
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp
  have hMaskSum (b : Finset (Fin n)) (u : E) :
      (∑ i : Fin n, maskedSummand X0 b i u) = ∑ i ∈ b, u i := by
    simp only [maskedSummand, X0]
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  obtain ⟨hwgt, hjlaw⟩ := dropout_split_gaussian_integral_7d0239f5 P Q n r X G t eps hX hG hGauss hGmean ht ht1 hvar hMP
  let J (i : Fin n) (x : W) : B × (Support r × Support r) :=
    (((b0 x).1, raw x), (copy 0 i x, copy 1 i x))
  let JS (b : Finset (Fin n)) (x : (Ω × ΩG) × (Support r × Support r)) : B × (Support r × Support r) :=
    (((b, liftX x.1.1), dropoutRaw X G eps t b x.1), x.2)
  let mu (i : Fin n) := Measure.map (X i) P
  let PS (i : Fin n) := (P.prod Q).prod ((mu i).prod (mu i))
  have hmRaw : Measurable raw := hmV0.add (measurable_const.smul hq1)
  have hmJ (i : Fin n) : Measurable (J i) :=
    ((measurable_fst.comp hb0).prodMk hmRaw).prodMk ((hmCopy 0 i).prodMk (hmCopy 1 i))
  have hmJS (b : Finset (Fin n)) : Measurable (JS b) := by
    have hmS : Measurable (fun x : Ω => ∑ i : Fin n, maskedSummand X b i x) := by
      apply Finset.measurable_sum Finset.univ
      intro i _
      change Measurable (fun x => if i ∈ b then X i x else 0)
      by_cases hi : i ∈ b
      · simpa only [if_pos hi] using hX i
      · simp only [if_neg hi]
        exact measurable_const
    have hmR : Measurable (dropoutRaw X G eps t b) :=
      (measurable_const.smul (hmS.comp measurable_fst)).add (measurable_const.smul (hG.comp measurable_snd))
    exact (((measurable_const.prodMk (hmLift.comp (measurable_fst.comp measurable_fst)))).prodMk
      (hmR.comp measurable_fst)).prodMk measurable_snd
  have hJoint (i : Fin n) : Measure.map (J i) PW =
      ∑ b : Finset (Fin n), ENNReal.ofReal (maskWeight t b) • Measure.map (JS b) (PS i) := by
    have hJ : J i = fun x => (((b0 x).1,
        (1+t) • (∑ k ∈ (b0 x).1.1, (b0 x).1.2 k) + sigma • (b0 x).2 + sigma • q1 x),
        ((pairC x).1 i, (pairC x).2 i)) := by
      funext x
      simp only [J, raw, V0, Function.comp_apply, V, hMaskSum, copy, if_true]
      rfl
    rw [hJ]
    exact hjlaw i
  have hLaw (i : Fin n) (ψ : B × (Support r × Support r) → ℝ) (hmψ : Measurable ψ)
      (hi : ∀ b, Integrable (ψ ∘ JS b) (PS i)) :
      (∫ x, ψ (J i x) ∂PW) = maskAverage t (fun b => ∫ x, ψ (JS b x) ∂PS i) := by
    calc
      _ = ∫ x, ψ x ∂Measure.map (J i) PW := (integral_map (hmJ i).aemeasurable hmψ.aestronglyMeasurable).symm
      _ = _ := by
        rw [hJoint, integral_finset_sum_measure]
        · unfold maskAverage
          apply Finset.sum_congr rfl
          intro b _
          rw [integral_smul_measure, ENNReal.toReal_ofReal (hwgt b), integral_map (hmJS b).aemeasurable hmψ.aestronglyMeasurable]
          rfl
        · intro b _
          exact ((integrable_map_measure hmψ.aestronglyMeasurable (hmJS b).aemeasurable).2 (hi b)).smul_measure ENNReal.ofReal_ne_top
  let ka (s : ℝ) := (1+t) * (1-s)^2 * ((3-t)*s - 2*t) / 6
  let kb (s : ℝ) := (1-t) * (1-s) / 2
  let kc (_ : ℝ) := t * (1-t) / (3*(1+t))
  let uB : B → Finset (Fin n) × E := Prod.fst
  let remPt (s : ℝ) (i : Fin n) (x : B × (Support r × Support r)) : Support r :=
    x.1.2 - (1+t) • maskedSummand X0 x.1.1.1 i x.1.1.2 + (s*(1+t)) • x.2.1
  let sel (j : Fin 2) (x : Support r × Support r) := if j = 0 then x.1 else x.2
  let dir4 (q : Fin 2) (d : Fin 2 → Fin 2) (x : Support r × Support r) : Fin 4 → Support r :=
    fun k => Fin.addCases (motive := fun _ => Support r) (fun _ : Fin 2 => sel q x) (fun j : Fin 2 => sel (d j) x) k
  let v4 (i : Fin n) (s : ℝ) (q : Fin 2) (d : Fin 2 → Fin 2) (x : B × (Support r × Support r)) :=
    iteratedFDeriv ℝ 4 fC (remPt s i x) (dir4 q d x.2)
  have hmPt (i : Fin n) (s : ℝ) : Measurable (remPt s i) := by
    have hMaskB : Measurable (fun x : B × (Support r × Support r) => maskVec i (x.1.1, 0)) :=
      (hmMask i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_const)
    exact ((measurable_snd.comp measurable_fst).sub (measurable_const.smul hMaskB)).add
      (measurable_const.smul (measurable_fst.comp measurable_snd))
  have hsel (j : Fin 2) : Continuous (sel j) := by
    by_cases hj : j = 0
    · simpa only [sel, if_pos hj] using (continuous_fst : Continuous (Prod.fst : Support r × Support r → Support r))
    · simpa only [sel, if_neg hj] using (continuous_snd : Continuous (Prod.snd : Support r × Support r → Support r))
  have hcDir4 (q : Fin 2) (d : Fin 2 → Fin 2) : Continuous (dir4 q d) := by
    apply continuous_pi
    intro j
    refine Fin.addCases (m := 2) (n := 2) (fun k => ?_) (fun k => ?_) j
    · simpa only [dir4, Fin.addCases_left] using hsel q
    · simpa only [dir4, Fin.addCases_right] using hsel (d k)
  have hmV4 (i : Fin n) (s : ℝ) (q : Fin 2) (d : Fin 2 → Fin 2) : Measurable (v4 i s q d) := by
    have hEval : Continuous (fun z : Support r × (Fin 4 → Support r) => iteratedFDeriv ℝ 4 fC z.1 z.2) := by
      have hD := hlogC.1.continuous_iteratedFDeriv (m := 4) (by norm_num)
      fun_prop
    have hmArg : Measurable (fun x : B × (Support r × Support r) => (remPt s i x, dir4 q d x.2)) :=
      (hmPt i s).prodMk ((hcDir4 q d).measurable.comp measurable_snd)
    change Measurable ((fun z : Support r × (Fin 4 → Support r) => iteratedFDeriv ℝ 4 fC z.1 z.2) ∘
      (fun x : B × (Support r × Support r) => (remPt s i x, dir4 q d x.2)))
    exact hEval.measurable.comp hmArg
  have hmuP (i : Fin n) : IsProbabilityMeasure (mu i) := by
    constructor
    change Measure.map (X i) P Set.univ = 1
    rw [Measure.map_apply (hX i) MeasurableSet.univ]
    simp
  let rad := ‖leftC‖ * delta
  have hrad : 0 ≤ rad := mul_nonneg (norm_nonneg _) hd
  have hmuBound (i : Fin n) : ∀ᵐ z ∂mu i, ‖z‖ ≤ rad := by
    apply (ae_map_iff (hX i).aemeasurable (measurableSet_le measurable_id.norm measurable_const)).2
    filter_upwards [hbound i] with w hw
    exact (hEucl _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  have hPSBounds (i : Fin n) : ∀ᵐ x ∂PS i, ‖x.2.1‖ ≤ rad ∧ ‖x.2.2‖ ≤ rad := by
    letI := hmuP i
    have hPair : Measure.map (Prod.snd : ((Ω × ΩG) × (Support r × Support r)) → Support r × Support r) (PS i) =
        (mu i).prod (mu i) := by
      change Measure.map Prod.snd ((P.prod Q).prod ((mu i).prod (mu i))) = _
      rw [Measure.map_snd_prod, IsProbabilityMeasure.measure_univ, one_smul]
    have hl : Measure.map (Prod.fst : Support r × Support r → Support r) ((mu i).prod (mu i)) = mu i := by
      rw [Measure.map_fst_prod, IsProbabilityMeasure.measure_univ, one_smul]
    have hr' : Measure.map (Prod.snd : Support r × Support r → Support r) ((mu i).prod (mu i)) = mu i := by
      rw [Measure.map_snd_prod, IsProbabilityMeasure.measure_univ, one_smul]
    have H := hmuBound i
    rw [← hl] at H
    have H' := hmuBound i
    rw [← hr'] at H'
    have hl' := ae_of_ae_map measurable_fst.aemeasurable H
    have hr'' := ae_of_ae_map measurable_snd.aemeasurable H'
    have hp' : ∀ᵐ z ∂(mu i).prod (mu i), ‖z.1‖ ≤ rad ∧ ‖z.2‖ ≤ rad := hl'.and hr''
    rw [← hPair] at hp'
    exact ae_of_ae_map measurable_snd.aemeasurable hp'
  obtain ⟨D4, hD4⟩ := hlogC.2 4 le_rfl
  have hv4Bound (i : Fin n) (s : ℝ) (q : Fin 2) (d : Fin 2 → Fin 2)
      (x : B × (Support r × Support r)) (hx : ‖x.2.1‖ ≤ rad ∧ ‖x.2.2‖ ≤ rad) :
      ‖v4 i s q d x‖ ≤ D4 * rad ^ 4 := by
    have hProd : (∏ j, ‖dir4 q d x.2 j‖) ≤ rad ^ 4 := by
      rw [← show (∏ _ : Fin 4, rad) = rad ^ 4 by simp]
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro j _
      have hSel (k : Fin 2) : ‖sel k x.2‖ ≤ rad := by
        by_cases hk : k = 0
        · simpa only [sel, if_pos hk] using hx.1
        · simpa only [sel, if_neg hk] using hx.2
      refine Fin.addCases (m := 2) (n := 2) (fun k => ?_) (fun k => ?_) j
      · simpa only [dir4, Fin.addCases_left] using hSel q
      · simpa only [dir4, Fin.addCases_right] using hSel (d k)
    refine (ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 4 fC (remPt s i x)) (dir4 q d x.2)).trans ?_
    exact mul_le_mul (hD4 _) hProd (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      ((norm_nonneg _).trans (hD4 (remPt s i x)))
  have hV4Int (i : Fin n) (s : ℝ) (q : Fin 2) (d : Fin 2 → Fin 2) (b : Finset (Fin n)) :
      Integrable (v4 i s q d ∘ JS b) (PS i) := by
    letI := hmuP i
    haveI : IsProbabilityMeasure (PS i) := by dsimp only [PS]; infer_instance
    apply MemLp.integrable (q := 1) le_rfl
    apply MemLp.of_bound ((hmV4 i s q d).comp (hmJS b)).aestronglyMeasurable (D4 * rad ^ 4)
    filter_upwards [hPSBounds i] with x hx
    exact hv4Bound i s q d (JS b x) hx
  have hV4Law (i : Fin n) (s : ℝ) (q : Fin 2) (d : Fin 2 → Fin 2) :=
    hLaw i (v4 i s q d) (hmV4 i s q d) (hV4Int i s q d)
  have hP4 (s : ℝ) (q : Fin 2) (d : Fin 2 → Fin 2) :
      ps PW fC raw (copy q) (fun i j => copy (d j) i) (disp s) =
      ∑ i, ∫ x, v4 i s q d (J i x) ∂PW := by
    unfold ps PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives.pairedSum
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    have hp' : raw x + disp s i x = remPt s i (J i x) := by
      change raw x + ((s * (1+t)) • copy 0 i x - (1+t) • maskVec i (b0 x)) =
        raw x - (1+t) • maskVec i (b0 x) + (s * (1+t)) • copy 0 i x
      abel
    change iteratedFDeriv ℝ 4 fC (raw x + disp s i x)
      (fun j => Fin.addCases (motive := fun _ => Support r) (fun _ : Fin 2 => copy q i x) (fun k : Fin 2 => copy (d k) i x) j) =
      iteratedFDeriv ℝ 4 fC (remPt s i (J i x)) (dir4 q d (J i x).2)
    rw [hp']
    congr 1
    have hcSel (j : Fin 2) : sel j (J i x).2 = copy j i x := by
      by_cases hj : j = 0 <;> simp [sel, J, copy, hj]
    funext j
    refine Fin.addCases (m := 2) (n := 2) (fun k => ?_) (fun k => ?_) j
    · simpa only [dir4, Fin.addCases_left] using (hcSel q).symm
    · simpa only [dir4, Fin.addCases_right] using (hcSel (d k)).symm
  let m4 (b : Finset (Fin n)) (i : Fin n) (s : ℝ) (q : Fin 2) (d : Fin 2 → Fin 2) :=
    ∫ x, v4 i s q d (JS b x) ∂PS i
  have hCont4 (b : Finset (Fin n)) (i : Fin n) (q : Fin 2) (d : Fin 2 → Fin 2) :
      Continuous (fun s => m4 b i s q d) := by
    letI := hmuP i
    haveI : IsProbabilityMeasure (PS i) := by dsimp only [PS]; infer_instance
    apply continuous_of_dominated (bound := fun _ => D4 * rad ^ 4)
    · exact fun s => (hV4Int i s q d b).aestronglyMeasurable
    · intro s
      filter_upwards [hPSBounds i] with x hx
      exact hv4Bound i s q d (JS b x) hx
    · exact integrable_const _
    · apply Filter.Eventually.of_forall
      intro x
      have hp : Continuous (fun s => remPt s i (JS b x)) := by
        unfold remPt
        fun_prop
      have hd' := hlogC.1.continuous_iteratedFDeriv (m := 4) (by norm_num)
      change Continuous (fun s => iteratedFDeriv ℝ 4 fC (remPt s i (JS b x)) (dir4 q d (JS b x).2))
      fun_prop
  let dc : Fin 2 → Fin 2 := ![1, 0]
  let sum4 (s : ℝ) := ka s * ps PW fC raw (copy 0) (fun i (_ : Fin 2) => copy 0 i) (disp s) +
    kb s * ps PW fC raw (copy 1) (fun i (_ : Fin 2) => copy 0 i) (disp s) +
    kc s * ps PW fC raw (copy 1) (fun i j => copy (dc j) i) (disp s)
  let rb (b : Finset (Fin n)) (i : Fin n) (s : ℝ) :=
    ka s * m4 b i s 0 (fun _ => 0) + kb s * m4 b i s 1 (fun _ => 0) + kc s * m4 b i s 1 dc
  have hrb (b : Finset (Fin n)) (i : Fin n) : Continuous (rb b i) := by
    have ha' : Continuous ka := by unfold ka; fun_prop
    have hb' : Continuous kb := by unfold kb; fun_prop
    have hc' : Continuous kc := continuous_const
    exact ((ha'.mul (hCont4 b i 0 _)).add (hb'.mul (hCont4 b i 1 _))).add (hc'.mul (hCont4 b i 1 dc))
  have hsum4 (s : ℝ) : sum4 s = ∑ b : Finset (Fin n), maskWeight t b * ∑ i, rb b i s := by
    have he (q : Fin 2) (d : Fin 2 → Fin 2) : ps PW fC raw (copy q) (fun i j => copy (d j) i) (disp s) =
        ∑ b : Finset (Fin n), maskWeight t b * ∑ i, m4 b i s q d := by
      rw [hP4]
      have he' (i : Fin n) : (∫ x, v4 i s q d (J i x) ∂PW) =
          ∑ b : Finset (Fin n), maskWeight t b * m4 b i s q d := hV4Law i s q d
      simp_rw [he']
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    unfold sum4 rb
    rw [he, he, he]
    simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hD4id (q : Fin 2) (d : Fin 2 → Fin 2) (v : Support r) (z : Support r × Support r) :
      iteratedFDeriv ℝ 4 fC v (dir4 q d z) = c⁻¹ ^ 4 *
        iteratedFDeriv ℝ 4 F (c⁻¹ • v) ![sel q z, sel q z, sel (d 0) z, sel (d 1) z] := by
    rw [hDerivScale 4 le_rfl]
    congr 2
    funext j
    fin_cases j <;> rfl
  have hseg (b : Finset (Fin n)) (i : Fin n) (s : ℝ) : rb b i s =
      c⁻¹ ^ 4 * ∫ x, fourthContract F (c⁻¹ • (dropoutRaw X G eps t b x.1 -
        (1+t) • maskedSummand X b i x.1.1 + (s*(1+t)) • x.2.1))
        x.2.1 x.2.2 (ka s) (kb s) (kc s) ∂PS i := by
    calc
      _ = ∫ x, ka s * v4 i s 0 (fun _ => 0) (JS b x) + kb s * v4 i s 1 (fun _ => 0) (JS b x) +
        kc s * v4 i s 1 dc (JS b x) ∂PS i := by
        have h1 := (hV4Int i s 0 (fun _ => 0) b).const_mul (ka s)
        have h2 := (hV4Int i s 1 (fun _ => 0) b).const_mul (kb s)
        have h3 := (hV4Int i s 1 dc b).const_mul (kc s)
        change _ = ∫ x, ((ka s * (v4 i s 0 (fun _ => 0) ∘ JS b) x +
          kb s * (v4 i s 1 (fun _ => 0) ∘ JS b) x) + kc s * (v4 i s 1 dc ∘ JS b) x) ∂PS i
        calc
          _ = (∫ x, (ka s * (v4 i s 0 (fun _ => 0) ∘ JS b) x + kb s * (v4 i s 1 (fun _ => 0) ∘ JS b) x) ∂PS i) +
            ∫ x, kc s * (v4 i s 1 dc ∘ JS b) x ∂PS i := by
              rw [integral_add h1 h2]
              simp only [integral_const_mul]
              rfl
          _ = _ := (integral_add (h1.add h2) h3).symm
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro x
        dsimp only [v4, Function.comp_apply]
        rw [hD4id, hD4id, hD4id]
        let y := c⁻¹ • (dropoutRaw X G eps t b x.1 - (1+t) • maskedSummand X b i x.1.1 + (s*(1+t)) • x.2.1)
        let A' := iteratedFDeriv ℝ 4 F y ![x.2.1, x.2.1, x.2.1, x.2.1]
        let B' := iteratedFDeriv ℝ 4 F y ![x.2.2, x.2.2, x.2.1, x.2.1]
        let C' := iteratedFDeriv ℝ 4 F y ![x.2.2, x.2.2, x.2.2, x.2.1]
        change ka s * (c⁻¹ ^ 4 * A') + kb s * (c⁻¹ ^ 4 * B') + kc s * (c⁻¹ ^ 4 * C') =
          c⁻¹ ^ 4 * (ka s * A' + kb s * B' + kc s * C')
        ring
  have hScale4 : c⁻¹ ^ 4 = ((1 + eps)^2)⁻¹ := by
    rw [inv_pow, show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]
  have hRemEq : seededRemainder P Q X G F eps t = ∫ s in (0 : ℝ)..1, sum4 s := by
    have hrbI (b : Finset (Fin n)) (i : Fin n) : IntervalIntegrable (rb b i) volume 0 1 :=
      (hrb b i).intervalIntegrable 0 1
    have hsumI (b : Finset (Fin n)) : IntervalIntegrable (fun s => maskWeight t b * ∑ i, rb b i s) volume 0 1 := by
      apply Continuous.intervalIntegrable
      exact continuous_const.mul (continuous_finset_sum _ (fun i _ => hrb b i))
    simp_rw [hsum4]
    rw [intervalIntegral.integral_finset_sum (fun b _ => hsumI b)]
    simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum (fun i _ => hrbI _ i)]
    unfold seededRemainder fourthIntegral maskAverage
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro i _
    have hi : (∫ s in (0 : ℝ)..1, rb b i s) = c⁻¹ ^ 4 *
        ∫ s in (0 : ℝ)..1, ∫ x, fourthContract F (c⁻¹ • (dropoutRaw X G eps t b x.1 -
          (1+t) • maskedSummand X b i x.1.1 + (s*(1+t)) • x.2.1))
          x.2.1 x.2.2 (ka s) (kb s) (kc s) ∂PS i := by
      simp_rw [hseg]
      rw [intervalIntegral.integral_const_mul]
    rw [hi, hScale4]
    change _ = _
    ring
  have hRemBound : |seededRemainder P Q X G F eps t| ≤ 16 * C * s4 * kap * L p / (h * (t + eps)) := by
    let K := C / sigma^2 * s4 * (c*h)⁻¹ * kap * L p
    have hK : 0 ≤ K := by unfold K; positivity
    have hKle : K ≤ 2 * C * s4 * kap * L p / (h * (t + eps)) := by
      have hcInv : (c*h)⁻¹ ≤ h⁻¹ := inv_le_inv₀ hch hh |>.2 (by nlinarith [mul_nonneg (sub_nonneg.mpr hc1) hh.le])
      unfold K
      calc
        _ ≤ C / sigma^2 * s4 * h⁻¹ * kap * L p := by gcongr
        _ = _ := by rw [hsigma2]; field_simp [hvar.ne', hh.ne'] <;> ring
    have hKern (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : |ka s| ≤ 2 ∧ |kb s| ≤ 2 ∧ |kc s| ≤ 2 := by
      obtain ⟨hs0, hs1⟩ := hs
      have h1 : 0 ≤ 1 - s := by linarith
      have h2 : (1-s)^2 ≤ 1 := by nlinarith [mul_nonneg hs0 h1]
      have h3 : 0 ≤ (3-t)*s := mul_nonneg (by linarith) hs0
      have h4 : (3-t)*s ≤ 3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (show 0 ≤ 3-t by linarith)]
      have h5 : |(3-t)*s - 2*t| ≤ 5 := abs_le.2 ⟨by linarith, by linarith⟩
      have hγ : 0 ≤ 1 + t := by positivity
      refine ⟨?_, ?_, ?_⟩
      · unfold ka
        rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hγ, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
        have hh' : (1+t) * (1-s)^2 ≤ 2 := by
          exact (mul_le_mul_of_nonneg_left h2 hγ).trans (by linarith)
        have := mul_le_mul hh' h5 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
        linarith
      · unfold kb
        rw [abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr ht1.le) h1) (by norm_num))]
        nlinarith [mul_nonneg (sub_nonneg.mpr ht1.le) hs0]
      · unfold kc
        rw [abs_of_nonneg (div_nonneg (mul_nonneg ht.le (sub_nonneg.mpr ht1.le)) (by positivity))]
        apply (div_le_iff₀ (by positivity)).2
        nlinarith [sq_nonneg t]
    have hPoint (s : ℝ) (hs : s ∈ Set.uIoc (0 : ℝ) 1) : ‖sum4 s‖ ≤ 6 * K := by
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by
        change s ∈ Set.Ioc (min (0:ℝ) 1) (max (0:ℝ) 1) at hs
        norm_num at hs
        exact ⟨hs.1.le, hs.2⟩
      obtain ⟨ha', hb', hc'⟩ := hKern s hs'
      have h1 := hFourth s hs' 0 (fun _ => 0)
      have h2 := hFourth s hs' 1 (fun _ => 0)
      have h3 := hFourth s hs' 1 dc
      change _ ≤ K at h1 h2 h3
      unfold sum4
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans ?_
      simp only [abs_mul]
      have hma := mul_le_mul ha' h1 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      have hmb := mul_le_mul hb' h2 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      have hmc := mul_le_mul hc' h3 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      linarith
    rw [hRemEq]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hPoint
    rw [Real.norm_eq_abs] at hi
    norm_num at hi
    refine hi.trans ((mul_le_mul_of_nonneg_left hKle (by norm_num : (0:ℝ) ≤ 6)).trans ?_)
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (mul_nonneg hh.le hvar.le)
    calc
      _ = 12 * (C * s4 * kap * L p) := by ring
      _ ≤ 16 * (C * s4 * kap * L p) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  let e := EuclideanSpace.basisFun (Fin r) ℝ
  have hBasis (z : Support r) : (∑ k : Fin r, coord z k • e k) = z := by
    simpa only [e, EuclideanSpace.basisFun_repr] using e.sum_repr z
  have hSlot (D : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Support r) ℝ)
      (v : Fin 3 → Support r) (j : Fin 3) (z : Support r) :
      D (Function.update v j z) = ∑ k : Fin r, coord z k * D (Function.update v j (e k)) := by
    conv_lhs => rw [← hBasis z]
    have H := D.toMultilinearMap.map_update_sum Finset.univ j (fun k : Fin r => coord z k • e k) v
    change D (Function.update v j (∑ k : Fin r, coord z k • e k)) =
      ∑ k : Fin r, D (Function.update v j (coord z k • e k)) at H
    rw [H]
    simp only [ContinuousMultilinearMap.map_update_smul, smul_eq_mul]
  have hExpand (D : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Support r) ℝ) (x y z : Support r) :
      D ![x,y,z] = ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
        D ![e j,e k,e l] * (coord x j * coord y k * coord z l) := by
    have h0 (v : Support r) : Function.update ![x,y,z] 0 v = ![v,y,z] := by
      funext j; fin_cases j <;> simp [Function.update]
    have h1 (u v : Support r) : Function.update ![u,y,z] 1 v = ![u,v,z] := by
      funext j; fin_cases j <;> simp [Function.update]
    have h2 (u v w : Support r) : Function.update ![u,v,z] 2 w = ![u,v,w] := by
      funext j; fin_cases j <;> simp [Function.update]
    have he0 := hSlot D ![x,y,z] 0 x
    simp only [h0] at he0
    rw [he0]
    have he1 (u : Support r) := hSlot D ![u,y,z] 1 y
    have he2 (u v : Support r) := hSlot D ![u,v,z] 2 z
    simp only [h1] at he1
    simp only [h2] at he2
    simp_rw [he1, he2, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    ring
  let K3 := thirdTensor P X
  let cf (j k l : Fin r) (x : Support r) := iteratedFDeriv ℝ 3 fC x ![e j,e k,e l]
  let mf (j k l : Fin r) (z : Support r) := coord z j * coord z k * coord z l
  have hmcf (j k l : Fin r) : Measurable (cf j k l) := by
    have hc' := hlogC.1.continuous_iteratedFDeriv (m := 3) (by norm_num)
    have H : Continuous (fun x => iteratedFDeriv ℝ 3 fC x ![e j,e k,e l]) := by fun_prop
    exact H.measurable
  have hmmf (j k l : Fin r) : Measurable (mf j k l) := ((hcoord j).mul (hcoord k)).mul (hcoord l)
  obtain ⟨D3, hD3⟩ := hlogC.2 3 (by norm_num)
  have hcfB (j k l : Fin r) (x : Support r) : ‖cf j k l x‖ ≤ D3 * ∏ d : Fin 3, ‖(![e j,e k,e l] : Fin 3 → Support r) d‖ := by
    exact ((iteratedFDeriv ℝ 3 fC x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hD3 x) (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))
  have hmfB (j k l : Fin r) (z : Support r) (hz : ‖z‖ ≤ rad) : ‖mf j k l z‖ ≤ rad ^ 3 := by
    have hk (i : Fin r) : ‖coord z i‖ ≤ rad := (PiLp.norm_apply_le z i).trans hz
    unfold mf
    rw [norm_mul, norm_mul, pow_succ, pow_two]
    exact mul_le_mul (mul_le_mul (hk j) (hk k) (norm_nonneg _) hrad) (hk l) (norm_nonneg _) (mul_nonneg hrad hrad)
  let f3 (i : Fin n) (b : Finset (Fin n)) (x : (Ω × ΩG) × (Support r × Support r)) :=
    iteratedFDeriv ℝ 3 fC (dropoutRaw X G eps t b x.1) ![x.2.1,x.2.1,x.2.1]
  have hCubicCoef (i : Fin n) (b : Finset (Fin n)) :
      (∫ x, f3 i b x ∂PS i) = ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
        (∫ x, cf j k l (dropoutRaw X G eps t b x) ∂(P.prod Q)) * ∫ w, mf j k l (X i w) ∂P := by
    letI := hmuP i
    haveI : IsProbabilityMeasure (PS i) := by dsimp only [PS]; infer_instance
    let fun3 (j k l : Fin r) (x : (Ω × ΩG) × (Support r × Support r)) :=
      cf j k l (dropoutRaw X G eps t b x.1) * mf j k l x.2.1
    have hme : Measurable (fun x : (Ω × ΩG) × (Support r × Support r) => dropoutRaw X G eps t b x.1) :=
      measurable_snd.comp (measurable_fst.comp (hmJS b))
    have hi (j k l : Fin r) : Integrable (fun3 j k l) (PS i) := by
      apply MemLp.integrable (q := 1) le_rfl
      apply MemLp.of_bound (((hmcf j k l).comp hme).mul ((hmmf j k l).comp (measurable_fst.comp measurable_snd))).aestronglyMeasurable
        ((D3 * ∏ d : Fin 3, ‖(![e j,e k,e l] : Fin 3 → Support r) d‖) * rad ^ 3)
      filter_upwards [hPSBounds i] with x hx
      change ‖cf j k l (dropoutRaw X G eps t b x.1) * mf j k l x.2.1‖ ≤ _
      rw [norm_mul]
      have H := hcfB j k l (dropoutRaw X G eps t b x.1)
      exact mul_le_mul H (hmfB j k l _ hx.1) (norm_nonneg _) ((norm_nonneg _).trans H)
    have hp (j k l : Fin r) : (∫ x, fun3 j k l x ∂PS i) =
        (∫ x, cf j k l (dropoutRaw X G eps t b x) ∂(P.prod Q)) * ∫ w, mf j k l (X i w) ∂P := by
      have hmp : Measure.map (Prod.fst : Support r × Support r → Support r) ((mu i).prod (mu i)) = mu i := by
        rw [Measure.map_fst_prod, IsProbabilityMeasure.measure_univ, one_smul]
      have hm' : (∫ z : Support r × Support r, mf j k l z.1 ∂(mu i).prod (mu i)) = ∫ w, mf j k l (X i w) ∂P := by
        calc
          _ = ∫ z, mf j k l z ∂Measure.map (Prod.fst : Support r × Support r → Support r) ((mu i).prod (mu i)) :=
            (integral_map measurable_fst.aemeasurable (hmmf j k l).aestronglyMeasurable).symm
          _ = _ := by rw [hmp]; exact integral_map (hX i).aemeasurable (hmmf j k l).aestronglyMeasurable
      change (∫ x, fun3 j k l x ∂(P.prod Q).prod ((mu i).prod (mu i))) = _
      calc
        _ = (∫ y, cf j k l (dropoutRaw X G eps t b y) ∂P.prod Q) *
            ∫ z : Support r × Support r, mf j k l z.1 ∂(mu i).prod (mu i) :=
          integral_prod_mul (fun y => cf j k l (dropoutRaw X G eps t b y))
            (fun z : Support r × Support r => mf j k l z.1)
        _ = _ := by rw [hm']
    calc
      _ = ∫ x, ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r, fun3 j k l x ∂PS i := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro x
        exact hExpand _ _ _ _
      _ = _ := by
        rw [integral_finset_sum Finset.univ (fun j _ => integrable_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => hi j k l)))]
        apply Finset.sum_congr rfl; intro j _
        rw [integral_finset_sum Finset.univ (fun k _ => integrable_finset_sum _ (fun l _ => hi j k l))]
        apply Finset.sum_congr rfl; intro k _
        rw [integral_finset_sum Finset.univ (fun l _ => hi j k l)]
        exact Finset.sum_congr rfl (fun l _ => hp j k l)
  have hPCubic : ps PW fC raw (copy 0) (fun i (_ : Fin 1) => copy 0 i) (fun _ _ => 0) =
      ∑ i, maskAverage t (fun b => ∫ x, f3 i b x ∂PS i) := by
    unfold ps PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.PairedDerivatives.pairedSum
    apply Finset.sum_congr rfl; intro i _
    let ψ : B × (Support r × Support r) → ℝ := fun x => iteratedFDeriv ℝ 3 fC x.1.2 ![x.2.1,x.2.1,x.2.1]
    have hψ : Measurable ψ := by
      have hc' := hlogC.1.continuous_iteratedFDeriv (m := 3) (by norm_num)
      let v : Support r → Fin 3 → Support r := fun z _ => z
      have hv : Continuous v := continuous_pi (fun _ => continuous_id)
      have H : Continuous (fun x : Support r × Support r => iteratedFDeriv ℝ 3 fC x.1 (v x.2)) := by fun_prop
      have hmArg : Measurable (fun x : B × (Support r × Support r) => (x.1.2, x.2.1)) :=
        (measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
      have hEq : ψ = (fun x : Support r × Support r => iteratedFDeriv ℝ 3 fC x.1 (v x.2)) ∘
          (fun x : B × (Support r × Support r) => (x.1.2, x.2.1)) := by
        funext x
        change iteratedFDeriv ℝ 3 fC x.1.2 ![x.2.1,x.2.1,x.2.1] = iteratedFDeriv ℝ 3 fC x.1.2 (v x.2.1)
        congr 1
        funext j
        fin_cases j <;> rfl
      rw [hEq]
      exact H.measurable.comp hmArg
    have hi (b : Finset (Fin n)) : Integrable (ψ ∘ JS b) (PS i) := by
      letI := hmuP i
      haveI : IsProbabilityMeasure (PS i) := by dsimp only [PS]; infer_instance
      apply MemLp.integrable (q := 1) le_rfl
      apply MemLp.of_bound (hψ.comp (hmJS b)).aestronglyMeasurable (D3 * rad^3)
      filter_upwards [hPSBounds i] with x hx
      have H := (iteratedFDeriv ℝ 3 fC (dropoutRaw X G eps t b x.1)).le_opNorm ![x.2.1,x.2.1,x.2.1]
      have hp : (∏ j : Fin 3, ‖(![x.2.1,x.2.1,x.2.1] : Fin 3 → Support r) j‖) ≤ rad^3 := by
        rw [← show (∏ _ : Fin 3, rad) = rad^3 by simp]
        apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        intro j _; fin_cases j <;> exact hx.1
      have HD := hD3 (dropoutRaw X G eps t b x.1)
      exact H.trans (mul_le_mul HD hp (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) ((norm_nonneg _).trans HD))
    refine Eq.trans ?_ (hLaw i ψ hψ hi)
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    dsimp only [ψ, J]
    rw [add_zero]
    congr 1
    funext j
    fin_cases j <;> rfl
  have hPCubic' : ps PW fC raw (copy 0) (fun i (_ : Fin 1) => copy 0 i) (fun _ _ => 0) =
      maskAverage t (fun b => ∫ x, cubicContract fC K3 (dropoutRaw X G eps t b x) ∂(P.prod Q)) := by
    let A3 (b : Finset (Fin n)) (j k l : Fin r) := ∫ x, cf j k l (dropoutRaw X G eps t b x) ∂(P.prod Q)
    let M3 (i : Fin n) (j k l : Fin r) := ∫ w, mf j k l (X i w) ∂P
    have hCoef (i : Fin n) (b : Finset (Fin n)) : (∫ x, f3 i b x ∂PS i) =
        ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r, A3 b j k l * M3 i j k l := hCubicCoef i b
    have hIntCoef (b : Finset (Fin n)) (j k l : Fin r) :
        Integrable (fun x => cf j k l (dropoutRaw X G eps t b x) * K3 j k l) (P.prod Q) := by
      have hmR : Measurable (dropoutRaw X G eps t b) := by
        have hm' : Measurable (fun x : Ω × ΩG => JS b (x, (0, 0))) :=
          (hmJS b).comp (measurable_id.prodMk measurable_const)
        exact measurable_snd.comp (measurable_fst.comp hm')
      have hm' := ((hmcf j k l).comp hmR).mul (measurable_const (a := K3 j k l))
      apply MemLp.integrable (q := 1) le_rfl
      apply MemLp.of_bound hm'.aestronglyMeasurable ((D3 * ∏ d : Fin 3, ‖(![e j,e k,e l] : Fin 3 → Support r) d‖) * ‖K3 j k l‖)
      apply Filter.Eventually.of_forall
      intro x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hcfB j k l _) (norm_nonneg _)
    have hInt (b : Finset (Fin n)) : (∫ x, cubicContract fC K3 (dropoutRaw X G eps t b x) ∂(P.prod Q)) =
        ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r, A3 b j k l * K3 j k l := by
      change (∫ x, ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r, cf j k l (dropoutRaw X G eps t b x) * K3 j k l ∂P.prod Q) = _
      rw [integral_finset_sum Finset.univ (fun j _ => integrable_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => hIntCoef b j k l)))]
      apply Finset.sum_congr rfl; intro j _
      rw [integral_finset_sum Finset.univ (fun k _ => integrable_finset_sum _ (fun l _ => hIntCoef b j k l))]
      apply Finset.sum_congr rfl; intro k _
      rw [integral_finset_sum Finset.univ (fun l _ => hIntCoef b j k l)]
      apply Finset.sum_congr rfl; intro l _
      exact integral_mul_const _ _
    rw [hPCubic]
    simp_rw [maskAverage, hCoef, hInt]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    change _ = A3 b j k l * ∑ i, M3 i j k l
    rw [Finset.mul_sum]
  have hPCubicScale : c⁻¹ ^ 3 * dropoutMean P Q X G (cubicContract F K3) eps t =
      ps PW fC raw (copy 0) (fun i (_ : Fin 1) => copy 0 i) (fun _ _ => 0) := by
    rw [hPCubic']
    unfold dropoutMean maskAverage
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_left_comm, ← integral_const_mul]
    congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    unfold cubicContract
    simp only [hDerivScale 3 (by norm_num), Finset.mul_sum, mul_assoc]
    rfl
  have hc3 : (1 + eps) ^ ((3 : ℝ) / 2) = c ^ 3 := by
    rw [show (3 : ℝ) / 2 = (1 / 2) * ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_mul (by positivity), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  constructor
  · change |t * dropoutMean P Q X G (cubicContract F K3) eps t / (3 * (1+eps)^((3:ℝ)/2))| ≤ _
    rw [hc3]
    rw [show t * dropoutMean P Q X G (cubicContract F K3) eps t / (3*c^3) =
      t / 3 * (c⁻¹ ^ 3 * dropoutMean P Q X G (cubicContract F K3) eps t) by
        rw [inv_pow]; field_simp [hc.ne'] <;> ring, hPCubicScale, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hThird (by positivity)).trans ?_
    rw [hsigma2]
    have hne : 0 ≤ C * s3 * kap * L p * t := by positivity
    calc
      _ = (2/3 : ℝ) * (C * s3 * kap * L p * t) / (t + eps) := by field_simp [hvar.ne'] <;> ring
      _ ≤ 16 * (C * s3 * kap * L p * t) / (t + eps) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hne) hvar.le
      _ = (16 * C * s3 * kap * L p * t) / (t + eps) := by ring
  · exact hRemBound
  /- @proof-region region.target-node.session.5715c95ebf82014a end -/

end

end Statlib.Imported

