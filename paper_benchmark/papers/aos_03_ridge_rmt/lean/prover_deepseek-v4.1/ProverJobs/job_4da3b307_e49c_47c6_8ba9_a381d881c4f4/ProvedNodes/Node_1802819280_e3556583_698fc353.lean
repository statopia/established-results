import Lean
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Vocabulary
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Base
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.ProvedNodes.Node_1709588257_cad31acd_2b097977
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.ProvedNodes.Node_4266289115_084a2058_ef8e9516

namespace PaperProofTasks.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem finite_sample_ridge_risk_identity_e3556583 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (alphaSq : ℝ) (h_alphaSq : 0 < alphaSq)
    (SigmaMat : Matrix (Fin p) (Fin p) ℝ)
    (hSigma_psd : SigmaMat.PosSemidef)
    (X : Ω → Matrix (Fin n) (Fin p) ℝ)
    (w : Ω → Fin p → ℝ)
    (eps : Ω → Fin n → ℝ)
    (Y : Ω → Fin n → ℝ)
    (xTest : Ω → Fin p → ℝ)
    (epsTest : Ω → ℝ)
    (hX_meas : ∀ i j, Measurable (fun ω => X ω i j))
    (hw_meas : ∀ i, Measurable (fun ω => w ω i))
    (heps_meas : ∀ i, Measurable (fun ω => eps ω i))
    (hY_meas : ∀ i, Measurable (fun ω => Y ω i))
    (hxTest_meas : ∀ i, Measurable (fun ω => xTest ω i))
    (hepsTest_meas : Measurable epsTest)
    (hX_L2 : ∀ i j, MemLp (fun ω => X ω i j) 2 μ)
    (hw_L2 : ∀ i, MemLp (fun ω => w ω i) 2 μ)
    (heps_L2 : ∀ i, MemLp (fun ω => eps ω i) 2 μ)
    (hxTest_L2 : ∀ i, MemLp (fun ω => xTest ω i) 2 μ)
    (hepsTest_L2 : MemLp epsTest 2 μ)
    (hY_eq : ∀ ω, Y ω = Matrix.mulVec (X ω) (w ω) + eps ω)
    (hw_mean : ∀ i, ∫ ω, w ω i ∂μ = 0)
    (hw_cov : ∀ i j,
      ∫ ω, w ω i * w ω j ∂μ = if i = j then alphaSq / (p : ℝ) else 0)
    (heps_mean : ∀ i, ∫ ω, eps ω i ∂μ = 0)
    (heps_cov : ∀ i j,
      ∫ ω, eps ω i * eps ω j ∂μ = if i = j then (1 : ℝ) else 0)
    (hw_indep_X : IndepFun w X μ)
    (heps_indep_Xw : IndepFun eps (fun ω => (X ω, w ω)) μ)
    (hxTest_mean : ∀ i, ∫ ω, xTest ω i ∂μ = 0)
    (hxTest_cov : ∀ i j,
      ∫ ω, xTest ω i * xTest ω j ∂μ = SigmaMat i j)
    (htest_indep_train : IndepFun (fun ω => (xTest ω, epsTest ω))
      (fun ω => ((X ω, w ω), eps ω)) μ)
    (hepsTest_mean : ∫ ω, epsTest ω ∂μ = 0)
    (hepsTest_var : ∫ ω, (epsTest ω) ^ (2 : ℕ) ∂μ = 1)
    (hepsTest_indep_xTest : IndepFun epsTest xTest μ),
    ∀ lam : ℝ, 0 < lam → ∀ᵐ ω ∂μ,
      ridgeRiskAt μ X Y w xTest epsTest lam ω =
        1 + ((p : ℝ) / (n : ℝ)) *
              (((p : ℝ)⁻¹) * Matrix.trace
                (SigmaMat * (shiftedSampleCovariance (X ω) lam)⁻¹)) +
            lam * (lam * alphaSq - (p : ℝ) / (n : ℝ)) *
              (((p : ℝ)⁻¹) * Matrix.trace
                (SigmaMat * ((shiftedSampleCovariance (X ω) lam)⁻¹ *
                  (shiftedSampleCovariance (X ω) lam)⁻¹))) := by
  /- @proof-region region.target-node.session.f35ff26fcfd4d353 begin -/
  intro Ω instΩ μ instμ n p hn hp alphaSq h_alphaSq SigmaMat hSigma_psd
    X w eps Y xTest epsTest
    hX_meas hw_meas heps_meas hY_meas hxTest_meas hepsTest_meas
    hX_L2 hw_L2 heps_L2 hxTest_L2 hepsTest_L2 hY_eq
    hw_mean hw_cov heps_mean heps_cov hw_indep_X heps_indep_Xw
    hxTest_mean hxTest_cov htest_indep_train hepsTest_mean hepsTest_var hepsTest_indep_xTest
  intro lam hlam
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let F : Ω → ℝ := fun ω =>
    1 + ((p : ℝ) / (n : ℝ)) *
          (((p : ℝ)⁻¹) * Matrix.trace
            (SigmaMat * (shiftedSampleCovariance (X ω) lam)⁻¹)) +
        lam * (lam * alphaSq - (p : ℝ) / (n : ℝ)) *
          (((p : ℝ)⁻¹) * Matrix.trace
            (SigmaMat * ((shiftedSampleCovariance (X ω) lam)⁻¹ *
              (shiftedSampleCovariance (X ω) lam)⁻¹)))
  let g : Ω → ℝ := fun ω =>
    ((∑ j : Fin p, xTest ω j * w ω j) + epsTest ω -
        (∑ j : Fin p, ridgeWeight (X ω) (Y ω) lam j * xTest ω j)) ^ (2 : ℕ)
  let Z : Ω → ((Matrix (Fin n) (Fin p) ℝ) × (Fin p → ℝ)) × (Fin n → ℝ) :=
    fun ω => ((X ω, w ω), eps ω)
  let d : Ω → Fin p → ℝ := fun ω j => ridgeWeight (X ω) (Y ω) lam j - w ω j
  let Q : Ω → ℝ := fun ω => 1 + ∑ i : Fin p, ∑ j : Fin p, d ω i * SigmaMat i j * d ω j
  let R : Ω → Matrix (Fin p) (Fin p) ℝ := fun ω =>
    (X ω).transpose * X ω + (lam * (n : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ)
  let G : Ω → ℝ := fun ω =>
    1 + (lam * (n : ℝ)) ^ 2 * (alphaSq / (p : ℝ)) *
          Matrix.trace (SigmaMat * ((R ω)⁻¹ * (R ω)⁻¹)) +
        Matrix.trace (SigmaMat * ((R ω)⁻¹ * (X ω).transpose * X ω * (R ω)⁻¹))
  have hmeasX : Measurable X := by
    rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j; exact hX_meas i j
  have hmeasw : Measurable w := measurable_pi_iff.mpr hw_meas
  have hmeaseps : Measurable eps := measurable_pi_iff.mpr heps_meas
  have hmeasZ : Measurable Z :=
    Measurable.prod (Measurable.prod hmeasX hmeasw) hmeaseps
  have hleXZ : MeasurableSpace.comap X inferInstance ≤ MeasurableSpace.comap Z inferInstance := by
    have hfst : Measurable (fun q : ((Matrix (Fin n) (Fin p) ℝ) × (Fin p → ℝ)) × (Fin n → ℝ) => q.1.1) :=
      measurable_fst.comp measurable_fst
    have hXZ : X = (fun q : ((Matrix (Fin n) (Fin p) ℝ) × (Fin p → ℝ)) × (Fin n → ℝ) => q.1.1) ∘ Z := rfl
    rw [hXZ, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp hfst)
  have htower :
      condExp (MeasurableSpace.comap X inferInstance) μ g
        =ᵐ[μ] condExp (MeasurableSpace.comap X inferInstance) μ
          (condExp (MeasurableSpace.comap Z inferInstance) μ g) := by
    have hmeasZ' : MeasurableSpace.comap Z inferInstance ≤ instΩ :=
      measurable_iff_comap_le.mp hmeasZ
    have h := condExp_condExp_of_le (μ := μ) (f := g) hleXZ hmeasZ'
    exact h.symm
  have hX_sq : ∀ i j, Integrable (fun ω => (X ω i j) ^ (2 : ℕ)) μ :=
    fun i j => (memLp_two_iff_integrable_sq (hX_meas i j).aestronglyMeasurable).mp (hX_L2 i j)
  have hw_sq : ∀ i, Integrable (fun ω => (w ω i) ^ (2 : ℕ)) μ :=
    fun i => (memLp_two_iff_integrable_sq (hw_meas i).aestronglyMeasurable).mp (hw_L2 i)
  have heps_sq : ∀ i, Integrable (fun ω => (eps ω i) ^ (2 : ℕ)) μ :=
    fun i => (memLp_two_iff_integrable_sq (heps_meas i).aestronglyMeasurable).mp (heps_L2 i)
  have hxTest_sq : ∀ i, Integrable (fun ω => (xTest ω i) ^ (2 : ℕ)) μ :=
    fun i => (memLp_two_iff_integrable_sq (hxTest_meas i).aestronglyMeasurable).mp (hxTest_L2 i)
  have hepsTest_sq : Integrable (fun ω => (epsTest ω) ^ (2 : ℕ)) μ :=
    (memLp_two_iff_integrable_sq hepsTest_meas.aestronglyMeasurable).mp hepsTest_L2
  have hchildA := cond_exp_test_residual_given_training_data_084a2058
    (μ := μ) (n := n) (p := p) (hn := hn) (hp := hp) (lam := lam) (hlam := hlam)
    (X := X) (w := w) (eps := eps) (Y := Y) (xTest := xTest) (epsTest := epsTest)
    (hX_meas := hX_meas) (hw_meas := hw_meas) (heps_meas := heps_meas)
    (hY_meas := hY_meas) (hxTest_meas := hxTest_meas) (hepsTest_meas := hepsTest_meas)
    (hY_eq := hY_eq) (hX_sq := hX_sq) (hw_sq := hw_sq) (heps_sq := heps_sq)
    (hxTest_sq := hxTest_sq) (hepsTest_sq := hepsTest_sq) (Sigma := SigmaMat)
    (hxTest_mean := hxTest_mean) (hxTest_cov := hxTest_cov)
    (hepsTest_mean := hepsTest_mean) (hepsTest_var := hepsTest_var)
    (hTest_indep_eps_x := hepsTest_indep_xTest) (hTest_indep_train := htest_indep_train)
  have hstepA : condExp (MeasurableSpace.comap Z inferInstance) μ g =ᵐ[μ] Q := by
    filter_upwards [hchildA] with ω hω
    exact hω.1
  have hstepB : condExp (MeasurableSpace.comap X inferInstance) μ Q =ᵐ[μ] G := by
    have hchildB := cond_exp_quadratic_form_given_design_cad31acd
      (μ := μ) (n := n) (p := p) (hn := hn) (hp := hp)
      (lam := lam) (alphaSq := alphaSq) (hlam := hlam) (halphaSq := h_alphaSq)
      (Sigma := SigmaMat) (X := X) (w := w) (eps := eps) (Y := Y)
      (hX_meas := hmeasX) (hw_meas := hmeasw) (heps_meas := hmeaseps)
      (hY_meas := measurable_pi_iff.mpr hY_meas)
      (hY_eq := hY_eq) (hX_L2 := hX_sq) (hw_L2 := hw_sq) (heps_L2 := heps_sq)
      (hw_mean := hw_mean) (hw_cov := hw_cov)
      (heps_mean := heps_mean) (heps_cov := heps_cov)
      (hw_indep := hw_indep_X) (heps_indep := heps_indep_Xw)
    simpa only [Q, G, d, R] using hchildB
  have hstepC : G = F := by
    funext ω
    change 1 + (lam * (n : ℝ)) ^ 2 * (alphaSq / (p : ℝ)) *
            Matrix.trace (SigmaMat * ((R ω)⁻¹ * (R ω)⁻¹)) +
          Matrix.trace (SigmaMat * ((R ω)⁻¹ * (X ω).transpose * X ω * (R ω)⁻¹))
        = 1 + ((p : ℝ) / (n : ℝ)) *
            (((p : ℝ)⁻¹) * Matrix.trace (SigmaMat * (shiftedSampleCovariance (X ω) lam)⁻¹)) +
          lam * (lam * alphaSq - (p : ℝ) / (n : ℝ)) *
            (((p : ℝ)⁻¹) * Matrix.trace
              (SigmaMat * ((shiftedSampleCovariance (X ω) lam)⁻¹ *
                (shiftedSampleCovariance (X ω) lam)⁻¹)))
    set U : Matrix (Fin p) (Fin p) ℝ := shiftedSampleCovariance (X ω) lam with hU
    set T : Matrix (Fin p) (Fin p) ℝ := U⁻¹ with hT
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnR
    have hpne : (p : ℝ) ≠ 0 := ne_of_gt hpR
    have hRU : R ω = (n : ℝ) • U := by
      rw [hU]
      ext i j
      simp [R, shiftedSampleCovariance, sampleCovarianceMatrix, mul_add, mul_assoc, mul_comm,
        mul_left_comm, mul_inv_cancel₀ hnne]
    have hconj : (X ω).conjTranspose = (X ω).transpose := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    have hMpsd : ((X ω).transpose * X ω).PosSemidef := by
      rw [← hconj]
      exact Matrix.posSemidef_conjTranspose_mul_self (X ω)
    have hscale : ((n : ℝ)⁻¹ • ((X ω).transpose * X ω)).PosSemidef :=
      hMpsd.smul (a := (n : ℝ)⁻¹) (le_of_lt (by positivity))
    have hpd1 : (lam • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
      Matrix.PosDef.smul (a := lam) Matrix.PosDef.one hlam
    have hUeq : U = ((n : ℝ)⁻¹ • ((X ω).transpose * X ω)) +
        lam • (1 : Matrix (Fin p) (Fin p) ℝ) := by
      rw [hU]
      rfl
    have hUpd : U.PosDef := by
      rw [hUeq]
      exact Matrix.PosDef.posSemidef_add hscale hpd1
    have hUdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hUpd.isUnit
    have hUT : U * T = 1 := by
      rw [hT]
      exact Matrix.mul_nonsing_inv U hUdet
    have hTU : T * U = 1 := by
      rw [hT]
      exact Matrix.nonsing_inv_mul U hUdet
    have hRinv : (R ω)⁻¹ = (n : ℝ)⁻¹ • T := by
      apply Matrix.inv_eq_right_inv
      rw [hRU, Matrix.smul_mul, Matrix.mul_smul, hUT, smul_smul, mul_inv_cancel₀ hnne, one_smul]
    have hTT : ((n : ℝ)⁻¹ • T) * ((n : ℝ)⁻¹ • T) =
        ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) • (T * T) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hM : (X ω).transpose * X ω =
        (n : ℝ) • (U - lam • (1 : Matrix (Fin p) (Fin p) ℝ)) := by
      rw [hU]
      ext i j
      simp [shiftedSampleCovariance, sampleCovarianceMatrix, mul_add, mul_assoc, mul_comm,
        mul_left_comm, mul_inv_cancel₀ hnne]
    have hinner : (T * (U - lam • (1 : Matrix (Fin p) (Fin p) ℝ))) * T =
        T - lam • (T * T) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hTU, Matrix.sub_mul, Matrix.one_mul,
        Matrix.smul_mul]
    have hTMT : (n : ℝ)⁻¹ • T * (X ω).transpose * X ω * ((n : ℝ)⁻¹ • T)
        = (n : ℝ)⁻¹ • (T - lam • (T * T)) := by
      have hA1 : (n : ℝ)⁻¹ • T * (X ω).transpose * X ω
          = ((n : ℝ)⁻¹ • T) * ((X ω).transpose * X ω) := by
        rw [Matrix.mul_assoc]
      rw [hA1, hM]
      have hA2 : ((n : ℝ)⁻¹ • T) * ((n : ℝ) • (U - lam • (1 : Matrix (Fin p) (Fin p) ℝ)))
          = ((n : ℝ)⁻¹ * (n : ℝ)) • (T * (U - lam • (1 : Matrix (Fin p) (Fin p) ℝ))) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [hA2]
      have hA3 : (((n : ℝ)⁻¹ * (n : ℝ)) • (T * (U - lam • (1 : Matrix (Fin p) (Fin p) ℝ)))) *
            ((n : ℝ)⁻¹ • T)
          = (((n : ℝ)⁻¹ * (n : ℝ)) * (n : ℝ)⁻¹) •
              ((T * (U - lam • (1 : Matrix (Fin p) (Fin p) ℝ))) * T) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [hA3]
      have hleft : ((n : ℝ)⁻¹ * (n : ℝ)) * (n : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
        rw [inv_mul_cancel₀ hnne, one_mul]
      rw [hleft, hinner]
    rw [hRinv, hTT, hTMT]
    have htr1 : Matrix.trace (SigmaMat * (((n : ℝ)⁻¹ * (n : ℝ)⁻¹) • (T * T)))
        = ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * Matrix.trace (SigmaMat * (T * T)) := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have htr2 : Matrix.trace (SigmaMat * ((n : ℝ)⁻¹ • (T - lam • (T * T))))
        = (n : ℝ)⁻¹ * (Matrix.trace (SigmaMat * T) -
            lam * Matrix.trace (SigmaMat * (T * T))) := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    rw [htr1, htr2]
    field_simp
    ring
  have hcond : ridgeRiskAt μ X Y w xTest epsTest lam =
      condExp (MeasurableSpace.comap X inferInstance) μ g := rfl
  have hfinal : ridgeRiskAt μ X Y w xTest epsTest lam =ᵐ[μ] F := by
    rw [hcond]
    have h1 : condExp (MeasurableSpace.comap X inferInstance) μ
          (condExp (MeasurableSpace.comap Z inferInstance) μ g)
        =ᵐ[μ] condExp (MeasurableSpace.comap X inferInstance) μ Q :=
      condExp_congr_ae hstepA
    exact htower.trans (h1.trans (hstepB.trans (Filter.EventuallyEq.of_eq hstepC)))
  exact hfinal
  /- @proof-region region.target-node.session.f35ff26fcfd4d353 end -/

end Statlib.Imported

