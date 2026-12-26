import Lean
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Vocabulary
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.ProvedNodes
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Base

namespace PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem Theorem_2_1
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ → ℕ) (gamma alphaSq C : ℝ)
    (hnpos : ∀ k : ℕ, 0 < n k) (hn : Tendsto n atTop atTop)
    (hppos : ∀ k : ℕ, 0 < p k) (hp : Tendsto p atTop atTop)
    (hgamma : 0 < gamma) (halphaSq : 0 < alphaSq) (hC : 0 < C)
    (haspect : Tendsto (fun k : ℕ => (p k : ℝ) / (n k : ℝ)) atTop (𝓝 gamma))
    (Sigma : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ)
    (hSigma : ∀ k : ℕ, (Sigma (p k)).PosSemidef)
    (hSigmaBound : ∀ (k : ℕ) (j : Fin (p k)), (hSigma k).isHermitian.eigenvalues j ≤ C)
    (H : ProbabilityMeasure ℝ) (hHsupport : (H : Measure ℝ) (Set.Iio 0) = 0)
    (hPSD : ridgeWeakConverges (fun k : ℕ => ridgeSpectralMeasure (hSigma k).isHermitian) H)
    (Z X : (r d : ℕ) → Ω → Matrix (Fin r) (Fin d) ℝ)
    (hZmeas : ∀ k : ℕ, Measurable (Z (n k) (p k))) (hXmeas : ∀ k : ℕ, Measurable (X (n k) (p k)))
    (hDesign : ∀ k : ℕ, ∀ᵐ ω ∂μ, X (n k) (p k) ω = Z (n k) (p k) ω * (hSigma k).sqrt)
    (hZind : ∀ k : ℕ, iIndepFun
      (fun (a : Fin (n k) × Fin (p k)) (ω : Ω) => Z (n k) (p k) ω a.1 a.2) μ)
    (hZident : ∀ (k : ℕ) (a b : Fin (n k) × Fin (p k)),
      IdentDistrib (fun ω => Z (n k) (p k) ω a.1 a.2) (fun ω => Z (n k) (p k) ω b.1 b.2) μ μ)
    (hZmoms : ∀ (k : ℕ) (i : Fin (n k)) (j : Fin (p k)),
      (∫ ω, Z (n k) (p k) ω i j ∂μ) = 0 ∧ variance (fun ω => Z (n k) (p k) ω i j) μ = 1)
    (hZtwelfth : ∀ (k : ℕ) (i : Fin (n k)) (j : Fin (p k)),
      Integrable (fun ω => Z (n k) (p k) ω i j ^ (12 : ℕ)) μ ∧
        (∫ ω, Z (n k) (p k) ω i j ^ (12 : ℕ) ∂μ) < C)
    (w x : (r d : ℕ) → Ω → Fin d → ℝ)
    (hwmeas : ∀ k : ℕ, Measurable (w (n k) (p k))) (hxmeas : ∀ k : ℕ, Measurable (x (n k) (p k)))
    (hWeightIndependent : ∀ k : ℕ, IndepFun (w (n k) (p k)) (X (n k) (p k)) μ)
    (hWeightMean : ∀ (k : ℕ) (j : Fin (p k)), (∫ ω, w (n k) (p k) ω j ∂μ) = 0)
    (hWeightCov : ∀ (k : ℕ) (i j : Fin (p k)),
      Integrable (fun ω => w (n k) (p k) ω i * w (n k) (p k) ω j) μ ∧
        (∫ ω, w (n k) (p k) ω i * w (n k) (p k) ω j ∂μ) = (if i = j then alphaSq / (p k : ℝ) else 0))
    (hSignal : ∀ k : ℕ, (∫ ω, ∑ j : Fin (p k), w (n k) (p k) ω j ^ (2 : ℕ) ∂μ) = alphaSq)
    (eps : (r : ℕ) → ℕ → Ω → Option (Fin r) → ℝ)
    (hEpsmeas : ∀ k : ℕ, Measurable (eps (n k) (p k)))
    (hEpsind : ∀ k : ℕ, iIndepFun (fun (i : Option (Fin (n k))) (ω : Ω) => eps (n k) (p k) ω i) μ)
    (hEpsother : ∀ k : ℕ, IndepFun (eps (n k) (p k)) (fun ω => (Z (n k) (p k) ω, X (n k) (p k) ω, w (n k) (p k) ω, x (n k) (p k) ω)) μ)
    (hEpsmoms : ∀ (k : ℕ) (i : Option (Fin (n k))),
      Integrable (fun ω => eps (n k) (p k) ω i ^ (2 : ℕ)) μ ∧
        (∫ ω, eps (n k) (p k) ω i ∂μ) = 0 ∧ variance (fun ω => eps (n k) (p k) ω i) μ = 1)
    (hTestIndependent : ∀ k : ℕ, IndepFun (x (n k) (p k)) (fun ω => (X (n k) (p k) ω, w (n k) (p k) ω)) μ)
    (hTestLaw : ∀ (k : ℕ) (i : Fin (n k)),
      ridgeSameConditionalLaw μ (w (n k) (p k))
        (fun ω => (x (n k) (p k) ω, dotProduct (x (n k) (p k) ω) (w (n k) (p k) ω) + eps (n k) (p k) ω none))
        (fun ω => (X (n k) (p k) ω i, ridgeResponses (X (n k) (p k) ω) (w (n k) (p k) ω) (eps (n k) (p k) ω) i))) :
    let F := ridgeLimitLaw μ (fun (k : ℕ) (ω : Ω) => ridgeSampleSpectral (X (n k) (p k) ω))
    let Fcomp := ridgeLimitLaw μ (fun (k : ℕ) (ω : Ω) => ridgeCompanionSpectral (X (n k) (p k) ω))
    let m := ridgeStieltjes (F : Measure ℝ)
    let mDeriv := ridgeStieltjesDeriv (F : Measure ℝ)
    let v := ridgeStieltjes (Fcomp : Measure ℝ)
    let vDeriv := ridgeStieltjesDeriv (Fcomp : Measure ℝ)
    let gammaP := fun k : ℕ => (p k : ℝ) / (n k : ℝ)
    let lamPStar := fun k : ℕ => gammaP k / alphaSq
    let lamStar := gamma / alphaSq
    let vNeg := fun lam : ℝ => (v (-(lam : ℂ))).re
    let vDerivNeg := fun lam : ℝ => (vDeriv (-(lam : ℂ))).re
    let RStar : ℝ := 1 / (lamStar * vNeg lamStar)
    let R := fun lam : ℝ =>
      (1 / (lam * vNeg lam)) *
        (1 + (lam * alphaSq / gamma - 1) * (1 - lam * vDerivNeg lam / vNeg lam))
    let risk := fun (k : ℕ) (lam : ℝ) => ridgePredictiveRisk μ (X (n k) (p k)) (w (n k) (p k)) (x (n k) (p k)) (eps (n k) (p k)) lam
    (F : Measure ℝ) (Set.Iio 0) = 0 ∧ (Fcomp : Measure ℝ) (Set.Iio 0) = 0 ∧
    (∀ᵐ ω ∂μ,
      ridgeWeakConverges (fun k : ℕ => ridgeSampleSpectral (X (n k) (p k) ω)) F ∧
      ridgeWeakConverges (fun k : ℕ => ridgeCompanionSpectral (X (n k) (p k) ω)) Fcomp) ∧
    (∀ z : ℂ, z ∉ Complex.ofReal '' Set.Ici (0 : ℝ) →
      (∀ (k : ℕ) (ω : Ω), ridgeStieltjes (ridgeSampleSpectral (X (n k) (p k) ω)) z =
        ridgeEmpiricalStieltjes (ridgeSampleCov (X (n k) (p k) ω)) z) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ => ridgeEmpiricalStieltjes (ridgeSampleCov (X (n k) (p k) ω)) z)
        atTop (𝓝 (m z))) ∧
      Tendsto (fun k : ℕ => ∫ ω, ridgeEmpiricalStieltjes (ridgeSampleCov (X (n k) (p k) ω)) z ∂μ)
        atTop (𝓝 (m z)) ∧
      (gamma : ℂ) * (m z + 1 / z) = v z + 1 / z ∧
      HasDerivAt m (mDeriv z) z ∧ HasDerivAt v (vDeriv z) z ∧
      vDeriv z = (gamma : ℂ) * (mDeriv z - (z ^ (2 : ℕ))⁻¹) + (z ^ (2 : ℕ))⁻¹) ∧
    (∀ lam : ℝ, 0 < lam → ∀ᵐ ω ∂μ,
      Tendsto (fun k : ℕ => (p k : ℝ)⁻¹ * Matrix.trace
        (((ridgeSampleCov (X (n k) (p k) ω) + lam • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹) ^ (2 : ℕ)))
        atTop (𝓝 (mDeriv (-(lam : ℂ))).re)) ∧
    (∀ k : ℕ, ∀ᵐ ω ∂μ, risk k (lamPStar k) ω =
      1 + (gammaP k / (p k : ℝ)) * Matrix.trace
        (Sigma (p k) * (ridgeSampleCov (X (n k) (p k) ω) +
          lamPStar k • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹)) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ => risk k (lamPStar k) ω) atTop (𝓝 RStar)) ∧
    (∀ lam : ℝ, 0 < lam →
      (∀ᵐ ω ∂μ, Tendsto (fun k : ℕ => risk k lam ω) atTop (𝓝 (R lam))) ∧ R lamStar ≤ R lam)
:= by
  /- @proof-region region.root.fedc67919b70 begin -/
  classical
  intro F Fcomp m mDeriv v vDeriv gammaP lamPStar lamStar vNeg vDerivNeg RStar R risk
  let A := fun k (ω : Ω) => X (n k) (p k) ω
  have hZcoordinate (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) :
      Measurable (fun ω => Z (n k) (p k) ω i j) := by
    have hk := hZmeas k
    fun_prop
  have hZsecond (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) :
      (∫ ω, Z (n k) (p k) ω i j ^ (2 : ℕ) ∂μ) = 1 := by
    simpa only [(hZmoms k i j).1, sub_zero] using
      ((variance_eq_integral (hZcoordinate k i j).aemeasurable).symm.trans (hZmoms k i j).2)
  obtain ⟨ell, hrow⟩ := ridge_rational_row_resolvent_a5c713b9 μ n p gamma C hnpos hppos hn
    hgamma hC haspect Sigma hSigma hSigmaBound H hPSD Z X hZmeas hDesign hZind
    (fun k i j => (hZmoms k i j).1) hZsecond
    (fun k i j => ⟨(hZtwelfth k i j).1, (hZtwelfth k i j).2.le⟩)
  obtain ⟨P, G, hP, hG, hweak⟩ := ridge_deterministic_weak_laws_75570c7e μ n p gamma
    hnpos hppos hgamma haspect A ell (hrow.mono fun ω hω => ⟨hω.1, fun q => (hω.2 q).1⟩)
  have hSpectralProb {d : ℕ} (hd : 0 < d) {B : Matrix (Fin d) (Fin d) ℝ}
      (hB : B.IsHermitian) : IsProbabilityMeasure (ridgeSpectralMeasure hB) := by
    constructor
    rw [ridgeSpectralMeasure, Measure.smul_apply, Measure.finset_sum_apply]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hd.ne') (ENNReal.natCast_ne_top d)
  have hUniq (M : ℕ → Measure ℝ) (hM : ∀ k, IsProbabilityMeasure (M k))
      (J K : ProbabilityMeasure ℝ) (hJ : ridgeWeakConverges M J)
      (hK : ridgeWeakConverges M K) : J = K := by
    let Mp : ℕ → ProbabilityMeasure ℝ := fun k => ⟨M k, hM k⟩
    have hj' : Tendsto Mp atTop (𝓝 J) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hJ
    have hk' : Tendsto Mp atTop (𝓝 K) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hK
    exact tendsto_nhds_unique hj' hk'
  have hSelect (laws : ℕ → Ω → Measure ℝ) (J : ProbabilityMeasure ℝ)
      (hj : ∀ᵐ ω ∂μ, ridgeWeakConverges (fun k => laws k ω) J)
      (huniq : ∀ ω (K : ProbabilityMeasure ℝ),
        ridgeWeakConverges (fun k => laws k ω) J →
        ridgeWeakConverges (fun k => laws k ω) K → J = K) : ridgeLimitLaw μ laws = J := by
    have hex : ∃ K : ProbabilityMeasure ℝ, ∀ᵐ ω ∂μ,
        ridgeWeakConverges (fun k => laws k ω) K := ⟨J, hj⟩
    unfold ridgeLimitLaw
    rw [dif_pos hex]
    obtain ⟨ω, hωJ, hωK⟩ := (hj.and (Classical.choose_spec hex)).exists
    exact (huniq ω _ hωJ hωK).symm
  have hF : F = P := by
    apply hSelect _ _ (hweak.mono fun _ hω => hω.1)
    intro ω K hJ hK
    exact hUniq _ (fun k => hSpectralProb (hppos k) _) _ _ hJ hK
  have hFcomp : Fcomp = G := by
    apply hSelect _ _ (hweak.mono fun _ hω => hω.2)
    intro ω K hJ hK
    exact hUniq _ (fun k => hSpectralProb (hnpos k) _) _ _ hJ hK
  have hF0 : (F : Measure ℝ) (Set.Iio 0) = 0 := hF.symm ▸ hP
  have hFcomp0 : (Fcomp : Measure ℝ) (Set.Iio 0) = 0 := hFcomp.symm ▸ hG
  have hFG : ∀ᵐ ω ∂μ,
      ridgeWeakConverges (fun k => ridgeSampleSpectral (A k ω)) F ∧
      ridgeWeakConverges (fun k => ridgeCompanionSpectral (A k ω)) Fcomp := by
    rw [hF, hFcomp]
    exact hweak
  have hTestMom (k : ℕ) : ∀ i j : Fin (p k),
      Integrable (fun ω => x (n k) (p k) ω i * x (n k) (p k) ω j) μ ∧
      (∫ ω, x (n k) (p k) ω i * x (n k) (p k) ω j ∂μ) = Sigma (p k) i j := by
    let i : Fin (n k) := ⟨0, hnpos k⟩
    let z := fun ω => Z (n k) (p k) ω i
    let y := fun ω => dotProduct (x (n k) (p k) ω) (w (n k) (p k) ω) + eps (n k) (p k) ω none
    let Y := fun ω => ridgeResponses (X (n k) (p k) ω) (w (n k) (p k) ω) (eps (n k) (p k) ω) i
    have hz : Measurable z := by
      have hm := hZmeas k
      dsimp [z]
      fun_prop
    have hy : Measurable y := by
      have hxk := hxmeas k
      have hwk := hwmeas k
      have hek := hEpsmeas k
      simp only [y, dotProduct]
      fun_prop
    have hY : Measurable Y := by
      have hXk := hXmeas k
      have hwk := hwmeas k
      have hek := hEpsmeas k
      simp only [Y, ridgeResponses, Matrix.mulVec, dotProduct]
      fun_prop
    have hzi : iIndepFun (fun (j : Fin (p k)) ω => z ω j) μ :=
      iIndepFun.precomp (g := fun j => (i, j)) (fun _ _ h => congrArg Prod.snd h) (hZind k)
    have hrowEq : ∀ᵐ ω ∂μ, X (n k) (p k) ω i = (hSigma k).sqrt.mulVec (z ω) := by
      have hsym : (hSigma k).sqrt.conjTranspose = (hSigma k).sqrt := by
        have hnonneg : 0 ≤ Sigma (p k) := Matrix.nonneg_iff_posSemidef.mpr (hSigma k)
        have heq : (hSigma k).sqrt = CFC.sqrt (Sigma (p k)) := by
          rw [CFC.sqrt_eq_real_sqrt _ hnonneg,
            cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn Real.sqrt_zero,
            Matrix.IsHermitian.cfc_eq (hSigma k).isHermitian]
          rfl
        rw [heq]
        exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Sigma (p k)))).isHermitian.eq
      filter_upwards [hDesign k] with ω hω
      ext j
      rw [hω, Matrix.mul_apply, Matrix.mulVec]
      change (∑ l, z ω l * (hSigma k).sqrt l j) = ∑ l, (hSigma k).sqrt j l * z ω l
      apply Finset.sum_congr rfl
      intro l _
      have hh : (hSigma k).sqrt l j = (hSigma k).sqrt j l := by
        simpa using congrFun (congrFun hsym j) l
      rw [hh, mul_comm]
    have hLaw : ridgeSameConditionalLaw μ (w (n k) (p k)) (fun ω => (x (n k) (p k) ω, y ω))
        (fun ω => ((hSigma k).sqrt.mulVec (z ω), Y ω)) := by
      intro B hB
      refine (hTestLaw k i B hB).trans (condExp_congr_ae ?_)
      filter_upwards [hrowEq] with ω hω
      change B.indicator (fun _ => (1 : ℝ)) (X (n k) (p k) ω i, Y ω) = _
      rw [hω]
    exact ridge_test_covariance_94340401 μ (hppos k) _ (hSigma k) z _ _ y Y hz (hxmeas k)
      (hwmeas k) hy hY hzi (fun j => (hZmoms k i j).1) (fun j => (hZmoms k i j).2)
      (fun j => (hZtwelfth k i j).1) hLaw
  let Q := fun k (lam : ℝ) (ω : Ω) => (ridgeSampleCov (A k ω) + lam • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹
  let K := fun k lam ω => (p k : ℝ)⁻¹ * Matrix.trace (Sigma (p k) * Q k lam ω)
  let L := fun k lam ω => (p k : ℝ)⁻¹ * Matrix.trace (Sigma (p k) * Q k lam ω ^ (2 : ℕ))
  let f := fun k lam ω => 1 + gammaP k * K k lam ω + (lam * alphaSq - gammaP k) * lam * L k lam ω
  have hRisk (k : ℕ) (lam : ℝ) (hlam : 0 < lam) : risk k lam =ᵐ[μ] f k lam := by
    have hNoise : IndepFun (eps (n k) (p k)) (fun ω => (A k ω, w (n k) (p k) ω, x (n k) (p k) ω)) μ :=
      (hEpsother k).comp measurable_id (ψ := Prod.snd) measurable_snd
    have hNoiseMom (i : Option (Fin (n k))) :
        Integrable (fun ω => eps (n k) (p k) ω i ^ (2 : ℕ)) μ ∧
        (∫ ω, eps (n k) (p k) ω i ∂μ) = 0 ∧ (∫ ω, eps (n k) (p k) ω i ^ (2 : ℕ) ∂μ) = 1 := by
      obtain ⟨hi, hm, hv⟩ := hEpsmoms k i
      refine ⟨hi, hm, ?_⟩
      have hm' : Measurable (fun ω => eps (n k) (p k) ω i) := by
        have hk := hEpsmeas k
        fun_prop
      simpa only [hm, sub_zero] using ((variance_eq_integral hm'.aemeasurable).symm.trans hv)
    exact ridge_conditional_risk_0d0d4581 μ (n k) (p k) (hnpos k) (hppos k) alphaSq lam
      halphaSq hlam _ (hSigma k) (A k) _ _ _ (hXmeas k) (hwmeas k) (hxmeas k) (hEpsmeas k)
      (hWeightIndependent k) (hTestIndependent k) hNoise (hEpsind k) (hWeightMean k)
      (hWeightCov k) (hTestMom k) hNoiseMom
  have hSigmaUpper (k : ℕ) : (C • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) - Sigma (p k)).PosSemidef := by
    let U := (hSigma k).isHermitian.eigenvectorUnitary
    let e := Unitary.conjStarAlgAut ℝ (Matrix (Fin (p k)) (Fin (p k)) ℝ) U
    let t := (hSigma k).isHermitian.eigenvalues
    have hrep : Sigma (p k) = e (Matrix.diagonal t) := (hSigma k).isHermitian.spectral_theorem
    have hc : Matrix.diagonal (fun _ : Fin (p k) => C) = C • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
    have heq : C • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) - Sigma (p k) =
        e (Matrix.diagonal (fun i => C - t i)) := by
      rw [← Matrix.diagonal_sub, map_sub, hc, map_smul, map_one, ← hrep]
    rw [heq]
    exact (Matrix.posSemidef_diagonal_iff.mpr (fun j => sub_nonneg.mpr (hSigmaBound k j))).mul_mul_conjTranspose_same _
  have hGP (k : ℕ) : 0 < gammaP k := by
    apply div_pos
    · exact_mod_cast hppos k
    · exact_mod_cast hnpos k
  have hLP (k : ℕ) : 0 < lamPStar k := div_pos (hGP k) halphaSq
  have hLS : 0 < lamStar := div_pos hgamma halphaSq
  have hLPconv : Tendsto lamPStar atTop (𝓝 lamStar) := haspect.div_const _
  have hLPcancel (k : ℕ) : lamPStar k * alphaSq - gammaP k = 0 := by
    change gammaP k / alphaSq * alphaSq - gammaP k = 0
    field_simp [halphaSq.ne'] <;> ring
  have hRStar : R lamStar = RStar := by
    have heq : lamStar * alphaSq / gamma - 1 = 0 := by
      change gamma / alphaSq * alphaSq / gamma - 1 = 0
      field_simp [halphaSq.ne', hgamma.ne'] <;> ring
    change RStar * (1 + (lamStar * alphaSq / gamma - 1) * _) = RStar
    rw [heq, zero_mul, add_zero, mul_one]
  have hFinite (k : ℕ) : ∀ᵐ ω ∂μ, risk k (lamPStar k) ω =
      1 + gammaP k / (p k : ℝ) * Matrix.trace (Sigma (p k) * Q k (lamPStar k) ω) := by
    filter_upwards [hRisk k (lamPStar k) (hLP k)] with ω hω
    rw [hω]
    dsimp only [f]
    rw [hLPcancel, zero_mul, zero_mul, add_zero]
    simp only [K, div_eq_mul_inv, mul_assoc]
  let kap := fun lam => gamma⁻¹ * ((lam * vNeg lam)⁻¹ - 1)
  let ellW := fun lam => (vNeg lam - lam * vDerivNeg lam) / (gamma * (lam * vNeg lam) ^ 2)
  have hWeighted : ∀ᵐ ω ∂μ, ∀ lam : ℝ, 0 < lam →
      0 < vNeg lam ∧ Tendsto (fun k => K k lam ω) atTop (𝓝 (kap lam)) ∧
      Tendsto (fun k => L k lam ω) atTop (𝓝 (ellW lam)) ∧
      (∀ lamSeq : ℕ → ℝ, (∀ k, 0 < lamSeq k) → Tendsto lamSeq atTop (𝓝 lam) →
        Tendsto (fun k => K k (lamSeq k) ω) atTop (𝓝 (kap lam))) := by
    filter_upwards [hFG, hrow] with ω hω hrowω
    apply ridge_weighted_trace_limits_e043af0b n p gamma C hnpos hppos hgamma hC haspect
      (fun k => Sigma (p k)) hSigma hSigmaUpper (fun k => A k ω) Fcomp hFcomp0 hω.2
    intro q hq
    have ht := (hrowω.2 ⟨q, hq⟩).2
    have heq (k : ℕ) : gammaP k * K k (q : ℝ) ω =
        (n k : ℝ)⁻¹ * Matrix.trace (Sigma (p k) * Q k (q : ℝ) ω) := by
      have hp0 : (p k : ℝ) ≠ 0 := by exact_mod_cast (hppos k).ne'
      have hn0 : (n k : ℝ) ≠ 0 := by exact_mod_cast (hnpos k).ne'
      dsimp only [gammaP, K]
      field_simp [hp0, hn0] <;> ring
    change Tendsto (fun k => (q : ℝ) * (ridgeStieltjes (ridgeCompanionSpectral (A k ω))
      (-((q : ℝ) : ℂ))).re - (1 + gammaP k * K k (q : ℝ) ω)⁻¹) atTop (𝓝 (0 : ℝ))
    simpa only [heq] using ht
  have hGam : Tendsto gammaP atTop (𝓝 gamma) := haspect
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hProxyStar : ∀ᵐ ω ∂μ, Tendsto (fun k => f k (lamPStar k) ω) atTop (𝓝 RStar) := by
    filter_upwards [hWeighted] with ω hω
    have hK := (hω lamStar hLS).2.2.2 lamPStar hLP hLPconv
    have heq : 1 + gamma * kap lamStar = RStar := by
      dsimp only [kap, RStar]
      rw [one_div, ← mul_assoc]
      simp [hgamma.ne']
    rw [← heq]
    apply (hOne.add (hGam.mul hK)).congr
    intro k
    simp only [f, hLPcancel, zero_mul, add_zero]
  have hProxy (lam : ℝ) (hlam : 0 < lam) :
      ∀ᵐ ω ∂μ, Tendsto (fun k => f k lam ω) atTop (𝓝 (R lam)) := by
    filter_upwards [hWeighted] with ω hω
    obtain ⟨hV, hK, hL, _⟩ := hω lam hlam
    have hc := hGam.const_sub (lam * alphaSq)
    have ht := (hOne.add (hGam.mul hK)).add ((hc.mul (tendsto_const_nhds (x := lam))).mul hL)
    have heq : 1 + gamma * kap lam + (lam * alphaSq - gamma) * lam * ellW lam = R lam := by
      dsimp only [kap, ellW, R]
      field_simp [hgamma.ne', hlam.ne', hV.ne'] <;> ring
    rw [← heq]
    exact ht
  have hRiskStarLimit : ∀ᵐ ω ∂μ, Tendsto (fun k => risk k (lamPStar k) ω) atTop (𝓝 RStar) := by
    have hAll : ∀ᵐ ω ∂μ, ∀ k, risk k (lamPStar k) ω = f k (lamPStar k) ω :=
      ae_all_iff.mpr (fun k => hRisk k (lamPStar k) (hLP k))
    filter_upwards [hProxyStar, hAll] with ω hlim heq
    exact hlim.congr fun k => (heq k).symm
  have hRiskLimit (lam : ℝ) (hlam : 0 < lam) :
      ∀ᵐ ω ∂μ, Tendsto (fun k => risk k lam ω) atTop (𝓝 (R lam)) := by
    have hAll : ∀ᵐ ω ∂μ, ∀ k, risk k lam ω = f k lam ω := ae_all_iff.mpr (fun k => hRisk k lam hlam)
    filter_upwards [hProxy lam hlam, hAll] with ω hlim heq
    exact hlim.congr fun k => (heq k).symm
  have hMinimum (lam : ℝ) (hlam : 0 < lam) : R lamStar ≤ R lam := by
    obtain ⟨ω, hopt, hfix⟩ := (hProxyStar.and (hProxy lam hlam)).exists
    rw [hRStar]
    apply le_of_tendsto_of_tendsto hopt hfix
    apply Eventually.of_forall
    intro k
    let S := ridgeSampleCov (A k ω)
    have hS : S.PosSemidef := (Matrix.posSemidef_conjTranspose_mul_self (A k ω)).smul
      (inv_nonneg.mpr (Nat.cast_nonneg (n k)))
    let U := hS.isHermitian.eigenvectorUnitary
    let e := Unitary.conjStarAlgAut ℝ (Matrix (Fin (p k)) (Fin (p k)) ℝ) U
    let t := hS.isHermitian.eigenvalues
    let M : Matrix (Fin (p k)) (Fin (p k)) ℝ := ↑U
    let B := M.conjTranspose * Sigma (p k) * M
    have hB : B.PosSemidef := (hSigma k).conjTranspose_mul_mul_same _
    have hRep : S = e (Matrix.diagonal t) := hS.isHermitian.spectral_theorem
    have hTrace (g : Fin (p k) → ℝ) : Matrix.trace (Sigma (p k) * e (Matrix.diagonal g)) =
        ∑ j, B j j * g j := by
      change Matrix.trace (Sigma (p k) * (M * Matrix.diagonal g * M.conjTranspose)) = _
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm (((Sigma (p k) * M) * Matrix.diagonal g)) M.conjTranspose]
      calc
        Matrix.trace (M.conjTranspose * ((Sigma (p k) * M) * Matrix.diagonal g)) =
            Matrix.trace (B * Matrix.diagonal g) := by
          dsimp only [B]
          simp only [Matrix.mul_assoc]
        _ = ∑ j, B j j * g j := by
          change (∑ j, (B * Matrix.diagonal g) j j) = _
          exact Finset.sum_congr rfl (fun j _ => Matrix.mul_diagonal g B j j)
    have hQrep (l : ℝ) (hl : 0 < l) : Q k l ω = e (Matrix.diagonal (fun j => (t j + l)⁻¹)) := by
      have hShift : S + l • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) = e (Matrix.diagonal (fun j => t j + l)) := by
        have hd : Matrix.diagonal (fun _ : Fin (p k) => l) = l • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) := by
          ext i j
          by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
        rw [← Matrix.diagonal_add, map_add, hd, map_smul, map_one, ← hRep]
      change (S + l • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹ = _
      rw [hShift]
      apply Matrix.inv_eq_right_inv
      rw [← map_mul, Matrix.diagonal_mul_diagonal, ← map_one e]
      congr 1
      ext i j
      have ht : 0 < t i + l := add_pos_of_nonneg_of_pos (hS.eigenvalues_nonneg i) hl
      by_cases hij : i = j
      · subst j
        simp [Matrix.diagonal_apply, Matrix.one_apply, ht.ne']
      · simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
    have hFormula (l : ℝ) (hl : 0 < l) : f k l ω = 1 + (p k : ℝ)⁻¹ *
        ∑ j, B j j * ((alphaSq * l ^ 2 + gammaP k * t j) / (t j + l) ^ 2) := by
      have hQ2 : Q k l ω ^ (2 : ℕ) = e (Matrix.diagonal (fun j => (t j + l)⁻¹ * (t j + l)⁻¹)) := by
        rw [hQrep l hl, pow_two, ← map_mul, Matrix.diagonal_mul_diagonal]
      dsimp only [f, K, L]
      rw [hQ2, hQrep l hl, hTrace, hTrace]
      have heq (j : Fin (p k)) :
          gammaP k * (B j j * (t j + l)⁻¹) + (l * alphaSq - gammaP k) * l *
            (B j j * ((t j + l)⁻¹ * (t j + l)⁻¹)) =
          B j j * ((alphaSq * l ^ 2 + gammaP k * t j) / (t j + l) ^ 2) := by
        have ht : 0 < t j + l := add_pos_of_nonneg_of_pos (hS.eigenvalues_nonneg j) hl
        field_simp [ht.ne'] <;> ring
      simp_rw [← heq, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    change f k (lamPStar k) ω ≤ f k lam ω
    rw [hFormula _ (hLP k), hFormula _ hlam]
    refine add_le_add_right ?_ (1 : ℝ)
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ hB.diag_nonneg
    have ht := hS.eigenvalues_nonneg j
    have htL : 0 < t j + lam := add_pos_of_nonneg_of_pos ht hlam
    have htP : 0 < t j + lamPStar k := add_pos_of_nonneg_of_pos ht (hLP k)
    have hγ : gammaP k = lamPStar k * alphaSq := (sub_eq_zero.mp (hLPcancel k)).symm
    have hd : (alphaSq * lam ^ 2 + gammaP k * t j) / (t j + lam) ^ 2 -
        (alphaSq * lamPStar k ^ 2 + gammaP k * t j) / (t j + lamPStar k) ^ 2 =
        alphaSq * t j * (lam - lamPStar k) ^ 2 / ((t j + lam) ^ 2 * (t j + lamPStar k)) := by
      rw [hγ]
      field_simp [htL.ne', htP.ne'] <;> ring
    apply sub_nonneg.mp
    rw [hd]
    positivity
  let cut := Complex.ofReal '' Set.Ici (0 : ℝ)
  have hClosed : IsClosed cut := by
    have he : cut = Complex.re ⁻¹' Set.Ici (0 : ℝ) ∩ Complex.im ⁻¹' ({0} : Set ℝ) := by
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨by simpa only [Set.mem_preimage, Complex.ofReal_re] using ht,
          by simp [Set.mem_preimage, Complex.ofReal_im]⟩
      · rintro ⟨hr, hi⟩
        refine ⟨z.re, hr, Complex.ext (Complex.ofReal_re _) ?_⟩
        simpa only [Complex.ofReal_im] using (show z.im = 0 from hi).symm
    rw [he]
    exact (isClosed_Ici.preimage Complex.continuous_re).inter (isClosed_singleton.preimage Complex.continuous_im)
  have hGap (z : ℂ) (hz : z ∉ cut) : ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, 0 ≤ t → b ≤ ‖(t : ℂ) - z‖ := by
    obtain ⟨b, hb, hball⟩ := Metric.isOpen_iff.mp hClosed.isOpen_compl z hz
    refine ⟨b, hb, fun t ht => le_of_not_gt fun hc => ?_⟩
    exact (hball (Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hc))) ⟨t, ht, rfl⟩
  have hGood {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosSemidef) :
      ridgeSpectralMeasure hB.isHermitian (Set.Iio 0) = 0 := by
    rw [ridgeSpectralMeasure, Measure.smul_apply, Measure.finset_sum_apply]
    have he (j : Fin d) : Measure.dirac (hB.isHermitian.eigenvalues j) (Set.Iio 0) = 0 := by
      simp [Measure.dirac_apply, measurableSet_Iio, not_lt.mpr (hB.eigenvalues_nonneg j)]
    simp [he]
  have hSample0 (k : ℕ) (ω : Ω) : ridgeSampleSpectral (A k ω) (Set.Iio 0) = 0 :=
    hGood ((Matrix.posSemidef_conjTranspose_mul_self (A k ω)).smul (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have hComp0 (k : ℕ) (ω : Ω) : ridgeCompanionSpectral (A k ω) (Set.Iio 0) = 0 :=
    hGood ((Matrix.posSemidef_self_mul_conjTranspose (A k ω)).smul (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have hAE (M : Measure ℝ) (h : M (Set.Iio 0) = 0) : ∀ᵐ t ∂M, 0 ≤ t := by
    rw [ae_iff]
    simpa only [not_le] using h
  have hRestr (M : Measure ℝ) (h : M (Set.Iio 0) = 0) : M.restrict (Set.Ici 0) = M :=
    Measure.restrict_eq_self_of_ae_mem (hAE M h)
  have hStLim (z : ℂ) (hz : z ∉ cut) : ∀ᵐ ω ∂μ,
      Tendsto (fun k => ridgeStieltjes (ridgeSampleSpectral (A k ω)) z) atTop (𝓝 (m z)) ∧
      Tendsto (fun k => ridgeStieltjes (ridgeCompanionSpectral (A k ω)) z) atTop (𝓝 (v z)) := by
    obtain ⟨b, hb, hgap⟩ := hGap z hz
    let g := fun t : ℝ => (((max t 0 : ℝ) : ℂ) - z)⁻¹
    have hg (t : ℝ) : ‖g t‖ ≤ b⁻¹ := by
      have hh := hgap (max t 0) (le_max_right t 0)
      rw [show ‖g t‖ = ‖((max t 0 : ℝ) : ℂ) - z‖⁻¹ by simp only [g, norm_inv]]
      exact (inv_le_inv₀ (hb.trans_le hh) hb).2 hh
    have hcont : Continuous g := by
      apply (Complex.continuous_ofReal.comp (continuous_id.max continuous_const) |>.sub continuous_const).inv₀
      intro t he
      change (((max t 0 : ℝ) : ℂ) - z) = 0 at he
      have hh := hgap (max t 0) (le_max_right t 0)
      rw [he, norm_zero] at hh
      exact hb.not_ge hh
    let bc : BoundedContinuousFunction ℝ ℂ := BoundedContinuousFunction.mkOfBound ⟨g, hcont⟩
      (b⁻¹ + b⁻¹) (fun x y => calc
        dist (g x) (g y) ≤ dist (g x) 0 + dist 0 (g y) := dist_triangle _ _ _
        _ ≤ _ := by rw [dist_zero_right, dist_comm 0, dist_zero_right]; exact add_le_add (hg x) (hg y))
    have heq (M : Measure ℝ) (hM : M (Set.Iio 0) = 0) : ridgeStieltjes M z = ∫ t, bc t ∂M := by
      rw [ridgeStieltjes, hRestr M hM]
      apply integral_congr_ae
      filter_upwards [hAE M hM] with t ht
      change _ = g t
      simp [g, max_eq_left ht]
    have hlim (M : ℕ → Measure ℝ) (J : ProbabilityMeasure ℝ)
        (hM : ∀ k, IsProbabilityMeasure (M k)) (hM0 : ∀ k, M k (Set.Iio 0) = 0)
        (hJ0 : (J : Measure ℝ) (Set.Iio 0) = 0) (hW : ridgeWeakConverges M J) :
        Tendsto (fun k => ridgeStieltjes (M k) z) atTop (𝓝 (ridgeStieltjes (J : Measure ℝ) z)) := by
      let Mp : ℕ → ProbabilityMeasure ℝ := fun k => ⟨M k, hM k⟩
      have ht : Tendsto Mp atTop (𝓝 J) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hW
      rw [heq _ hJ0]
      refine ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht bc).congr ?_
      intro k
      exact (heq (M k) (hM0 k)).symm
    filter_upwards [hFG] with ω hω
    exact ⟨hlim _ F (fun k => hSpectralProb (hppos k) _) (fun k => hSample0 k ω) hF0 hω.1,
      hlim _ Fcomp (fun k => hSpectralProb (hnpos k) _) (fun k => hComp0 k ω) hFcomp0 hω.2⟩
  have hRelation (z : ℂ) (hz : z ∉ cut) : (gamma : ℂ) * (m z + 1 / z) = v z + 1 / z := by
    obtain ⟨ω, hm, hv⟩ := (hStLim z hz).exists
    have hone : Tendsto (fun _ : ℕ => 1 / z) atTop (𝓝 (1 / z)) := tendsto_const_nhds
    have hgc : Tendsto (fun k => (gammaP k : ℂ)) atTop (𝓝 (gamma : ℂ)) :=
      (Complex.continuous_ofReal.tendsto gamma).comp hGam
    have hleft := hgc.mul (hm.add hone)
    have hright := hv.add hone
    apply tendsto_nhds_unique hleft
    refine hright.congr fun k => ?_
    have hfin := ridge_companion_transform_finite_d2971f34 (n k) (p k) (hnpos k) (hppos k) (A k ω) z hz
    simpa only [gammaP, Complex.ofReal_div] using hfin.symm
  have hDeriv (J : ProbabilityMeasure ℝ) (z : ℂ) (hz : z ∉ cut) :
      HasDerivAt (ridgeStieltjes (J : Measure ℝ)) (ridgeStieltjesDeriv (J : Measure ℝ) z) z := by
    let N := (J : Measure ℝ).restrict (Set.Ici 0)
    obtain ⟨b, hb, hgap⟩ := hGap z hz
    let F₁ := fun (u : ℂ) (t : ℝ) => ((t : ℂ) - u)⁻¹
    let F₂ := fun (u : ℂ) (t : ℝ) => (((t : ℂ) - u) ^ (2 : ℕ))⁻¹
    have hae : ∀ᵐ t : ℝ ∂N, t ∈ Set.Ici (0 : ℝ) := ae_restrict_mem measurableSet_Ici
    have hnear (t : ℝ) (ht : 0 ≤ t) (u : ℂ) (hu : u ∈ Metric.ball z (b / 2)) :
        b / 2 ≤ ‖(t : ℂ) - u‖ := by
      have ht' := hgap t ht
      have htri := dist_triangle (t : ℂ) u z
      rw [Metric.mem_ball] at hu
      rw [dist_eq_norm, dist_eq_norm] at htri
      linarith
    have hm₁ (u : ℂ) : Measurable (F₁ u) := by dsimp [F₁]; fun_prop
    have hm₂ : Measurable (F₂ z) := by dsimp [F₂]; fun_prop
    have hi : Integrable (F₁ z) N := by
      apply Integrable.of_bound (hm₁ z).aestronglyMeasurable (b⁻¹)
      filter_upwards [hae] with t ht
      have hh := hgap t ht
      simp only [F₁, norm_inv]
      exact (inv_le_inv₀ (hb.trans_le hh) hb).2 hh
    have hb₂ : 0 < b / 2 := by positivity
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := N) (F := F₁) (F' := F₂) (bound := fun _ => ((b / 2) ^ 2)⁻¹)
      (Metric.ball_mem_nhds z hb₂) (Eventually.of_forall fun u => (hm₁ u).aestronglyMeasurable)
      hi hm₂.aestronglyMeasurable
    apply (hd ?_ (integrable_const _) ?_).2
    · filter_upwards [hae] with t ht
      intro u hu
      have hh := hnear t ht u hu
      have hh2 : (b / 2) ^ 2 ≤ ‖(t : ℂ) - u‖ ^ 2 := by nlinarith
      simp only [F₂, norm_inv, norm_pow]
      exact (inv_le_inv₀ (pow_pos (hb₂.trans_le hh) 2) (pow_pos hb₂ 2)).2 hh2
    · filter_upwards [hae] with t ht
      intro u hu
      have hh := hnear t ht u hu
      have hnz : (t : ℂ) - u ≠ 0 := by
        intro he
        rw [he, norm_zero] at hh
        exact hb₂.not_ge hh
      have hbase := (hasDerivAt_const u (t : ℂ)).fun_sub (hasDerivAt_id u)
      simpa [F₁, F₂, one_div] using hbase.inv hnz
  have hDRelation (z : ℂ) (hz : z ∉ cut) :
      vDeriv z = (gamma : ℂ) * (mDeriv z - (z ^ 2)⁻¹) + (z ^ 2)⁻¹ := by
    have hz0 : z ≠ 0 := by
      rintro rfl
      apply hz
      exact ⟨0, by change (0 : ℝ) ≤ 0; exact le_rfl, by simp⟩
    have hd : HasDerivAt (fun z : ℂ => 1 / z) (-(z ^ 2)⁻¹) z := by
      simpa only [one_div] using hasDerivAt_inv hz0
    have hm : HasDerivAt m (mDeriv z) z := hDeriv F z hz
    have hv : HasDerivAt v (vDeriv z) z := hDeriv Fcomp z hz
    have he : (fun u => v u + 1 / u) =ᶠ[𝓝 z] (fun u => (gamma : ℂ) * (m u + 1 / u)) := by
      filter_upwards [hClosed.isOpen_compl.mem_nhds (show z ∈ cutᶜ from hz)] with u hu
      exact (hRelation u hu).symm
    have hu := (hv.fun_add hd).unique (((hm.fun_add hd).const_mul (gamma : ℂ)).congr_of_eventuallyEq he)
    linear_combination hu
  have hSpectralIntegral {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsHermitian)
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : ℝ → E) :
      (∫ t, g t ∂(ridgeSpectralMeasure hB)) = (d : ℝ)⁻¹ • ∑ j, g (hB.eigenvalues j) := by
    rw [ridgeSpectralMeasure, integral_smul_measure, integral_finset_sum_measure]
    · simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · intro i hi
      exact integrable_dirac (by simp)
  have hEmp (k : ℕ) (ω : Ω) (z : ℂ) (hz : z ∉ cut) :
      ridgeStieltjes (ridgeSampleSpectral (A k ω)) z = ridgeEmpiricalStieltjes (ridgeSampleCov (A k ω)) z := by
    let S := ridgeSampleCov (A k ω)
    have hS : S.PosSemidef := (Matrix.posSemidef_conjTranspose_mul_self (A k ω)).smul
      (inv_nonneg.mpr (Nat.cast_nonneg (n k)))
    let t := hS.isHermitian.eigenvalues
    let U : Matrix (Fin (p k)) (Fin (p k)) ℝ := ↑hS.isHermitian.eigenvectorUnitary
    let V := U.map Complex.ofReal
    let W := U.conjTranspose.map Complex.ofReal
    let D := fun j => (t j : ℂ) - z
    have hUD : U.conjTranspose * U = 1 := Unitary.coe_star_mul_self hS.isHermitian.eigenvectorUnitary
    have hDU : U * U.conjTranspose = 1 := Unitary.coe_mul_star_self hS.isHermitian.eigenvectorUnitary
    let e : Matrix (Fin (p k)) (Fin (p k)) ℝ →+* Matrix (Fin (p k)) (Fin (p k)) ℂ := Complex.ofRealHom.mapMatrix
    have hWV : W * V = 1 := by
      change e U.conjTranspose * e U = 1
      rw [← map_mul, hUD, map_one]
    have hVW : V * W = 1 := by
      change e U * e U.conjTranspose = 1
      rw [← map_mul, hDU, map_one]
    have hmap : e (Matrix.diagonal t) = Matrix.diagonal (fun j => (t j : ℂ)) := by
      ext i j
      change (↑((Matrix.diagonal t) i j) : ℂ) = _
      by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]
    have hspec : S = U * Matrix.diagonal t * U.conjTranspose := hS.isHermitian.spectral_theorem
    have hshift : S.map Complex.ofReal - z • (1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) = V * Matrix.diagonal D * W := by
      have hconst : Matrix.diagonal (fun _ : Fin (p k) => z) = z • (1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) := by
        ext i j
        by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
      change e S - z • (1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) = _
      rw [hspec, map_mul, map_mul, hmap]
      change V * Matrix.diagonal (fun j => (t j : ℂ)) * W - z • 1 = _
      simp only [D, ← Matrix.diagonal_sub, hconst, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hVW]
    have hDnz (j : Fin (p k)) : D j ≠ 0 := by
      intro hzero
      exact hz ⟨t j, hS.eigenvalues_nonneg j, sub_eq_zero.mp hzero⟩
    have hInv : (S.map Complex.ofReal - z • (1 : Matrix (Fin (p k)) (Fin (p k)) ℂ))⁻¹ =
        V * Matrix.diagonal (fun j => (D j)⁻¹) * W := by
      rw [hshift]
      apply Matrix.inv_eq_right_inv
      have hd : Matrix.diagonal D * Matrix.diagonal (fun j => (D j)⁻¹) = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst j
          simp [Matrix.diagonal_apply, Matrix.one_apply, hDnz i]
        · simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
      calc
        _ = V * (Matrix.diagonal D * ((W * V) * Matrix.diagonal (fun j => (D j)⁻¹))) * W := by
          simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hWV, one_mul, hd, mul_one, hVW]
    have htr (g : Fin (p k) → ℂ) : Matrix.trace (V * Matrix.diagonal g * W) = ∑ j, g j := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWV, one_mul, Matrix.trace_diagonal]
    rw [ridgeStieltjes, hRestr _ (hSample0 k ω), ridgeEmpiricalStieltjes]
    change (∫ t', ((t' : ℂ) - z)⁻¹ ∂(ridgeSpectralMeasure hS.isHermitian)) =
      (p k : ℂ)⁻¹ * (S.map Complex.ofReal - z • 1)⁻¹.trace
    refine (hSpectralIntegral hS.isHermitian (fun t' : ℝ => ((t' : ℂ) - z)⁻¹)).trans ?_
    rw [hInv, htr]
    simp [Complex.real_smul, D, t]
  refine ⟨hF0, hFcomp0, hFG, ?_, ?_, hFinite, hRiskStarLimit, fun lam hlam => ⟨hRiskLimit lam hlam, hMinimum lam hlam⟩⟩
  · intro z hz
    refine ⟨?_, ?_, ?_, hRelation z hz, hDeriv F z hz, hDeriv Fcomp z hz, hDRelation z hz⟩
    · exact fun k ω => hEmp k ω z hz
    · filter_upwards [hStLim z hz] with ω hω
      exact hω.1.congr fun k => hEmp k ω z hz
    · obtain ⟨b, hb, hgap⟩ := hGap z hz
      let g := fun k (ω : Ω) => ridgeEmpiricalStieltjes (ridgeSampleCov (A k ω)) z
      have hgm (k : ℕ) : Measurable (g k) := by
        let B := fun ω => (ridgeSampleCov (A k ω)).map Complex.ofReal - z •
          (1 : Matrix (Fin (p k)) (Fin (p k)) ℂ)
        have hB (i j : Fin (p k)) : Measurable (fun ω => B ω i j) := by
          have hAk : Measurable (A k) := hXmeas k
          simp only [B, ridgeSampleCov, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.mul_apply, Matrix.conjTranspose_apply]
          fun_prop
        have hDet (D : Ω → Matrix (Fin (p k)) (Fin (p k)) ℂ)
            (hD : ∀ i j, Measurable (fun ω => D ω i j)) : Measurable (fun ω => (D ω).det) := by
          simp only [Matrix.det_apply]
          fun_prop
        have hAdj (i j : Fin (p k)) : Measurable (fun ω => (B ω).adjugate i j) := by
          simp only [Matrix.adjugate_apply]
          apply hDet
          intro a c
          by_cases ha : a = j
          · subst a
            change Measurable (fun ω => Function.update (B ω) j (Pi.single i 1) j c)
            simp [Function.update_apply]
          · change Measurable (fun ω => Function.update (B ω) j (Pi.single i 1) a c)
            simpa [Function.update_apply, ha] using hB a c
        have hdet := hDet B hB
        change Measurable (fun ω => (p k : ℂ)⁻¹ * (B ω)⁻¹.trace)
        simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.trace, Matrix.diag, Matrix.smul_apply]
        change Measurable (fun ω => (p k : ℂ)⁻¹ * ∑ i, (B ω).det⁻¹ * (B ω).adjugate i i)
        fun_prop
      have hBound (k : ℕ) (ω : Ω) : ‖g k ω‖ ≤ b⁻¹ := by
        change ‖ridgeEmpiricalStieltjes (ridgeSampleCov (A k ω)) z‖ ≤ b⁻¹
        rw [← hEmp k ω z hz, ridgeStieltjes, hRestr _ (hSample0 k ω)]
        letI : IsProbabilityMeasure (ridgeSampleSpectral (A k ω)) := hSpectralProb (hppos k) _
        have ht : ∀ᵐ t : ℝ ∂(ridgeSampleSpectral (A k ω)), ‖((t : ℂ) - z)⁻¹‖ ≤ b⁻¹ := by
          filter_upwards [hAE _ (hSample0 k ω)] with t ht
          rw [norm_inv]
          exact (inv_le_inv₀ (hb.trans_le (hgap t ht)) hb).2 (hgap t ht)
        simpa [Measure.real, measure_univ] using norm_integral_le_of_norm_le_const ht
      have ht := tendsto_integral_filter_of_dominated_convergence (F := g) (f := fun _ => m z) (fun _ => b⁻¹)
        (Eventually.of_forall fun k => (hgm k).aestronglyMeasurable)
        (Eventually.of_forall fun k => Eventually.of_forall (hBound k)) (integrable_const _)
        (by
          filter_upwards [hStLim z hz] with ω hω
          exact hω.1.congr fun k => hEmp k ω z hz)
      simpa using ht
  · intro lam hlam
    let g := fun t : ℝ => ((max t 0 + lam) ^ (2 : ℕ))⁻¹
    have hg (t : ℝ) : ‖g t‖ ≤ (lam ^ 2)⁻¹ := by
      have ht : lam ≤ max t 0 + lam := by linarith [le_max_right t (0 : ℝ)]
      have hsq : lam ^ 2 ≤ (max t 0 + lam) ^ 2 := by nlinarith
      have hgn : 0 ≤ g t := by dsimp only [g]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hgn]
      change ((max t 0 + lam) ^ (2 : ℕ))⁻¹ ≤ (lam ^ 2)⁻¹
      exact (inv_le_inv₀ (pow_pos (hlam.trans_le ht) 2) (pow_pos hlam 2)).2 hsq
    have hgc : Continuous g := by
      have hc : Continuous (fun t : ℝ => (max t 0 + lam) ^ (2 : ℕ)) :=
        ((continuous_id.max continuous_const).add continuous_const).pow _
      exact hc.inv₀ (fun t => pow_ne_zero _ (ne_of_gt (add_pos_of_nonneg_of_pos (le_max_right t 0) hlam)))
    let bc : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound ⟨g, hgc⟩
      ((lam ^ 2)⁻¹ + (lam ^ 2)⁻¹) (fun x y => calc
        dist (g x) (g y) ≤ dist (g x) 0 + dist 0 (g y) := dist_triangle _ _ _
        _ ≤ _ := by rw [dist_zero_right, dist_comm 0, dist_zero_right]; exact add_le_add (hg x) (hg y))
    have hInt (M : Measure ℝ) (hM : M (Set.Iio 0) = 0) :
        (∫ t, bc t ∂M) = ∫ t, ((t + lam) ^ (2 : ℕ))⁻¹ ∂M := by
      apply integral_congr_ae
      filter_upwards [hAE M hM] with t ht
      change g t = _
      simp [g, max_eq_left ht]
    have hLim : (∫ t, bc t ∂(F : Measure ℝ)) = (mDeriv (-(lam : ℂ))).re := by
      change _ = (ridgeStieltjesDeriv (F : Measure ℝ) (-(lam : ℂ))).re
      rw [ridgeStieltjesDeriv, hRestr _ hF0]
      let bfun := fun t : ℝ => (((t : ℂ) - -(lam : ℂ)) ^ (2 : ℕ))⁻¹
      change _ = Complex.reCLM (∫ t, bfun t ∂(F : Measure ℝ))
      have hbi : Integrable bfun (F : Measure ℝ) := by
        have hbm : Measurable bfun := by dsimp [bfun]; fun_prop
        apply Integrable.of_bound hbm.aestronglyMeasurable ((lam ^ 2)⁻¹)
        filter_upwards [hAE _ hF0] with t ht
        simpa [bfun, g, max_eq_left ht, ← Complex.ofReal_add, ← Complex.ofReal_pow, ← Complex.ofReal_inv] using hg t
      rw [← Complex.reCLM.integral_comp_comm hbi, hInt _ hF0]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change _ = (bfun t).re
        simp [bfun, ← Complex.ofReal_add, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
    filter_upwards [hFG] with ω hω
    rw [← hLim]
    refine (hω.1 bc).congr fun k => ?_
    let S := ridgeSampleCov (A k ω)
    have hS : S.PosSemidef := (Matrix.posSemidef_conjTranspose_mul_self (A k ω)).smul
      (inv_nonneg.mpr (Nat.cast_nonneg (n k)))
    let t := hS.isHermitian.eigenvalues
    let U := hS.isHermitian.eigenvectorUnitary
    let e := Unitary.conjStarAlgAut ℝ (Matrix (Fin (p k)) (Fin (p k)) ℝ) U
    have hRep : S = e (Matrix.diagonal t) := hS.isHermitian.spectral_theorem
    have hDiag : Matrix.diagonal (fun _ : Fin (p k) => lam) = lam • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
    have hQrep : Q k lam ω = e (Matrix.diagonal (fun j => (t j + lam)⁻¹)) := by
      have hShift : S + lam • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) = e (Matrix.diagonal (fun j => t j + lam)) := by
        rw [← Matrix.diagonal_add, map_add, hDiag, map_smul, map_one, ← hRep]
      change (S + lam • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹ = _
      rw [hShift]
      apply Matrix.inv_eq_right_inv
      rw [← map_mul, Matrix.diagonal_mul_diagonal, ← map_one e]
      congr 1
      ext i j
      have ht : 0 < t i + lam := add_pos_of_nonneg_of_pos (hS.eigenvalues_nonneg i) hlam
      by_cases hij : i = j
      · subst j
        simp [Matrix.diagonal_apply, Matrix.one_apply, ht.ne']
      · simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
    have hQ2 : Q k lam ω ^ (2 : ℕ) = e (Matrix.diagonal (fun j => ((t j + lam) ^ (2 : ℕ))⁻¹)) := by
      rw [hQrep, pow_two, ← map_mul, Matrix.diagonal_mul_diagonal]
      simp [pow_two, mul_inv_rev]
    have htr (v : Fin (p k) → ℝ) : (e (Matrix.diagonal v)).trace = ∑ j, v j := by
      let V : Matrix (Fin (p k)) (Fin (p k)) ℝ := ↑U
      have hV : V.conjTranspose * V = 1 := Unitary.coe_star_mul_self U
      change (V * Matrix.diagonal v * V.conjTranspose).trace = _
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, one_mul, Matrix.trace_diagonal]
    change (∫ t', bc t' ∂(ridgeSampleSpectral (A k ω))) = (p k : ℝ)⁻¹ * (Q k lam ω ^ (2 : ℕ)).trace
    rw [hInt _ (hSample0 k ω), hQ2, htr]
    exact hSpectralIntegral hS.isHermitian (fun s : ℝ => ((s + lam) ^ (2 : ℕ))⁻¹)
  /- @proof-region region.root.fedc67919b70 end -/

end Statlib.Imported

