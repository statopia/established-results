import Lean
import ProverJobs.job_48af25df_8e9b_4351_a1f7_effc529831bf.ExternalNodes.Node_dbdcec39d3b54246a75f
import ProverJobs.job_48af25df_8e9b_4351_a1f7_effc529831bf.Vocabulary
import ProverJobs.job_48af25df_8e9b_4351_a1f7_effc529831bf.ProvedNodes
import ProverJobs.job_48af25df_8e9b_4351_a1f7_effc529831bf.Base

namespace PaperProofTasks.job_48af25df_8e9b_4351_a1f7_effc529831bf

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DecorrelatedScore314 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DecorrelatedScore314))
open _root_.PaperProofTasks.job_48af25df_8e9b_4351_a1f7_effc529831bf.Statlib.Imported.DecorrelatedScore314

theorem Theorem_3_14
    {A : ℕ → Type*} [∀ n : ℕ, MeasurableSpace (A n)]
    (p s : ℕ → ℕ)
    (models : (n : ℕ) → Model n (p n) (A n))
    (hSparse : Tendsto (fun n : ℕ => (s n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hNull : ∀ᶠ n : ℕ in atTop, Nonempty ((models n).Null (s n)))
    (hSampling : ∀ n : ℕ, 0 < n → (models n).CorrectSampling)
    (hFitMeas : ∀ n : ℕ, 0 < n → Measurable (models n).betaHat ∧ Measurable (models n).wHat)
    (hPenalizedFit : ∀ n : ℕ, 0 < n → ∀ b : (models n).Null (s n),
      ∀ᵐ x ∂(models n).jointLaw b.val, (models n).IsPenalizedFit x)
    (hDerivatives : ∀ n : ℕ, 0 < n → ∀ b : (models n).Null (s n),
      ∀ᵐ x ∂(models n).jointLaw b.val,
        (models n).HasLikelihoodGradientAt x b.val ∧
        (models n).HasLikelihoodBlockDerivativesAt x (join 0 ((models n).gammaHat x)) ∧
        (models n).HasLikelihoodHessianAt x b.val ∧
        (models n).HasLikelihoodHessianAt x ((models n).betaHat x))
    
    (hInfoMeas : ∀ n : ℕ, 0 < n → ∀ b : (models n).Null (s n),
      ∀ i j : Coordinate (p n), Measurable (fun x : Fin n → A n => (models n).hess x b.val i j))
    (hInfoIntegrable : ∀ n : ℕ, 0 < n → ∀ b : (models n).Null (s n),
      ∀ i j : Coordinate (p n), Integrable (fun x : Fin n → A n => (models n).hess x b.val i j)
        ((models n).jointLaw b.val))
    (hInfoGG : ∀ n : ℕ, 0 < n → ∀ b : (models n).Null (s n), ((models n).infoGG b.val).det ≠ 0)
    (hInfoCompatibility : ∀ n : ℕ, 0 < n → ∀ b : (models n).Null (s n),
      (models n).InformationCompatible b.val)
    (hFittedHessMeas : ∀ n : ℕ, 0 < n →
      Measurable (fun (x : Fin n → A n) (i j : Coordinate (p n)) =>
        (models n).hess x ((models n).betaHat x) i j))
    (hTrueGradMeas : ∀ n : ℕ, 0 < n → ∀ b : (models n).Null (s n),
      Measurable (fun x : Fin n → A n => (models n).grad x b.val))
    (hNoiseGradMeas : ∀ n : ℕ, 0 < n → ∀ b : (models n).Null (s n),
      Measurable (fun x : Fin n → A n => (models n).nuisanceGrad x (join 0 (nuisance b.val))))
    (hNullScoreMeas : ∀ n : ℕ, 0 < n →
      Measurable (fun x : Fin n → A n => (models n).scoreHat x 0))
    (hStatMeas : ∀ n : ℕ, 0 < n → Measurable (models n).uHat ∧
      ∀ b : (models n).Null (s n), Measurable ((models n).oracle b.val))
    (eta1 eta2 eta3 eta4 eta5 : ℕ → ℝ≥0)
    (hEta1 : Tendsto eta1 atTop (𝓝 0)) (hEta2 : Tendsto eta2 atTop (𝓝 0))
    (hEta3 : Tendsto eta3 atTop (𝓝 0)) (hEta4 : Tendsto eta4 atTop (𝓝 0))
    (hEta5 : Tendsto eta5 atTop (𝓝 0))
    
    (hF1 : UniformEventBound models s eta1 (fun n => (models n).F1))
    (hF2 : UniformEventBound models s eta2 (fun n => (models n).F2))
    
    (hF3 : UniformEventBound models s eta3 (fun n => (models n).F3))
    (hF4 : UniformEventBound models s eta4 (fun n => (models n).F4))
    
    (hCLT : UniformGaussian models s (fun n => (models n).oracle))
    (Cprime : ℝ) (hCprime : 0 < Cprime)
    (hPartialInfo : ∀ n : ℕ, 0 < n → ∀ b : (models n).Null (s n),
      Cprime ≤ (models n).partialInfo b.val)
    
    (hF5 : UniformEventBound models s eta5 (fun n => (models n).F5))
    (hRateW : UniformLittleO models s (fun n b => l1 ((models n).wStar b) * (eta5 n : ℝ)))
    (hRateInfo : UniformLittleO models s (fun n b => (eta2 n : ℝ) *
      maxAbs (fun j : Fin (p n) => (models n).info b none (some j))))
    (hRateProducts : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) *
      ((eta2 n : ℝ) * (eta3 n : ℝ) + (eta1 n : ℝ) * (eta4 n : ℝ))) atTop (𝓝 0)) :
    UniformGaussian models s (fun n _ => (models n).uHat)
:= by
  /- @proof-region region.root.a8b73a24b06b begin -/
  have hn : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hProb (n : ℕ) (hn : 0 < n) (b : (models n).Null (s n)) :
      IsProbabilityMeasure ((models n).jointLaw b.val) :=
    (hSampling n hn b.val b.property.1).2.2.2.1
  have hU (n : ℕ) (hn : 0 < n) (b : (models n).Null (s n)) :
      Measurable ((models n).normalizedScore b.val) :=
    ((measurable_const.mul (hNullScoreMeas n hn)).div measurable_const)
  let em : (n : ℕ) → PaperProofTasks.job_paper_eef61787c81343ce92fb8969f884c7f4.Statlib.Imported.DecorrelatedScoreA1.Model n (p n) (A n) :=
    fun n => ⟨(models n).parameterSpace, (models n).reference, (models n).density,
      (models n).jointLaw, (models n).penalty, (models n).tuning,
      (models n).betaHat, (models n).wHat⟩
  have hJ (n : ℕ) (hn : 0 < n) (b : (models n).Null (s n)) :
      (em n).partialInfo b.val = (models n).partialInfo b.val :=
    (hInfoCompatibility n hn b).2.symm
  have hUN (n : ℕ) (hn : 0 < n) (b : (models n).Null (s n)) :
      (em n).normalizedScore b.val = (models n).normalizedScore b.val := by
    unfold PaperProofTasks.job_paper_eef61787c81343ce92fb8969f884c7f4.Statlib.Imported.DecorrelatedScoreA1.Model.normalizedScore
      Model.normalizedScore
    rw [hJ n hn b]
    rfl
  have hA := PaperProofTasks.job_paper_eef61787c81343ce92fb8969f884c7f4.Statlib.Imported.paper_eef61787c81343ce92fb8969f884c7f4
    p s em hSparse (by
      unfold PaperProofTasks.job_paper_eef61787c81343ce92fb8969f884c7f4.Statlib.Imported.DecorrelatedScoreA1.Model.CorrectSampling
      intro n hn b hb
      obtain ⟨hm, hnonneg, hone, hjoint, hind, hid⟩ := hSampling n hn b hb
      exact ⟨⟨hm, hnonneg, hone⟩, hjoint, hind, hid⟩) (by exact hFitMeas) (by exact hPenalizedFit)
    (by
      intro n hn b
      filter_upwards [hDerivatives n hn b, hPenalizedFit n hn b] with x hd hf
      refine ⟨hd.1, hd.2.2.1, ?_, fun i j => hd.2.2.2.1 i (some j)⟩
      unfold PaperProofTasks.job_paper_eef61787c81343ce92fb8969f884c7f4.Statlib.Imported.DecorrelatedScoreA1.Model.HasFiniteLikelihoodAt
      obtain ⟨hm, hnonneg, hone, _⟩ := hSampling n hn _ hf.1
      exact ⟨⟨hm, hnonneg, hone⟩, hf.2.1⟩)
    (by exact hInfoIntegrable) (by exact hInfoGG)
    (by
      intro n hn b
      rw [hUN n hn b]
      exact ⟨(hU n hn b).aemeasurable, ((hStatMeas n hn).2 b).aemeasurable⟩)
    eta1 eta2 eta3 eta4 hEta1 hEta2 hEta3 hEta4
    (by
      obtain ⟨C, hC, hm, ht⟩ := hF1
      exact ⟨C, hC, fun n hn b => (hm n hn b).nullMeasurableSet, ht⟩)
    (by
      obtain ⟨C, hC, hm, ht⟩ := hF2
      exact ⟨C, hC, fun n hn b => (hm n hn b).nullMeasurableSet, ht⟩)
    (by
      obtain ⟨C, hC, hm, ht⟩ := hF3
      exact ⟨C, hC, fun n hn b => (hm n hn b).nullMeasurableSet, ht⟩)
    (by
      obtain ⟨C, hC, hm, ht⟩ := hF4
      exact ⟨C, hC, fun n hn b => (hm n hn b).nullMeasurableSet, ht⟩)
    Cprime hCprime (by
      intro n hn b
      rw [hJ n hn b]
      exact hPartialInfo n hn b) (by exact hCLT)
  have hCLTU : UniformGaussian models s (fun n => (models n).normalizedScore) := by
    have ht := hA.2 (by simpa using hRateProducts)
    unfold UniformGaussian
    unfold PaperProofTasks.job_paper_eef61787c81343ce92fb8969f884c7f4.Statlib.Imported.DecorrelatedScoreA1.UniformGaussian at ht
    apply ht.congr' 
    filter_upwards [hn] with n hn
    congr 1
    funext b
    simp only [hUN n hn b]
    rfl
  obtain ⟨KS, hKS, hSm, hSt⟩ := hA.1
  let R : ℕ → ℝ≥0 := fun n => eta2 n * eta3 n + eta1 n * eta4 n
  let S := fun n (b : (models n).Null (s n)) => (em n).scoreErrorEvent b.val (KS * (R n : ℝ))
  have hSbound (n : ℕ) (b : (models n).Null (s n)) (x : Fin n → A n) (hx : x ∈ S n b) :
      |(models n).scoreHat x 0 - (models n).score x b.val ((models n).wStar b.val)| ≤ KS * (R n : ℝ) := by
    unfold S PaperProofTasks.job_paper_eef61787c81343ce92fb8969f884c7f4.Statlib.Imported.DecorrelatedScoreA1.Model.scoreErrorEvent at hx
    exact hx
  have hFail (E : (n : ℕ) → (models n).Null (s n) → Set (Fin n → A n))
      (hEm : ∀ n : ℕ, 0 < n → ∀ b : (models n).Null (s n),
        NullMeasurableSet (E n b) ((models n).jointLaw b.val))
      (hEt : Tendsto (fun n => ⨅ b, ((models n).jointLaw b.val).real (E n b)) atTop (𝓝 1))
      (eps : ℝ) (heps : 0 < eps) : ∀ᶠ n in atTop, ∀ b : (models n).Null (s n),
        ((models n).jointLaw b.val).real (E n b)ᶜ ≤ eps := by
    filter_upwards [hn, Metric.tendsto_nhds.mp hEt eps heps] with n hnp hnear b
    letI := hProb n hnp b
    have hlow : (⨅ b, ((models n).jointLaw b.val).real (E n b)) ≤
        ((models n).jointLaw b.val).real (E n b) :=
      ciInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact measureReal_nonneg⟩ b
    rw [Real.dist_eq] at hnear
    rw [measureReal_compl₀ (hEm n hnp b)]
    have hu : ((models n).jointLaw b.val).real Set.univ = 1 := by
      simp [measureReal_def]
    rw [hu]
    linarith [neg_lt_of_abs_lt hnear]
  obtain ⟨K2, hK2, h2m, h2t⟩ := hF2
  obtain ⟨K5, hK5, h5m, h5t⟩ := hF5
  let E2 := fun n (b : (models n).Null (s n)) => (models n).F2 b.val (K2 * (eta2 n : ℝ))
  let E5 := fun n (b : (models n).Null (s n)) => (models n).F5 b.val (K5 * (eta5 n : ℝ))
  let D := fun n (b : (models n).Null (s n)) => { x : Fin n → A n |
    (models n).HasLikelihoodGradientAt x b.val ∧
      (models n).MixedBlocksTransposeAt x ((models n).betaHat x) }
  let G := fun n b => E2 n b ∩ (E5 n b ∩ (S n b ∩ D n b))
  have hG : ∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop, ∀ b : (models n).Null (s n),
      (models n).jointLaw b.val (G n b)ᶜ ≤ ENNReal.ofReal eps := by
    intro eps heps
    have hp : 0 < eps / 3 := by positivity
    filter_upwards [hn, hFail E2 (fun n hn b => (h2m n hn b).nullMeasurableSet) h2t _ hp,
      hFail E5 (fun n hn b => (h5m n hn b).nullMeasurableSet) h5t _ hp,
      hFail S hSm hSt _ hp] with n hnp he2 he5 hs b
    letI := hProb n hnp b
    let μ := (models n).jointLaw b.val
    have hd : μ (D n b)ᶜ = 0 := by
      apply ae_iff.mp
      filter_upwards [hDerivatives n hnp b] with x hx
      exact ⟨hx.1, hx.2.2.2.2⟩
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) heps.le).2
    change μ.real (G n b)ᶜ ≤ eps
    have hsub : (G n b)ᶜ ⊆ (E2 n b)ᶜ ∪ ((E5 n b)ᶜ ∪ ((S n b)ᶜ ∪ (D n b)ᶜ)) := by
      classical
      intro x hx
      change ¬ (x ∈ E2 n b ∧ x ∈ E5 n b ∧ x ∈ S n b ∧ x ∈ D n b) at hx
      change x ∉ E2 n b ∨ x ∉ E5 n b ∨ x ∉ S n b ∨ x ∉ D n b
      tauto
    have hdr : μ.real (D n b)ᶜ = 0 := by simp [measureReal_def, hd]
    calc
      _ ≤ μ.real ((E2 n b)ᶜ ∪ ((E5 n b)ᶜ ∪ ((S n b)ᶜ ∪ (D n b)ᶜ))) := measureReal_mono hsub
      _ ≤ μ.real (E2 n b)ᶜ + μ.real ((E5 n b)ᶜ ∪ ((S n b)ᶜ ∪ (D n b)ᶜ)) := measureReal_union_le _ _
      _ ≤ μ.real (E2 n b)ᶜ + (μ.real (E5 n b)ᶜ + (μ.real (S n b)ᶜ + μ.real (D n b)ᶜ)) := by
        apply add_le_add_right
        exact (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
      _ ≤ eps := by
        have h2 := he2 b
        have h5 := he5 b
        have hS := hs b
        change μ.real (E2 n b)ᶜ ≤ eps / 3 at h2
        change μ.real (E5 n b)ᶜ ≤ eps / 3 at h5
        change μ.real (S n b)ᶜ ≤ eps / 3 at hS
        linarith
  obtain ⟨r, hr, hInfo⟩ := partial_information_envelope_3eba11d0 p s models G eta2 eta5 K2 K5
    hEta2 hEta5 hK2.le hK5.le
    (hn.mono fun n hn => hInfoCompatibility n hn)
    (Eventually.of_forall fun n b x hx => ⟨hx.1, hx.2.1, hx.2.2.2.2⟩)
    hRateW hRateInfo
  have hQuad (n : ℕ) (hn : 0 < n) (b : (models n).Null (s n)) :
      (∑ i : Coordinate (p n), (models n).vStar b.val i *
        ((models n).info b.val).mulVec ((models n).vStar b.val) i) =
        (models n).partialInfo b.val := by
    let M := models n
    let I := M.info b.val
    let v := M.vStar b.val
    let w := M.wStar b.val
    let H := M.infoGG b.val
    let a : Nuisance (p n) := fun j => I (some j) none
    have hsol : H.mulVec w = a := by
      change H.mulVec (H⁻¹.mulVec a) = a
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr (hInfoGG n hn b)), Matrix.one_mulVec]
    have hrow (i : Coordinate (p n)) : I.mulVec v i =
        I i none - ∑ j : Fin (p n), I i (some j) * w j := by
      change (∑ k : Coordinate (p n), I i k * v k) = _
      rw [Fintype.sum_option]
      simp [v, Model.vStar, w, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
    have hz (i : Fin (p n)) : I.mulVec v (some i) = 0 := by
      have hi := congrFun hsol i
      change (∑ j : Fin (p n), I (some i) (some j) * w j) = I (some i) none at hi
      rw [hrow, hi, sub_self]
    change (∑ i : Coordinate (p n), v i * I.mulVec v i) = M.partialInfo b.val
    rw [Fintype.sum_option, hrow none]
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
    change 1 * (I none none - ∑ j : Fin (p n), I none (some j) * w j) = _
    rw [one_mul]
    rfl
  have hScore (n : ℕ) (b : Param (p n)) (x : Fin n → A n)
      (hd : (models n).HasLikelihoodGradientAt x b) :
      (∑ i : Coordinate (p n), (models n).vStar b i * (models n).grad x b i) =
        (models n).score x b ((models n).wStar b) := by
    let M := models n
    let e := coordinateLine (0 : Param (p n)) none 1
    have heq : (fun t : ℝ => b + (t - b none) • e) = coordinateLine b none := by
      funext t i
      cases i <;> simp [e, coordinateLine]
    have hl : HasDerivAt (coordinateLine b none) e (b none) := by
      rw [← heq]
      simpa only [one_smul] using ((((hasDerivAt_id (b none)).sub_const (b none)).smul_const e).const_add b)
    have hb : coordinateLine b none (b none) = b := by
      funext i
      cases i <;> simp [coordinateLine]
    have hdiff := hd.2.hasFDerivAt
    have hθ : M.lossPartial x b none = M.grad x b none := by
      have h := (show HasFDerivAt (M.loss x) (fderiv ℝ (M.loss x) b)
          (coordinateLine b none (b none)) from hb.symm ▸ hdiff).comp_hasDerivAt (b none) hl
      exact h.deriv
    let L : Nuisance (p n) →L[ℝ] Param (p n) := ContinuousLinearMap.pi fun i =>
      match i with
      | none => 0
      | some j => ContinuousLinearMap.proj j
    have hL : (fun g : Nuisance (p n) => join (b none) g) = (fun g => join (b none) 0 + L g) := by
      funext g i
      cases i <;> simp [L]
    have hb' : join (b none) (nuisance b) = b := by
      funext i
      cases i <;> rfl
    have hγ (j : Fin (p n)) : M.nuisanceGrad x b j = M.grad x b (some j) := by
      have hj : HasFDerivAt (fun g : Nuisance (p n) => join (b none) g) L (nuisance b) := by
        rw [hL]
        exact L.hasFDerivAt.const_add _
      have h := (show HasFDerivAt (M.loss x) (fderiv ℝ (M.loss x) b)
          (join (b none) (nuisance b)) from hb'.symm ▸ hdiff).comp (nuisance b) hj
      have hf : fderiv ℝ (fun g : Nuisance (p n) => M.loss x (join (b none) g)) (nuisance b) =
          (fderiv ℝ (M.loss x) b).comp L := h.fderiv
      change fderiv ℝ (fun g : Nuisance (p n) => M.loss x (join (b none) g)) (nuisance b)
          (fun k => if k = j then 1 else 0) = _
      rw [hf]
      change fderiv ℝ (M.loss x) b (L (fun k => if k = j then 1 else 0)) = _
      congr 1
      funext i
      cases i <;> simp [L, ContinuousLinearMap.pi_apply, coordinateLine]
    change (∑ i : Coordinate (p n), M.vStar b i * M.grad x b i) = M.score x b (M.wStar b)
    rw [Fintype.sum_option]
    simp [Model.vStar, Model.score, hθ, hγ, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  let Q : ℕ → ℝ := fun n => (KS / Real.sqrt Cprime) * (Real.sqrt (n : ℝ) * (R n : ℝ))
  let q : ℕ → ℝ≥0 := fun n => ⟨Q n, by dsimp [Q]; positivity⟩
  have hq : Tendsto q atTop (𝓝 0) := by
    apply (NNReal.tendsto_coe (x := (0 : ℝ≥0))).mp
    have hR : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (R n : ℝ)) atTop (𝓝 0) := by
      simpa [R] using hRateProducts
    simpa [q, Q] using hR.const_mul (KS / Real.sqrt Cprime)
  obtain ⟨δ, hδ, hδt, hB⟩ := studentization_perturbation_f6f3e7a8 p s models
    (hn.mono fun n hn => hProb n hn) (hn.mono fun n hn => (hStatMeas n hn).2)
    Cprime hCprime (hn.mono fun n hn => hPartialInfo n hn) hCLT G hG r q hr hq (by
      filter_upwards [hn, hInfo] with n hnp hi b x hx
      refine ⟨hi b x hx, ?_⟩
      have hS := hSbound n b x hx.2.2.1
      have hc := Real.sqrt_pos.2 hCprime
      have hj : Real.sqrt Cprime ≤ Real.sqrt ((models n).partialInfo b.val) :=
        Real.sqrt_le_sqrt (hPartialInfo n hnp b)
      have hjp := hc.trans_le hj
      simp only [Model.normalizedScore, Model.oracle, hQuad n hnp b, hScore n b.val x hx.2.2.2.1]
      rw [← sub_div, ← mul_sub, abs_div, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hjp]
      change _ ≤ Q n
      calc
        _ ≤ Real.sqrt (n : ℝ) * (KS * (R n : ℝ)) / Real.sqrt ((models n).partialInfo b.val) := by gcongr
        _ ≤ Real.sqrt (n : ℝ) * (KS * (R n : ℝ)) / Real.sqrt Cprime := by gcongr
        _ = Q n := by dsimp [Q]; ring)
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hΦ (a b : ℝ) (hab : a ≤ b) : normalCDF b - normalCDF a ≤ C * (b - a) := by
    let ν := gaussianReal 0 1
    have he : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := by
      ext x
      change (x ≤ a ∨ a < x ∧ x ≤ b) ↔ x ≤ b
      constructor
      · rintro (hx | hx)
        · exact hx.trans hab
        · exact hx.2
      · intro hx
        rcases le_or_gt x a with hh | hh
        · exact Or.inl hh
        · exact Or.inr ⟨hh, hx⟩
    have hd : Disjoint (Set.Iic a) (Set.Ioc a b) := Set.disjoint_left.mpr fun _ hx hy =>
      (not_lt_of_ge hx) hy.1
    have hAdd : normalCDF b = normalCDF a + ν.real (Set.Ioc a b) := by
      simp only [normalCDF, cdf_eq_real]
      change ν.real (Set.Iic b) = ν.real (Set.Iic a) + ν.real (Set.Ioc a b)
      rw [← he, measureReal_union hd measurableSet_Ioc]
    have hpdf (x : ℝ) : gaussianPDF 0 1 x ≤ ENNReal.ofReal C := by
      change ENNReal.ofReal (gaussianPDFReal 0 1 x) ≤ ENNReal.ofReal C
      apply ENNReal.ofReal_le_ofReal
      rw [gaussianPDFReal_def]
      have hExp : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      simpa [C] using mul_le_mul_of_nonneg_left hExp hC
    have hmass : ν (Set.Ioc a b) ≤ ENNReal.ofReal C * ENNReal.ofReal (b - a) := by
      change gaussianReal 0 1 (Set.Ioc a b) ≤ _
      rw [gaussianReal_apply 0 one_ne_zero]
      calc
        _ ≤ ∫⁻ _ in Set.Ioc a b, ENNReal.ofReal C := lintegral_mono hpdf
        _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
    have hmassR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hmass
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hmassR
    rw [hAdd, add_sub_cancel_left]
    exact hmassR
  let Err := fun n (b : (models n).Null (s n)) (t : ℝ) =>
    |((models n).jointLaw b.val).real {x | (models n).normalizedScore b.val x ≤ t} - normalCDF t|
  have hUT : Tendsto (fun n => ⨆ b, ⨆ t, Err n b t) atTop (𝓝 0) := hCLTU
  have hδC : Tendsto (fun n => C * δ n) atTop (𝓝 0) := by simpa using hδt.const_mul C
  unfold UniformGaussian
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  have hp : 0 < eps / 4 := by positivity
  filter_upwards [hn, hNull, Metric.tendsto_nhds.mp hUT _ hp,
    Metric.tendsto_nhds.mp hδC _ hp, hB _ hp] with n hnp hne hUn hdn hBn
  letI : Nonempty ((models n).Null (s n)) := hne
  have hErr1 (b : (models n).Null (s n)) (t : ℝ) : Err n b t ≤ 1 := by
    letI := hProb n hnp b
    change |((models n).jointLaw b.val).real {x | (models n).normalizedScore b.val x ≤ t} - normalCDF t| ≤ 1
    have h1 : ((models n).jointLaw b.val).real {x | (models n).normalizedScore b.val x ≤ t} ≤ 1 := measureReal_le_one
    have h0 : 0 ≤ ((models n).jointLaw b.val).real {x | (models n).normalizedScore b.val x ≤ t} := measureReal_nonneg
    have hΦ1 : normalCDF t ≤ 1 := cdf_le_one (gaussianReal 0 1) t
    have hΦ0 : 0 ≤ normalCDF t := cdf_nonneg (gaussianReal 0 1) t
    exact abs_le.mpr ⟨by linarith only [h0, hΦ1], by linarith only [h1, hΦ0]⟩
  have hErr (b : (models n).Null (s n)) (t : ℝ) : Err n b t ≤ eps / 4 := by
    have hbdd (c : (models n).Null (s n)) : BddAbove (Set.range (Err n c)) :=
      ⟨1, by rintro _ ⟨v, rfl⟩; exact hErr1 c v⟩
    have hbdd' : BddAbove (Set.range fun c => ⨆ v, Err n c v) :=
      ⟨1, by rintro _ ⟨c, rfl⟩; exact ciSup_le (hErr1 c)⟩
    have ht := (le_ciSup (hbdd b) t).trans (le_ciSup hbdd' b)
    rw [Real.dist_eq, sub_zero] at hUn
    exact ht.trans (abs_lt.mp hUn).2.le
  have hShift : C * δ n ≤ eps / 4 := by
    rw [Real.dist_eq, sub_zero] at hdn
    exact (abs_lt.mp hdn).2.le
  let ErrY := fun (b : (models n).Null (s n)) (t : ℝ) =>
    |((models n).jointLaw b.val).real {x | (models n).uHat x ≤ t} - normalCDF t|
  have hErrY (b : (models n).Null (s n)) (t : ℝ) : ErrY b t ≤ 3 * (eps / 4) := by
    letI := hProb n hnp b
    let μ := (models n).jointLaw b.val
    let U := (models n).normalizedScore b.val
    let Y := (models n).uHat
    let B : Set (Fin n → A n) := {x | δ n ≤ |Y x - U x|}
    let u := fun v : ℝ => μ.real {x | U x ≤ v}
    let y := μ.real {x | Y x ≤ t}
    have hBR : μ.real B ≤ eps / 4 :=
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ B) hp.le).mp (hBn b)
    have hsub1 : {x | Y x ≤ t} ⊆ {x | U x ≤ t + δ n} ∪ B := by
      intro x hx
      change Y x ≤ t at hx
      by_cases hxb : x ∈ B
      · exact Or.inr hxb
      · change ¬ δ n ≤ |Y x - U x| at hxb
        exact Or.inl (show U x ≤ t + δ n by linarith [(abs_lt.mp (lt_of_not_ge hxb)).1])
    have hsub2 : {x | U x ≤ t - δ n} ⊆ {x | Y x ≤ t} ∪ B := by
      intro x hx
      change U x ≤ t - δ n at hx
      by_cases hxb : x ∈ B
      · exact Or.inr hxb
      · change ¬ δ n ≤ |Y x - U x| at hxb
        exact Or.inl (show Y x ≤ t by linarith [(abs_lt.mp (lt_of_not_ge hxb)).2])
    have h1 : y ≤ u (t + δ n) + μ.real B := (measureReal_mono hsub1).trans (measureReal_union_le _ _)
    have h2 : u (t - δ n) ≤ y + μ.real B := (measureReal_mono hsub2).trans (measureReal_union_le _ _)
    have hp1 := (abs_le.mp (hErr b (t + δ n))).2
    have hp2 := (abs_le.mp (hErr b (t - δ n))).1
    change u (t + δ n) - normalCDF (t + δ n) ≤ eps / 4 at hp1
    change -(eps / 4) ≤ u (t - δ n) - normalCDF (t - δ n) at hp2
    have hφ1 := hΦ t (t + δ n) (by linarith [hδ n])
    have hφ2 := hΦ (t - δ n) t (by linarith [hδ n])
    rw [show t + δ n - t = δ n by ring] at hφ1
    rw [show t - (t - δ n) = δ n by ring] at hφ2
    change |y - normalCDF t| ≤ 3 * (eps / 4)
    apply abs_le.mpr
    constructor <;> linarith
  change dist (⨆ b, ⨆ t, ErrY b t) 0 < eps
  rw [Real.dist_eq, sub_zero]
  have hsup : (⨆ b, ⨆ t, ErrY b t) ≤ 3 * (eps / 4) := ciSup_le fun b => ciSup_le (hErrY b)
  obtain ⟨b₀⟩ := hne
  have hbdd (b : (models n).Null (s n)) : BddAbove (Set.range (ErrY b)) :=
    ⟨_, by rintro _ ⟨v, rfl⟩; exact hErrY b v⟩
  have hbdd' : BddAbove (Set.range fun b => ⨆ t, ErrY b t) :=
    ⟨_, by rintro _ ⟨b, rfl⟩; exact ciSup_le (hErrY b)⟩
  have h0 : 0 ≤ (⨆ b, ⨆ t, ErrY b t) :=
    (show 0 ≤ ErrY b₀ 0 from abs_nonneg _).trans ((le_ciSup (hbdd b₀) 0).trans (le_ciSup hbdd' b₀))
  rw [abs_of_nonneg h0]
  linarith
  /- @proof-region region.root.a8b73a24b06b end -/

end

end Statlib.Imported

-- Paper root revision b2f56a77-cd20-4b20-9951-1f9995b1cbc6

