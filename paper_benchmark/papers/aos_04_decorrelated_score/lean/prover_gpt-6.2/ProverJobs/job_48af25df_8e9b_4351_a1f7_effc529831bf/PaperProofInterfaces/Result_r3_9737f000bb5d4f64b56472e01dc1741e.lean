import Lean
import ProverJobs.job_paper_eef61787c81343ce92fb8969f884c7f4.Vocabulary
import ProverJobs.job_paper_eef61787c81343ce92fb8969f884c7f4.ProvedNodes
import ProverJobs.job_paper_eef61787c81343ce92fb8969f884c7f4.Base

namespace PaperProofTasks.job_paper_eef61787c81343ce92fb8969f884c7f4

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DecorrelatedScoreA1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DecorrelatedScoreA1))
open _root_.PaperProofTasks.job_paper_eef61787c81343ce92fb8969f884c7f4.Statlib.Imported.DecorrelatedScoreA1

theorem paper_eef61787c81343ce92fb8969f884c7f4
    {A : ℕ → Type*} [∀ n : ℕ, MeasurableSpace (A n)]
    (p s : ℕ → ℕ)
    (models : (n : ℕ) → Model n (p n) (A n))
    (hSparse : Tendsto (fun n : ℕ => (s n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hSampling : ∀ n : ℕ, 0 < n → (models n).CorrectSampling)
    (hFitMeas : ∀ n : ℕ, 0 < n → Measurable (models n).betaHat ∧ Measurable (models n).wHat)
    (hPenalizedFit : ∀ n : ℕ, 0 < n → ∀ b : (models n).Null (s n),
      ∀ᵐ x ∂(models n).jointLaw b.val, (models n).IsPenalizedFit x)
    (hDerivatives : ∀ n : ℕ, 0 < n → ∀ b : (models n).Null (s n),
      ∀ᵐ x ∂(models n).jointLaw b.val,
        (models n).HasLikelihoodGradientAt x b.val ∧
        (models n).HasLikelihoodHessianAt x b.val ∧
        let fit := (models n).betaHat x
        (models n).HasFiniteLikelihoodAt x fit ∧
          ∀ (i : Coordinate (p n)) (j : Fin (p n)),
            (models n).HasLikelihoodSecondPartialAt x fit i (some j))
    (hInfoIntegrable : ∀ n : ℕ, 0 < n → ∀ b : (models n).Null (s n),
      ∀ i j : Coordinate (p n), Integrable (fun x : Fin n → A n => (models n).hess x b.val i j)
        ((models n).jointLaw b.val))
    (hInfoGG : ∀ n : ℕ, 0 < n → ∀ b : (models n).Null (s n), ((models n).infoGG b.val).det ≠ 0)
    (hStatMeas : ∀ n : ℕ, 0 < n → ∀ b : (models n).Null (s n),
      AEMeasurable ((models n).normalizedScore b.val) ((models n).jointLaw b.val) ∧
      AEMeasurable ((models n).oracle b.val) ((models n).jointLaw b.val))
    (eta1 eta2 eta3 eta4 : ℕ → ℝ≥0)
    (hEta1 : Tendsto eta1 atTop (𝓝 0)) (hEta2 : Tendsto eta2 atTop (𝓝 0))
    (hEta3 : Tendsto eta3 atTop (𝓝 0)) (hEta4 : Tendsto eta4 atTop (𝓝 0))
    (hF1 : UniformEventBound models s eta1 (fun n : ℕ => (models n).F1))
    (hF2 : UniformEventBound models s eta2 (fun n : ℕ => (models n).F2))
    (hF3 : UniformEventBound models s eta3 (fun n : ℕ => (models n).F3))
    (hF4 : UniformEventBound models s eta4 (fun n : ℕ => (models n).F4))
    (Cprime : ℝ) (hCprime : 0 < Cprime)
    (hPartialInfo : ∀ n : ℕ, 0 < n → ∀ b : (models n).Null (s n),
      Cprime ≤ (models n).partialInfo b.val)
    (hCLT : UniformGaussian models s (fun n : ℕ => (models n).oracle)) :
    let r : ℕ → ℝ≥0 := fun n : ℕ => eta2 n * eta3 n + eta1 n * eta4 n
    UniformEventBound models s r (fun n : ℕ => (models n).scoreErrorEvent) ∧
      (Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (r n : ℝ)) atTop (𝓝 0) →
        UniformGaussian models s (fun n : ℕ => (models n).normalizedScore))
:= by
  /- @proof-region region.root.c76ac4d04fae begin -/
  classical
  dsimp only
  let r : ℕ → ℝ≥0 := fun n => eta2 n * eta3 n + eta1 n * eta4 n
  change UniformEventBound models s r (fun n => (models n).scoreErrorEvent) ∧
    (Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (r n : ℝ)) atTop (𝓝 0) →
      UniformGaussian models s (fun n => (models n).normalizedScore))
  obtain ⟨c1, hc1, hm1, ht1⟩ := hF1
  obtain ⟨c2, hc2, hm2, ht2⟩ := hF2
  obtain ⟨c3, hc3, hm3, ht3⟩ := hF3
  obtain ⟨c4, hc4, hm4, ht4⟩ := hF4
  let K : ℝ := 1 + c2 * c3 + c1 * c4
  have hK : 0 < K := by dsimp [K]; positivity
  let F := fun (n : ℕ) (b : (models n).Null (s n)) =>
    (models n).F1 b.val (c1 * (eta1 n : ℝ)) ∩
    ((models n).F2 b.val (c2 * (eta2 n : ℝ)) ∩
    ((models n).F3 b.val (c3 * (eta3 n : ℝ)) ∩
      (models n).F4 b.val (c4 * (eta4 n : ℝ))))
  have hProb (n : ℕ) (hn : 0 < n) (b : (models n).Null (s n)) :
      IsProbabilityMeasure ((models n).jointLaw b.val) :=
    (hSampling n hn b.val b.property.1).2.1
  have hRaw (n : ℕ) (b : (models n).Null (s n)) (x : Fin n → A n)
      (hx : x ∈ F n b) :
      |(models n).scoreHat x 0 - (models n).scoreStar b.val x| ≤ K * (r n : ℝ) := by
    rcases hx with ⟨hx1, hx2, hx3, hx4⟩
    refine (score_error_on_rate_event_6d94b3fa (models n) x b.val b.property.2.1
      _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)
      hx1 hx2 hx3 hx4).trans ?_
    have h23 : c2 * c3 ≤ K := by dsimp [K]; nlinarith [mul_pos hc1 hc4]
    have h14 : c1 * c4 ≤ K := by dsimp [K]; nlinarith [mul_pos hc2 hc3]
    have h23' := mul_le_mul_of_nonneg_right h23
      (show 0 ≤ (eta2 n : ℝ) * (eta3 n : ℝ) by positivity)
    have h14' := mul_le_mul_of_nonneg_right h14
      (show 0 ≤ (eta1 n : ℝ) * (eta4 n : ℝ) by positivity)
    push_cast [r]
    linarith only [h23', h14']
  have hOracle (n : ℕ) (hn : 0 < n) (b : (models n).Null (s n)) :
      ∀ᵐ x ∂(models n).jointLaw b.val,
        (models n).oracle b.val x =
          Real.sqrt (n : ℝ) * (models n).scoreStar b.val x /
            Real.sqrt ((models n).partialInfo b.val) := by
    let M := models n
    let v := M.vStar b.val
    let I := M.info b.val
    let w := M.wStar b.val
    let c : Nuisance (p n) := fun j => I (some j) none
    have hsymm (j : Fin (p n)) : I none (some j) = I (some j) none := by
      apply integral_congr_ae
      filter_upwards [hDerivatives n hn b] with x hx
      exact hx.2.1.2 j
    have hBw : (M.infoGG b.val).mulVec w = c := by
      change (M.infoGG b.val).mulVec ((M.infoGG b.val)⁻¹.mulVec c) = c
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hInfoGG n hn b)),
        Matrix.one_mulVec]
    have hIvSome (i : Fin (p n)) : I.mulVec v (some i) = 0 := by
      have hi := congrFun hBw i
      change (∑ j : Fin (p n), I (some i) (some j) * w j) = c i at hi
      change (∑ j : Coordinate (p n), I (some i) j * v j) = 0
      rw [Fintype.sum_option]
      simp only [v, Model.vStar, DecorrelatedScoreA1.join, mul_one, mul_neg, Finset.sum_neg_distrib]
      change c i + -(∑ j : Fin (p n), I (some i) (some j) * w j) = 0
      rw [hi]; ring
    have hIvNone : I.mulVec v none = M.partialInfo b.val := by
      change (∑ j : Coordinate (p n), I none j * v j) = _
      rw [Fintype.sum_option]
      simp only [v, Model.vStar, DecorrelatedScoreA1.join, mul_neg, Finset.sum_neg_distrib, hsymm,
        Model.partialInfo, sub_eq_add_neg, I, mul_comm, one_mul]
    have hDenom : (∑ i : Coordinate (p n), v i * I.mulVec v i) = M.partialInfo b.val := by
      rw [Fintype.sum_option]
      rw [hIvNone]
      simp only [hIvSome, mul_zero, Finset.sum_const_zero, add_zero]
      change 1 * M.partialInfo b.val = M.partialInfo b.val
      exact one_mul _
    filter_upwards [hDerivatives n hn b] with x hx
    have hD := hx.1.2.hasFDerivAt
    have hPart : M.lossPartial x b.val none = M.grad x b.val none := by
      have hLine : HasDerivAt (coordinateLine b.val none)
          (coordinateLine (0 : Param (p n)) none 1) (b.val none) := by
        apply hasDerivAt_pi.mpr
        intro i
        cases i with
        | none => simpa [coordinateLine] using hasDerivAt_id (b.val none)
        | some j => simpa [coordinateLine] using hasDerivAt_const (b.val none) (b.val (some j))
      have hAt : coordinateLine b.val none (b.val none) = b.val := by
        ext i; cases i <;> simp [coordinateLine]
      have hD' : HasFDerivAt (M.loss x) (fderiv ℝ (M.loss x) b.val)
          (coordinateLine b.val none (b.val none)) := by rw [hAt]; exact hD
      exact (hD'.comp_hasDerivAt (b.val none) hLine).deriv
    let L : Nuisance (p n) →L[ℝ] Param (p n) := ContinuousLinearMap.pi
      (fun i : Coordinate (p n) => match i with
        | none => (0 : Nuisance (p n) →L[ℝ] ℝ)
        | some j => ContinuousLinearMap.proj j)
    have hJoin : HasFDerivAt (DecorrelatedScoreA1.join (b.val none)) L (nuisance b.val) := by
      apply hasFDerivAt_pi.mpr
      intro i
      cases i with
      | none => exact hasFDerivAt_const (b.val none) (nuisance b.val)
      | some j => exact (ContinuousLinearMap.proj j : Nuisance (p n) →L[ℝ] ℝ).hasFDerivAt
    have hJoinAt : DecorrelatedScoreA1.join (b.val none) (nuisance b.val) = b.val := by
      ext i; cases i <;> rfl
    have hNuis (j : Fin (p n)) : M.nuisanceGrad x b.val j = M.grad x b.val (some j) := by
      have hD' : HasFDerivAt (M.loss x) (fderiv ℝ (M.loss x) b.val)
          (DecorrelatedScoreA1.join (b.val none) (nuisance b.val)) := by rw [hJoinAt]; exact hD
      have hComp := hD'.comp (nuisance b.val) hJoin
      unfold Model.nuisanceGrad Model.grad
      rw [show (fun g : Nuisance (p n) => M.loss x (DecorrelatedScoreA1.join (b.val none) g)) =
        M.loss x ∘ DecorrelatedScoreA1.join (b.val none) from rfl, hComp.fderiv]
      simp only [ContinuousLinearMap.comp_apply]
      congr 1
      ext i
      cases i <;> simp [L, coordinateLine]
    have hNumer : (∑ i : Coordinate (p n), v i * M.grad x b.val i) = M.scoreStar b.val x := by
      rw [Fintype.sum_option]
      simp only [v, Model.vStar, DecorrelatedScoreA1.join, one_mul, neg_mul, Finset.sum_neg_distrib,
        Model.scoreStar, Model.score, hPart, hNuis, sub_eq_add_neg]
    change Real.sqrt (n : ℝ) * (∑ i : Coordinate (p n), v i * M.grad x b.val i) /
      Real.sqrt (∑ i : Coordinate (p n), v i * I.mulVec v i) = _
    rw [hNumer, hDenom]
  have hPos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hCompl {n : ℕ} (hn : 0 < n) (b : (models n).Null (s n))
      {E : Set (Fin n → A n)} (hE : NullMeasurableSet E ((models n).jointLaw b.val)) :
      ((models n).jointLaw b.val).real E + ((models n).jointLaw b.val).real Eᶜ = 1 := by
    let μ := (models n).jointLaw b.val
    letI : IsProbabilityMeasure μ := hProb n hn b
    have he := congrArg ENNReal.toReal (measure_add_measure_compl₀ hE)
    change (μ E + μ Eᶜ).toReal = (μ Set.univ).toReal at he
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at he
    simpa [Measure.real] using he
  have hOneRate (E : (n : ℕ) → (models n).Null (s n) → Set (Fin n → A n))
      (hm : ∀ n : ℕ, 0 < n → ∀ b : (models n).Null (s n),
        NullMeasurableSet (E n b) ((models n).jointLaw b.val))
      (ht : Tendsto (fun n : ℕ => ⨅ b : (models n).Null (s n),
        ((models n).jointLaw b.val).real (E n b)) atTop (𝓝 1))
      (d : ℝ) (hd : 0 < d) : ∀ᶠ n : ℕ in atTop, ∀ b : (models n).Null (s n),
        ((models n).jointLaw b.val).real (E n b)ᶜ < d := by
    filter_upwards [hPos, (tendsto_order.mp ht).1 (1 - d) (by linarith)] with n hn hlow b
    have hle : (⨅ b : (models n).Null (s n), ((models n).jointLaw b.val).real (E n b)) ≤
        ((models n).jointLaw b.val).real (E n b) := by
      apply ciInf_le
      exact ⟨0, by rintro _ ⟨j, rfl⟩; exact measureReal_nonneg⟩
    linarith [hCompl hn b (hm n hn b)]
  have hTail (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      ∀ b : (models n).Null (s n), ((models n).jointLaw b.val).real (F n b)ᶜ < ε := by
    have hε4 : 0 < ε / 4 := by positivity
    filter_upwards [
      hOneRate (fun n b => (models n).F1 b.val (c1 * (eta1 n : ℝ))) hm1 ht1 _ hε4,
      hOneRate (fun n b => (models n).F2 b.val (c2 * (eta2 n : ℝ))) hm2 ht2 _ hε4,
      hOneRate (fun n b => (models n).F3 b.val (c3 * (eta3 n : ℝ))) hm3 ht3 _ hε4,
      hOneRate (fun n b => (models n).F4 b.val (c4 * (eta4 n : ℝ))) hm4 ht4 _ hε4]
      with n h1 h2 h3 h4 b
    let μ := (models n).jointLaw b.val
    let U1 := ((models n).F1 b.val (c1 * (eta1 n : ℝ)))ᶜ
    let U2 := ((models n).F2 b.val (c2 * (eta2 n : ℝ)))ᶜ
    let U3 := ((models n).F3 b.val (c3 * (eta3 n : ℝ)))ᶜ
    let U4 := ((models n).F4 b.val (c4 * (eta4 n : ℝ)))ᶜ
    have he : (F n b)ᶜ = U1 ∪ (U2 ∪ (U3 ∪ U4)) := by
      ext x
      simp [F, U1, U2, U3, U4]
      tauto
    have hh1 : μ.real U1 < ε / 4 := h1 b
    have hh2 : μ.real U2 < ε / 4 := h2 b
    have hh3 : μ.real U3 < ε / 4 := h3 b
    have hh4 : μ.real U4 < ε / 4 := h4 b
    rw [he]
    linarith only [hh1, hh2, hh3, hh4,
      measureReal_union_le (μ := μ) U1 (U2 ∪ (U3 ∪ U4)),
      measureReal_union_le (μ := μ) U2 (U3 ∪ U4),
      measureReal_union_le (μ := μ) U3 U4]
  have hNonempty : ∀ᶠ n : ℕ in atTop, Nonempty ((models n).Null (s n)) := by
    filter_upwards [(tendsto_order.mp ht1).1 0 zero_lt_one] with n hn
    by_contra he
    haveI : IsEmpty ((models n).Null (s n)) := ⟨fun b => he ⟨b⟩⟩
    rw [Real.iInf_of_isEmpty] at hn
    exact (lt_irrefl 0) hn
  let E := fun (n : ℕ) (b : (models n).Null (s n)) =>
    (models n).scoreErrorEvent b.val (K * (r n : ℝ))
  have hE (n : ℕ) (hn : 0 < n) (b : (models n).Null (s n)) :
      NullMeasurableSet (E n b) ((models n).jointLaw b.val) := by
    let M := models n
    let μ := M.jointLaw b.val
    let a := Real.sqrt (n : ℝ)
    let d := Real.sqrt (M.partialInfo b.val)
    have ha : 0 < a := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hd : 0 < d := Real.sqrt_pos.mpr (hCprime.trans_le (hPartialInfo n hn b))
    have hMeas := hStatMeas n hn b
    have hScaled : AEMeasurable (fun x =>
        (M.normalizedScore b.val x - M.oracle b.val x) * (d / a)) μ :=
      (hMeas.1.sub hMeas.2).mul_const _
    have hDiff : AEMeasurable (fun x => M.scoreHat x 0 - M.scoreStar b.val x) μ := by
      refine hScaled.congr ?_
      filter_upwards [hOracle n hn b] with x hx
      change M.oracle b.val x = a * M.scoreStar b.val x / d at hx
      change (a * M.scoreHat x 0 / d - M.oracle b.val x) * (d / a) = _
      rw [hx]
      field_simp [ha.ne', hd.ne']
    exact hDiff.abs.nullMeasurable (measurableSet_Iic (a := K * (r n : ℝ)))
  constructor
  · refine ⟨K, hK, hE, ?_⟩
    change Tendsto (fun n : ℕ => ⨅ b : (models n).Null (s n),
      ((models n).jointLaw b.val).real (E n b)) atTop (𝓝 1)
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have hd : 0 < (1 - a) / 2 := by linarith
      filter_upwards [hPos, hNonempty, hTail _ hd] with n hn hb ht
      letI : Nonempty ((models n).Null (s n)) := hb
      have hle : 1 - (1 - a) / 2 ≤ ⨅ b : (models n).Null (s n),
          ((models n).jointLaw b.val).real (E n b) := by
        apply le_ciInf
        intro b
        letI := hProb n hn b
        have hs : (E n b)ᶜ ⊆ (F n b)ᶜ :=
          Set.compl_subset_compl.mpr (fun x hx => hRaw n b x hx)
        have hl := measureReal_mono (μ := (models n).jointLaw b.val) hs
        linarith [hCompl hn b (hE n hn b), ht b]
      linarith
    · intro a ha
      filter_upwards [hPos, hNonempty] with n hn hb
      obtain ⟨b⟩ := hb
      letI := hProb n hn b
      have hle : (⨅ b : (models n).Null (s n), ((models n).jointLaw b.val).real (E n b)) ≤
          ((models n).jointLaw b.val).real (E n b) :=
        ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact measureReal_nonneg⟩ b
      exact hle.trans_lt (measureReal_le_one.trans_lt ha)
  · intro hRate
    let q : ℕ → ℝ := fun n => K * (Real.sqrt (n : ℝ) * (r n : ℝ)) / Real.sqrt Cprime
    have hq (n : ℕ) : 0 ≤ q n := by dsimp [q]; positivity
    have hqLim : Tendsto q atTop (𝓝 0) := by
      simpa [q] using (hRate.const_mul K).div_const (Real.sqrt Cprime)
    let G := fun (n : ℕ) (b : (models n).Null (s n)) => F n b ∩
      {x | (models n).oracle b.val x = Real.sqrt (n : ℝ) * (models n).scoreStar b.val x /
        Real.sqrt ((models n).partialInfo b.val)}
    have hG (n : ℕ) (hn : 0 < n) (b : (models n).Null (s n)) :
        ((models n).jointLaw b.val).real (G n b)ᶜ ≤
          ((models n).jointLaw b.val).real (F n b)ᶜ := by
      let μ := (models n).jointLaw b.val
      let H : Set (Fin n → A n) := {x | (models n).oracle b.val x =
        Real.sqrt (n : ℝ) * (models n).scoreStar b.val x / Real.sqrt ((models n).partialInfo b.val)}
      have hNull : μ Hᶜ = 0 := ae_iff.mp (hOracle n hn b)
      have hEq : (G n b)ᶜ = (F n b)ᶜ ∪ Hᶜ := by
        ext x
        change ¬ (x ∈ F n b ∧ x ∈ H) ↔ ¬ x ∈ F n b ∨ ¬ x ∈ H
        tauto
      rw [hEq]
      have hUnion := measureReal_union_le (μ := μ) (F n b)ᶜ Hᶜ
      simpa [Measure.real, hNull] using hUnion
    have hClose (n : ℕ) (hn : 0 < n) (b : (models n).Null (s n))
        (x : Fin n → A n) (hx : x ∈ G n b) :
        |(models n).normalizedScore b.val x - (models n).oracle b.val x| ≤ q n := by
      let a := Real.sqrt (n : ℝ)
      let d := Real.sqrt ((models n).partialInfo b.val)
      have ha : 0 ≤ a := Real.sqrt_nonneg _
      have hd0 : 0 < Real.sqrt Cprime := Real.sqrt_pos.mpr hCprime
      have hd : Real.sqrt Cprime ≤ d := Real.sqrt_le_sqrt (hPartialInfo n hn b)
      have hor : (models n).oracle b.val x = a * (models n).scoreStar b.val x / d := hx.2
      change |a * (models n).scoreHat x 0 / d - (models n).oracle b.val x| ≤ q n
      rw [hor, div_sub_div_same, ← mul_sub, abs_div, abs_mul, abs_of_nonneg ha,
        abs_of_nonneg (hd0.le.trans hd)]
      calc
        a * |(models n).scoreHat x 0 - (models n).scoreStar b.val x| / d ≤
            a * (K * (r n : ℝ)) / d :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hRaw n b x hx.1) ha) (hd0.le.trans hd)
        _ ≤ a * (K * (r n : ℝ)) / Real.sqrt Cprime :=
          div_le_div_of_nonneg_left (by positivity) hd0 hd
        _ = q n := by dsimp [q, a]; ring
    let D := fun (n : ℕ) (b : (models n).Null (s n)) (Y : (Fin n → A n) → ℝ) (t : ℝ) =>
      |((models n).jointLaw b.val).real {x | Y x ≤ t} - normalCDF t|
    have hDle (n : ℕ) (hn : 0 < n) (b : (models n).Null (s n))
        (Y : (Fin n → A n) → ℝ) (t : ℝ) : D n b Y t ≤ 1 := by
      letI := hProb n hn b
      have hp0 : 0 ≤ ((models n).jointLaw b.val).real {x | Y x ≤ t} := measureReal_nonneg
      have hp1 : ((models n).jointLaw b.val).real {x | Y x ≤ t} ≤ 1 := measureReal_le_one
      have hg0 : 0 ≤ normalCDF t := cdf_nonneg _ _
      have hg1 : normalCDF t ≤ 1 := cdf_le_one _ _
      change |((models n).jointLaw b.val).real {x | Y x ≤ t} - normalCDF t| ≤ 1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hSupLe (n : ℕ) (hn : 0 < n) (b : (models n).Null (s n))
        (Y : (Fin n → A n) → ℝ) : (⨆ t : ℝ, D n b Y t) ≤ 1 :=
      ciSup_le (hDle n hn b Y)
    have hPoint (n : ℕ) (hn : 0 < n)
        (Y : (b : (models n).Null (s n)) → (Fin n → A n) → ℝ)
        (b : (models n).Null (s n)) (t : ℝ) :
        D n b (Y b) t ≤ ⨆ j : (models n).Null (s n), ⨆ u : ℝ, D n j (Y j) u := by
      have h1 : D n b (Y b) t ≤ ⨆ u : ℝ, D n b (Y b) u :=
        le_ciSup ⟨1, by rintro _ ⟨u, rfl⟩; exact hDle n hn b (Y b) u⟩ t
      have hbdd : BddAbove (Set.range (fun j : (models n).Null (s n) =>
          ⨆ u : ℝ, D n j (Y j) u)) :=
        ⟨1, by rintro _ ⟨j, rfl⟩; exact hSupLe n hn j (Y j)⟩
      exact h1.trans (le_ciSup hbdd b)
    change Tendsto (fun n : ℕ => ⨆ b : (models n).Null (s n), ⨆ t : ℝ,
      D n b ((models n).normalizedScore b.val) t) atTop (𝓝 0)
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [hPos, hNonempty] with n hn hb
      obtain ⟨b⟩ := hb
      have hz : 0 ≤ D n b ((models n).normalizedScore b.val) 0 := abs_nonneg _
      exact ha.trans_le (hz.trans (hPoint n hn (fun j => (models n).normalizedScore j.val) b 0))
    · intro ε hε
      let d : ℝ := ε / 4
      have hd : 0 < d := by dsimp [d]; positivity
      have hCLT' : Tendsto (fun n : ℕ => ⨆ b : (models n).Null (s n), ⨆ t : ℝ,
        D n b ((models n).oracle b.val) t) atTop (𝓝 0) := hCLT
      have hqLim' : Tendsto (fun n => q n / Real.sqrt (2 * Real.pi)) atTop (𝓝 0) := by
        simpa using hqLim.div_const (Real.sqrt (2 * Real.pi))
      filter_upwards [hPos, hNonempty, hTail d hd, (tendsto_order.mp hCLT').2 d hd,
        (tendsto_order.mp hqLim').2 d hd] with n hn hb hF hZ hQ
      letI : Nonempty ((models n).Null (s n)) := hb
      have hBd : (⨆ b : (models n).Null (s n), ⨆ t : ℝ,
          D n b ((models n).normalizedScore b.val) t) ≤ 3 * d := by
        apply ciSup_le
        intro b
        apply ciSup_le
        intro t
        let μ := (models n).jointLaw b.val
        letI : IsProbabilityMeasure μ := hProb n hn b
        have hz (u : ℝ) : D n b ((models n).oracle b.val) u ≤ d :=
          (hPoint n hn (fun j => (models n).oracle j.val) b u).trans hZ.le
        have hs := gaussian_cdf_shift_on_event_fc934b40 μ
          ((models n).normalizedScore b.val) ((models n).oracle b.val) (G n b) (q n) d
          (hq n) hd.le (hClose n hn b) hz t
        change D n b ((models n).normalizedScore b.val) t ≤
          d + q n / Real.sqrt (2 * Real.pi) + μ.real (G n b)ᶜ at hs
        have hGt : μ.real (G n b)ᶜ < d := (hG n hn b).trans_lt (hF b)
        linarith only [hs, hGt, hQ]
      exact hBd.trans_lt (by dsimp [d]; linarith)
  /- @proof-region region.root.c76ac4d04fae end -/

end

end Statlib.Imported

-- Paper root revision 75a9ae3b-0bda-401a-a778-d82138a18934

