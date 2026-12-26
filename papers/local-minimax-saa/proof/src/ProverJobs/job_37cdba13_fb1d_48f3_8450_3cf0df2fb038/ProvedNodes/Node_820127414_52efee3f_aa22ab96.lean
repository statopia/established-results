import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Vocabulary
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Base
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.ProvedNodes.Node_3106655522_70def463_e6da2fdb
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.ProvedNodes.Node_322161060_92dc1f71_3f2e1756
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.ProvedNodes.Node_3247503478_a148e83f_35e0de88
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.ExternalNodes.Node_a322bd198d9643f48f80



open Filter MeasureTheory Topology
open scoped BigOperators
open Statlib.Imported
open Statlib.Imported.LocalGaussianRegret
open LocalGaussianRegret

open Filter MeasureTheory Topology
open scoped BigOperators
namespace Statlib.Imported
open LocalGaussianRegret

set_option autoImplicit false in
theorem local_minimax_jensen_gap_52efee3f : ∀ (d n : ℕ) (hn : 1 ≤ n) (M : ℝ) (hM : 0 < M) (mu : Vec d)
    (lower upper : ℝ) (hLower : 0 < lower) (hBounds : lower ≤ upper)
    (A : Mat d) (hA : A ∈ covClass d lower upper)
    (Omega : Set (Vec d)) (hCompact : IsCompact Omega)
    (hConvex : Convex ℝ Omega) (hZero : (0 : Vec d) ∈ Omega)
    (wStar : Vec d → Vec d) (hMeasurable : Measurable wStar)
    (hSelected : ∀ z : Vec d, wStar z ∈ LocalGaussianRegret.argmax Omega z),
    let r (v : Vec d) : ℝ :=
      LocalGaussianRegret.support Omega (mu + v) -
        LocalGaussianRegret.support Omega mu - inner ℝ (wStar mu) v
    minimaxRegret Omega n M mu A =
      ⨆ p : Prior d M,
        ∫ q : Vec d × Vec d,
          (r ((Real.sqrt (n : ℝ))⁻¹ • q.1) -
            r ((Real.sqrt (n : ℝ))⁻¹ • posteriorMean p.val A q)) ∂(shiftLaw p.val A) := by
  /- @proof-region region.target-node.session.9ea8ad281a32d40c begin -/
  intro d n hn M hM mu lower upper hLower hBounds A hA Omega hCompact hConvex hZero
    wStar hMeasurable hSelected
  dsimp only
  let B : Set (Vec d) := {t | ‖t‖ ≤ M}
  let Θ : Set (Vec d × Mat d) := B ×ˢ {A}
  have hB : B = Metric.closedBall 0 M := by
    ext t
    exact mem_closedBall_zero_iff.symm
  have hBcompact : IsCompact B := by
    rw [hB]
    exact isCompact_closedBall _ _
  have hΘcompact : IsCompact Θ := hBcompact.prod isCompact_singleton
  have hΘne : Θ.Nonempty := ⟨(0, A), by exact ⟨by change ‖(0 : Vec d)‖ ≤ M; simpa using hM.le, rfl⟩⟩
  have hΘsub : Θ ⊆ {t : Vec d | ‖t‖ ≤ M} ×ˢ covClass d lower upper := by
    intro x hx
    have hxA : x.2 = A := hx.2
    exact ⟨hx.1, hxA.symm ▸ hA⟩
  have hgame :=
    (PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711.Statlib.Imported.paper_da08869728d544f2bae0f7bc264e1711
      d Omega hCompact hConvex hZero n hn M hM mu lower upper hLower hBounds Θ
      hΘne hΘcompact hΘsub Omega ⟨0, hZero⟩ hCompact hConvex (fun _ hx => hx)).1
  let e : Ball d M ≃ Θ :=
    { toFun := fun t => ⟨(t.val, A), t.property, rfl⟩
      invFun := fun t => ⟨t.val.1, t.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun t => Subtype.ext (Prod.ext rfl (show t.val.2 = A from t.property.2).symm) }
  have hgameL : minimaxRegret Omega n M mu A =
      PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711.Statlib.Imported.LocalGaussianRegret.compactMinimaxRegret
        Omega Omega n mu Θ := by
    change (⨅ a : Policy Omega n, ⨆ t : Ball d M,
      expectedRegret Omega n (localMean n mu t.val) A a.val) =
      (⨅ a : Policy Omega n, ⨆ t : Θ,
        expectedRegret Omega n (localMean n mu t.val.1) t.val.2 a.val)
    apply congrArg iInf
    funext a
    let f : Θ → ℝ := fun t =>
      expectedRegret Omega n (localMean n mu t.val.1) t.val.2 a.val
    change (⨆ t : Ball d M, f (e t)) = ⨆ t : Θ, f t
    exact e.iSup_comp (g := f)
  rw [hgameL, hgame]
  let F : Θ → Vec d := fun t => t.val.1
  have hF : Measurable F := measurable_fst.comp measurable_subtype_coe
  have hFB (t : Θ) : F t ∈ B := t.property.1
  have hBm : MeasurableSet B := hBcompact.isClosed.measurableSet
  let transport (P : ProbabilityMeasure Θ) : Prior d M :=
    ⟨P.map hF.aemeasurable, by
      change Measure.map F (P : Measure Θ) Bᶜ = 0
      rw [Measure.map_apply hF hBm.compl]
      have hEmpty : F ⁻¹' Bᶜ = ∅ := by
        ext t
        simpa using hFB t
      rw [hEmpty, measure_empty]⟩
  have hpos : A.PosDef := by
    rcases hA with ⟨hAs, hAq⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · change A.conjTranspose = A
      ext i j
      exact congrFun (congrFun hAs i) j
    · intro x hx
      let v : Vec d := WithLp.toLp 2 x
      have hv : v ≠ 0 := by
        intro he
        apply hx
        exact congrArg (fun w : Vec d => w.ofLp) he
      have hquad : 0 < quadratic A v :=
        (mul_pos hLower (pow_pos (norm_pos_iff.mpr hv) 2)).trans_le (hAq v).1
      simpa only [quadratic, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum,
        mul_assoc, v] using hquad
  classical
  let clip : Vec d → Vec d := B.piecewise id (fun _ => 0)
  have hclip : Measurable clip := measurable_id.piecewise hBm measurable_const
  have hclip_mem (x : Vec d) : clip x ∈ B := by
    by_cases hx : x ∈ B
    · simpa [clip, Set.piecewise, hx] using hx
    · have hz : (0 : Vec d) ∈ B := by change ‖(0 : Vec d)‖ ≤ M; simpa using hM.le
      simpa [clip, Set.piecewise, hx] using hz
  let G : Vec d → Θ := fun x => ⟨(clip x, A), hclip_mem x, rfl⟩
  have hG : Measurable G := (hclip.prodMk measurable_const).subtype_mk
  have hsurj : Function.Surjective transport := by
    intro p
    refine ⟨p.val.map hG.aemeasurable, ?_⟩
    apply Subtype.ext
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map F (Measure.map G (p.val : Measure (Vec d))) = p.val.toMeasure
    rw [Measure.map_map hF hG]
    have hae : ∀ᵐ x ∂(p.val : Measure (Vec d)), x ∈ B := ae_iff.mpr p.property
    have heq : F ∘ G =ᵐ[(p.val : Measure (Vec d))] id := by
      filter_upwards [hae] with x hx
      change clip x = x
      simp [clip, Set.piecewise, hx]
    rw [Measure.map_congr heq, Measure.map_id]
  have hFG (x : Vec d) (hx : x ∈ B) : F (G x) = x := by
    change clip x = x
    simp [clip, Set.piecewise, hx]
  have hGF : Function.LeftInverse G F := by
    intro t
    apply Subtype.ext
    apply Prod.ext
    · exact hFG (F t) (hFB t)
    · exact (show t.val.2 = A from t.property.2).symm
  have hFrange : Set.range F = B := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact hFB t
    · intro hx
      exact ⟨G x, hFG x hx⟩
  have hFemb : MeasurableEmbedding F :=
    MeasurableEmbedding.of_measurable_inverse hF (hFrange.symm ▸ hBm) hG hGF
  let risk (a : Policy Omega n) (t : Vec d) : ℝ :=
    expectedRegret Omega n (localMean n mu t) A a.val
  have hprior (P : ProbabilityMeasure Θ) (a : Policy Omega n) :
      PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711.Statlib.Imported.LocalGaussianRegret.priorRisk
        Omega n mu P a.val = ∫ t, risk a t ∂((transport P).val : Measure (Vec d)) := by
    change (∫ t : Θ, expectedRegret Omega n (localMean n mu t.val.1) t.val.2 a.val ∂(P : Measure Θ)) =
      ∫ t, risk a t ∂Measure.map F (P : Measure Θ)
    rw [hFemb.integral_map]
    apply integral_congr_ae
    filter_upwards [] with t
    have ht : t.val.2 = A := t.property.2
    change expectedRegret Omega n (localMean n mu (F t)) t.val.2 a.val = risk a (F t)
    rw [ht]
  let R (p : Prior d M) : ℝ :=
    ⨅ a : Policy Omega n, ∫ t, risk a t ∂(p.val : Measure (Vec d))
  let gap (p : Prior d M) : ℝ :=
    ∫ q : Vec d × Vec d,
      ((LocalGaussianRegret.support Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • q.1) -
          LocalGaussianRegret.support Omega mu - inner ℝ (wStar mu) ((Real.sqrt (n : ℝ))⁻¹ • q.1)) -
        (LocalGaussianRegret.support Omega (mu + (Real.sqrt (n : ℝ))⁻¹ • posteriorMean p.val A q) -
          LocalGaussianRegret.support Omega mu -
            inner ℝ (wStar mu) ((Real.sqrt (n : ℝ))⁻¹ • posteriorMean p.val A q))) ∂(shiftLaw p.val A)
  have hR (p : Prior d M) : R p = gap p :=
    ambient_prior_bayes_regret_92dc1f71 d n hn M hM mu A hpos Omega hCompact hZero
      wStar hMeasurable hSelected p
  let compactRisk (P : ProbabilityMeasure Θ) : ℝ :=
    ⨅ a : Policy Omega n,
      PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711.Statlib.Imported.LocalGaussianRegret.priorRisk
        Omega n mu P a.val
  change (⨆ P : ProbabilityMeasure Θ, compactRisk P) = ⨆ p : Prior d M, gap p
  refine Function.Surjective.iSup_congr transport hsurj ?_
  intro P
  rw [← hR]
  change R (transport P) = compactRisk P
  unfold R compactRisk
  simp only [hprior]
  /- @proof-region region.target-node.session.9ea8ad281a32d40c end -/

end Statlib.Imported
