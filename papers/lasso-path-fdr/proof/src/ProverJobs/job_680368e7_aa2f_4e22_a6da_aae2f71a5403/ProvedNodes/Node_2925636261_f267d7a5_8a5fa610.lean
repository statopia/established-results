import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_1929077745_c193304f_9fa0c521
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_2833335878_d17efaf6_b0cea8ea
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_2947933582_9060462b_be6e4212
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_713255634_9242fb52_0fbd3e14
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_857842466_5d24d087_205515ea

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403




open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem noiseless_compact_transfer_f267d7a5 : ∀ (delta eps : ℝ) (hDelta : 0 < delta) (hEpsPos : 0 < eps) (hEpsLt : eps < 1)
    (n p : ℕ → ℕ) (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (prior : Measure ℝ) (hPrior : LassoPrior eps prior)
    (fitPath : ∀ m : ℕ, LassoPath (n m) (p m)),
    let law0 := fun m : ℕ => lassoWorkingLaw (n m) (p m) prior 0
    let joint : Measure (ℝ × ℝ) := prior.prod (gaussianReal 0 1)
    let soft := Statlib.HighDim.MatrixAnalysis.soft
    let selection := fun (a t : ℝ) =>
      joint.real {bw : ℝ × ℝ | a * t < |bw.1 + t * bw.2|}
    let calibrated := fun (s : ℝ≥0) (lam : ℝ) (z : ℝ × ℝ) =>
      let a := z.1
      let t := z.2
      0 < a ∧ 0 < t ∧
        t ^ 2 = (s : ℝ) ^ 2 +
          (∫ bw : ℝ × ℝ, (soft (bw.1 + t * bw.2) (a * t) - bw.1) ^ 2 ∂joint) / delta ∧
        lam = a * t * (1 - selection a t / delta)
    ∃ f0 d0 : ℝ → ℝ,
      ContinuousOn f0 (Set.Ioi (0 : ℝ)) ∧ ContinuousOn d0 (Set.Ioi (0 : ℝ)) ∧
      (∀ lo hi e0 : ℝ, 0 < lo → lo ≤ hi → 0 < e0 →
        ∃ E : ∀ m : ℕ, Set (LassoSample (n m) (p m)),
          (∀ m : ℕ, MeasurableSet (E m)) ∧
          Tendsto (fun m : ℕ => (law0 m).real (E m)) atTop (𝓝 (1 : ℝ)) ∧
          (∀ (m : ℕ) (sample : LassoSample (n m) (p m)), sample ∈ E m →
            ∀ lam : ℝ, lam ∈ Set.Icc lo hi →
              let selected := lassoSupport ((fitPath m).fit sample.1 (lassoResponse sample) lam)
              let signal := lassoSupport sample.2.1
              |((selected \ signal).card : ℝ) / (p m : ℝ) - f0 lam| ≤ e0 ∧
              |((selected ∩ signal).card : ℝ) / (p m : ℝ) - d0 lam| ≤ e0)) ∧
      (∀ (lam : ℝ) (s : ℕ → ℝ≥0) (ell : ℕ → ℝ),
        0 < lam → (∀ i : ℕ, 0 < s i) → (∀ i : ℕ, 0 < ell i) →
        Tendsto s atTop (𝓝 (0 : ℝ≥0)) → Tendsto ell atTop (𝓝 lam) →
        let clusters : Set (ℝ × ℝ) := {z | ∃ states : ℕ → ℝ × ℝ,
          (∀ i : ℕ, calibrated (s i) (ell i) (states i)) ∧ MapClusterPt z atTop states}
        clusters.Nonempty ∧
          ∀ z : ℝ × ℝ, z ∈ clusters →
            calibrated 0 lam z ∧
            f0 lam = 2 * (1 - eps) * lassoPhi (-z.1) ∧
            d0 lam = joint.real {bw : ℝ × ℝ | bw.1 ≠ 0 ∧ z.1 * z.2 < |bw.1 + z.2 * bw.2|}) := by
  /- @proof-region region.target-node.session.4cd756a4a6d11500 begin -/
  classical
  intro delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio prior hPrior fitPath
  intro law0 joint soft selection calibrated
  have hAnchor := fun s hs ell hEll => noisy_anchor_bands_c193304f delta eps hDelta
    hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio prior hPrior s hs fitPath ell hEll
  have hExists (s : ℝ≥0) (ell : ℝ) (hs : 0 < s) (hell : 0 < ell) :
      ∃ z : ℝ × ℝ, calibrated s ell z ∧ ∀ w : ℝ × ℝ, calibrated s ell w → w = z := by
    obtain ⟨a, t, hcal, _, huniq, _⟩ := hAnchor s hs ell hell
    exact ⟨(a, t), hcal, huniq⟩
  let state : (ℝ≥0 × ℝ) → ℝ × ℝ := fun q =>
    if h : 0 < q.1 ∧ 0 < q.2 then Classical.choose (hExists q.1 q.2 h.1 h.2) else (0, 0)
  have hState (s : ℝ≥0) (ell : ℝ) (hs : 0 < s) (hell : 0 < ell) :
      calibrated s ell (state (s, ell)) ∧
        ∀ z : ℝ × ℝ, calibrated s ell z → z = state (s, ell) := by
    simpa only [state, dif_pos (show 0 < (s, ell).1 ∧ 0 < (s, ell).2 from ⟨hs, hell⟩)]
      using Classical.choose_spec (hExists s ell hs hell)
  obtain ⟨hWindow, _, _⟩ := state_compactness_5d24d087 delta eps hDelta hEpsPos
    hEpsLt prior hPrior state hState
  have hModel := fun s => model_kkt_tail_9242fb52 delta eps hDelta hEpsPos hEpsLt
    n p hnPos hpPos hn hp hRatio prior hPrior s fitPath
  let counts (m : ℕ) (sample : LassoSample (n m) (p m)) (ell : ℝ) : ℝ × ℝ :=
    let S := lassoSupport ((fitPath m).fit sample.1 (lassoResponse sample) ell)
    let T := lassoSupport sample.2.1
    (((S \ T).card : ℝ) / (p m : ℝ), ((S ∩ T).card : ℝ) / (p m : ℝ))
  let rates (z : ℝ × ℝ) : ℝ × ℝ :=
    (2 * (1 - eps) * lassoPhi (-z.1),
      joint.real {bw : ℝ × ℝ | bw.1 ≠ 0 ∧ z.1 * z.2 < |bw.1 + z.2 * bw.2|})
  have hCompare := lasso_small_noise_anchor_comparison_9060462b delta eps hDelta
    hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio prior hPrior fitPath
  let clusters (s : ℕ → ℝ≥0) (ell : ℕ → ℝ) : Set (ℝ × ℝ) :=
    {z | ∃ states : ℕ → ℝ × ℝ,
      (∀ i, calibrated (s i) (ell i) (states i)) ∧ MapClusterPt z atTop states}
  have hClusters (lam : ℝ) (s : ℕ → ℝ≥0) (ell : ℕ → ℝ)
      (hl : 0 < lam) (hs : ∀ i, 0 < s i) (he : ∀ i, 0 < ell i)
      (hs0 : Tendsto s atTop (𝓝 0)) (hel : Tendsto ell atTop (𝓝 lam)) :
      (clusters s ell).Nonempty ∧ ∀ z ∈ clusters s ell, calibrated 0 lam z := by
    have hH : lam / 2 ≤ 2 * lam := by linarith
    let window := Set.Ioc (0 : ℝ≥0) 1 ×ˢ Set.Icc (lam / 2) (2 * lam)
    have hw : ∀ᶠ i in atTop, (s i, ell i) ∈ window := by
      have h1 := hs0.eventually (Iio_mem_nhds (show (0 : ℝ≥0) < 1 by norm_num))
      have h2 := hel.eventually (Ioo_mem_nhds (show lam / 2 < lam by linarith)
        (show lam < 2 * lam by linarith))
      filter_upwards [h1, h2] with i hi hj
      exact ⟨⟨hs i, hi.le⟩, ⟨hj.1.le, hj.2.le⟩⟩
    obtain ⟨⟨a₁, a₂, t₁, t₂, _, _, _, _, _, _, hBounds⟩, hClosure⟩ :=
      hWindow 1 (lam / 2) (2 * lam) (by norm_num) (by linarith) hH
    let states : ℕ → ℝ × ℝ := fun i => state (s i, ell i)
    have hcal i : calibrated (s i) (ell i) (states i) :=
      (hState (s i) (ell i) (hs i) (he i)).1
    have hb : ∀ᶠ i in atTop, states i ∈ Set.Icc a₁ a₂ ×ˢ Set.Icc t₁ t₂ :=
      hw.mono fun _ hi => (hBounds _ hi).1
    have hc : IsCompact (Set.Icc a₁ a₂ ×ˢ Set.Icc t₁ t₂) := by
      exact (by exact isCompact_Icc : IsCompact (Set.Icc a₁ a₂)).prod
        (by exact isCompact_Icc : IsCompact (Set.Icc t₁ t₂))
    obtain ⟨z, _, hz⟩ := hc.exists_mapClusterPt_of_frequently hb.frequently
    refine ⟨⟨z, states, hcal, hz⟩, ?_⟩
    rintro z ⟨us, hu, hz⟩
    have heq (i : ℕ) : us i = states i :=
      (hState (s i) (ell i) (hs i) (he i)).2 _ (hu i)
    have hGraph : ((0, lam), z) ∈ closure
        {w : (ℝ≥0 × ℝ) × (ℝ × ℝ) | w.1 ∈ window ∧ w.2 = state w.1} := by
      apply mem_closure_iff.mpr
      intro o ho hzo
      have hN := ho.mem_nhds hzo
      rw [nhds_prod_eq] at hN
      obtain ⟨u, huN, v, hvN, huv⟩ := Filter.mem_prod_iff.mp hN
      have hq := (hs0.prodMk_nhds hel).eventually huN
      obtain ⟨i, hi, hqi, hwi⟩ := ((mapClusterPt_iff_frequently.mp hz v hvN).and_eventually
        (hq.and hw)).exists
      refine ⟨((s i, ell i), us i), huv ⟨hqi, hi⟩, hwi, heq i⟩
    exact (hClosure (0, lam) z hGraph).1
  letI : IsProbabilityMeasure prior := hPrior.1
  letI (m : ℕ) : IsProbabilityMeasure (law0 m) := by
    change IsProbabilityMeasure (lassoWorkingLaw (n m) (p m) prior 0)
    unfold lassoWorkingLaw
    infer_instance
  let Event := ∀ m : ℕ, Set (LassoSample (n m) (p m))
  let Good (E : Event) : Prop := (∀ m, MeasurableSet (E m)) ∧
    Tendsto (fun m => (law0 m).real (E m)) atTop (𝓝 1)
  have hInter (E F : Event) (hE : Good E) (hF : Good F) :
      Good (fun m => E m ∩ F m) := by
    refine ⟨fun m => (hE.1 m).inter (hF.1 m), tendsto_order.mpr ⟨?_, ?_⟩⟩
    · intro a ha
      have h₁ := (tendsto_order.mp hE.2).1 ((a + 1) / 2) (by linarith)
      have h₂ := (tendsto_order.mp hF.2).1 ((a + 1) / 2) (by linarith)
      filter_upwards [h₁, h₂] with m hm hn'
      have hu := measureReal_union_le (μ := law0 m) (E m)ᶜ (F m)ᶜ
      rw [← Set.compl_inter, measureReal_compl ((hE.1 m).inter (hF.1 m)),
        measureReal_compl (hE.1 m), measureReal_compl (hF.1 m), probReal_univ] at hu
      linarith
    · intro a ha
      exact Filter.Eventually.of_forall fun m =>
        lt_of_le_of_lt (by rw [← probReal_univ (μ := law0 m)]; exact measureReal_mono (Set.subset_univ _)) ha
  have hSome (E : Event) (hE : Good E) : ∃ m sample, sample ∈ E m := by
    obtain ⟨m, hm⟩ := ((tendsto_order.mp hE.2).1 0 zero_lt_one).exists
    by_contra! h
    have hempty : E m = ∅ := Set.eq_empty_iff_forall_notMem.mpr (h m)
    simp [hempty] at hm
  let Point (lam : ℝ) (v : ℝ × ℝ) : Prop := ∀ e : ℝ, 0 < e →
    ∃ E : Event, Good E ∧ ∀ m sample, sample ∈ E m → ‖counts m sample lam - v‖ ≤ e
  have hBound (lam : ℝ) (v w : ℝ × ℝ) (hv : Point lam v) (e : ℝ)
      (E : Event) (hE : Good E)
      (hw : ∀ m sample, sample ∈ E m → ‖counts m sample lam - w‖ ≤ e) :
      ‖v - w‖ ≤ e := by
    by_contra! hh
    let d := (‖v - w‖ - e) / 2
    have hd : 0 < d := by dsimp [d]; linarith
    obtain ⟨F, hF, hFv⟩ := hv d hd
    obtain ⟨m, x, hx⟩ := hSome _ (hInter E F hE hF)
    have h1 := hw m x hx.1
    have h2 := hFv m x hx.2
    have htri : ‖v - w‖ ≤ ‖counts m x lam - v‖ + ‖counts m x lam - w‖ := by
      calc
        ‖v - w‖ = ‖(-(counts m x lam - v)) + (counts m x lam - w)‖ := by congr 1; abel
        _ ≤ ‖counts m x lam - v‖ + ‖counts m x lam - w‖ := by
          simpa only [norm_neg] using norm_add_le (-(counts m x lam - v)) (counts m x lam - w)
    dsimp [d] at h2
    linarith
  have hUnique (lam : ℝ) (v w : ℝ × ℝ) (hv : Point lam v) (hw : Point lam w) : v = w := by
    by_contra hne
    have hd : 0 < ‖v - w‖ / 2 := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    obtain ⟨E, hE, h⟩ := hw _ hd
    have := hBound lam v w hv _ E hE h
    linarith
  have hFinish (limit : ℝ → ℝ × ℝ) (hPoint : ∀ b, 0 < b → Point b (limit b)) :
      ContinuousOn limit (Set.Ioi (0 : ℝ)) ∧
      ∀ lo hi e : ℝ, 0 < lo → lo ≤ hi → 0 < e →
        ∃ E : Event, Good E ∧ ∀ m sample, sample ∈ E m →
          ∀ b ∈ Set.Icc lo hi, ‖counts m sample b - limit b‖ ≤ e := by
    have hLocal (L H e : ℝ) (hL : 0 < L) (hLH : L ≤ H) (he : 0 < e)
        (b : ℝ) (hb : b ∈ Set.Icc L H) :
        ∃ r > 0, ∃ v : ℝ × ℝ, ∃ E : Event, Good E ∧
          (∀ m x, x ∈ E m → ∀ a ∈ Metric.ball b r, ‖counts m x a - v‖ ≤ e) ∧
          (∀ a ∈ Metric.ball b r, ‖limit a - v‖ ≤ e) := by
      obtain ⟨r, hr, hrL, h⟩ := hCompare L H e hL hLH he
      let s : ℝ≥0 := ⟨r / 2, by positivity⟩
      have hs : 0 < s := by exact (show 0 < r / 2 by positivity)
      have hb0 : 0 < b := lt_of_lt_of_le hL hb.1
      let z := state (s, b)
      obtain ⟨E, hEm, hEt, hEc⟩ := h s b z hs (show r / 2 < r by linarith) hb
        (hState s b hs hb0).1
      have hSub (a : ℝ) (ha : a ∈ Metric.ball b (r / 2)) :
          a ∈ Set.Icc (b - r / 2) (b + r / 2) := by
        have hab := abs_lt.mp (by simpa only [Metric.mem_ball, Real.dist_eq] using ha : |a - b| < r / 2)
        exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
      refine ⟨r / 2, by positivity, rates z, E, ⟨hEm, hEt⟩, ?_, ?_⟩
      · exact fun m x hx a ha => hEc m x hx a (hSub a ha)
      · intro a ha
        have hba := (hSub a ha).1
        have hbL := hb.1
        have ha0 : 0 < a := by linarith
        exact hBound a _ _ (hPoint a ha0) e E ⟨hEm, hEt⟩
          (fun m x hx => hEc m x hx a (hSub a ha))
    have hTri (a b c : ℝ × ℝ) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
      calc
        ‖a - c‖ = ‖(a - b) + (b - c)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    refine ⟨?_, ?_⟩
    · apply Metric.continuousOn_iff.mpr
      intro b hb e he
      have hb0 : 0 < b := hb
      obtain ⟨r, hr, v, E, hE, _, hV⟩ := hLocal b b (e / 3) hb0 le_rfl (by positivity)
        b ⟨le_rfl, le_rfl⟩
      refine ⟨r, hr, ?_⟩
      intro a _ ha
      have h₁ := hV a ha
      have h₂ := hV b (by simpa only [Metric.mem_ball, dist_self] using hr)
      have h₃ := hTri (limit a) v (limit b)
      rw [norm_sub_rev v (limit b)] at h₃
      rw [dist_eq_norm]
      linarith
    · intro lo hi e hlo hle he
      let I := Set.Icc lo hi
      have hl (b : I) := hLocal lo hi (e / 2) hlo hle (by positivity) b b.property
      choose r hr v E hE hCount hRate using hl
      let U (b : I) := Metric.ball (b : ℝ) (r b)
      have hCover : I ⊆ ⋃ b, U b := by
        intro b hb
        refine Set.mem_iUnion.mpr ⟨⟨b, hb⟩, ?_⟩
        change dist b b < r ⟨b, hb⟩
        simpa only [dist_self] using hr ⟨b, hb⟩
      obtain ⟨t, ht⟩ := (by exact isCompact_Icc : IsCompact I).elim_finite_subcover U
        (fun _ => Metric.isOpen_ball) hCover
      let inter (q : Finset I) : Event := fun m => ⋂ b ∈ q, E b m
      have hAll (q : Finset I) : Good (inter q) := by
        induction q using Finset.induction_on with
        | empty =>
          have heq (m : ℕ) : inter ∅ m = Set.univ := by simp [inter]
          refine ⟨fun m => by rw [heq]; exact MeasurableSet.univ, ?_⟩
          simpa only [heq, probReal_univ] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
        | insert b q hb ih =>
          have heq : inter (insert b q) = fun m => E b m ∩ inter q m := by
            funext m
            apply Set.ext
            intro x
            change (x ∈ ⋂ c ∈ insert b q, E c m) ↔ x ∈ E b m ∩ (⋂ c ∈ q, E c m)
            simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_insert, or_imp, forall_and]
            simp
          rw [heq]
          exact hInter _ _ (hE b) ih
      refine ⟨inter t, hAll t, ?_⟩
      intro m x hx a ha
      obtain ⟨b, hb'⟩ := Set.mem_iUnion.mp (ht ha)
      obtain ⟨hb, hab⟩ := Set.mem_iUnion.mp hb'
      have hx' := Set.mem_iInter.mp (Set.mem_iInter.mp hx b) hb
      have h₁ := hCount b m x hx' a hab
      have h₂ := hRate b a hab
      have h₃ := hTri (counts m x a) (v b) (limit a)
      rw [norm_sub_rev (v b) (limit a)] at h₃
      linarith
  letI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal (by norm_num)
  let selected (z : ℝ × ℝ) : Set (ℝ × ℝ) :=
    {bw | bw.1 ≠ 0 ∧ z.1 * z.2 < |bw.1 + z.2 * bw.2|}
  have hSelected (z : ℝ × ℝ) : MeasurableSet (selected z) := by
    have h₁ : MeasurableSet {bw : ℝ × ℝ | bw.1 ≠ 0} :=
      (isClosed_eq (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)) continuous_const).isOpen_compl.measurableSet
    have hc : Continuous (fun bw : ℝ × ℝ => |bw.1 + z.2 * bw.2|) :=
      (continuous_fst.add (continuous_const.mul continuous_snd)).abs
    have h₂ := (isOpen_lt (f := fun _ : ℝ × ℝ => z.1 * z.2) continuous_const hc).measurableSet
    exact h₁.inter h₂
  have hBoundary (z : ℝ × ℝ) (ht : 0 < z.2) :
      ∀ᵐ bw ∂joint, |bw.1 + z.2 * bw.2| ≠ z.1 * z.2 := by
    apply ae_iff.mpr
    simp only [not_not]
    change (prior.prod (gaussianReal 0 1)) {bw | |bw.1 + z.2 * bw.2| = z.1 * z.2} = 0
    have hc : Continuous (fun bw : ℝ × ℝ => |bw.1 + z.2 * bw.2|) :=
      (continuous_fst.add (continuous_const.mul continuous_snd)).abs
    rw [Measure.prod_apply (isClosed_eq hc continuous_const).measurableSet]
    have hFiber (b : ℝ) : (gaussianReal 0 1) (Prod.mk b ⁻¹'
        {bw : ℝ × ℝ | |bw.1 + z.2 * bw.2| = z.1 * z.2}) = 0 := by
      let u := (z.1 * z.2 - b) / z.2
      let v := (-(z.1 * z.2) - b) / z.2
      apply le_antisymm _ bot_le
      calc
        _ ≤ (gaussianReal 0 1) ({u} ∪ {v}) := by
          apply measure_mono
          intro w hw
          change |b + z.2 * w| = z.1 * z.2 at hw
          by_cases h : 0 ≤ b + z.2 * w
          · rw [abs_of_nonneg h] at hw
            left
            change w = u
            dsimp [u]
            apply (eq_div_iff (ne_of_gt ht)).2
            linarith
          · rw [abs_of_neg (lt_of_not_ge h)] at hw
            right
            change w = v
            dsimp [v]
            apply (eq_div_iff (ne_of_gt ht)).2
            linarith
        _ = 0 := measure_union_null (NoAtoms.measure_singleton _) (NoAtoms.measure_singleton _)
    simp only [hFiber, lintegral_zero]
  have hRates (z : ℝ × ℝ) (ht : 0 < z.2) : ContinuousAt rates z := by
    let ind (v : ℝ × ℝ) := (selected v).indicator (fun _ : ℝ × ℝ => (1 : ℝ))
    have hInd (v : ℝ × ℝ) : Measurable (ind v) := measurable_const.indicator (hSelected v)
    have hInt (v : ℝ × ℝ) : (∫ bw, ind v bw ∂joint) = (rates v).2 := by
      change (∫ bw, (selected v).indicator (fun _ => (1 : ℝ)) bw ∂joint) = joint.real (selected v)
      rw [integral_indicator (hSelected v), integral_const]
      simp
    have hT : Tendsto (fun v => ∫ bw, ind v bw ∂joint) (𝓝 z) (𝓝 (∫ bw, ind z bw ∂joint)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      · exact Filter.Eventually.of_forall fun v => (hInd v).aestronglyMeasurable
      · apply Filter.Eventually.of_forall
        intro v
        apply Filter.Eventually.of_forall
        intro bw
        by_cases h : bw ∈ selected v <;> simp [ind, Set.indicator, h]
      · exact integrable_const 1
      · filter_upwards [hBoundary z ht] with bw hbw
        have hθ : Continuous (fun v : ℝ × ℝ => v.1 * v.2) := continuous_fst.mul continuous_snd
        have hU : Continuous (fun v : ℝ × ℝ => |bw.1 + v.2 * bw.2|) :=
          (continuous_const.add (continuous_snd.mul continuous_const)).abs
        have hEq : ∀ᶠ v in 𝓝 z, ind z bw = ind v bw := by
          rcases lt_or_gt_of_ne hbw with hlt | hgt
          · filter_upwards [hU.continuousAt.eventually_lt hθ.continuousAt hlt] with v hv
            have h₁ : bw ∉ selected v := fun h => hv.not_gt h.2
            have h₂ : bw ∉ selected z := fun h => hlt.not_gt h.2
            simp [ind, Set.indicator, h₁, h₂]
          · filter_upwards [hθ.continuousAt.eventually_lt hU.continuousAt hgt] with v hv
            by_cases hb : bw.1 = 0
            · simp [ind, Set.indicator, selected, hb]
            · simp [ind, Set.indicator, selected, hb, hv, hgt]
        exact tendsto_const_nhds.congr' hEq
    have hF : Continuous fun v : ℝ × ℝ => (rates v).1 := by
      have hCDF := Statlib.StatFoundation.Convergence.cdf_continuous_of_noAtoms
        (gaussianReal 0 1) inferInstance inferInstance
      have hNeg : Continuous (fun v : ℝ × ℝ => -v.1) := by fun_prop
      change Continuous (fun v : ℝ × ℝ => (2 * (1 - eps)) * lassoPhi (-v.1))
      exact continuous_const.mul (hCDF.comp hNeg)
    have hD : Tendsto (fun v => (rates v).2) (𝓝 z) (𝓝 (rates z).2) := by
      simpa only [hInt] using hT
    exact hF.continuousAt.prodMk_nhds hD
  have hClusterPoint (lam : ℝ) (s : ℕ → ℝ≥0) (ell : ℕ → ℝ)
      (hl : 0 < lam) (hs : ∀ i, 0 < s i) (he : ∀ i, 0 < ell i)
      (hs0 : Tendsto s atTop (𝓝 0)) (hel : Tendsto ell atTop (𝓝 lam))
      (z : ℝ × ℝ) (hz : z ∈ clusters s ell) : Point lam (rates z) := by
    have hcal := (hClusters lam s ell hl hs he hs0 hel).2 z hz
    obtain ⟨us, hu, hcl⟩ := hz
    intro e hEps
    obtain ⟨r, hr, _, h⟩ := hCompare (lam / 2) (2 * lam) (e / 2)
      (by positivity) (by linarith) (by positivity)
    have hs' : Tendsto (fun i => (s i : ℝ)) atTop (𝓝 0) := by
      simpa only [NNReal.coe_zero] using (NNReal.tendsto_coe.mpr hs0)
    have hSmall := (tendsto_order.mp hs').2 r hr
    have hWin := hel.eventually_mem (Ioo_mem_nhds (show lam / 2 < lam by linarith)
      (show lam < 2 * lam by linarith))
    have hNear := hel.eventually_mem (Metric.ball_mem_nhds lam (show 0 < r / 2 by positivity))
    have hN : rates ⁻¹' Metric.ball (rates z) (e / 2) ∈ 𝓝 z :=
      (hRates z hcal.2.1) (Metric.ball_mem_nhds _ (by positivity))
    obtain ⟨i, hi, hsi, hwi, hni⟩ := ((mapClusterPt_iff_frequently.mp hcl _ hN).and_eventually
      (hSmall.and (hWin.and hNear))).exists
    obtain ⟨E, hEm, hEt, hEc⟩ := h (s i) (ell i) (us i) (hs i) hsi ⟨hwi.1.le, hwi.2.le⟩ (hu i)
    have hli : lam ∈ Set.Icc (ell i - r / 2) (ell i + r / 2) := by
      have hh := abs_lt.mp (by simpa only [Metric.mem_ball, Real.dist_eq] using hni : |ell i - lam| < r / 2)
      exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
    have hRate : ‖rates (us i) - rates z‖ < e / 2 := by
      simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hi
    refine ⟨E, ⟨hEm, hEt⟩, ?_⟩
    intro m x hx
    calc
      ‖counts m x lam - rates z‖ =
          ‖(counts m x lam - rates (us i)) + (rates (us i) - rates z)‖ := by congr 1; abel
      _ ≤ ‖counts m x lam - rates (us i)‖ + ‖rates (us i) - rates z‖ := norm_add_le _ _
      _ ≤ e := by linarith [hEc m x hx lam hli]
  let sSeq (i : ℕ) : ℝ≥0 := 1 / ((i : ℝ≥0) + 1)
  have hsSeq (i : ℕ) : 0 < sSeq i := by dsimp [sSeq]; positivity
  have hsSeq0 : Tendsto sSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hPointExists (lam : ℝ) (hl : 0 < lam) : ∃ v, Point lam v := by
    obtain ⟨z, hz⟩ := (hClusters lam sSeq (fun _ => lam) hl hsSeq (fun _ => hl)
      hsSeq0 tendsto_const_nhds).1
    exact ⟨rates z, hClusterPoint lam sSeq (fun _ => lam) hl hsSeq (fun _ => hl)
      hsSeq0 tendsto_const_nhds z hz⟩
  let limit (lam : ℝ) : ℝ × ℝ := if h : 0 < lam then Classical.choose (hPointExists lam h) else 0
  have hPoint (lam : ℝ) (hl : 0 < lam) : Point lam (limit lam) := by
    simpa only [limit, dif_pos hl] using Classical.choose_spec (hPointExists lam hl)
  obtain ⟨hCont, hUniform⟩ := hFinish limit hPoint
  refine ⟨fun b => (limit b).1, fun b => (limit b).2, hCont.fst, hCont.snd, ?_, ?_⟩
  · intro lo hi e hlo hhi he
    obtain ⟨E, hE, hCounts⟩ := hUniform lo hi e hlo hhi he
    refine ⟨E, hE.1, hE.2, ?_⟩
    intro m x hx lam hlam
    have hc := hCounts m x hx lam hlam
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hc
    exact hc
  · intro lam s ell hl hs he hs0 hel
    obtain ⟨hne, hcal⟩ := hClusters lam s ell hl hs he hs0 hel
    refine ⟨hne, ?_⟩
    intro z hz
    have hv := hUnique lam (limit lam) (rates z) (hPoint lam hl)
      (hClusterPoint lam s ell hl hs he hs0 hel z hz)
    exact ⟨hcal z hz, congrArg Prod.fst hv, congrArg Prod.snd hv⟩
  /- @proof-region region.target-node.session.4cd756a4a6d11500 end -/

end

end Statlib.Imported

