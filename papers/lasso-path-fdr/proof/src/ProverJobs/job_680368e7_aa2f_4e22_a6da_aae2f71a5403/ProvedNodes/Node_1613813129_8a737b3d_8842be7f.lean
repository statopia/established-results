import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_3146073177_3af57da3_694e8c7a
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_3384028461_dd663556_08b080f9
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_4014857786_6b2d767b_6fc0da67
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_476550776_c301a27b_07fbc982
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ExternalNodes.Node_6feb554408b5a14b67be
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ExternalNodes.Node_7ea1fb34675429f4cdcc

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
theorem noiseless_compact_transfer_8a737b3d : ∀ (delta eps : ℝ) (hDelta : 0 < delta) (hEpsPos : 0 < eps) (hEpsLt : eps < 1)
    (n p : ℕ → ℕ) (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 delta))
    (prior : Measure ℝ) (hPrior : LassoPrior eps prior)
    (fitPath : ∀ m : ℕ, LassoPath (n m) (p m)) (l L : ℝ) (hl : 0 < l) (hlL : l < L),
    let I : Set ℝ := Set.Icc l L
    let law := fun m : ℕ => lassoWorkingLaw (n m) (p m) prior 0
    let joint : Measure (ℝ × ℝ) := prior.prod (gaussianReal 0 1)
    let u := fun (t : ℝ) (bw : ℝ × ℝ) => bw.1 + t * bw.2
    let selection := fun (a t : ℝ) => joint.real {bw : ℝ × ℝ | a * t < |u t bw|}
    let soft := Statlib.HighDim.MatrixAnalysis.soft
    let calibrated := fun (s : ℝ≥0) (lam : ℝ) (z : ℝ × ℝ) =>
      let a := z.1
      let t := z.2
      0 < a ∧ 0 < t ∧
        t ^ 2 = (s : ℝ) ^ 2 +
          (∫ bw : ℝ × ℝ, (soft (u t bw) (a * t) - bw.1) ^ 2 ∂joint) / delta ∧
        lam = a * t * (1 - selection a t / delta)
    let fd := fun (a : ℝ) => 2 * (1 - eps) * lassoPhi (-a)
    let td := fun (a t : ℝ) => joint.real {bw : ℝ × ℝ | bw.1 ≠ 0 ∧ a * t < |u t bw|}
    ∃ f d : ℝ → ℝ,
      ContinuousOn f I ∧ ContinuousOn d I ∧
      (∀ e : ℝ, 0 < e →
        ∃ E : ∀ m : ℕ, Set (LassoSample (n m) (p m)),
          (∀ m : ℕ, MeasurableSet (E m)) ∧
          Tendsto (fun m : ℕ => (law m).real (E m)) atTop (𝓝 (1 : ℝ)) ∧
          ∀ (m : ℕ) (sample : LassoSample (n m) (p m)), sample ∈ E m →
            ∀ lam : ℝ, lam ∈ I →
              let support := lassoSupport ((fitPath m).fit sample.1 (lassoResponse sample) lam)
              let signal := lassoSupport sample.2.1
              |((support \ signal).card : ℝ) / (p m : ℝ) - f lam| ≤ e ∧
              |((support ∩ signal).card : ℝ) / (p m : ℝ) - d lam| ≤ e) ∧
      (∀ lam : ℝ, lam ∈ I →
        (∃ (s : ℕ → ℝ≥0) (state : ℕ → ℝ × ℝ) (aLim tLim : ℝ),
          (∀ k : ℕ, 0 < s k) ∧ Tendsto s atTop (𝓝 (0 : ℝ≥0)) ∧
          (∀ k : ℕ, calibrated (s k) lam (state k) ∧ lassoRisk 0 (state k).1 < delta) ∧
          0 < aLim ∧ 0 < tLim ∧ Tendsto state atTop (𝓝 (aLim, tLim)) ∧
          Tendsto (fun k : ℕ => fd (state k).1) atTop (𝓝 (f lam)) ∧
          Tendsto (fun k : ℕ => td (state k).1 (state k).2) atTop (𝓝 (d lam))) ∧
        0 < f lam + d lam ∧ f lam + d lam < delta) := by
  /- @proof-region region.target-node.session.de8ef74bfa1be69d begin -/
  classical
  intro delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio
    prior hPrior fitPath l L hl hlL I law joint u selection soft calibrated fd td
  let F := fun (m : ℕ) (sample : LassoSample (n m) (p m)) (lam : ℝ) =>
    (((lassoSupport ((fitPath m).fit sample.1 (lassoResponse sample) lam) \
      lassoSupport sample.2.1).card : ℝ) / (p m : ℝ))
  let D := fun (m : ℕ) (sample : LassoSample (n m) (p m)) (lam : ℝ) =>
    (((lassoSupport ((fitPath m).fit sample.1 (lassoResponse sample) lam) ∩
      lassoSupport sample.2.1).card : ℝ) / (p m : ℝ))
  let Good := fun (E : ∀ m, Set (LassoSample (n m) (p m))) =>
    (∀ m, MeasurableSet (E m)) ∧
    Tendsto (fun m => (law m).real (E m)) atTop (𝓝 (1 : ℝ))
  letI : IsProbabilityMeasure prior := hPrior.1
  have hI : ∀ lam ∈ I, 0 < lam := fun _ hlam => hl.trans_le hlam.1
  have hNoisy : ∀ s : ℝ≥0, 0 < s → ∃ state : ℝ → ℝ × ℝ,
      (∀ lam ∈ I, calibrated s lam (state lam) ∧ lassoRisk 0 (state lam).1 < delta) ∧
      (∀ e : ℝ, 0 < e → ∃ E : ∀ m, Set (LassoSample (n m) (p m)),
        (∀ m, MeasurableSet (E m)) ∧
        Tendsto (fun m => (lassoWorkingLaw (n m) (p m) prior s).real (E m))
          atTop (𝓝 (1 : ℝ)) ∧
        ∀ m sample, sample ∈ E m → ∀ lam ∈ I,
          |F m sample lam - fd (state lam).1| ≤ e ∧
          |D m sample lam - td (state lam).1 (state lam).2| ≤ e) := by
    intro s hs
    obtain ⟨state, hState, _, _, hEvents⟩ := noisy_compact_path_6b2d767b
      delta eps hDelta hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio prior hPrior
      s hs fitPath l L hl hlL
    exact ⟨state, fun lam hlam => ⟨(hState lam hlam).1, (hState lam hlam).2.1⟩, hEvents⟩
  have hSoft (x theta : ℝ) : soft x theta = Real.sign x * max (|x| - theta) 0 := by
    change Statlib.HighDim.MatrixAnalysis.soft x theta = _
    unfold Statlib.HighDim.MatrixAnalysis.soft
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [h, Real.sign_of_neg h, ne_of_lt h]
    · simp [Real.sign_zero]
    · simp [not_lt_of_ge h.le, Real.sign_of_pos h, ne_of_gt h]
  let sq := fun k : ℕ => (1 : ℝ≥0) / ((k : ℝ≥0) + 1)
  have hsq (k : ℕ) : 0 < sq k ∧ sq k ≤ 1 := by
    dsimp [sq]
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity : (0 : ℝ≥0) < (k : ℝ≥0) + 1)).2
      simp
  have hsqR : Tendsto (fun k => (sq k : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa [sq] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hsqZero : Tendsto sq atTop (𝓝 (0 : ℝ≥0)) := by
    apply NNReal.tendsto_coe.mp
    simpa using hsqR
  choose states hstates hevents using hNoisy
  let st := fun k : ℕ => states (sq k) (hsq k).1
  have hCluster : ∀ lam ∈ I, ∃ (s : ℕ → ℝ≥0) (z : ℕ → ℝ × ℝ) (a t : ℝ),
      (∀ k, 0 < s k) ∧ Tendsto s atTop (𝓝 (0 : ℝ≥0)) ∧
      (∀ k, calibrated (s k) lam (z k) ∧ lassoRisk 0 (z k).1 < delta) ∧
      0 < a ∧ 0 < t ∧ Tendsto z atTop (𝓝 (a,t)) ∧
      Tendsto (fun k => fd (z k).1) atTop (𝓝 (fd a)) ∧
      Tendsto (fun k => td (z k).1 (z k).2) atTop (𝓝 (td a t)) ∧
      0 < fd a + td a t ∧ fd a + td a t < delta := by
    intro lam hlam
    have hc (k : ℕ) := hstates (sq k) (hsq k).1 lam hlam
    obtain ⟨j, a, t, hj, ha, ht, hz, hf, hd, hpos, hlt⟩ :=
      noiseless_scalar_cluster_3af57da3 delta eps lam hDelta hEpsPos hEpsLt (hI lam hlam)
        prior hPrior (fun k => (sq k : ℝ)) (fun k => (st k lam).1) (fun k => (st k lam).2)
        (fun k => by exact_mod_cast hsq k) hsqR
        (fun k => ⟨(hc k).1.1, (hc k).1.2.1⟩)
        (fun k => by
          have hv := (hc k).1.2.2.1
          have hr := (hc k).1.2.2.2
          constructor
          · simpa only [st, hSoft, div_eq_mul_inv, mul_comm delta⁻¹, u] using hv
          · exact hr)
    exact ⟨sq ∘ j, fun k => st (j k) lam, a, t, fun k => (hsq (j k)).1,
      hsqZero.comp hj.tendsto_atTop, fun k => hc (j k), ha, ht, hz, hf, hd, hpos, hlt⟩
  letI (m : ℕ) : IsProbabilityMeasure (law m) := by
    dsimp [law, lassoWorkingLaw]
    infer_instance
  have hGoodUniv : Good (fun _ => Set.univ) := by
    refine ⟨fun _ => MeasurableSet.univ, ?_⟩
    simpa only [measureReal_univ_eq_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have hGoodInter (E H : ∀ m, Set (LassoSample (n m) (p m)))
      (hE : Good E) (hH : Good H) : Good (fun m => E m ∩ H m) := by
    refine ⟨fun m => (hE.1 m).inter (hH.1 m), ?_⟩
    have hlower : Tendsto (fun m => (law m).real (E m) + (law m).real (H m) - 1)
        atTop (𝓝 (1 : ℝ)) := by
      convert (hE.2.add hH.2).sub tendsto_const_nhds using 1 <;> norm_num
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds
    · intro m
      have hu := measureReal_union_le (μ := law m) (E m)ᶜ (H m)ᶜ
      rw [← Set.compl_inter, measureReal_compl ((hE.1 m).inter (hH.1 m)),
        measureReal_compl (hE.1 m), measureReal_compl (hH.1 m), measureReal_univ_eq_one] at hu
      dsimp
      linarith
    · intro m
      exact measureReal_le_one
  have hGoodPoint (E : ∀ m, Set (LassoSample (n m) (p m))) (hE : Good E) :
      ∃ m sample, sample ∈ E m := by
    have hev := hE.2.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)
    obtain ⟨m, hm⟩ := hev.exists
    refine ⟨m, ?_⟩
    by_contra! hnE
    have hempty : E m = ∅ := Set.eq_empty_iff_forall_notMem.mpr hnE
    simpa [hempty, measureReal_empty] using hm
  let Cluster := fun (lam a t : ℝ) =>
    ∃ (s : ℕ → ℝ≥0) (z : ℕ → ℝ × ℝ),
      (∀ k, 0 < s k) ∧ Tendsto s atTop (𝓝 (0 : ℝ≥0)) ∧
      (∀ k, calibrated (s k) lam (z k) ∧ lassoRisk 0 (z k).1 < delta) ∧
      0 < a ∧ 0 < t ∧ Tendsto z atTop (𝓝 (a,t)) ∧
      Tendsto (fun k => fd (z k).1) atTop (𝓝 (fd a)) ∧
      Tendsto (fun k => td (z k).1 (z k).2) atTop (𝓝 (td a t))
  have hClusters : ∀ x : I, ∃ a t : ℝ,
      Cluster x a t ∧ 0 < fd a + td a t ∧ fd a + td a t < delta := by
    intro x
    obtain ⟨s, z, a, t, hs, hs0, hz, ha, ht, hzt, hf, hd, hpos, hlt⟩ := hCluster x x.2
    exact ⟨a, t, ⟨s, z, hs, hs0, hz, ha, ht, hzt, hf, hd⟩, hpos, hlt⟩
  choose a t hchosen using hClusters
  let f : ℝ → ℝ := fun x => if hx : x ∈ I then fd (a ⟨x,hx⟩) else 0
  let d : ℝ → ℝ := fun x => if hx : x ∈ I then td (a ⟨x,hx⟩) (t ⟨x,hx⟩) else 0
  have hfd (x : I) : f x = fd (a x) := dif_pos x.2
  have htd (x : I) : d x = td (a x) (t x) := dif_pos x.2
  let noisyLaw := fun (s : ℝ≥0) (m : ℕ) => lassoWorkingLaw (n m) (p m) prior s
  let Xlaw : ∀ m, Measure (LassoDesign (n m) (p m)) := fun m =>
    Measure.pi (fun _ : Fin (n m) =>
      Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹)))
  let Blaw : ∀ m, Measure (LassoVec (p m)) := fun m => Measure.pi (fun _ => prior)
  let Zlaw : ℝ≥0 → ∀ m, Measure (LassoVec (n m)) := fun s m =>
    Measure.pi (fun _ => gaussianReal 0 (s ^ 2))
  letI (s : ℝ≥0) (m : ℕ) : IsProbabilityMeasure (noisyLaw s m) := by
    dsimp [noisyLaw, lassoWorkingLaw]
    infer_instance
  let NGood := fun (s : ℝ≥0) (E : ∀ m, Set (LassoSample (n m) (p m))) =>
    (∀ m, MeasurableSet (E m)) ∧
    Tendsto (fun m => (noisyLaw s m).real (E m)) atTop (𝓝 (1 : ℝ))
  have hNGoodInter (s : ℝ≥0) (E H : ∀ m, Set (LassoSample (n m) (p m)))
      (hE : NGood s E) (hH : NGood s H) : NGood s (fun m => E m ∩ H m) := by
    refine ⟨fun m => (hE.1 m).inter (hH.1 m), ?_⟩
    have hlower : Tendsto (fun m => (noisyLaw s m).real (E m) + (noisyLaw s m).real (H m) - 1)
        atTop (𝓝 (1 : ℝ)) := by
      convert (hE.2.add hH.2).sub tendsto_const_nhds using 1 <;> norm_num
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds
    · intro m
      have hu := measureReal_union_le (μ := noisyLaw s m) (E m)ᶜ (H m)ᶜ
      rw [← Set.compl_inter, measureReal_compl ((hE.1 m).inter (hH.1 m)),
        measureReal_compl (hE.1 m), measureReal_compl (hH.1 m), measureReal_univ_eq_one] at hu
      dsimp
      linarith
    · intro m
      exact measureReal_le_one
  let zeroSample := fun (m : ℕ) (ω : LassoSample (n m) (p m)) =>
    (ω.1, (ω.2.1, (0 : LassoVec (n m))))
  have hTransfer (s : ℝ≥0) (E : ∀ m, Set (LassoSample (n m) (p m))) (hE : NGood s E) :
      ∃ H : ∀ m, Set (LassoSample (n m) (p m)), Good H ∧
        ∀ m ω, ω ∈ H m → ∃ ξ ∈ E m, ω = zeroSample m ξ := by
    let T : ∀ m, Set (LassoDesign (n m) (p m) × LassoVec (p m)) := fun m =>
      {q | 0 < Zlaw s m {v | (q.1, (q.2, v)) ∈ E m}}
    have hT (m : ℕ) : MeasurableSet (T m) := by
      letI : IsProbabilityMeasure (Zlaw s m) := by dsimp [Zlaw]; infer_instance
      let B := MeasurableEquiv.prodAssoc ⁻¹' (E m)
      have hB : MeasurableSet B := (hE.1 m).preimage MeasurableEquiv.prodAssoc.measurable
      exact measurableSet_lt measurable_const (measurable_measure_prodMk_left hB)
    let H : ∀ m, Set (LassoSample (n m) (p m)) := fun m =>
      {ω | (ω.1, ω.2.1) ∈ T m ∧ ω.2.2 = 0}
    have hH (m : ℕ) : MeasurableSet (H m) := by
      exact ((hT m).preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
        ((measurableSet_singleton (0 : LassoVec (n m))).preimage (measurable_snd.comp measurable_snd))
    refine ⟨H, ⟨hH, ?_⟩, ?_⟩
    · apply tendsto_of_tendsto_of_tendsto_of_le_of_le hE.2 tendsto_const_nhds
      · intro m
        let Q := (Xlaw m).prod (Blaw m)
        let B := MeasurableEquiv.prodAssoc ⁻¹' (E m)
        have hB : MeasurableSet B := (hE.1 m).preimage MeasurableEquiv.prodAssoc.measurable
        have heq : (noisyLaw s m) (E m) = (Q.prod (Zlaw s m)) B :=
          ((measurePreserving_prodAssoc (Xlaw m) (Blaw m) (Zlaw s m)).measure_preimage
            (hE.1 m).nullMeasurableSet).symm
        have hle : (Q.prod (Zlaw s m)) B ≤ Q (T m) := by
          rw [Measure.prod_apply hB]
          calc
            _ ≤ ∫⁻ q, (T m).indicator (fun _ => (1 : ENNReal)) q ∂Q := by
              apply lintegral_mono
              intro q
              by_cases hq : q ∈ T m
              · rw [Set.indicator_of_mem hq]
                letI : IsProbabilityMeasure (Zlaw s m) := by dsimp [Zlaw]; infer_instance
                exact prob_le_one
              · have hzero : Zlaw s m (Prod.mk q ⁻¹' B) = 0 := by
                  exact le_antisymm (le_of_not_gt hq) bot_le
                simp [hq, hzero]
            _ = _ := by rw [lintegral_indicator (hT m), lintegral_const]; simp
        have hz : (Zlaw 0 m) ({0} : Set (LassoVec (n m))) = 1 := by
          have hset : ({0} : Set (LassoVec (n m))) = Set.univ.pi (fun _ => ({0} : Set ℝ)) := by
            ext v
            simp [funext_iff]
          rw [hset]
          change (Measure.pi (fun _ : Fin (n m) => gaussianReal 0 ((0 : ℝ≥0) ^ 2))) _ = _
          rw [Measure.pi_pi]
          simp [gaussianReal_zero_var, Measure.dirac_apply_of_mem]
        have hh : (law m) (H m) = Q (T m) := by
          have hpre : MeasurableEquiv.prodAssoc ⁻¹' (H m) = (T m) ×ˢ ({0} : Set (LassoVec (n m))) := by
            ext q
            rfl
          calc
            (law m) (H m) = (Q.prod (Zlaw 0 m)) (MeasurableEquiv.prodAssoc ⁻¹' (H m)) :=
              ((measurePreserving_prodAssoc (Xlaw m) (Blaw m) (Zlaw 0 m)).measure_preimage
                (hH m).nullMeasurableSet).symm
            _ = Q (T m) := by rw [hpre, Measure.prod_prod, hz, mul_one]
        change (noisyLaw s m).real (E m) ≤ (law m).real (H m)
        rw [measureReal_def, measureReal_def, heq, hh]
        have hfin : Q (T m) ≠ ⊤ := by
          rw [← hh]
          exact measure_ne_top (law m) _
        exact ENNReal.toReal_mono hfin hle
      · intro m
        exact measureReal_le_one
    · intro m ω hω
      change (ω.1, ω.2.1) ∈ T m ∧ ω.2.2 = 0 at hω
      have hne : {v | (ω.1, (ω.2.1, v)) ∈ E m} ≠ ∅ := by
        intro h0
        have hh := hω.1
        change 0 < Zlaw s m {v | (ω.1, (ω.2.1, v)) ∈ E m} at hh
        rw [h0, measure_empty] at hh
        exact (lt_irrefl 0) hh
      obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hne
      refine ⟨(ω.1, (ω.2.1, v)), hv, ?_⟩
      rcases ω with ⟨X, β, z⟩
      simp [zeroSample] at hω ⊢
      exact hω.2
  have hSlope (A B r : ℝ) (hr : 0 < r)
      (h : ∀ v : ℝ, 0 < v → v < r → 0 ≤ v ^ 2 * A + v * B) : 0 ≤ B := by
    by_contra! hB
    let v := min (r / 2) (-B / (2 * (|A| + 1)))
    have hNB : 0 < -B := neg_pos.mpr hB
    have hv : 0 < v := by dsimp [v]; positivity
    have hvr : v < r := (min_le_left _ _).trans_lt (by linarith)
    have hva : v * (2 * (|A| + 1)) ≤ -B :=
      (le_div_iff₀ (by positivity : 0 < 2 * (|A| + 1))).mp (min_le_right _ _)
    have hvA : v * A ≤ v * |A| := mul_le_mul_of_nonneg_left (le_abs_self A) hv.le
    have h0 : 0 ≤ v * (v * A + B) := by
      calc
        0 ≤ v ^ 2 * A + v * B := h v hv hvr
        _ = v * (v * A + B) := by ring
    have h1 := nonneg_of_mul_nonneg_right h0 hv
    linarith
  let mv := fun {q r : ℕ} (X : LassoDesign q r) (b : LassoVec r) (i : Fin q) =>
    ∑ j, X i j * b j
  let tr := fun {q r : ℕ} (X : LassoDesign q r) (z : LassoVec q) (j : Fin r) =>
    ∑ i, X i j * z i
  have hKKT {q r : ℕ} (path : LassoPath q r) (X : LassoDesign q r)
      (y : LassoVec q) (lam : ℝ) (hlam : 0 ≤ lam) :
      let b := path.fit X y lam
      let rr := y - mv X b
      ∀ j, |tr X rr j| ≤ lam ∧ (b j) * tr X rr j = lam * |b j| := by
    dsimp only
    let b := path.fit X y lam
    let R := y - mv X b
    intro j
    let g := tr X R j
    let A := (1 / 2 : ℝ) * ∑ i, (X i j) ^ 2
    have hpert (v : ℝ) : 0 ≤ v ^ 2 * A - v * g + lam * (|b j + v| - |b j|) := by
      let bv : LassoVec r := fun k => b k + if k = j then v else 0
      have hmv (i : Fin q) : mv X bv i = mv X b i + X i j * v := by
        simp only [mv, bv, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hℓ : (∑ k, |bv k|) = (∑ k, |b k|) + (|b j + v| - |b j|) := by
        have he (k : Fin r) : |bv k| = |b k| + (if k = j then |b k + v| - |b k| else 0) := by
          by_cases h : k = j <;> simp [bv, h]
        simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hsq' (i : Fin q) : (y i - mv X bv i) ^ 2 =
          (R i) ^ 2 + (v ^ 2 * (X i j) ^ 2 - (2 * v) * (X i j * R i)) := by
        rw [hmv i]
        change _ = (y i - mv X b i) ^ 2 + _
        dsimp [R]
        ring
      have hdiff : lassoObjective X y lam bv - lassoObjective X y lam b =
          v ^ 2 * A - v * g + lam * (|b j + v| - |b j|) := by
        change ((1 / 2 : ℝ) * (∑ i, (y i - mv X bv i) ^ 2) + lam * (∑ k, |bv k|)) -
          ((1 / 2 : ℝ) * (∑ i, (R i) ^ 2) + lam * (∑ k, |b k|)) = _
        simp only [hsq', Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hℓ]
        dsimp [A, g, tr]
        ring
      rw [← hdiff]
      exact sub_nonneg.mpr (path.minimizes X y lam hlam bv)
    have hpos : g ≤ lam := by
      apply sub_nonneg.mp (hSlope A (lam - g) 1 (by norm_num) ?_)
      intro v hv _
      have hab : |b j + v| - |b j| ≤ v := by
        have hh := abs_add_le (b j) v
        rw [abs_of_pos hv] at hh
        linarith
      have h := mul_le_mul_of_nonneg_left hab hlam
      linarith only [hpert v, h]
    have hneg : -lam ≤ g := by
      have hh := hSlope A (g + lam) 1 (by norm_num) (by
        intro v hv _
        have hab : |b j + -v| - |b j| ≤ v := by
          have hh := abs_add_le (b j) (-v)
          rw [abs_neg, abs_of_pos hv] at hh
          linarith
        have hp := hpert (-v)
        rw [neg_sq] at hp
        have h := mul_le_mul_of_nonneg_left hab hlam
        linarith only [hp, h])
      linarith
    change |g| ≤ lam ∧ b j * g = lam * |b j|
    refine ⟨abs_le.mpr ⟨hneg, hpos⟩, ?_⟩
    rcases lt_trichotomy (b j) 0 with hj | hj | hj
    · have hh := hSlope A (-g - lam) (-b j) (by linarith) (by
        intro v _ hv
        have hh := hpert v
        rw [abs_of_neg (show b j + v < 0 by linarith), abs_of_neg hj] at hh
        linarith only [hh])
      rw [abs_of_neg hj, show g = -lam by linarith]
      ring
    · rw [hj]; simp
    · have hh := hSlope A (g - lam) (b j) hj (by
        intro v _ hv
        have hh := hpert (-v)
        rw [neg_sq, abs_of_pos (show b j + -v > 0 by linarith), abs_of_pos hj] at hh
        linarith only [hh])
      rw [abs_of_pos hj, show g = lam by linarith]
      ring
  let eu := fun {q : ℕ} (z : LassoVec q) => (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin q))
  let op := fun {q r : ℕ} (X : LassoDesign q r) =>
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin X)
  have hEuNorm {q : ℕ} (z : LassoVec q) : ‖eu z‖ = Real.sqrt (∑ i, (z i) ^ 2) := by
    simp only [eu, EuclideanSpace.norm_eq, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  have hEuMv {q r : ℕ} (X : LassoDesign q r) (v : LassoVec r) : op X (eu v) = eu (mv X v) := by
    change Matrix.toEuclideanLin X (eu v) = _
    rw [Matrix.toEuclideanLin_apply]
    rfl
  have hInner {q : ℕ} (u v : LassoVec q) : inner ℝ (eu u) (eu v) = ∑ i, u i * v i := by
    simp [eu, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hDual {q r : ℕ} (X : LassoDesign q r) (v : LassoVec r) (z : LassoVec q) :
      inner ℝ (eu (mv X v)) (eu z) = inner ℝ (eu v) (eu (tr X z)) := by
    rw [hInner, hInner]
    simp only [mv, tr, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
  have hBoundMv {q r : ℕ} (X : LassoDesign q r) (v : LassoVec r) :
      ‖eu (mv X v)‖ ≤ ‖op X‖ * ‖eu v‖ := by
    rw [← hEuMv]
    exact (op X).le_opNorm (eu v)
  have hBoundTr {q r : ℕ} (X : LassoDesign q r) (z : LassoVec q) :
      ‖eu (tr X z)‖ ≤ ‖op X‖ * ‖eu z‖ := by
    by_cases hz : ‖eu (tr X z)‖ = 0
    · rw [hz]; positivity
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
    calc
      ‖eu (tr X z)‖ * ‖eu (tr X z)‖ = inner ℝ (eu (tr X z)) (eu (tr X z)) := by
        rw [real_inner_self_eq_norm_sq, pow_two]
      _ = inner ℝ (eu (mv X (tr X z))) (eu z) := (hDual _ _ _).symm
      _ ≤ ‖eu (mv X (tr X z))‖ * ‖eu z‖ := real_inner_le_norm _ _
      _ ≤ (‖op X‖ * ‖eu z‖) * ‖eu (tr X z)‖ := by
        have h := mul_le_mul_of_nonneg_right (hBoundMv X (tr X z)) (norm_nonneg (eu z))
        simpa only [mul_right_comm] using h
  have hMvSub {q r : ℕ} (X : LassoDesign q r) (v w : LassoVec r) :
      mv X (v - w) = mv X v - mv X w := by
    ext i
    change (∑ j, X i j * (v j - w j)) = (∑ j, X i j * v j) - ∑ j, X i j * w j
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hTrSub {q r : ℕ} (X : LassoDesign q r) (v w : LassoVec q) :
      tr X (v - w) = tr X v - tr X w := by
    ext j
    change (∑ i, X i j * (v i - w i)) = (∑ i, X i j * v i) - ∑ i, X i j * w i
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hTrSmul {q r : ℕ} (X : LassoDesign q r) (k : ℝ) (v : LassoVec q) (j : Fin r) :
      tr X (k • v) j = k * tr X v j := by
    change (∑ i, X i j * (k * v i)) = k * ∑ i, X i j * v i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hVar {q r : ℕ} (X : LassoDesign q r) (b : LassoVec r) (R W : LassoVec q)
      (lam : ℝ) (hG : ∀ j, b j * tr X R j = lam * |b j|)
      (hW : ∀ j, |tr X W j| ≤ lam) : inner ℝ (eu (mv X b)) (eu W - eu R) ≤ 0 := by
    have he : eu W - eu R = eu (W - R) := (WithLp.toLp_sub 2 W R).symm
    rw [he,hDual,hTrSub,hInner]
    apply Finset.sum_nonpos
    intro j _
    change b j * (tr X W j - tr X R j) ≤ 0
    have hh : b j * tr X W j ≤ lam * |b j| := by
      calc
        _ ≤ |b j * tr X W j| := le_abs_self _
        _ = |b j| * |tr X W j| := abs_mul _ _
        _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hW j) (abs_nonneg (b j))
    rw [mul_sub, hG j]
    linarith
  have hFirm {q : ℕ} (V R V' R' : EuclideanSpace ℝ (Fin q))
      (h1 : inner ℝ V (R' - R) ≤ 0) (h2 : inner ℝ V' (R - R') ≤ 0) :
      ‖V - V'‖ ≤ ‖(V + R) - (V' + R')‖ ∧ ‖R - R'‖ ≤ ‖(V + R) - (V' + R')‖ := by
    have hcross : 0 ≤ inner ℝ (V - V') (R - R') := by
      simp only [inner_sub_left, inner_sub_right] at h1 h2 ⊢
      linarith
    have he : (V + R) - (V' + R') = (V - V') + (R - R') := by abel
    rw [he]
    let A := V - V'
    let B := R - R'
    change ‖A‖ ≤ ‖A + B‖ ∧ ‖B‖ ≤ ‖A + B‖
    have hsq : ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * inner ℝ A B := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm A B]
      ring
    have hcross' : 0 ≤ inner ℝ A B := hcross
    have ha : 0 ≤ ‖A‖ := norm_nonneg _
    have hb : 0 ≤ ‖B‖ := norm_nonneg _
    have hab : 0 ≤ ‖A+B‖ := norm_nonneg _
    constructor <;> nlinarith [sq_nonneg ‖A‖, sq_nonneg ‖B‖]
  have hStab {q r : ℕ} (path : LassoPath q r) (X : LassoDesign q r)
      (y y' : LassoVec q) (lam ell : ℝ) (hlam : 0 < lam) (hell : 0 < ell) :
      let V := mv X (path.fit X y lam)
      let V' := mv X (path.fit X y' ell)
      let R := y - V
      let R' := y' - V'
      let U := ‖eu (y - y')‖ + 2 * (|lam - ell| / ell) * ‖eu y'‖
      ‖eu (V - V')‖ ≤ U ∧ ‖eu (R - R')‖ ≤ U := by
    dsimp only
    let b := path.fit X y lam
    let b' := path.fit X y' ell
    let V := mv X b
    let V' := mv X b'
    let R := y - V
    let R' := y' - V'
    let k := lam / ell
    have hk : 0 < k := div_pos hlam hell
    have hke : k * ell = lam := div_mul_cancel₀ _ hell.ne'
    have hK := hKKT path X y lam hlam.le
    have hK' := hKKT path X y' ell hell.le
    have hkfun (j : Fin r) : |tr X (k • R') j| ≤ lam := by
      rw [hTrSmul, abs_mul, abs_of_pos hk, ← hke]
      exact mul_le_mul_of_nonneg_left (hK' j).1 hk.le
    have hinv : k⁻¹ * lam = ell := by
      rw [← hke]
      field_simp
    have hinvfun (j : Fin r) : |tr X (k⁻¹ • R) j| ≤ ell := by
      rw [hTrSmul, abs_mul, abs_of_pos (inv_pos.mpr hk), ← hinv]
      exact mul_le_mul_of_nonneg_left (hK j).1 (inv_nonneg.mpr hk.le)
    have hvi := hVar X b R (k • R') lam (fun j => (hK j).2) hkfun
    have hvi' := hVar X b' R' (k⁻¹ • R) ell (fun j => (hK' j).2) hinvfun
    change inner ℝ (eu V) (eu (k • R') - eu R) ≤ 0 at hvi
    change inner ℝ (eu V') (eu (k⁻¹ • R) - eu R') ≤ 0 at hvi'
    simp only [eu, WithLp.toLp_smul] at hvi hvi'
    have hscaled : inner ℝ (k • eu V') (eu R - k • eu R') ≤ 0 := by
      have he : eu R - k • eu R' = k • (k⁻¹ • eu R - eu R') := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
      rw [he, real_inner_smul_left, real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos hk.le (mul_nonpos_of_nonneg_of_nonpos hk.le hvi')
    obtain ⟨hV, hR⟩ := hFirm (eu V) (eu R) (k • eu V') (k • eu R') hvi hscaled
    have he : eu V + eu R = eu y := by
      change eu V + eu (y - V) = _
      rw [show eu (y - V) = eu y - eu V from WithLp.toLp_sub 2 y V]
      abel
    have he' : eu V' + eu R' = eu y' := by
      change eu V' + eu (y' - V') = _
      rw [show eu (y' - V') = eu y' - eu V' from WithLp.toLp_sub 2 y' V']
      abel
    rw [he, ← smul_add, he'] at hV hR
    have hz (j : Fin r) : |tr X (0 : LassoVec q) j| ≤ ell := by
      simpa [tr] using hell.le
    have hv0 := hVar X b' R' 0 ell (fun j => (hK' j).2) hz
    change inner ℝ (eu V') (eu (0 : LassoVec q) - eu R') ≤ 0 at hv0
    have hv0' : inner ℝ (eu V') (0 - eu R') ≤ 0 := hv0
    obtain ⟨hV0, hR0⟩ := hFirm (eu V') (eu R') 0 0 hv0' (by simp)
    simp only [sub_zero, add_zero, he'] at hV0 hR0
    have hdiff : ‖(k - 1) • eu y'‖ = (|lam - ell| / ell) * ‖eu y'‖ := by
      rw [norm_smul, Real.norm_eq_abs, show k - 1 = (lam - ell) / ell by dsimp [k]; field_simp,
        abs_div, abs_of_pos hell]
    have hmain : ‖eu y - k • eu y'‖ ≤ ‖eu (y-y')‖ + (|lam-ell| / ell) * ‖eu y'‖ := by
      have hh : eu y - k • eu y' = (eu y - eu y') - (k - 1) • eu y' := by
        rw [sub_smul, one_smul]
        abel
      rw [hh, show eu (y-y') = eu y - eu y' from WithLp.toLp_sub 2 y y', ← hdiff]
      exact norm_sub_le _ _
    have hfinish (A B : EuclideanSpace ℝ (Fin q))
        (hAB : ‖A - k • B‖ ≤ ‖eu y - k • eu y'‖) (hB : ‖B‖ ≤ ‖eu y'‖) :
        ‖A-B‖ ≤ ‖eu (y-y')‖ + 2 * (|lam-ell| / ell) * ‖eu y'‖ := by
      have heq : A - B = (A - k • B) + (k - 1) • B := by
        rw [sub_smul, one_smul]
        abel
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, show k - 1 = (lam-ell)/ell by dsimp [k]; field_simp,
        abs_div, abs_of_pos hell]
      have h := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ |lam-ell| / ell)
      linarith only [hAB, hmain, h]
    change ‖eu (V-V')‖ ≤ _ ∧ ‖eu (R-R')‖ ≤ _
    simp only [eu, WithLp.toLp_sub]
    exact ⟨hfinish _ _ hV hV0, hfinish _ _ hR hR0⟩
  have hCardEnergy {q : ℕ} (S : Finset (Fin q)) (v : LassoVec q) (h : ℝ) (hh : 0 ≤ h)
      (hS : ∀ j ∈ S, h ≤ |v j|) : (S.card : ℝ) * h ^ 2 ≤ ‖eu v‖ ^ 2 := by
    have he : ‖eu v‖ ^ 2 = ∑ j, (v j) ^ 2 := by
      rw [hEuNorm, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    rw [he]
    calc
      (S.card : ℝ) * h ^ 2 = ∑ j ∈ S, h ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, (v j) ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        rw [← sq_abs (v j)]
        nlinarith [hS j hj, abs_nonneg (v j)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hActive {q r : ℕ} (path : LassoPath q r) (X : LassoDesign q r)
      (y : LassoVec q) (ell : ℝ) (hell : 0 ≤ ell) :
      let b := path.fit X y ell
      let R := y - mv X b
      ∀ j ∈ lassoSupport b, |tr X R j| = ell := by
    dsimp only
    intro j hj
    have hj' : path.fit X y ell j ≠ 0 := by simpa [lassoSupport] using hj
    obtain ⟨_, h⟩ := hKKT path X y ell hell j
    have hh := congrArg abs h
    rw [abs_mul, abs_mul, abs_of_nonneg hell, abs_abs] at hh
    exact mul_left_cancel₀ (abs_ne_zero.mpr hj') (hh.trans (mul_comm _ _))
  have hAnchorResidual {q r : ℕ} (path : LassoPath q r) (X : LassoDesign q r)
      (y : LassoVec q) (ell K h : ℝ) (hell : 0 < ell) (hK : 0 < K) (hh : 0 ≤ h)
      (hX : ‖op X‖ ≤ K)
      (hSize : h * r ≤ ((lassoSupport (path.fit X y ell)).card : ℝ)) :
      (ell * Real.sqrt h / K) * Real.sqrt (r : ℝ) ≤
        ‖eu (y - mv X (path.fit X y ell))‖ := by
    let R := y - mv X (path.fit X y ell)
    have hb := hCardEnergy (lassoSupport (path.fit X y ell)) (tr X R) ell hell.le
      (fun j hj => (hActive path X y ell hell.le j hj).ge)
    have hs : (ell * (Real.sqrt h * Real.sqrt r)) ^ 2 ≤ ‖eu (tr X R)‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hh, Real.sq_sqrt (Nat.cast_nonneg r)]
      calc
        ell ^ 2 * (h * r) ≤ ell ^ 2 * ((lassoSupport (path.fit X y ell)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hSize (sq_nonneg ell)
        _ ≤ _ := by simpa only [mul_comm] using hb
    have hA : ell * (Real.sqrt h * Real.sqrt r) ≤ ‖eu (tr X R)‖ := by
      have hnon : 0 ≤ ell * (Real.sqrt h * Real.sqrt r) := by positivity
      nlinarith only [hs, hnon, norm_nonneg (eu (tr X R))]
    have hT := hBoundTr X R
    have hcap := mul_le_mul_of_nonneg_right hX (norm_nonneg (eu R))
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hK).2
    simpa only [mul_assoc, mul_comm K] using hA.trans (hT.trans hcap)
  have hEnergyFrac {q : ℕ} (hq : 0 < q) (S : Finset (Fin q)) (v : LassoVec q)
      (g h e : ℝ) (hg : 0 ≤ g) (hh : 0 < h)
      (hnorm : ‖eu v‖ ≤ g * Real.sqrt q) (hsmall : g ^ 2 ≤ h ^ 2 * e)
      (hS : ∀ j ∈ S, h ≤ |v j|) : (S.card : ℝ) / q ≤ e := by
    have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
    have h0 := hCardEnergy S v h hh.le hS
    have h1 : ‖eu v‖ ^ 2 ≤ g ^ 2 * q := by
      have hh' : ‖eu v‖ ^ 2 ≤ (g * Real.sqrt q) ^ 2 := by
        nlinarith only [hnorm, norm_nonneg (eu v), mul_nonneg hg (Real.sqrt_nonneg q)]
      simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)] using hh'
    have h2 : (S.card : ℝ) * h ^ 2 ≤ (e * q) * h ^ 2 := by
      calc
        _ ≤ g ^ 2 * q := h0.trans h1
        _ ≤ h ^ 2 * e * q := mul_le_mul_of_nonneg_right hsmall hqR.le
        _ = _ := by ring
    exact (div_le_iff₀ hqR).2 (le_of_mul_le_mul_right h2 (by positivity))
  have hAddBound {q r : ℕ} (hr : 0 < r) (path : LassoPath q r) (X : LassoDesign q r)
      (y y' : LassoVec q) (lam ell w K η v : ℝ) (hlam : 0 < lam) (hell : 0 < ell)
      (hw : 0 < w) (hK : 0 < K) (hη : 0 ≤ η)
      (hlamell : |lam-ell| ≤ w*ell/2) (hX : ‖op X‖ ≤ K)
      (hsmall : (K*η)^2 ≤ (w*ell/2)^2 * v) :
      let b := path.fit X y lam
      let b' := path.fit X y' ell
      let R := y - mv X b
      let R' := y' - mv X b'
      let B := Finset.univ.filter (fun j => b' j = 0 ∧ (1-w)*ell ≤ |tr X R' j| ∧ |tr X R' j| ≤ ell)
      ‖eu (R-R')‖ ≤ η * Real.sqrt r →
      (((lassoSupport b \ lassoSupport b').card : ℝ) / r) ≤ (B.card : ℝ) / r + v := by
    dsimp only
    let b := path.fit X y lam
    let b' := path.fit X y' ell
    let R := y - mv X b
    let R' := y' - mv X b'
    let B := Finset.univ.filter (fun j => b' j = 0 ∧ (1-w)*ell ≤ |tr X R' j| ∧ |tr X R' j| ≤ ell)
    let S := lassoSupport b \ lassoSupport b'
    intro hnr
    let W := Finset.univ.filter (fun j => w*ell/2 ≤ |tr X (R-R') j|)
    have hsub : S ⊆ B ∪ W := by
      intro j hj
      obtain ⟨hj, hj'⟩ := Finset.mem_sdiff.mp hj
      have hj0 : b' j = 0 := by simpa [lassoSupport, b'] using hj'
      by_cases hnear : (1-w)*ell ≤ |tr X R' j|
      · exact Finset.mem_union_left W (Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, hj0, hnear, (hKKT path X y' ell hell.le j).1⟩)
      · have h1 : |tr X R j| = lam := hActive path X y lam hlam.le j hj
        have h2 : ell - lam ≤ w*ell/2 := by
          rw [show ell-lam = -(lam-ell) by ring]
          exact (neg_le_abs (lam-ell)).trans hlamell
        have h3 := abs_sub_abs_le_abs_sub (tr X R j) (tr X R' j)
        rw [h1] at h3
        have hh : w*ell/2 ≤ |tr X (R-R') j| := by
          rw [hTrSub]
          change w*ell/2 ≤ |tr X R j - tr X R' j|
          linarith [lt_of_not_ge hnear]
        exact Finset.mem_union_right B (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hh⟩)
    have hnorm : ‖eu (tr X (R-R'))‖ ≤ (K*η)*Real.sqrt r := by
      calc
        _ ≤ ‖op X‖ * ‖eu (R-R')‖ := hBoundTr X _
        _ ≤ K * ‖eu (R-R')‖ := mul_le_mul_of_nonneg_right hX (norm_nonneg _)
        _ ≤ K * (η*Real.sqrt r) := mul_le_mul_of_nonneg_left hnr hK.le
        _ = _ := by ring
    have hW := hEnergyFrac hr W (tr X (R-R')) (K*η) (w*ell/2) v (by positivity) (by positivity)
      hnorm hsmall (fun j hj => (Finset.mem_filter.mp hj).2)
    have hcard : (S.card : ℝ) ≤ (B.card : ℝ) + (W.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le B W)
    change (S.card : ℝ) / r ≤ (B.card : ℝ) / r + v
    have hc := div_le_div_of_nonneg_right hcard (Nat.cast_nonneg r)
    rw [add_div] at hc
    linarith only [hc, hW]
  have hLossBound {q r : ℕ} (hr : 0 < r) (X : LassoDesign q r) (b b' : LassoVec r)
      (ρ κ ν η v : ℝ) (hκ : 0 < κ) (hν : 0 < ν) (hη : 0 ≤ η)
      (hsubmatrix : ∀ z : LassoVec r, ((lassoSupport z).card : ℝ) ≤ ρ * r →
        κ * ‖eu z‖ ≤ ‖eu (mv X z)‖)
      (hU : (((lassoSupport b ∪ lassoSupport b').card : ℕ) : ℝ) ≤ ρ * r)
      (hV : ‖eu (mv X b - mv X b')‖ ≤ η * Real.sqrt r)
      (hsmall : (η/κ)^2 ≤ ν^2*v) :
      let B := Finset.univ.filter (fun j => b' j ≠ 0 ∧ |b' j| ≤ ν)
      (((lassoSupport b' \ lassoSupport b).card : ℝ) / r) ≤ (B.card : ℝ) / r + v := by
    dsimp only
    let S := lassoSupport b' \ lassoSupport b
    let B := Finset.univ.filter (fun j => b' j ≠ 0 ∧ |b' j| ≤ ν)
    let W := Finset.univ.filter (fun j => ν ≤ |(b-b') j|)
    have hS' : lassoSupport (b-b') ⊆ lassoSupport b ∪ lassoSupport b' := by
      intro j hj
      simp only [Finset.mem_union, lassoSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra! hn
      change b j - b' j ≠ 0 at hj
      simp [hn.1, hn.2] at hj
    have hnorm : ‖eu (b-b')‖ ≤ (η/κ)*Real.sqrt r := by
      have hcard : ((lassoSupport (b-b')).card : ℝ) ≤ ((lassoSupport b ∪ lassoSupport b').card : ℝ) := by
        exact_mod_cast Finset.card_le_card hS'
      have hs := hsubmatrix (b-b') (hcard.trans hU)
      rw [hMvSub] at hs
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hκ).2
      simpa only [mul_comm κ] using hs.trans hV
    have hsub : S ⊆ B ∪ W := by
      intro j hj
      obtain ⟨hj', hj⟩ := Finset.mem_sdiff.mp hj
      have hj0 : b j = 0 := by simpa [lassoSupport] using hj
      have hj'0 : b' j ≠ 0 := by simpa [lassoSupport] using hj'
      by_cases ht : |b' j| ≤ ν
      · exact Finset.mem_union_left W (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj'0, ht⟩)
      · have hW : ν ≤ |(b-b') j| := by
          change ν ≤ |b j - b' j|
          simpa [hj0] using (le_of_not_ge ht : ν ≤ |b' j|)
        exact Finset.mem_union_right B (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hW⟩)
    have hW := hEnergyFrac hr W (b-b') (η/κ) ν v (by positivity) hν hnorm hsmall
      (fun j hj => (Finset.mem_filter.mp hj).2)
    have hcard : (S.card : ℝ) ≤ (B.card : ℝ) + (W.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le B W)
    change (S.card : ℝ) / r ≤ (B.card : ℝ) / r + v
    have hc := div_le_div_of_nonneg_right hcard (Nat.cast_nonneg r)
    rw [add_div] at hc
    linarith only [hc, hW]
  have hCounts {q : ℕ} (S T P : Finset (Fin q)) (e : ℝ)
      (hST : ((S \ T).card : ℝ) / q ≤ e) (hTS : ((T \ S).card : ℝ) / q ≤ e) :
      |((S \ P).card : ℝ) / q - ((T \ P).card : ℝ) / q| ≤ e ∧
      |((S ∩ P).card : ℝ) / q - ((T ∩ P).card : ℝ) / q| ≤ e := by
    have hdiff (A B C : Finset (Fin q)) (h : A \ B ⊆ C) :
        (A.card : ℝ) / q - (B.card : ℝ) / q ≤ (C.card : ℝ) / q := by
      have hAB := Finset.card_sdiff_add_card_inter A B
      have hI := Finset.card_le_card (show A ∩ B ⊆ B from fun _ hj => (Finset.mem_inter.mp hj).2)
      have hC := Finset.card_le_card h
      have hN : A.card ≤ C.card + B.card := by omega
      have hR : (A.card : ℝ) ≤ (C.card : ℝ) + (B.card : ℝ) := by exact_mod_cast hN
      have hq := div_le_div_of_nonneg_right hR (Nat.cast_nonneg q)
      rw [add_div] at hq
      linarith only [hq]
    have hsd (A B : Finset (Fin q)) : (A \ P) \ (B \ P) ⊆ A \ B := by
      intro j hj
      simp only [Finset.mem_sdiff] at hj ⊢
      tauto
    have hin (A B : Finset (Fin q)) : (A ∩ P) \ (B ∩ P) ⊆ A \ B := by
      intro j hj
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hj ⊢
      tauto
    have ha := (hdiff _ _ _ (hsd S T)).trans hST
    have hb := (hdiff _ _ _ (hsd T S)).trans hTS
    have hc := (hdiff _ _ _ (hin S T)).trans hST
    have hd := (hdiff _ _ _ (hin T S)).trans hTS
    exact ⟨abs_le.mpr ⟨by linarith only [hb], ha⟩, abs_le.mpr ⟨by linarith only [hd], hc⟩⟩
  have hUnique (s : ℝ≥0) (hs : 0 < s) (x : I) (z : ℝ × ℝ)
      (hz : calibrated s x z) : z = states s hs x := by
    obtain ⟨Q, hQ, _⟩ := noisy_compact_path_6b2d767b delta eps hDelta hEpsPos hEpsLt
      n p hnPos hpPos hn hp hRatio prior hPrior s hs fitPath l L hl hlL
    exact ((hQ x x.2).2.2 z hz).trans
      (((hQ x x.2).2.2 (states s hs x) (hstates s hs x x.2).1).symm)
  have hDesignEvent (s : ℝ≥0) (A : ∀ m, Set (LassoDesign (n m) (p m)))
      (hA : ∀ m, MeasurableSet (A m))
      (hA1 : Tendsto (fun m => (Xlaw m).real (A m)) atTop (𝓝 (1 : ℝ))) :
      NGood s (fun m => {ω | ω.1 ∈ A m}) := by
    refine ⟨fun m => (hA m).preimage measurable_fst, ?_⟩
    have he (m : ℕ) : (noisyLaw s m).real {ω | ω.1 ∈ A m} = (Xlaw m).real (A m) := by
      have hset : {ω : LassoSample (n m) (p m) | ω.1 ∈ A m} = A m ×ˢ Set.univ := by
        ext ω
        simp [Set.mem_prod]
      rw [hset]
      change ((Xlaw m).prod ((Blaw m).prod (Zlaw s m))).real (A m ×ˢ Set.univ) = _
      rw [measureReal_def, Measure.prod_prod, IsProbabilityMeasure.measure_univ, mul_one, measureReal_def]
    simpa only [he] using hA1
  have hProductMoment (μ : Measure ℝ) [IsProbabilityMeasure μ]
      (hμ : Integrable (fun x : ℝ => x^2) μ) (H : ℝ)
      (hH : (∫ x : ℝ, x^2 ∂μ) < H) :
      Tendsto (fun j : ℕ => (Measure.pi (fun _ : Fin j => μ)).real
        {x : LassoVec j | (j : ℝ)⁻¹ * ∑ i, (x i)^2 ≤ H}) atTop (𝓝 (1 : ℝ)) := by
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let V := fun (i : ℕ) (ω : ℕ → ℝ) => (ω i)^2
    have hV (i : ℕ) : Measurable (V i) := (measurable_pi_apply i).pow_const 2
    have hEval (i : ℕ) : MeasurePreserving (Function.eval i) P μ :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i
    have hvi : Integrable (V 0) P := ((hEval 0).integrable_comp hμ.aestronglyMeasurable).mpr hμ
    have hind : iIndepFun V P := iIndepFun_infinitePi (fun _ => (continuous_pow 2).measurable)
    have hidist (i : ℕ) : IdentDistrib (V i) (V 0) P P := by
      refine ⟨(hV i).aemeasurable, (hV 0).aemeasurable, ?_⟩
      have hh (j : ℕ) : P.map (V j) = μ.map (fun x : ℝ => x^2) := by
        change P.map ((fun x : ℝ => x^2) ∘ Function.eval j) = _
        rw [← Measure.map_map (continuous_pow 2).measurable (hEval j).measurable, (hEval j).map_eq]
      rw [hh, hh]
    have hlim := strong_law_ae V hvi (fun _ _ h => hind.indepFun h) hidist
    have hint : (∫ ω, V 0 ω ∂P) = ∫ x : ℝ, x^2 ∂μ := by
      have hm : AEStronglyMeasurable (fun x : ℝ => x^2) (P.map (Function.eval 0)) := by
        rw [(hEval 0).map_eq]
        exact hμ.aestronglyMeasurable
      rw [← (hEval 0).map_eq, integral_map (hEval 0).measurable.aemeasurable hm]
    let T := fun j : ℕ => {ω : ℕ → ℝ | (j : ℝ)⁻¹ * ∑ i ∈ Finset.range j, V i ω ≤ H}
    have hT (j : ℕ) : MeasurableSet (T j) := by
      apply measurableSet_le _ measurable_const
      fun_prop
    have hprob : Tendsto (fun j => P (T j)) atTop (𝓝 (1 : ENNReal)) := by
      letI : IsProbabilityMeasure P := by dsimp [P]; infer_instance
      have hh := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) (As := T)
        atTop MeasurableSet.univ hT (by
          filter_upwards [hlim] with ω hω
          rw [hint] at hω
          have hev := hω.eventually_lt_const hH
          filter_upwards [hev] with j hj
          exact ⟨fun _ => Set.mem_univ _, fun _ => le_of_lt hj⟩)
      simpa only [IsProbabilityMeasure.measure_univ] using hh
    let R := fun j : ℕ => {x : LassoVec j | (j : ℝ)⁻¹ * ∑ i, (x i)^2 ≤ H}
    have hR (j : ℕ) : MeasurableSet (R j) := by
      apply measurableSet_le _ measurable_const
      fun_prop
    have heq (j : ℕ) : (Measure.pi (fun _ : Fin j => μ)) (R j) = P (T j) := by
      let e : (Finset.range j) ≃ Fin j :=
        ((Equiv.subtypeEquivRight (fun _ : ℕ => Finset.mem_range)).trans Fin.equivSubtype.symm)
      let f : (ℕ → ℝ) → LassoVec j := fun x i => x i.val
      have hr : MeasurePreserving (Finset.range j).restrict P
          (Measure.pi (fun _ : (Finset.range j) => μ)) :=
        ⟨(Finset.range j).measurable_restrict, Measure.infinitePi_map_restrict (fun _ : ℕ => μ)⟩
      have hf : MeasurePreserving f P (Measure.pi (fun _ : Fin j => μ)) := by
        have hh := (measurePreserving_piCongrLeft (fun _ : Fin j => μ) e).comp hr
        exact hh
      have hpre : f ⁻¹' R j = T j := by
        ext x
        change ((j : ℝ)⁻¹ * ∑ i : Fin j, (x i.val)^2 ≤ H) ↔ _
        rw [Fin.sum_univ_eq_sum_range (fun i => (x i)^2)]
        rfl
      rw [← hf.measure_preimage (hR j).nullMeasurableSet, hpre]
    have hlim' := (ENNReal.tendsto_toReal (by simp : (1 : ENNReal) ≠ ⊤)).comp hprob
    simpa only [Function.comp_apply, ENNReal.toReal_one, measureReal_def, heq, R] using hlim'
  have hSelection (a t : ℝ) (ha : 0 < a) (ht : 0 < t) : selection a t = fd a + td a t := by
    let γ := gaussianReal 0 1
    letI : NoAtoms γ := noAtoms_gaussianReal (by norm_num)
    have htail : γ.real {w : ℝ | a < |w|} = 2 * lassoPhi (-a) := by
      have he : (fun x : ℝ => -x) ⁻¹' Set.Iio (-a) = Set.Ioi a := by
        ext x
        change -x < -a ↔ a < x
        constructor <;> intro h <;> linarith
      have hmap : Measure.map (fun x : ℝ => -x) γ = γ := by
        simpa [γ] using (gaussianReal_map_neg (μ := 0) (v := 1))
      have hsym := Measure.map_apply (μ := γ) (show Measurable (fun x : ℝ => -x) by fun_prop)
        (s := Set.Iio (-a)) measurableSet_Iio
      rw [hmap, he] at hsym
      have hLo : γ.real (Set.Iio (-a)) = γ.real (Set.Iic (-a)) := by
        have hs : Set.Iio (-a) = Set.Iic (-a) \ {-a} := by
          ext x
          change x < -a ↔ x ≤ -a ∧ x ≠ -a
          exact ⟨fun h => ⟨h.le, h.ne⟩, fun h => lt_of_le_of_ne h.1 h.2⟩
        rw [hs, measureReal_diff (by simp) (measurableSet_singleton _)]
        simp [Measure.real, NoAtoms.measure_singleton]
      have hsets : {w : ℝ | a < |w|} = Set.Ioi a ∪ Set.Iio (-a) := by
        ext w
        change a < |w| ↔ a < w ∨ w < -a
        by_cases h : 0 ≤ w
        · rw [abs_of_nonneg h]
          constructor
          · exact Or.inl
          · rintro (h' | h') <;> linarith
        · rw [abs_of_neg (lt_of_not_ge h)]
          constructor
          · exact fun h' => Or.inr (by linarith)
          · rintro (h' | h') <;> linarith
      have hdis : Disjoint (Set.Ioi a) (Set.Iio (-a)) := by
        refine Set.disjoint_left.mpr ?_
        intro x hx hnx
        change a < x at hx
        change x < -a at hnx
        linarith
      rw [hsets, measureReal_union hdis measurableSet_Iio]
      have hh : γ.real (Set.Ioi a) = γ.real (Set.Iio (-a)) := congrArg ENNReal.toReal hsym.symm
      change _ = 2 * cdf γ (-a)
      rw [cdf_eq_real, hh, hLo]
      ring
    have hatom : prior.real ({0} : Set ℝ) = 1 - eps := by
      have hset : ({0} : Set ℝ) = {b : ℝ | b ≠ 0}ᶜ := by ext b; simp
      have hms : MeasurableSet {b : ℝ | b ≠ 0} := (measurableSet_eq_fun measurable_id measurable_const).compl
      rw [hset, measureReal_compl hms, probReal_univ]
      change 1 - (prior {b : ℝ | b ≠ 0}).toReal = _
      rw [hPrior.2.2, ENNReal.toReal_ofReal hEpsPos.le]
    let E₀ : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ {w : ℝ | a < |w|}
    let E₁ : Set (ℝ × ℝ) := {bw | bw.1 ≠ 0 ∧ a*t < |u t bw|}
    have hset : {bw : ℝ × ℝ | a*t < |u t bw|} = E₀ ∪ E₁ := by
      ext bw
      change a*t < |bw.1+t*bw.2| ↔ (bw.1 = 0 ∧ a < |bw.2|) ∨ (bw.1 ≠ 0 ∧ a*t < |bw.1+t*bw.2|)
      by_cases h : bw.1 = 0
      · simp [h, abs_mul, abs_of_pos ht, mul_comm t, ht]
      · simp [h]
    have hdis : Disjoint E₀ E₁ := by
      refine Set.disjoint_left.mpr ?_
      intro bw h0 h1
      exact h1.1 h0.1
    have hE₁ : MeasurableSet E₁ := by
      have hsel : MeasurableSet {bw : ℝ × ℝ | a*t < |u t bw|} :=
        measurableSet_lt measurable_const (show Measurable (fun bw : ℝ × ℝ => |u t bw|) by dsimp [u]; fun_prop)
      exact (measurableSet_eq_fun measurable_fst measurable_const).compl.inter hsel
    change joint.real {bw : ℝ × ℝ | a*t < |u t bw|} = fd a + joint.real E₁
    rw [hset, measureReal_union hdis hE₁]
    have h0 : joint.real E₀ = prior.real ({0} : Set ℝ) * γ.real {w : ℝ | a < |w|} := by
      change (prior.prod γ).real (({0} : Set ℝ) ×ˢ {w : ℝ | a < |w|}) = _
      rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, measureReal_def, measureReal_def]
    rw [h0, hatom, htail]
    dsimp [fd]
    ring
  let ramp (ν b : ℝ) : ℝ := min 1 (max 0 ((|b| - ν) / ν))
  have hRampNonneg (ν b : ℝ) : 0 ≤ ramp ν b := by dsimp [ramp]; positivity
  have hRampLe (ν b : ℝ) : ramp ν b ≤ 1 := min_le_left _ _
  have hRampZero (ν b : ℝ) (hν : 0 < ν) (hb : |b| ≤ ν) : ramp ν b = 0 := by
    have h : (|b| - ν) / ν ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) hν.le
    simp [ramp, max_eq_left h]
  have hRampOne (ν b : ℝ) (hν : 0 < ν) (hb : 2*ν ≤ |b|) : ramp ν b = 1 := by
    have h : 1 ≤ (|b| - ν)/ν := (le_div_iff₀ hν).mpr (by linarith)
    exact min_eq_left (h.trans (le_max_right _ _))
  have hSoftAbs (x c : ℝ) (hc : 0 ≤ c) : |soft x c| = max (|x|-c) 0 := by
    rw [hSoft]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [Real.sign_of_neg hx, neg_one_mul, abs_neg, abs_of_nonneg (le_max_right _ _)]
    · rw [Real.sign_zero, zero_mul, abs_zero, zero_sub, max_eq_right (neg_nonpos.mpr hc)]
    · rw [Real.sign_of_pos hx, one_mul, abs_of_nonneg (le_max_right _ _)]
  have hRampModel (ν : ℝ) (z bw : ℝ × ℝ) (hz : 0 ≤ z.1*z.2) :
      ramp ν (soft (u z.2 bw) (z.1*z.2)) =
        min 1 (max 0 ((max (|u z.2 bw|-z.1*z.2) 0 - ν)/ν)) := by
    dsimp only [ramp]
    rw [hSoftAbs _ _ hz]
  have hLocal : ∀ (x : I) (e : ℝ), 0 < e → ∃ r > 0,
      ∃ E : ∀ m, Set (LassoSample (n m) (p m)), Good E ∧
        ∀ m sample, sample ∈ E m → ∀ y ∈ I, dist y (x : ℝ) < r →
          |F m sample y - f x| ≤ e ∧ |D m sample y - d x| ≤ e := by
    intro x e he
    let ell : ℝ := x
    have hell : 0 < ell := hI x x.2
    obtain ⟨hc, hpos, hlt⟩ := hchosen x
    obtain ⟨s, z, hs, hs0, hz, ha, ht, hzt, hf, hd⟩ := hc
    let q := fd (a x) + td (a x) (t x)
    have hq : 0 < q := hpos
    have hqd : q < delta := hlt
    obtain ⟨ρ, hqρ, hρd⟩ := exists_between hqd
    obtain ⟨K, κ, hK, hκ, hGA⟩ := gaussian_sparse_conditioning_c301a27b delta ρ (hq.trans hqρ) hρd
    obtain ⟨A, hA, hA1, hAX⟩ := hGA n p hnPos hpPos hn hp hRatio
    let v := min (e/12) (min (q/8) ((ρ-q)/12))
    have hρq : 0 < ρ-q := sub_pos.mpr hqρ
    have hv : 0 < v := by dsimp [v]; positivity
    have hve : v ≤ e/12 := min_le_left _ _
    have hvq : v ≤ q/8 := (min_le_right _ _).trans (min_le_left _ _)
    have hvρ : v ≤ (ρ-q)/12 := (min_le_right _ _).trans (min_le_right _ _)
    let c := ell * Real.sqrt (q/2) / K
    have hcpos : 0 < c := by dsimp [c]; positivity
    obtain ⟨C, hC, hBand⟩ := gaussian_inactive_score_band_dd663556 delta ell c hDelta hell hcpos
    let w := min (1/2 : ℝ) (v/C)
    have hw : 0 < w := by dsimp [w]; positivity
    have hw1 : w < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hCw : C*w ≤ v := by
      rw [mul_comm]
      exact (le_div_iff₀ hC).mp (min_le_right _ _)
    have hCaps : ∃ B Z : ℝ, 0 < B ∧ 0 < Z ∧ ∀ s₀ : ℝ≥0, 0 < s₀ →
        ∃ E : ∀ m, Set (LassoSample (n m) (p m)), NGood s₀ E ∧
          ∀ m (ω : LassoSample (n m) (p m)), ω ∈ E m →
            ‖eu ω.2.1‖ ≤ B * Real.sqrt (p m : ℝ) ∧
            ‖eu ω.2.2‖ ≤ Z * (s₀ : ℝ) * Real.sqrt (p m : ℝ) := by
      let M := max 1 ((∫ x : ℝ, x^2 ∂prior) + 1)
      have hM : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hMg : (∫ x : ℝ, x^2 ∂prior) < M := by
        exact (lt_add_one _).trans_le (le_max_right _ _)
      have hQ : 0 < 2*(delta+1) := by positivity
      refine ⟨Real.sqrt M, Real.sqrt (2*(delta+1)), Real.sqrt_pos.2 hM, Real.sqrt_pos.2 hQ, ?_⟩
      intro σ hσ
      have hσR : 0 < (σ : ℝ) := by exact_mod_cast hσ
      have hInt : Integrable (fun x : ℝ => x^2) (gaussianReal 0 (σ^2)) := by
        exact (show MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 (σ^2)) from memLp_id_gaussianReal 2).integrable_sq
      have hm2 : (∫ x : ℝ, x^2 ∂gaussianReal 0 (σ^2)) = (σ : ℝ)^2 := by
        have hh := variance_eq_integral (X := (id : ℝ → ℝ)) (μ := gaussianReal 0 (σ^2)) measurable_id.aemeasurable
        rw [variance_id_gaussianReal] at hh
        change ((σ^2 : ℝ≥0) : ℝ) = (∫ x : ℝ, (x - ∫ y : ℝ, y ∂gaussianReal 0 (σ^2))^2 ∂gaussianReal 0 (σ^2)) at hh
        simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_pow] using hh.symm
      let U : ∀ m, Set (LassoVec (p m)) := fun m => {b | (p m : ℝ)⁻¹ * ∑ j, (b j)^2 ≤ M}
      let W : ∀ m, Set (LassoVec (n m)) := fun m => {z | (n m : ℝ)⁻¹ * ∑ j, (z j)^2 ≤ 2*(σ : ℝ)^2}
      have hUm (m : ℕ) : MeasurableSet (U m) := by
        apply measurableSet_le _ measurable_const
        fun_prop
      have hWm (m : ℕ) : MeasurableSet (W m) := by
        apply measurableSet_le _ measurable_const
        fun_prop
      have hU := (hProductMoment prior hPrior.2.1 M hMg).comp hp
      have hW := (hProductMoment (gaussianReal 0 (σ^2)) hInt (2*(σ : ℝ)^2)
        (by rw [hm2]; nlinarith only [sq_pos_of_pos hσR])).comp hn
      have hR := hRatio.eventually_lt_const (lt_add_one delta)
      let E : ∀ m, Set (LassoSample (n m) (p m)) := fun m =>
        if (n m : ℝ)/(p m : ℝ) < delta+1 then Set.univ ×ˢ (U m ×ˢ W m) else ∅
      refine ⟨E, ⟨?_, ?_⟩, ?_⟩
      · intro m
        dsimp only [E]
        split
        · exact MeasurableSet.univ.prod ((hUm m).prod (hWm m))
        · exact MeasurableSet.empty
      · have hprod : Tendsto (fun m => (Blaw m).real (U m) * (Zlaw σ m).real (W m)) atTop (𝓝 (1 : ℝ)) := by
          have hh := hU.mul hW
          rw [mul_one] at hh
          exact hh
        apply hprod.congr'
        filter_upwards [hR] with m hm
        change _ = (noisyLaw σ m).real (E m)
        dsimp only [E]
        rw [if_pos hm]
        change _ = ((Xlaw m).prod ((Blaw m).prod (Zlaw σ m))).real (Set.univ ×ˢ (U m ×ˢ W m))
        have hxone : Xlaw m Set.univ = 1 := by
          change (Measure.pi (fun _ : Fin (n m) => Measure.pi (fun _ : Fin (p m) =>
            gaussianReal 0 ((n m : ℝ≥0)⁻¹)))) Set.univ = 1
          exact IsProbabilityMeasure.measure_univ
        simp only [measureReal_def, Measure.prod_prod, hxone, one_mul, ENNReal.toReal_mul]
      · intro m ω hm
        by_cases hr : (n m : ℝ)/(p m : ℝ) < delta+1
        · have hmem : ω ∈ Set.univ ×ˢ (U m ×ˢ W m) := by simpa only [E, if_pos hr] using hm
          obtain ⟨hu, hw⟩ := (Set.mem_prod.mp hmem).2
          have hpn : 0 < (p m : ℝ) := by exact_mod_cast hpPos m
          have hnn : 0 < (n m : ℝ) := by exact_mod_cast hnPos m
          have hu' : (∑ i, (ω.2.1 i)^2) ≤ M*(p m : ℝ) := by
            apply (div_le_iff₀ hpn).mp
            simpa only [div_eq_mul_inv, mul_comm] using hu
          have hw' : (∑ i, (ω.2.2 i)^2) ≤ (2*(σ : ℝ)^2)*(n m : ℝ) := by
            apply (div_le_iff₀ hnn).mp
            change (n m : ℝ)⁻¹ * (∑ i, (ω.2.2 i)^2) ≤ 2*(σ : ℝ)^2 at hw
            rw [div_eq_mul_inv, mul_comm ((∑ i, (ω.2.2 i)^2) : ℝ)]
            exact hw
          have hn' := (div_lt_iff₀ hpn).mp hr
          have hz' := hw'.trans (mul_le_mul_of_nonneg_left hn'.le (by positivity : 0 ≤ 2*(σ : ℝ)^2))
          constructor
          · rw [hEuNorm, ← Real.sqrt_mul hM.le]
            exact Real.sqrt_le_sqrt hu'
          · rw [hEuNorm, ← Real.sqrt_sq hσR.le, ← Real.sqrt_mul hQ.le,
                ← Real.sqrt_mul (mul_nonneg hQ.le (sq_nonneg (σ : ℝ)))]
            apply Real.sqrt_le_sqrt
            convert hz' using 1 <;> ring
        · simpa only [E, if_neg hr, Set.mem_empty_iff_false] using hm
    obtain ⟨B, Z, hB, hZ, hCaps⟩ := hCaps
    let Y := K*B+Z
    have hY : 0 < Y := by dsimp [Y]; positivity
    have hSmall : ∃ ν : ℝ, 0 < ν ∧ ∀ᶠ k in atTop,
        ∃ E : ∀ m, Set (LassoSample (n m) (p m)), NGood (s k) E ∧
          ∀ m (ω : LassoSample (n m) (p m)), ω ∈ E m →
            let b := (fitPath m).fit ω.1 (lassoResponse ω) ell
            ((Finset.univ.filter (fun j => b j ≠ 0 ∧ |b j| ≤ ν)).card : ℝ) / (p m : ℝ) ≤ v := by
      letI : IsProbabilityMeasure joint := by dsimp [joint]; infer_instance
      let z₀ : ℝ × ℝ := (a x, t x)
      let g := fun (z bw : ℝ × ℝ) => soft (u z.2 bw) (z.1*z.2)
      let S₀ : Set (ℝ × ℝ) := {bw | z₀.1*z₀.2 < |u z₀.2 bw|}
      have hS₀ : MeasurableSet S₀ := measurableSet_lt measurable_const
        (show Measurable (fun bw : ℝ × ℝ => |u z₀.2 bw|) by dsimp [u]; fun_prop)
      have hP k : 0 ≤ (z k).1 * (z k).2 := mul_nonneg (hz k).1.1.le (hz k).1.2.1.le
      have hP₀ : 0 ≤ z₀.1*z₀.2 := mul_nonneg ha.le ht.le
      have hm (ν : ℝ) (z : ℝ × ℝ) (hz : 0 ≤ z.1*z.2) :
          Continuous (fun bw => ramp ν (g z bw)) := by
        simp only [g, hRampModel _ _ _ hz, u]
        fun_prop
      have hdom (ν : ℝ) (z bw : ℝ × ℝ) : ‖ramp ν (g z bw)‖ ≤ (1 : ℝ) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (hRampNonneg ..)]
        exact hRampLe ..
      have hlim₀ : Tendsto (fun j => ∫ bw, ramp (sq j : ℝ) (g z₀ bw) ∂joint) atTop (𝓝 q) := by
        have heq : (∫ bw, S₀.indicator (1 : ℝ × ℝ → ℝ) bw ∂joint) = q := by
          rw [integral_indicator_one hS₀]
          exact hSelection (a x) (t x) ha ht
        rw [← heq]
        apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        · intro j
          exact (hm (sq j : ℝ) z₀ hP₀).aestronglyMeasurable
        · exact integrable_const 1
        · intro j
          exact Eventually.of_forall (hdom (sq j : ℝ) z₀)
        · refine Eventually.of_forall (fun bw => ?_)
          by_cases hb : bw ∈ S₀
          · have hpos : 0 < |g z₀ bw| := by
              change z₀.1*z₀.2 < |u z₀.2 bw| at hb
              dsimp only [g]
              rw [hSoftAbs _ _ hP₀]
              exact (sub_pos.mpr hb).trans_le (le_max_left _ _)
            rw [Set.indicator_of_mem hb]
            apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).congr'
            filter_upwards [hsqR.eventually_lt_const (show 0 < |g z₀ bw|/2 by positivity)] with j hj
            exact (hRampOne _ _ (by exact_mod_cast (hsq j).1) (by linarith)).symm
          · have hzero : |g z₀ bw| = 0 := by
              change ¬ z₀.1*z₀.2 < |u z₀.2 bw| at hb
              dsimp only [g]
              rw [hSoftAbs _ _ hP₀, max_eq_right (sub_nonpos.mpr (le_of_not_gt hb))]
            rw [Set.indicator_of_notMem hb]
            apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
            exact Eventually.of_forall (fun j => (hRampZero _ _ (by exact_mod_cast (hsq j).1)
              (by rw [hzero]; positivity)).symm)
      obtain ⟨j,hj⟩ := (hlim₀.eventually_const_lt (show q-v/4 < q by linarith)).exists
      let ν : ℝ := sq j
      have hν : 0 < ν := by exact_mod_cast (hsq j).1
      refine ⟨ν,hν,?_⟩
      have hlim : Tendsto (fun k => ∫ bw, ramp ν (g (z k) bw) ∂joint) atTop
          (𝓝 (∫ bw, ramp ν (g z₀ bw) ∂joint)) := by
        apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        · exact fun k => (hm ν (z k) (hP k)).aestronglyMeasurable
        · exact integrable_const 1
        · exact fun k => Eventually.of_forall (hdom ν (z k))
        · refine Eventually.of_forall (fun bw => ?_)
          let M := fun z : ℝ × ℝ => min 1 (max 0 ((max (|u z.2 bw|-z.1*z.2) 0 - ν)/ν))
          have hc : Continuous M := by dsimp [M,u]; fun_prop
          have hk (k : ℕ) : ramp ν (g (z k) bw) = M (z k) := hRampModel _ _ _ (hP k)
          have h0 : ramp ν (g z₀ bw) = M z₀ := hRampModel _ _ _ hP₀
          simp only [hk, h0]
          exact (hc.continuousAt (x := z₀)).tendsto.comp hzt
      have hj' : q-v/4 < ∫ bw, ramp ν (g z₀ bw) ∂joint := hj
      have hlateR := hlim.eventually_const_lt (show q-v/2 < ∫ bw, ramp ν (g z₀ bw) ∂joint by linarith)
      have hlimTotal := hf.add hd
      have hlateT := hlimTotal.eventually_lt_const (show q+v/8 > q by linarith)
      filter_upwards [hlateR, hlateT] with k hkR hkT
      let ψ : ℝ × ℝ → ℝ := fun b => ramp ν b.1
      let euc := fun b : ℝ × ℝ => Real.sqrt (b.1^2+b.2^2)
      have hψ : ∃ C : ℝ, 0 ≤ C ∧ ∀ b b' : ℝ × ℝ,
          |ψ b - ψ b'| ≤ C * (1 + euc b + euc b') * euc (b-b') := by
        have hclip : LipschitzWith 1 (fun u : ℝ => min 1 (max 0 u)) := by
          simpa [id] using (LipschitzWith.const (α := ℝ) (1 : ℝ)).min
            ((LipschitzWith.const (α := ℝ) (0 : ℝ)).max (LipschitzWith.id (α := ℝ)))
        refine ⟨ν⁻¹, inv_nonneg.mpr hν.le, ?_⟩
        intro b b'
        have hh := hclip.dist_le_mul ((|b.1| - ν)/ν) ((|b'.1| - ν)/ν)
        simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hh
        change |ψ b - ψ b'| ≤ _ at hh
        have hlip : |(|b.1| - ν)/ν - (|b'.1| - ν)/ν| ≤ ν⁻¹ * |b.1-b'.1| := by
          rw [← sub_div, show |b.1| - ν - (|b'.1| - ν) = |b.1| - |b'.1| by ring,
            abs_div, abs_of_pos hν, div_eq_mul_inv, mul_comm ν⁻¹]
          exact mul_le_mul_of_nonneg_right (abs_abs_sub_abs_le_abs_sub _ _) (inv_nonneg.mpr hν.le)
        have h1 : |b.1-b'.1| ≤ euc (b-b') := by
          change |b.1-b'.1| ≤ Real.sqrt ((b.1-b'.1)^2 + (b.2-b'.2)^2)
          apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
          rw [sq_abs]
          exact le_add_of_nonneg_right (sq_nonneg _)
        have h2 : ν⁻¹ ≤ ν⁻¹ * (1 + euc b + euc b') := by
          nth_rw 1 [← mul_one (ν⁻¹)]
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hν.le)
          exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
            (le_add_of_nonneg_right (Real.sqrt_nonneg _))
        exact hh.trans (hlip.trans ((mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hν.le)).trans
          (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))))
      let soft' := fun (θ x : ℝ) => (if x < 0 then -1 else if x = 0 then 0 else 1) * max (|x|-θ) 0
      have hEta (θ x : ℝ) : soft' θ x = soft x θ := by
        rw [hSoft]
        rcases lt_trichotomy x 0 with h | rfl | h
        · simp [soft', h, Real.sign_of_neg h]
        · simp [soft', Real.sign_zero]
        · simp [soft', not_lt_of_ge h.le, ne_of_gt h, Real.sign_of_pos h]
      have hstate' : 0 < (z k).1 ∧
          2 * ((1 + (z k).1^2) * lassoPhi (-(z k).1) - (z k).1 * lassoPhiDensity (z k).1) < delta ∧
          0 < (z k).2 ∧ (z k).2^2 = (s k : ℝ)^2 + delta⁻¹ *
            (∫ bw, (soft' ((z k).1*(z k).2) (u (z k).2 bw) - bw.1)^2 ∂joint) ∧
          ell = (z k).1*(z k).2 * (1 - delta⁻¹ * selection (z k).1 (z k).2) := by
        obtain ⟨hk, hrisk⟩ := hz k
        obtain ⟨ha', ht', hv', hl'⟩ := hk
        refine ⟨ha', ?_, ht', ?_, ?_⟩
        · simpa [lassoRisk] using hrisk
        · simpa only [hEta, div_eq_mul_inv, mul_comm delta⁻¹] using hv'
        · simpa only [div_eq_mul_inv, mul_comm delta⁻¹] using hl'
      let A := fun (m : ℕ) (ω : LassoSample (n m) (p m)) => (fitPath m).fit ω.1 (lassoResponse ω) ell
      let avg := fun (m : ℕ) (ω : LassoSample (n m) (p m)) => (p m : ℝ)⁻¹ * ∑ i, ramp ν (A m ω i)
      let mean := ∫ bw, ramp ν (g (z k) bw) ∂joint
      let Bad : ∀ m, Set (LassoSample (n m) (p m)) := fun m => {ω | v/8 < |avg m ω - mean|}
      have hBad : Tendsto (fun m => (noisyLaw (s k) m).real (Bad m)) atTop (𝓝 (0 : ℝ)) := by
        have hh := (ext_theorem_1_5_of_3_6feb5544 delta eps hDelta hEpsPos hEpsLt n p
          hnPos hpPos hn hp hRatio prior hPrior (s k) (hs k) fitPath).2.1
          ell (z k) ψ hell hstate' hψ (v/8) (by positivity)
        change Tendsto (fun m => (noisyLaw (s k) m).real
          {ω | v/8 < |avg m ω - ∫ bw, ramp ν (soft' ((z k).1*(z k).2) (u (z k).2 bw)) ∂joint|})
          atTop (𝓝 (0 : ℝ)) at hh
        simpa only [Bad, mean, g, hEta] using hh
      have hHull (m : ℕ) : ∃ B : Set (LassoSample (n m) (p m)), Bad m ⊆ B ∧
          MeasurableSet B ∧ (noisyLaw (s k) m) B = (noisyLaw (s k) m) (Bad m) :=
        exists_measurable_superset (noisyLaw (s k) m) (Bad m)
      choose B hSub hMeas hEq using hHull
      have hGoodB : NGood (s k) (fun m => (B m)ᶜ) := by
        refine ⟨fun m => (hMeas m).compl, ?_⟩
        have hReal (m : ℕ) : (noisyLaw (s k) m).real ((B m)ᶜ) = 1 - (noisyLaw (s k) m).real (Bad m) := by
          rw [measureReal_compl (hMeas m), probReal_univ, measureReal_def _ (B m), hEq]
          rfl
        simpa only [hReal, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hBad
      obtain ⟨J, hMJ, hTJ, hJ⟩ := hevents (s k) (hs k) (v/16) (by positivity)
      refine ⟨fun m => (B m)ᶜ ∩ J m, hNGoodInter _ _ _ hGoodB ⟨hMJ,hTJ⟩, ?_⟩
      intro m ω hω
      have hEmp : |avg m ω - mean| ≤ v/8 := le_of_not_gt (fun h => hω.1 (hSub m h))
      obtain ⟨hfE,hdE⟩ := hJ m ω hω.2 ell x.2
      rw [← hUnique (s k) (hs k) x (z k) (hz k).1] at hfE hdE
      let b := A m ω
      let T := Finset.univ.filter (fun j => b j ≠ 0 ∧ |b j| ≤ ν)
      have hCard : (T.card : ℝ) / (p m : ℝ) + avg m ω ≤ F m ω ell + D m ω ell := by
        let S := lassoSupport b
        let P := lassoSupport ω.2.1
        have hsum : (T.card : ℝ) + (∑ i, ramp ν (b i)) ≤ (S.card : ℝ) := by
          have hcast (U : Finset (Fin (p m))) : (U.card : ℝ) = ∑ i, if i ∈ U then (1 : ℝ) else 0 := by
            rw [← Finset.sum_filter]
            simp
          rw [hcast T, hcast S, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro i _
          by_cases h0 : b i = 0
          · have hZ : ramp ν (b i) = 0 := hRampZero _ _ hν (by simp [h0, hν.le])
            have hT : i ∉ T := by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, h0, ne_self_iff_false, false_and, not_false_eq_true]
            have hS : i ∉ S := by simpa only [S, lassoSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using h0
            simp only [if_neg hT, if_neg hS, hZ, add_zero, le_refl]
          · have hS : i ∈ S := by simpa only [S, lassoSupport, Finset.mem_filter, Finset.mem_univ, true_and] using h0
            by_cases hle : |b i| ≤ ν
            · have hZ : ramp ν (b i) = 0 := hRampZero _ _ hν hle
              have hT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0, hle⟩
              simp only [if_pos hT, if_pos hS, hZ, add_zero, le_refl]
            · have hT : i ∉ T := fun hi => hle (Finset.mem_filter.mp hi).2.2
              simpa only [if_neg hT, if_pos hS, zero_add] using hRampLe ν (b i)
        change (T.card : ℝ) / (p m : ℝ) + (p m : ℝ)⁻¹ * (∑ i, ramp ν (b i)) ≤
          ((S \ P).card : ℝ) / (p m : ℝ) + ((S ∩ P).card : ℝ) / (p m : ℝ)
        rw [← add_div, ← Nat.cast_add, Finset.card_sdiff_add_card_inter,
          div_eq_mul_inv (T.card : ℝ), mul_comm ((p m : ℝ)⁻¹), ← add_mul]
        exact mul_le_mul_of_nonneg_right hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
      have hkR' : q-v/2 < mean := hkR
      change fd (z k).1 + td (z k).1 (z k).2 < q+v/8 at hkT
      change (T.card : ℝ) / (p m : ℝ) ≤ v
      linarith only [hCard, (abs_le.mp hEmp).1, (abs_le.mp hfE).2, (abs_le.mp hdE).2, hkR', hkT, hv.le]
    obtain ⟨ν, hν, hSmall⟩ := hSmall
    let η := min ((w*ell/2) * Real.sqrt v / K) (ν * Real.sqrt v * κ)
    have hη : 0 < η := by dsimp [η]; positivity
    have hη₁ : (K*η)^2 ≤ (w*ell/2)^2*v := by
      have hh : η*K ≤ (w*ell/2)*Real.sqrt v := (le_div_iff₀ hK).mp (min_le_left _ _)
      have hh' : (K*η)^2 ≤ ((w*ell/2)*Real.sqrt v)^2 := by
        nlinarith only [hh, mul_nonneg hK.le hη.le, show 0 ≤ (w*ell/2)*Real.sqrt v by positivity]
      simpa only [mul_pow, Real.sq_sqrt hv.le] using hh'
    have hη₂ : (η/κ)^2 ≤ ν^2*v := by
      have hh : η/κ ≤ ν*Real.sqrt v := (div_le_iff₀ hκ).mpr (min_le_right _ _)
      have hh' : (η/κ)^2 ≤ (ν*Real.sqrt v)^2 := by
        nlinarith only [hh, div_nonneg hη.le hκ.le, mul_nonneg hν.le (Real.sqrt_nonneg v)]
      simpa only [mul_pow, Real.sq_sqrt hv.le] using hh'
    have hsR : Tendsto (fun k => (s k : ℝ)) atTop (𝓝 (0 : ℝ)) := by
      simpa using NNReal.tendsto_coe.mpr hs0
    have hsR' := hsR.eventually_lt_const (show 0 < min (1 : ℝ) (η/(2*Z)) by positivity)
    obtain ⟨Nf, hNf⟩ := Metric.tendsto_atTop.mp hf v hv
    obtain ⟨Nd, hNd⟩ := Metric.tendsto_atTop.mp hd v hv
    have hlate : ∀ᶠ k in atTop, Nf ≤ k ∧ Nd ≤ k := by
      exact (eventually_ge_atTop Nf).and (eventually_ge_atTop Nd)
    obtain ⟨k, ⟨Esmall, hEsmall, hsm⟩, hsk, hkf, hkd⟩ := (hSmall.and (hsR'.and hlate)).exists
    have hf' : |fd (z k).1 - f x| < v := by simpa only [Real.dist_eq, hfd] using hNf k hkf
    have hd' : |td (z k).1 (z k).2 - d x| < v := by simpa only [Real.dist_eq, htd] using hNd k hkd
    have hsk1 : (s k : ℝ) ≤ 1 := hsk.le.trans (min_le_left _ _)
    have hskη : Z * (s k : ℝ) ≤ η/2 := by
      have hh := (le_div_iff₀ (show 0 < 2*Z by positivity)).mp (hsk.le.trans (min_le_right _ _))
      linarith only [hh]
    obtain ⟨Ecap, hEcap, hcap⟩ := hCaps (s k) (hs k)
    obtain ⟨Eband, hmBand, htBand, hband⟩ := hBand eps hEpsPos hEpsLt n p hnPos hpPos hn hp hRatio
      prior hPrior fitPath (s k) (hs k) w v hw hw1 hv
    obtain ⟨Ecount, hmCount, htCount, hcount⟩ := hevents (s k) (hs k) v hv
    let Edesign : ∀ m, Set (LassoSample (n m) (p m)) := fun m => {ω | ω.1 ∈ A m}
    have hEdesign : NGood (s k) Edesign := hDesignEvent (s k) A hA hA1
    let E : ∀ m, Set (LassoSample (n m) (p m)) := fun m =>
      Edesign m ∩ (Ecount m ∩ (Ecap m ∩ (Eband m ∩ Esmall m)))
    have hE : NGood (s k) E := hNGoodInter _ _ _ hEdesign (hNGoodInter _ _ _ ⟨hmCount,htCount⟩
      (hNGoodInter _ _ _ hEcap (hNGoodInter _ _ _ ⟨hmBand,htBand⟩ hEsmall)))
    obtain ⟨H, hH, hchoose⟩ := hTransfer (s k) E hE
    let r := min (w*ell/2) (η*ell / (4*Y))
    have hr : 0 < r := by dsimp [r]; positivity
    refine ⟨r, hr, H, hH, ?_⟩
    intro m ω hω lam hlam hlamr
    obtain ⟨ξ, hξ, rfl⟩ := hchoose m ω hω
    have hpR : 0 < (p m : ℝ) := by exact_mod_cast hpPos m
    have hlampos := hI lam hlam
    obtain ⟨hX, hInv⟩ := hAX m ξ.1 hξ.1
    obtain ⟨hBξ, hZξ⟩ := hcap m ξ hξ.2.2.1
    obtain ⟨hFξ, hDξ⟩ := hcount m ξ hξ.2.1 ell x.2
    rw [← hUnique (s k) (hs k) x (z k) (hz k).1] at hFξ hDξ
    let y' := lassoResponse ξ
    let y := lassoResponse (zeroSample m ξ)
    let b' := (fitPath m).fit ξ.1 y' ell
    let b := (fitPath m).fit ξ.1 y lam
    let S' := lassoSupport b'
    let S := lassoSupport b
    let P := lassoSupport ξ.2.1
    have hfitF : |F m ξ ell - f x| ≤ 2*v := by
      have hab := abs_add_le (F m ξ ell - fd (z k).1) (fd (z k).1 - f x)
      rw [show F m ξ ell - fd (z k).1 + (fd (z k).1 - f x) = F m ξ ell - f x by ring] at hab
      linarith only [hab, hFξ, hf']
    have hfitD : |D m ξ ell - d x| ≤ 2*v := by
      have hab := abs_add_le (D m ξ ell - td (z k).1 (z k).2) (td (z k).1 (z k).2 - d x)
      rw [show D m ξ ell - td (z k).1 (z k).2 + (td (z k).1 (z k).2 - d x) = D m ξ ell - d x by ring] at hab
      linarith only [hab, hDξ, hd']
    have htot : F m ξ ell + D m ξ ell = (S'.card : ℝ) / (p m : ℝ) := by
      change ((S' \ P).card : ℝ) / (p m : ℝ) + ((S' ∩ P).card : ℝ) / (p m : ℝ) = _
      rw [← add_div, ← Nat.cast_add, Finset.card_sdiff_add_card_inter]
    have hqeq : f x + d x = q := by rw [hfd, htd]
    have hsl : q/2 * p m ≤ (S'.card : ℝ) := by
      apply (le_div_iff₀ hpR).mp
      linarith only [htot, hqeq, hvq, (abs_le.mp hfitF).1, (abs_le.mp hfitD).1]
    have hsu : (S'.card : ℝ) / (p m : ℝ) ≤ q + 4*v := by
      linarith only [htot, hqeq, (abs_le.mp hfitF).2, (abs_le.mp hfitD).2]
    have hres := hAnchorResidual (fitPath m) ξ.1 y' ell K (q/2) hell hK (by positivity) hX hsl
    rw [hEuNorm] at hres
    have hband' := hband m ξ hξ.2.2.2.1 hres
    let R' := y' - mv ξ.1 b'
    let R := y - mv ξ.1 b
    let SB := Finset.univ.filter (fun j => b' j = 0 ∧ (1-w)*ell ≤ |tr ξ.1 R' j| ∧ |tr ξ.1 R' j| ≤ ell)
    have hcardB : Nat.card {j : Fin (p m) //
        b' j = 0 ∧ (1-w)*ell ≤ |tr ξ.1 R' j| ∧ |tr ξ.1 R' j| ≤ ell} = SB.card := by
      let eq := Equiv.subtypeEquiv (Equiv.refl (Fin (p m)))
        (p := fun j => b' j = 0 ∧ (1-w)*ell ≤ |tr ξ.1 R' j| ∧ |tr ξ.1 R' j| ≤ ell)
        (q := fun j => j ∈ SB) (fun j => by simp [SB])
      rw [Nat.card_congr eq, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hBnd : (SB.card : ℝ) / (p m : ℝ) ≤ C*w+v := by
      rw [← hcardB]
      exact hband'
    have hy' : y' = mv ξ.1 ξ.2.1 + ξ.2.2 := rfl
    have hy : y = mv ξ.1 ξ.2.1 := by
      ext i
      simp [y, zeroSample, lassoResponse, mv]
    have hdiff : ‖eu (y-y')‖ = ‖eu ξ.2.2‖ := by
      have heq : y-y' = -ξ.2.2 := by rw [hy,hy']; abel
      rw [heq]
      exact norm_neg (eu ξ.2.2)
    have hYξ : ‖eu y'‖ ≤ Y * Real.sqrt (p m : ℝ) := by
      rw [hy']
      change ‖WithLp.toLp 2 (mv ξ.1 ξ.2.1 + ξ.2.2)‖ ≤ _
      rw [WithLp.toLp_add]
      refine (norm_add_le _ _).trans ?_
      have hmvξ : ‖eu (mv ξ.1 ξ.2.1)‖ ≤ (K*B)*Real.sqrt (p m : ℝ) := by
        calc
          _ ≤ ‖op ξ.1‖ * ‖eu ξ.2.1‖ := hBoundMv _ _
          _ ≤ K * ‖eu ξ.2.1‖ := mul_le_mul_of_nonneg_right hX (norm_nonneg _)
          _ ≤ K * (B*Real.sqrt (p m : ℝ)) := mul_le_mul_of_nonneg_left hBξ hK.le
          _ = _ := by ring
      have hZξ' : ‖eu ξ.2.2‖ ≤ Z * Real.sqrt (p m : ℝ) := by
        refine hZξ.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hsk1 hZ.le
      change ‖eu (mv ξ.1 ξ.2.1)‖ + ‖eu ξ.2.2‖ ≤ _
      have hh := add_le_add hmvξ hZξ'
      simpa only [Y, add_mul] using hh
    have hdist : |lam-ell| ≤ r := by simpa only [Real.dist_eq] using hlamr.le
    have hpen : |lam-ell| ≤ w*ell/2 := hdist.trans (min_le_left _ _)
    have hpen' : 2 * (|lam-ell|/ell) * Y ≤ η/2 := by
      have hh := (le_div_iff₀ (show 0 < 4*Y by positivity)).mp (hdist.trans (min_le_right _ _))
      have hh' : 2 * (|lam-ell|/ell) * Y * ell = |lam-ell| * (4*Y) / 2 := by
        field_simp [hell.ne']
        <;> ring
      apply (le_of_mul_le_mul_right _ hell)
      rw [hh']
      linarith only [hh]
    obtain ⟨hV,hR⟩ := hStab (fitPath m) ξ.1 y y' lam ell hlampos hell
    have hU : ‖eu (y-y')‖ + 2 * (|lam-ell|/ell) * ‖eu y'‖ ≤ η * Real.sqrt (p m : ℝ) := by
      rw [hdiff]
      have h1 := hZξ.trans (mul_le_mul_of_nonneg_right hskη (Real.sqrt_nonneg (p m : ℝ)))
      have h2 := mul_le_mul_of_nonneg_left hYξ (show 0 ≤ 2*(|lam-ell|/ell) by positivity)
      have hh := add_le_add h1 (h2.trans (show 2*(|lam-ell|/ell)*(Y*Real.sqrt (p m : ℝ)) ≤
          (η/2)*Real.sqrt (p m : ℝ) by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hpen' (Real.sqrt_nonneg _)))
      convert hh using 1 <;> ring
    have hAdd := hAddBound (hpPos m) (fitPath m) ξ.1 y y' lam ell w K η v hlampos hell
      hw hK hη.le hpen hX hη₁ (hR.trans hU)
    change (((S \ S').card : ℝ) / (p m : ℝ)) ≤ (SB.card : ℝ) / (p m : ℝ) + v at hAdd
    have hAdd' : (((S \ S').card : ℝ) / (p m : ℝ)) ≤ 3*v := by
      linarith only [hAdd,hBnd,hCw]
    have hUnion : ((S ∪ S').card : ℝ) ≤ ρ * (p m : ℝ) := by
      rw [← Finset.card_sdiff_add_card, Nat.cast_add]
      apply (div_le_iff₀ hpR).mp
      rw [add_div]
      linarith only [hAdd', hsu, hvρ, hv.le]
    have hLoss := hLossBound (hpPos m) ξ.1 b b' ρ κ ν η v hκ hν hη.le
      (fun z hz => by simpa only [hEuNorm, mv] using hInv z hz)
      hUnion (hV.trans hU) hη₂
    have hsmall := hsm m ξ hξ.2.2.2.2
    have hLoss' : (((S' \ S).card : ℝ) / (p m : ℝ)) ≤ 3*v := by
      change (((S' \ S).card : ℝ) / (p m : ℝ)) ≤ _ at hLoss
      linarith only [hLoss, hsmall, hv.le]
    obtain ⟨hFdiff,hDdiff⟩ := hCounts S S' P (3*v) hAdd' hLoss'
    change |F m (zeroSample m ξ) lam - F m ξ ell| ≤ 3*v at hFdiff
    change |D m (zeroSample m ξ) lam - D m ξ ell| ≤ 3*v at hDdiff
    have htri (a b c : ℝ) : |a-c| ≤ |a-b|+|b-c| := by
      convert abs_add_le (a-b) (b-c) using 2 <;> ring
    exact ⟨(htri _ _ _).trans (by linarith only [hFdiff, hfitF, hve, he]),
      (htri _ _ _).trans (by linarith only [hDdiff, hfitD, hve, he])⟩
  have hMod : ∀ (x : I) (e : ℝ), 0 < e → ∃ r > 0,
      (∀ y ∈ I, dist y (x : ℝ) < r → |f y - f x| ≤ 2 * e ∧ |d y - d x| ≤ 2 * e) ∧
      ∃ E : ∀ m, Set (LassoSample (n m) (p m)), Good E ∧
        ∀ m sample, sample ∈ E m → ∀ y ∈ I, dist y (x : ℝ) < r →
          |F m sample y - f y| ≤ 3 * e ∧ |D m sample y - d y| ≤ 3 * e := by
    intro x e he
    obtain ⟨r, hr, E, hE, hBound⟩ := hLocal x e he
    have htri (a b c : ℝ) : |a - c| ≤ |a - b| + |b - c| := by
      convert abs_add_le (a - b) (b - c) using 2 <;> ring
    have hdet : ∀ y ∈ I, dist y (x : ℝ) < r → |f y - f x| ≤ 2 * e ∧ |d y - d x| ≤ 2 * e := by
      intro y hy hyr
      obtain ⟨v, hv, H, hH, hBoundH⟩ := hLocal ⟨y,hy⟩ e he
      obtain ⟨m, sample, hm⟩ := hGoodPoint _ (hGoodInter E H hE hH)
      obtain ⟨hF, hD⟩ := hBound m sample hm.1 y hy hyr
      obtain ⟨hFy, hDy⟩ := hBoundH m sample hm.2 y hy (by simpa using hv)
      change |F m sample y - f y| ≤ e at hFy
      change |D m sample y - d y| ≤ e at hDy
      rw [abs_sub_comm] at hFy hDy
      exact ⟨(htri _ _ _).trans (by linarith), (htri _ _ _).trans (by linarith)⟩
    refine ⟨r, hr, hdet, E, hE, ?_⟩
    intro m sample hm y hy hyr
    obtain ⟨hF, hD⟩ := hBound m sample hm y hy hyr
    obtain ⟨hf, hd⟩ := hdet y hy hyr
    rw [abs_sub_comm] at hf hd
    exact ⟨(htri _ _ _).trans (by linarith), (htri _ _ _).trans (by linarith)⟩
  refine ⟨f, d, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply Metric.continuousWithinAt_iff.mpr
    intro e he
    obtain ⟨r, hr, hdet, _⟩ := hMod ⟨x,hx⟩ (e / 4) (by positivity)
    refine ⟨r, hr, fun y hy hyr => ?_⟩
    rw [Real.dist_eq]
    have h := (hdet y hy hyr).1
    change |f y - f x| ≤ 2 * (e / 4) at h
    linarith
  · intro x hx
    apply Metric.continuousWithinAt_iff.mpr
    intro e he
    obtain ⟨r, hr, hdet, _⟩ := hMod ⟨x,hx⟩ (e / 4) (by positivity)
    refine ⟨r, hr, fun y hy hyr => ?_⟩
    rw [Real.dist_eq]
    have h := (hdet y hy hyr).2
    change |d y - d x| ≤ 2 * (e / 4) at h
    linarith
  · intro e he
    let q := e / 3
    have hq : 0 < q := by dsimp [q]; positivity
    have hloc : ∀ x : I, ∃ r : ℝ, 0 < r ∧
        ∃ E : ∀ m, Set (LassoSample (n m) (p m)), Good E ∧
          ∀ m sample, sample ∈ E m → ∀ y ∈ I, dist y (x : ℝ) < r →
            |F m sample y - f y| ≤ e ∧ |D m sample y - d y| ≤ e := by
      intro x
      obtain ⟨r, hr, _, E, hE, hB⟩ := hMod x q hq
      refine ⟨r, hr, E, hE, ?_⟩
      intro m sample hm y hy hyr
      have hqeq : 3 * q = e := by dsimp [q]; ring
      simpa only [hqeq] using hB m sample hm y hy hyr
    choose r hr E hE hB using hloc
    let U := fun x : I => Metric.ball (x : ℝ) (r x)
    have hcover : I ⊆ ⋃ x : I, U x := by
      intro y hy
      exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball.mpr (by simpa using hr ⟨y,hy⟩)⟩
    have hic : IsCompact I := by
      dsimp [I]
      exact isCompact_Icc
    obtain ⟨J, hJ⟩ := hic.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcover
    have hfin : ∀ J : Finset I, ∃ H : ∀ m, Set (LassoSample (n m) (p m)),
        Good H ∧ ∀ x ∈ J, ∀ m, H m ⊆ E x m := by
      intro J
      induction J using Finset.induction_on with
      | empty => exact ⟨fun _ => Set.univ, hGoodUniv, by simp⟩
      | @insert x J hx ih =>
        obtain ⟨H, hH, hsub⟩ := ih
        refine ⟨fun m => E x m ∩ H m, hGoodInter _ _ (hE x) hH, ?_⟩
        intro y hy m sample hs
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hs.1
        · exact hsub y hy m hs.2
    obtain ⟨H, hH, hsub⟩ := hfin J
    refine ⟨H, hH.1, hH.2, ?_⟩
    intro m sample hm y hy
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hJ hy)
    obtain ⟨hxJ, hyx⟩ := Set.mem_iUnion.mp hx
    exact hB x m sample (hsub x hxJ m hm) y hy (Metric.mem_ball.mp hyx)
  · intro lam hlam
    let x : I := ⟨lam, hlam⟩
    obtain ⟨hc, hp, hdlt⟩ := hchosen x
    obtain ⟨s, z, hs, hs0, hz, ha, ht, hzt, hf, hd⟩ := hc
    change (∃ (s : ℕ → ℝ≥0) (z : ℕ → ℝ × ℝ) (a t : ℝ),
      (∀ k, 0 < s k) ∧ Tendsto s atTop (𝓝 (0 : ℝ≥0)) ∧
      (∀ k, calibrated (s k) (x : ℝ) (z k) ∧ lassoRisk 0 (z k).1 < delta) ∧
      0 < a ∧ 0 < t ∧ Tendsto z atTop (𝓝 (a,t)) ∧
      Tendsto (fun k => fd (z k).1) atTop (𝓝 (f x)) ∧
      Tendsto (fun k => td (z k).1 (z k).2) atTop (𝓝 (d x))) ∧
      0 < f x + d x ∧ f x + d x < delta
    rw [hfd, htd]
    exact ⟨⟨s, z, a x, t x, hs, hs0, hz, ha, ht, hzt, hf, hd⟩, hp, hdlt⟩
  /- @proof-region region.target-node.session.de8ef74bfa1be69d end -/

end

end Statlib.Imported

