import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c.Statlib.Imported
open MeasureTheory Filter Topology
open scoped ContDiff

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped ContDiff

set_option autoImplicit false in
theorem slice_energy_aemeasurable_from_smooth_test_f3046413 : ∀ (m : ℕ)
    (μ : ℝ → Measure (DataSpace m))
    (hprob : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ r))
    (hcont : ∀ f : DataSpace m → ℝ, SmoothCompactSupport f →
      ContinuousOn (fun r : ℝ => ∫ x, f x ∂(μ r)) (Set.Icc (0 : ℝ) 1))
    (F : ℝ × DataSpace m → ENNReal)
    (hF : Measurable F),
    Measurable (fun r : Set.Icc (0 : ℝ) 1 =>
      ∫⁻ x, F ((r : ℝ), x) ∂(μ (r : ℝ))) ∧
    AEMeasurable (fun r : ℝ => ∫⁻ x, F (r, x) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  /- @proof-region region.target-node.session.a3aac2c953531617 begin -/
  intro m μ hprob hcont F hF
  have hcut : ∀ (K U : Set (DataSpace m)), IsCompact K → IsOpen U → K ⊆ U →
      ∃ f : DataSpace m → ℝ, SmoothCompactSupport f ∧
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ Set.EqOn f 1 K ∧ Function.support f ⊆ U := by
    intro K U hK hU hKU
    classical
    have hε : ∀ x : K, ∃ ε > 0, Metric.ball (x : DataSpace m) ε ⊆ U := by
      intro x
      exact Metric.isOpen_iff.mp hU (x : DataSpace m) (hKU x.2)
    let ρ : K → ℝ := fun x => Classical.choose (hε x)
    have hρ_pos : ∀ x : K, 0 < ρ x := fun x => (Classical.choose_spec (hε x)).1
    have hρ_sub : ∀ x : K, Metric.ball (x : DataSpace m) (ρ x) ⊆ U :=
      fun x => (Classical.choose_spec (hε x)).2
    let b : ∀ x : K, ContDiffBump (x : DataSpace m) := fun x =>
      ⟨ρ x / 4, ρ x / 2, by linarith [hρ_pos x], by linarith [hρ_pos x]⟩
    have hcover : K ⊆ ⋃ x : K, Metric.ball (x : DataSpace m) (ρ x / 4) := by
      intro y hy
      refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
      exact Metric.mem_ball_self (by linarith [hρ_pos ⟨y, hy⟩])
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover
      (fun x : K => Metric.ball (x : DataSpace m) (ρ x / 4))
      (fun x => Metric.isOpen_ball) hcover
    let φ : DataSpace m → ℝ := fun y => 1 - ∏ x ∈ t, (1 - (b x) y)
    have hprod_cd_all : ∀ s : Finset K,
        ContDiff ℝ ∞ (fun y : DataSpace m => ∏ x ∈ s, (1 - (b x) y)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : DataSpace m => (1 : ℝ)))
      | insert a s ha ih =>
          simp only [Finset.prod_insert ha]
          have ha' : ContDiff ℝ ∞ (fun y : DataSpace m => 1 - (b a) y) :=
            contDiff_const.sub (b a).contDiff
          exact ha'.mul ih
    have hprod_cd := hprod_cd_all t
    have hφ_cd : ContDiff ℝ ∞ φ := contDiff_const.sub hprod_cd
    have hb_range : ∀ (x : K) (y : DataSpace m), 0 ≤ (b x) y ∧ (b x) y ≤ 1 :=
      fun x y => ⟨(b x).nonneg, (b x).le_one⟩
    have hφ_range : ∀ y : DataSpace m, 0 ≤ φ y ∧ φ y ≤ 1 := by
      intro y
      have hprod_nonneg : 0 ≤ ∏ x ∈ t, (1 - (b x) y) := by
        refine Finset.prod_nonneg ?_
        intro x hx
        have h0 := (hb_range x y).1
        have h1 := (hb_range x y).2
        linarith
      have hprod_le : ∏ x ∈ t, (1 - (b x) y) ≤ 1 := by
        refine Finset.prod_le_one ?_ ?_
        · intro x hx
          have h0 := (hb_range x y).1
          have h1 := (hb_range x y).2
          linarith
        · intro x hx
          have h0 := (hb_range x y).1
          have h1 := (hb_range x y).2
          linarith
      simp only [φ]
      constructor <;> linarith
    have hφ_one : Set.EqOn φ 1 K := by
      intro y hy
      have hycover := ht hy
      simp only [Set.mem_iUnion, exists_prop] at hycover
      rcases hycover with ⟨x, hx, hyball⟩
      have hyclosed : y ∈ Metric.closedBall (x : DataSpace m) (b x).rIn := by
        rw [Metric.mem_closedBall]
        exact le_of_lt (Metric.mem_ball.mp hyball)
      have hbx : (b x) y = 1 := (b x).one_of_mem_closedBall hyclosed
      have hzero : ∏ z ∈ t, (1 - (b z) y) = 0 := by
        exact Finset.prod_eq_zero hx (by simp [hbx])
      simp [φ, hzero]
    have hφ_supp : Function.support φ ⊆ U := by
      intro y hy
      by_contra hyU
      have hbzero : ∀ x : K, (b x) y = 0 := by
        intro x
        by_contra hb
        have hyb : y ∈ Function.support (b x) := hb
        rw [(b x).support_eq] at hyb
        have hsub : Metric.ball (x : DataSpace m) ((b x).rOut) ⊆ U := by
          apply subset_trans _ (hρ_sub x)
          apply Metric.ball_subset_ball
          simp [b]
          linarith [hρ_pos x]
        exact hyU (hsub hyb)
      have hprod_one : ∏ x ∈ t, (1 - (b x) y) = 1 := by
        refine Finset.prod_eq_one ?_
        intro x hx
        simp [hbzero x]
      have : φ y = 0 := by simp [φ, hprod_one]
      exact hy this
    let C : Set (DataSpace m) :=
      ⋃ x ∈ t, Metric.closedBall (x : DataSpace m) ((b x).rOut)
    have hCcompact_all : ∀ s : Finset K,
        IsCompact (⋃ x ∈ s, Metric.closedBall (x : DataSpace m) ((b x).rOut)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          have hbcomp : IsCompact (Metric.closedBall (a : DataSpace m) ((b a).rOut)) :=
            ProperSpace.isCompact_closedBall (a : DataSpace m) ((b a).rOut)
          simpa using hbcomp.union ih
    have hCcompact : IsCompact C := hCcompact_all t
    have hCclosed : IsClosed C := hCcompact.isClosed
    have hsuppC : Function.support φ ⊆ C := by
      intro y hy
      by_contra hyC
      have hbzero : ∀ x ∈ t, (b x) y = 0 := by
        intro x hx
        by_contra hb
        have hyb : y ∈ Function.support (b x) := hb
        rw [(b x).support_eq] at hyb
        have hyball : y ∈ Metric.closedBall (x : DataSpace m) ((b x).rOut) :=
          Metric.ball_subset_closedBall hyb
        exact hyC (Set.mem_biUnion hx hyball)
      have hprod_one : ∏ x ∈ t, (1 - (b x) y) = 1 := by
        refine Finset.prod_eq_one ?_
        intro x hx
        simp [hbzero x hx]
      have : φ y = 0 := by simp [φ, hprod_one]
      exact hy this
    have htsupp_sub : tsupport φ ⊆ C := closure_minimal hsuppC hCclosed
    have hφ_hcs : HasCompactSupport φ := by
      exact (hCcompact.of_isClosed_subset (isClosed_tsupport φ) htsupp_sub)
    refine ⟨φ, ⟨hφ_cd, hφ_hcs⟩, hφ_range, hφ_one, hφ_supp⟩
  have hopen : ∀ {U : Set (DataSpace m)}, IsOpen U →
      Measurable (fun r : Set.Icc (0 : ℝ) 1 => μ (r : ℝ) U) := by
    intro U hU
    classical
    haveI : SigmaCompactSpace ↥U := by
      haveI : LocallyCompactSpace ↥U := hU.locallyCompactSpace
      exact sigmaCompactSpace_of_locallyCompact_secondCountable
    let K : ℕ → Set (DataSpace m) := fun n =>
      Subtype.val '' compactCovering ↥U n
    have hKcompact : ∀ n, IsCompact (K n) := fun n =>
      (isCompact_compactCovering ↥U n).image continuous_subtype_val
    have hKsub : ∀ n, K n ⊆ U := by
      rintro n _ ⟨x, hx, rfl⟩
      exact x.2
    have hKmono : Monotone K := by
      intro m n hmn
      exact Set.image_mono (compactCovering_subset ↥U hmn)
    have hKcover : ∀ x ∈ U, ∃ n, x ∈ K n := by
      intro x hx
      have hmem : (⟨x, hx⟩ : ↥U) ∈ ⋃ n, compactCovering ↥U n := by
        rw [iUnion_compactCovering]
        exact Set.mem_univ _
      simp only [Set.mem_iUnion] at hmem
      rcases hmem with ⟨n, hn⟩
      exact ⟨n, ⟨⟨x, hx⟩, hn, rfl⟩⟩
    choose φ hφ using fun n => hcut (K n) U (hKcompact n) hU (hKsub n)
    let g : ℕ → Set.Icc (0 : ℝ) 1 → ℝ := fun n r =>
      ∫ x, φ n x ∂(μ (r : ℝ))
    have hgmeas : ∀ n, Measurable (g n) := by
      intro n
      have hcontg : Continuous (g n) := by
        exact continuousOn_iff_continuous_restrict.mp
          (hcont (φ n) (hφ n).1)
      exact hcontg.measurable
    have hφtendsto : ∀ x : DataSpace m,
        Tendsto (fun n => φ n x) atTop
          (nhds (U.indicator (fun _ : DataSpace m => (1 : ℝ)) x)) := by
      intro x
      by_cases hxU : x ∈ U
      · rw [Set.indicator_of_mem hxU]
        obtain ⟨N, hN⟩ := hKcover x hxU
        apply tendsto_const_nhds.congr'
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hxn : x ∈ K n := hKmono hn hN
        exact ((hφ n).2.2.1 hxn).symm
      · rw [Set.indicator_of_notMem hxU]
        apply tendsto_const_nhds.congr'
        filter_upwards with n
        have hxnot : x ∉ Function.support (φ n) := by
          intro hxs
          exact hxU ((hφ n).2.2.2 hxs)
        have hxzero : φ n x = 0 := by simpa using hxnot
        exact hxzero.symm
    have hg_tendsto_real : ∀ r : Set.Icc (0 : ℝ) 1,
        Tendsto (fun n => g n r) atTop (nhds ((μ (r : ℝ) U).toReal)) := by
      intro r
      haveI : IsProbabilityMeasure (μ (r : ℝ)) := hprob (r : ℝ) r.2
      have hdom := tendsto_integral_of_dominated_convergence
        (μ := μ (r : ℝ))
        (F := fun n x => φ n x)
        (f := U.indicator (fun _ : DataSpace m => (1 : ℝ)))
        (bound := fun _ : DataSpace m => (1 : ℝ))
        (fun n => ((hφ n).1.1.continuous).aestronglyMeasurable)
        (integrable_const (1 : ℝ))
        (fun n => Filter.Eventually.of_forall (fun x => by
          have hx := (hφ n).2.1 x
          rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
          exact hx.2))
        (Filter.Eventually.of_forall (fun x => hφtendsto x))
      rw [integral_indicator_const (1 : ℝ) hU.measurableSet] at hdom
      simpa [g, Measure.real] using hdom
    let G : ℕ → Set.Icc (0 : ℝ) 1 → ENNReal := fun n r =>
      ENNReal.ofReal (g n r)
    have hGmeas : ∀ n, Measurable (G n) := by
      intro n
      exact ENNReal.measurable_ofReal.comp (hgmeas n)
    have hGtendsto : Tendsto G atTop
        (nhds (fun r : Set.Icc (0 : ℝ) 1 => μ (r : ℝ) U)) := by
      rw [tendsto_pi_nhds]
      intro r
      have h1 := hg_tendsto_real r
      have h2 : Tendsto (fun n => ENNReal.ofReal (g n r)) atTop
          (nhds (ENNReal.ofReal ((μ (r : ℝ) U).toReal))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp h1
      haveI : IsProbabilityMeasure (μ (r : ℝ)) := hprob (r : ℝ) r.2
      have hle : μ (r : ℝ) U ≤ 1 := by
        simpa using (measure_mono (μ := μ (r : ℝ)) (Set.subset_univ U : U ⊆ Set.univ))
      have hne : μ (r : ℝ) U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
      have hfin : ENNReal.ofReal ((μ (r : ℝ) U).toReal) = μ (r : ℝ) U :=
        ENNReal.ofReal_toReal hne
      simpa [G, hfin] using h2
    exact ENNReal.measurable_of_tendsto hGmeas hGtendsto
  have hμ : Measurable (fun r : Set.Icc (0 : ℝ) 1 => μ (r : ℝ)) := by
    rw [Measure.measurable_measure]
    intro s hs
    have h_eq : (inferInstance : MeasurableSpace (DataSpace m)) =
        MeasurableSpace.generateFrom {t : Set (DataSpace m) | IsOpen t} := by
      rw [BorelSpace.measurable_eq (α := DataSpace m)]
      rfl
    have hpi : IsPiSystem {t : Set (DataSpace m) | IsOpen t} := by
      intro t ht u hu hne
      exact (show IsOpen t from ht).inter (show IsOpen u from hu)
    refine MeasurableSpace.induction_on_inter
      (m := inferInstance)
      (C := fun t _ => Measurable fun r : Set.Icc (0 : ℝ) 1 => μ (r : ℝ) t)
      h_eq hpi ?_ ?_ ?_ ?_ s hs
    · simp only [measure_empty]
      exact measurable_const
    · intro t ht
      exact hopen ht
    · intro t htm ih
      have hfun : (fun r : Set.Icc (0 : ℝ) 1 => μ (r : ℝ) tᶜ) =
          fun r : Set.Icc (0 : ℝ) 1 => (1 : ENNReal) - μ (r : ℝ) t := by
        funext r
        haveI : IsProbabilityMeasure (μ (r : ℝ)) := hprob (r : ℝ) r.2
        have hle : μ (r : ℝ) t ≤ 1 := by
          simpa using (measure_mono (μ := μ (r : ℝ)) (Set.subset_univ t : t ⊆ Set.univ))
        have hfin : μ (r : ℝ) t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
        rw [measure_compl htm hfin, measure_univ]
      rw [hfun]
      exact measurable_const.sub ih
    · intro f hdis hfm ih
      have hsum_meas : Measurable
          (fun r : Set.Icc (0 : ℝ) 1 => ∑' i, μ (r : ℝ) (f i)) :=
        Measurable.ennreal_tsum ih
      have hfun : (fun r : Set.Icc (0 : ℝ) 1 => μ (r : ℝ) (⋃ i, f i)) =
          fun r : Set.Icc (0 : ℝ) 1 => ∑' i, μ (r : ℝ) (f i) := by
        funext r
        exact measure_iUnion hdis (fun i => hfm i)
      rw [hfun]
      exact hsum_meas
  have h1 : Measurable (fun r : Set.Icc (0 : ℝ) 1 =>
      ∫⁻ x, F ((r : ℝ), x) ∂(μ (r : ℝ))) := by
    let κ : ProbabilityTheory.Kernel (Set.Icc (0 : ℝ) 1) (DataSpace m) :=
      ⟨fun r => μ (r : ℝ), hμ⟩
    have hF' : Measurable (Function.uncurry
        (fun r : Set.Icc (0 : ℝ) 1 => fun x : DataSpace m => F ((r : ℝ), x))) := by
      apply hF.comp
      exact (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
    haveI hfinκ : ProbabilityTheory.IsFiniteKernel κ := by
      refine ⟨1, ENNReal.one_lt_top, ?_⟩
      intro r
      haveI : IsProbabilityMeasure (μ (r : ℝ)) := hprob (r : ℝ) r.2
      simp [κ]
    haveI : ProbabilityTheory.IsSFiniteKernel κ :=
      ProbabilityTheory.Kernel.IsFiniteKernel.isSFiniteKernel
    exact Measurable.lintegral_kernel_prod_right (κ := κ) hF'
  refine ⟨h1, ?_⟩
  exact aemeasurable_restrict_of_measurable_subtype measurableSet_Icc h1
  /- @proof-region region.target-node.session.a3aac2c953531617 end -/

end Statlib.Imported

