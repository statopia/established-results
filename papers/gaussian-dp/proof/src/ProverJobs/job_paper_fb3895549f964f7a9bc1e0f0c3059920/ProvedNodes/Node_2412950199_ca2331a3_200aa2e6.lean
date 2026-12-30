import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_1972525337_513609b3_74e2366f
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ExternalNodes.Node_0aed64cdbf5840eb9ecf

namespace PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib
universe u

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

set_option autoImplicit false in
theorem finite_tradeoff_canonical_density_ca2331a3 : ∀ (f : ℝ → ℝ)
    (hsym : IsSymmetricTradeOff.{u} f)
    (hk3 : kappa3 f < (⊤ : ℝ≥0∞)),
    f 0 = 1 ∧ f 1 = 0 ∧
    (∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        deriv f x ≤ 0 ∧ deriv f x ≠ 0) ∧
    (∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        0 ≤ -deriv f (1 - x) ∧ 0 < -deriv f (1 - x)) ∧
    IntegrableOn (fun x : ℝ => -deriv f (1 - x))
      (Set.Ioo (0 : ℝ) 1) volume ∧
    (∫ x in Set.Ioo (0 : ℝ) 1, -deriv f (1 - x)) = 1 ∧
    (∫⁻ x in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (-deriv f (1 - x))) = 1 ∧
    IsProbabilityMeasure
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
        (fun x : ℝ => ENNReal.ofReal (-deriv f (1 - x)))) ∧
    (∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
      tradeOff (volume.restrict (Set.Icc (0 : ℝ) 1))
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
          (fun x : ℝ => ENNReal.ofReal (-deriv f (1 - x)))) α = f α) ∧
    IntegrableOn (fun x : ℝ => abs (Real.log (abs (deriv f x))))
      (Set.Ioo (0 : ℝ) 1) volume ∧
    kl f < (⊤ : ℝ≥0∞) ∧
    kappa2 f < (⊤ : ℝ≥0∞) ∧
    barKappa3 f < (⊤ : ℝ≥0∞) ∧
    kl f = ENNReal.ofReal
      (-∫ x in Set.Ioo (0 : ℝ) 1,
          Real.log (-deriv f (1 - x))) ∧
    (0 ≤ -∫ x in Set.Ioo (0 : ℝ) 1,
          Real.log (-deriv f (1 - x))) ∧
    kappa2 f = ENNReal.ofReal
      (∫ x in Set.Ioo (0 : ℝ) 1,
          (Real.log (-deriv f (1 - x))) ^ 2) ∧
    barKappa3 f = ENNReal.ofReal
      (∫ x in Set.Ioo (0 : ℝ) 1,
          (abs (Real.log (-deriv f (1 - x)) + (kl f).toReal)) ^ 3) ∧
    (0 ≤ (kl f).toReal ∧ 0 ≤ (kappa2 f).toReal ∧ 0 ≤ (barKappa3 f).toReal) := by
  /- @proof-region region.target-node.session.23f94ba031d3446c begin -/
  intro f hsym hk3
  rcases hsym with ⟨htrade, hsymm⟩
  rcases htrade with ⟨Ω, mΩ, P, Q, hP, hQ, hftr⟩
  haveI : @IsProbabilityMeasure Ω mΩ P := hP
  haveI : @IsProbabilityMeasure Ω mΩ Q := hQ
  have hbounds : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ f x ∧ f x ≤ 1 := by
    intro x hx
    rw [hftr x hx]
    let S : Set ℝ := {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧
      (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧ (∫ ω, φ ω ∂P) ≤ x ∧ y = 1 - ∫ ω, φ ω ∂Q}
    change 0 ≤ sInf S ∧ sInf S ≤ 1
    have hY : ∀ y ∈ S, 0 ≤ y ∧ y ≤ 1 := by
      intro y hy
      rcases hy with ⟨φ, hφm, hφb, hφP, rfl⟩
      have hintQ : Integrable φ Q := by
        refine Integrable.of_bound hφm.aestronglyMeasurable 1 ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (hφb ω).1]
        exact (hφb ω).2
      have hnonneg : 0 ≤ ∫ ω, φ ω ∂Q := integral_nonneg (fun ω => (hφb ω).1)
      have hle_one : (∫ ω, φ ω ∂Q) ≤ 1 := by
        have hle : (∫ ω, φ ω ∂Q) ≤ ∫ _ : Ω, (1 : ℝ) ∂Q :=
          integral_mono hintQ (integrable_const (1 : ℝ)) (fun ω => (hφb ω).2)
        simpa using hle
      constructor <;> linarith
    have hone : (1 : ℝ) ∈ S := by
      refine ⟨fun _ => 0, measurable_const, ?_, ?_, ?_⟩
      · intro ω; norm_num
      · simp [hx.1]
      · simp
    have hSne : S.Nonempty := ⟨1, hone⟩
    have hbdd : BddBelow S := ⟨0, fun y hy => (hY y hy).1⟩
    constructor
    · exact le_csInf hSne (fun y hy => (hY y hy).1)
    · exact csInf_le hbdd hone
  have htrade : IsTradeOffFunction.{u} f := ⟨Ω, mΩ, P, Q, hP, hQ, hftr⟩
  have hchar := (PaperProofTasks.job_paper_d2aa8a9862674b06987cb55e1e55457e.Statlib.Imported.paper_d2aa8a9862674b06987cb55e1e55457e f hbounds).mp htrade
  rcases hchar with ⟨hconv, hcont, hanti, hsub⟩
  have h1 : f 0 = 1 := by
    by_contra hne
    have hf0non : 0 ≤ f 0 := (hbounds 0 ⟨by norm_num, by norm_num⟩).1
    have hf0le : f 0 ≤ 1 := (hbounds 0 ⟨by norm_num, by norm_num⟩).2
    have hf0lt : f 0 < 1 := lt_of_le_of_ne hf0le hne
    let c : ℝ := (f 0 + 1) / 2
    have hc0 : 0 < c := by dsimp [c]; linarith
    have hfc : f 0 < c := by dsimp [c]; linarith
    have hc1 : c < 1 := by dsimp [c]; linarith
    have hzero : ∀ x ∈ Set.Ioo c 1, f x = 0 := by
      intro x hx
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_of_lt (lt_trans hc0 hx.1), le_of_lt hx.2⟩
      rw [hsymm x hxIcc]
      let T : Set ℝ := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ f t ≤ x}
      change sInf T = 0
      have h0mem : (0 : ℝ) ∈ T :=
        ⟨⟨by norm_num, by norm_num⟩, le_trans (le_of_lt hfc) (le_of_lt hx.1)⟩
      have hbdd : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
      have hs0le : sInf T ≤ 0 := csInf_le hbdd h0mem
      have h0les : 0 ≤ sInf T := le_csInf ⟨0, h0mem⟩ (fun t ht => ht.1.1)
      exact le_antisymm hs0le h0les
    have hderzero : ∀ x ∈ Set.Ioo c 1, deriv f x = 0 := by
      intro x hx
      have hloc : f =ᶠ[𝓝 x] fun _ : ℝ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        exact hzero y hy
      rw [hloc.deriv_eq]
      simp
    have htop : kappa3 f = ⊤ := by
      rw [kappa3]
      let F : ℝ → ℝ≥0∞ := fun x =>
        if deriv f x = 0 then ⊤
        else ENNReal.ofReal ((|Real.log (|deriv f x|)|) ^ 3)
      change (∫⁻ x in Set.Ioo (0 : ℝ) 1, F x) = ⊤
      let I : ℝ → ℝ≥0∞ := Set.indicator (Set.Ioo c 1) (fun _ => (⊤ : ℝ≥0∞))
      have hIint : (∫⁻ x in Set.Ioo (0 : ℝ) 1, I x) = ⊤ := by
        rw [lintegral_indicator measurableSet_Ioo]
        have hsub : Set.Ioo c 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
          Set.Ioo_subset_Ioo (le_of_lt hc0) le_rfl
        have hnonzero : (volume : Measure ℝ) (Set.Ioo c 1 ∩ Set.Ioo (0 : ℝ) 1) ≠ 0 := by
          rw [Set.inter_eq_left.mpr hsub]
          simp [Real.volume_Ioo, hc1]
        simp [hnonzero]
      have hmono : (∫⁻ x in Set.Ioo (0 : ℝ) 1, I x) ≤
          (∫⁻ x in Set.Ioo (0 : ℝ) 1, F x) := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ Set.Ioo c 1
        · have hxz := hderzero x hx
          simp [I, F, hx, hxz]
        · simp [I, hx]
      rw [hIint] at hmono
      exact le_antisymm le_top hmono
    rw [htop] at hk3
    exact lt_irrefl (⊤ : ℝ≥0∞) hk3
  have h2 : f 1 = 0 := by
    have hle : f 1 ≤ 0 := by simpa using hsub 1 ⟨by norm_num, by norm_num⟩
    exact le_antisymm hle (hbounds 1 ⟨by norm_num, by norm_num⟩).1
  have hantiIoo : AntitoneOn f (Set.Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    exact hanti (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hxy
  have h3 : (∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      deriv f x ≤ 0 ∧ deriv f x ≠ 0) := by
    have hnonpos : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), deriv f x ≤ 0 := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hxmem
      have hnon : derivWithin f (Set.Ioo (0 : ℝ) 1) x ≤ 0 := hantiIoo.derivWithin_nonpos
      rw [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hxmem)] at hnon
      exact hnon
    let F : ℝ → ℝ≥0∞ := fun x =>
      if deriv f x = 0 then ⊤
      else ENNReal.ofReal ((|Real.log (|deriv f x|)|) ^ 3)
    have hFmeas : Measurable F := by
      have hd : Measurable (deriv f) := measurable_deriv f
      have hd0 : MeasurableSet {x : ℝ | deriv f x = 0} :=
        hd (measurableSet_eq (a := (0 : ℝ)))
      have hlogabs : Measurable (fun x : ℝ => |Real.log (|deriv f x|)|) :=
        (Real.measurable_log.comp (hd.abs)).abs
      have hpow : Measurable (fun x : ℝ => (|Real.log (|deriv f x|)|) ^ 3) := by
        simpa using hlogabs.pow (measurable_const : Measurable (fun _ : ℝ => (3 : ℕ)))
      have hof : Measurable (fun x : ℝ => ENNReal.ofReal ((|Real.log (|deriv f x|)|) ^ 3)) :=
        ENNReal.measurable_ofReal.comp hpow
      dsimp [F]
      exact Measurable.ite hd0 measurable_const hof
    have hmu_zero : (volume.restrict (Set.Ioo (0 : ℝ) 1)) {x : ℝ | F x = ⊤} = 0 := by
      by_contra hne
      have htop : (∫⁻ x in Set.Ioo (0 : ℝ) 1, F x) = ⊤ :=
        MeasureTheory.lintegral_eq_top_of_measure_eq_top_ne_zero hFmeas.aemeasurable hne
      have htopk : kappa3 f = ⊤ := by
        rw [kappa3]
        simpa [F] using htop
      rw [htopk] at hk3
      exact lt_irrefl (⊤ : ℝ≥0∞) hk3
    have hset : {x : ℝ | F x = ⊤} = {x : ℝ | deriv f x = 0} := by
      ext x
      by_cases hx : deriv f x = 0
      · simp [F, hx]
      · simp [F, hx]
    rw [hset] at hmu_zero
    have hnonzero : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), deriv f x ≠ 0 := by
      rw [MeasureTheory.ae_iff]
      simpa using hmu_zero
    filter_upwards [hnonpos, hnonzero] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  have h4 : (∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      0 ≤ -deriv f (1 - x) ∧ 0 < -deriv f (1 - x)) := by
    let T : ℝ → ℝ := fun x => (1 : ℝ) - x
    let p : ℝ → Prop := fun y => y ∈ Set.Ioo (0 : ℝ) 1 →
      (deriv f y ≤ 0 ∧ deriv f y ≠ 0)
    have hpmeas : MeasurableSet {y : ℝ | p y} := by
      have hd : Measurable (deriv f) := measurable_deriv f
      have hle : MeasurableSet {y : ℝ | deriv f y ≤ 0} :=
        hd (measurableSet_Iic (a := (0 : ℝ)))
      have hne : MeasurableSet {y : ℝ | deriv f y ≠ 0} :=
        (hd (measurableSet_eq (a := (0 : ℝ)))).compl
      have hQ : MeasurableSet {y : ℝ | deriv f y ≤ 0 ∧ deriv f y ≠ 0} := hle.inter hne
      have hEq : {y : ℝ | p y} =
          (Set.Ioo (0 : ℝ) 1)ᶜ ∪ {y : ℝ | deriv f y ≤ 0 ∧ deriv f y ≠ 0} := by
        ext y
        dsimp [p]
        by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1 <;> simp [hy]
      rw [hEq]
      exact measurableSet_Ioo.compl.union hQ
    have hmp : MeasurePreserving T (volume : Measure ℝ) volume :=
      Measure.measurePreserving_sub_left (volume : Measure ℝ) 1
    have hTmeas : AEMeasurable T volume := hmp.measurable.aemeasurable
    have h3glob : ∀ᵐ y ∂(volume : Measure ℝ), p y := by
      dsimp [p]
      exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mp h3
    have hmap : Measure.map T volume = volume := hmp.map_eq
    rw [← hmap] at h3glob
    have hpT : ∀ᵐ x ∂(volume : Measure ℝ), p (T x) :=
      (MeasureTheory.ae_map_iff hTmeas hpmeas).mp h3glob
    have h4glob : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo (0 : ℝ) 1 →
        (deriv f (1 - x) ≤ 0 ∧ deriv f (1 - x) ≠ 0) := by
      filter_upwards [hpT] with x hx hxmem
      have hTx : T x ∈ Set.Ioo (0 : ℝ) 1 := by
        dsimp [T]
        exact ⟨by linarith [hxmem.2], by linarith [hxmem.1]⟩
      simpa [T] using hx hTx
    have hcond := (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr h4glob
    filter_upwards [hcond] with x hx
    have hlt : deriv f (1 - x) < 0 := lt_of_le_of_ne hx.1 hx.2
    exact ⟨by linarith, by linarith⟩
  let r : ℝ → ℝ := fun x => derivWithin f (Set.Ioi x) x
  have hr_nonpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, r x ≤ 0 := by
    intro x hx
    have hxint : x ∈ interior (Set.Icc (0 : ℝ) 1) := by simpa using hx
    have hder : HasDerivWithinAt f (r x) (Set.Ioi x) x :=
      hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hxint
    let s : Set ℝ := Set.Ioi x ∩ Set.Icc (0 : ℝ) 1
    have hanti_s : AntitoneOn f s := by
      intro a ha b hb hab
      exact hanti ha.2 hb.2 hab
    have hIcc_nhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) Set.Ioo_subset_Icc_self
    have ht : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Ioi x] x := nhdsWithin_le_nhds hIcc_nhds
    have huniq : UniqueDiffWithinAt ℝ (Set.Ioi x ∩ Set.Icc (0 : ℝ) 1) x :=
      (uniqueDiffWithinAt_inter' ht).mpr (uniqueDiffWithinAt_Ioi x)
    have hder_s : HasDerivWithinAt f (r x) (Set.Ioi x ∩ Set.Icc (0 : ℝ) 1) x :=
      hder.mono Set.inter_subset_left
    have hr_eq : derivWithin f (Set.Ioi x ∩ Set.Icc (0 : ℝ) 1) x = r x :=
      hder_s.derivWithin huniq
    have hnon := hanti_s.derivWithin_nonpos (x := x)
    rw [hr_eq] at hnon
    exact hnon
  have hmonoNeg : MonotoneOn (fun x : ℝ => -f x) (Set.Ioo (0 : ℝ) 1) := hantiIoo.neg
  have haediffNeg := hmonoNeg.ae_differentiableWithinAt measurableSet_Ioo
  have hdiff_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      DifferentiableAt ℝ f x := by
    filter_upwards [haediffNeg, MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hxdiff hxmem
    have hxdiff' : DifferentiableAt ℝ (fun y : ℝ => -f y) x :=
      hxdiff.differentiableAt (isOpen_Ioo.mem_nhds hxmem)
    have hneg := hxdiff'.neg
    simpa using hneg
  have hr_eq_deriv_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      r x = deriv f x := by
    filter_upwards [hdiff_ae, MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hxdiff hxmem
    have hder : HasDerivWithinAt f (deriv f x) (Set.Ioi x) x :=
      hxdiff.hasDerivAt.hasDerivWithinAt
    have hEq : derivWithin f (Set.Ioi x) x = deriv f x :=
      hder.derivWithin (uniqueDiffWithinAt_Ioi x)
    simpa [r] using hEq
  have hder_right : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt f (r x) (Set.Ioi x) x := by
    intro x hx
    have hxint : x ∈ interior (Set.Icc (0 : ℝ) 1) := by simpa using hx
    exact hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hxint
  have hIntNegR : IntegrableOn (fun x : ℝ => -r x) (Set.Ioc (0 : ℝ) 1) volume := by
    exact intervalIntegral.integrableOn_deriv_right_of_nonneg
      (g' := fun x : ℝ => -r x) (g := fun x : ℝ => -f x) (a := (0 : ℝ)) (b := 1)
      hcont.neg
      (by
        intro x hx
        simpa using (hder_right x hx).neg)
      (by
        intro x hx
        exact neg_nonneg.mpr (hr_nonpos x hx))
  have hint_r_Ioc : IntegrableOn r (Set.Ioc (0 : ℝ) 1) volume := by
    have h : Integrable (fun x : ℝ => -(-r x))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := hIntNegR.neg
    simpa using h
  have hcont_uIcc : ContinuousOn f (Set.uIcc (0 : ℝ) 1) := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hcont
  have hInt_r_interval : IntervalIntegrable r volume (0 : ℝ) 1 := by
    simpa [IntervalIntegrable, Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hint_r_Ioc
  have hInt0_interval : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume (0 : ℝ) 1 :=
    intervalIntegrable_const
  have hIbp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDeriv_right
    (a := (0 : ℝ)) (b := 1)
    (u := f) (v := fun _ : ℝ => (1 : ℝ))
    (u' := r) (v' := fun _ : ℝ => (0 : ℝ))
    hcont_uIcc continuousOn_const
    (by
      intro x hx
      exact hder_right x (by simpa using hx))
    (by
      intro x hx
      simpa using (hasDerivAt_const x (1 : ℝ)).hasDerivWithinAt)
    hInt_r_interval hInt0_interval
  have hInt_r_val : (∫ x in (0 : ℝ)..1, r x) = -1 := by
    have h := hIbp
    have h' : (∫ x in (0 : ℝ)..1, r x) = f 1 - f 0 := by simpa using h
    rw [h', h2, h1]
    norm_num
  let A : Set ℝ := Set.Ioo (0 : ℝ) 1
  let T : ℝ → ℝ := fun x => (1 : ℝ) - x
  have hmp : MeasurePreserving T (volume : Measure ℝ) volume :=
    Measure.measurePreserving_sub_left (volume : Measure ℝ) 1
  have hTpreA : T ⁻¹' A = A := by
    ext y
    dsimp [T, A]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hTmp : MeasurePreserving T (volume.restrict A) (volume.restrict A) := by
    refine ⟨hmp.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hmp.measurable hs]
    rw [Measure.restrict_apply (hmp.measurable hs)]
    rw [Measure.restrict_apply hs]
    have hmeas_sA : MeasurableSet (s ∩ A) := hs.inter measurableSet_Ioo
    have hvol_pre : volume (T ⁻¹' (s ∩ A)) = volume (s ∩ A) := by
      rw [← Measure.map_apply hmp.measurable hmeas_sA, hmp.map_eq]
    have hL : T ⁻¹' s ∩ A = T ⁻¹' (s ∩ A) := by
      calc T ⁻¹' s ∩ A = T ⁻¹' s ∩ T ⁻¹' A := by rw [hTpreA]
        _ = T ⁻¹' (s ∩ A) := Set.preimage_inter.symm
    rw [hL]
    exact hvol_pre
  have hTemb : MeasurableEmbedding T := by
    refine ⟨?_, hmp.measurable, ?_⟩
    · intro x y hxy
      dsimp [T] at hxy
      linarith
    · intro s hs
      have himg : T '' s = T ⁻¹' s := by
        ext y
        constructor
        · rintro ⟨x, hx, hxy⟩
          have hTy : T y = x := by dsimp [T]; linarith
          change T y ∈ s
          rw [hTy]
          exact hx
        · intro hy
          refine ⟨T y, hy, ?_⟩
          dsimp [T]
          ring
      rw [himg]
      exact hmp.measurable hs
  have hint_r_Ioo : IntegrableOn r A volume := by
    exact hint_r_Ioc.mono_set (by
      intro x hx
      exact ⟨hx.1, le_of_lt hx.2⟩)
  have hint_deriv_Ioo : IntegrableOn (deriv f) A volume :=
    hint_r_Ioo.congr_fun_ae hr_eq_deriv_ae
  have hint_negderiv_Ioo : IntegrableOn (fun y : ℝ => -deriv f y) A volume := by
    have h : Integrable (fun y : ℝ => -deriv f y) (volume.restrict A) :=
      MeasureTheory.Integrable.neg hint_deriv_Ioo
    exact h
  have hmeas_negderiv : AEStronglyMeasurable (fun y : ℝ => -deriv f y)
      (volume.restrict A) :=
    ((measurable_deriv f).neg).aestronglyMeasurable
  have h5 : IntegrableOn (fun x : ℝ => -deriv f (1 - x))
      (Set.Ioo (0 : ℝ) 1) volume := by
    have h := (hTmp.integrable_comp hmeas_negderiv).mpr hint_negderiv_Ioo
    simpa [A, T, Function.comp] using h
  have hInt_r_A : (∫ x in A, r x) = -1 := by
    have h := hInt_r_val
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo] at h
    exact h
  have hInt_deriv_A : (∫ x in A, deriv f x) = -1 := by
    rw [← hInt_r_A]
    exact (integral_congr_ae hr_eq_deriv_ae).symm
  have hInt_negderiv_A : (∫ x in A, -deriv f x) = 1 := by
    rw [integral_neg, hInt_deriv_A]
    norm_num
  have hInt_subst : (∫ x in A, -deriv f (1 - x)) = (∫ x in A, -deriv f x) := by
    have h := hTmp.integral_comp hTemb (fun y : ℝ => -deriv f y)
    simpa [A, T] using h
  have h6 : (∫ x in Set.Ioo (0 : ℝ) 1, -deriv f (1 - x)) = 1 := by
    rw [← show A = Set.Ioo (0 : ℝ) 1 by rfl]
    rw [hInt_subst, hInt_negderiv_A]
  have h7 : (∫⁻ x in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (-deriv f (1 - x))) = 1 := by
    have hnonneg : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        0 ≤ -deriv f (1 - x) := by
      filter_upwards [h4] with x hx
      exact hx.1
    have h := (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
      (f := fun x : ℝ => -deriv f (1 - x)) h5 hnonneg).symm
    rw [h]
    have hint_eq : (∫ x : ℝ, -deriv f (1 - x)
        ∂(volume.restrict (Set.Ioo (0 : ℝ) 1))) = 1 := h6
    rw [hint_eq]
    norm_num
  have h8 : IsProbabilityMeasure
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
        (fun x : ℝ => ENNReal.ofReal (-deriv f (1 - x)))) := by
    refine ⟨?_⟩
    have hrestr : volume.restrict (Set.Icc (0 : ℝ) 1) =
        volume.restrict (Set.Ioo (0 : ℝ) 1) :=
      (MeasureTheory.restrict_Ioo_eq_restrict_Icc).symm
    rw [hrestr]
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ]
    simpa using h7
  have h9 : (∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
      tradeOff (volume.restrict (Set.Icc (0 : ℝ) 1))
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
          (fun x : ℝ => ENNReal.ofReal (-deriv f (1 - x)))) α = f α) := by
    have h4Icc : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        0 ≤ -deriv f (1 - x) ∧ 0 < -deriv f (1 - x) := by
      rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
      exact h4
    have hdens_eq : (fun x : ℝ => ENNReal.ofReal (max (-deriv f (1 - x)) 0))
        =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        (fun x : ℝ => ENNReal.ofReal (-deriv f (1 - x))) := by
      filter_upwards [h4Icc] with x hx
      rw [max_eq_left hx.1]
    have hQeqMax :
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
          (fun x : ℝ => ENNReal.ofReal (max (-deriv f (1 - x)) 0))) =
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
          (fun x : ℝ => ENNReal.ofReal (-deriv f (1 - x)))) :=
      MeasureTheory.withDensity_congr_ae hdens_eq
    have hQprob_max : IsProbabilityMeasure
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
          (fun x : ℝ => ENNReal.ofReal (max (-deriv f (1 - x)) 0))) := by
      rw [hQeqMax]
      exact h8
    have hcdf : ∀ h : ℝ, h ∈ Set.Icc (0 : ℝ) 1 →
        (∫ x in Set.Ioc (0 : ℝ) h, (-(deriv f (1 - x))) ∂volume) = f (1 - h) := by
      intro h hh
      have hh0 : 0 ≤ h := hh.1
      have hh1 : h ≤ 1 := hh.2
      let a : ℝ := 1 - h
      have ha0 : 0 ≤ a := by dsimp [a]; linarith
      have ha1 : a ≤ 1 := by dsimp [a]; linarith
      have hint_r_ab : IntegrableOn r (Set.Ioc a 1) volume := by
        refine hint_r_Ioc.mono_set ?_
        intro x hx
        exact ⟨lt_of_le_of_lt ha0 hx.1, hx.2⟩
      have hint_r_int_ab : IntervalIntegrable r volume a 1 := by
        refine ⟨?_, ?_⟩
        · exact hint_r_ab
        · have hempty : Set.Ioc (1 : ℝ) a = ∅ :=
            Set.Ioc_eq_empty_iff.mpr (not_lt.mpr ha1)
          rw [hempty]
          simp
      have hcont_ab : ContinuousOn f (Set.uIcc a 1) := by
        rw [Set.uIcc_of_le ha1]
        refine hcont.mono ?_
        intro x hx
        exact ⟨le_trans ha0 hx.1, hx.2⟩
      have hIbp_ab := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDeriv_right
        (a := a) (b := 1)
        (u := f) (v := fun _ : ℝ => (1 : ℝ))
        (u' := r) (v' := fun _ : ℝ => (0 : ℝ))
        hcont_ab continuousOn_const
        (by
          intro x hx
          have hx' : x ∈ Set.Ioo a 1 := by
            simpa [min_eq_left ha1, max_eq_right ha1] using hx
          exact hder_right x ⟨lt_of_le_of_lt ha0 hx'.1, hx'.2⟩)
        (by
          intro x hx
          simpa using (hasDerivAt_const x (1 : ℝ)).hasDerivWithinAt)
        hint_r_int_ab intervalIntegrable_const
      have hInt_r_ab_val : (∫ x in a..1, r x) = f 1 - f a := by
        simpa using hIbp_ab
      have hglob_eq : ∀ᵐ x ∂(volume : Measure ℝ),
          x ∈ Set.Ioo (0 : ℝ) 1 → r x = deriv f x :=
        (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mp hr_eq_deriv_ae
      have hsmall : r =ᵐ[volume.restrict (Set.Ioo a 1)] deriv f := by
        apply (MeasureTheory.ae_restrict_iff' (measurableSet_Ioo (a := a) (b := 1))).mpr
        filter_upwards [hglob_eq] with x hx hxsub
        exact hx ⟨lt_of_le_of_lt ha0 hxsub.1, hxsub.2⟩
      have hInt_deriv_Ioc : (∫ x in Set.Ioc a 1, deriv f x) = f 1 - f a := by
        calc (∫ x in Set.Ioc a 1, deriv f x)
            = (∫ x in Set.Ioo a 1, deriv f x) :=
                MeasureTheory.integral_Ioc_eq_integral_Ioo
          _ = (∫ x in Set.Ioo a 1, r x) :=
                (integral_congr_ae hsmall.symm)
          _ = (∫ x in Set.Ioc a 1, r x) :=
                (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
          _ = (∫ x in a..1, r x) := by
                rw [intervalIntegral.integral_of_le ha1]
          _ = f 1 - f a := hInt_r_ab_val
      have hInt_neg_Ioc : (∫ x in Set.Ioc a 1, -deriv f x) = f a := by
        rw [integral_neg, hInt_deriv_Ioc, h2]
        ring
      calc (∫ x in Set.Ioc (0 : ℝ) h, -deriv f (1 - x))
          = (∫ x in (0 : ℝ)..h, -deriv f (1 - x)) := by
              rw [intervalIntegral.integral_of_le hh0]
        _ = (∫ x in (1 - h)..1, -deriv f x) := by
              simpa using (intervalIntegral.integral_comp_sub_left
                (fun y : ℝ => -deriv f y) 1 (a := (0 : ℝ)) (b := h))
        _ = (∫ x in Set.Ioc a 1, -deriv f x) := by
              rw [intervalIntegral.integral_of_le ha1]
        _ = f (1 - h) := by
              simpa [a] using hInt_neg_Ioc
    have hmax := canonical_density_tradeoff_identification_513609b3
      f hconv hcont hanti h1 h2 hQprob_max hcdf
    intro α hα
    simpa [hQeqMax] using hmax α hα
  let L : ℝ → ℝ := fun x => Real.log (|deriv f x|)
  have hLmeas : Measurable L := Real.measurable_log.comp (measurable_deriv f).abs
  have hκ3_eq : kappa3 f = (∫⁻ x in A, ENNReal.ofReal ((|L x|) ^ 3)) := by
    unfold kappa3
    apply MeasureTheory.lintegral_congr_ae
    filter_upwards [h3] with x hx
    simp [L, hx.2]
  have hL3_lintegral_lt : (∫⁻ x in A, ENNReal.ofReal ((|L x|) ^ 3)) < ⊤ := by
    rw [← hκ3_eq]
    exact hk3
  have t_le_one_add_cube : ∀ t : ℝ, 0 ≤ t → t ≤ 1 + t ^ 3 := by
    intro t ht
    by_cases h1 : t ≤ 1
    · have hcub : 0 ≤ t ^ 3 := pow_nonneg ht 3
      linarith
    · have ht1 : 1 ≤ t := le_of_lt (lt_of_not_ge h1)
      have hsq : 1 ≤ t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
      have hcube : t ≤ t ^ 3 := by
        calc t = t * 1 := by ring
          _ ≤ t * t ^ 2 := mul_le_mul_of_nonneg_left hsq ht
          _ = t ^ 3 := by ring
      linarith
  have t_sq_le_one_add_cube : ∀ t : ℝ, 0 ≤ t → t ^ 2 ≤ 1 + t ^ 3 := by
    intro t ht
    by_cases h1 : t ≤ 1
    · have hsq : t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t, ht, h1]
      have hcub : 0 ≤ t ^ 3 := pow_nonneg ht 3
      linarith
    · have ht1 : 1 ≤ t := le_of_lt (lt_of_not_ge h1)
      have hsqle : t ^ 2 ≤ t ^ 3 := by
        calc t ^ 2 = t ^ 2 * 1 := by ring
          _ ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left ht1 (sq_nonneg t)
          _ = t ^ 3 := by ring
      have hcub : 0 ≤ t ^ 3 := pow_nonneg ht 3
      linarith
  have hL1_lintegral_lt : (∫⁻ x in A, ENNReal.ofReal (|L x|)) < ⊤ := by
    have hle : (∫⁻ x in A, ENNReal.ofReal (|L x|)) ≤
        (∫⁻ x in A, (1 : ℝ≥0∞) + ENNReal.ofReal ((|L x|) ^ 3)) := by
      apply MeasureTheory.lintegral_mono
      intro x
      have ht : 0 ≤ |L x| := abs_nonneg (L x)
      have hreal := t_le_one_add_cube (|L x|) ht
      calc ENNReal.ofReal (|L x|)
          ≤ ENNReal.ofReal (1 + (|L x|) ^ 3) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal 1 + ENNReal.ofReal ((|L x|) ^ 3) :=
            ENNReal.ofReal_add zero_le_one (pow_nonneg ht 3)
        _ = (1 : ℝ≥0∞) + ENNReal.ofReal ((|L x|) ^ 3) := by rw [ENNReal.ofReal_one]
    have hconst : (∫⁻ _ : ℝ in A, (1 : ℝ≥0∞)) = 1 := by
      rw [MeasureTheory.lintegral_const, one_mul]
      simp [A, Real.volume_Ioo]
    have hsum : (∫⁻ x in A, (1 : ℝ≥0∞) + ENNReal.ofReal ((|L x|) ^ 3)) < ⊤ := by
      rw [MeasureTheory.lintegral_add_left measurable_const, hconst]
      exact ENNReal.add_lt_top.mpr ⟨by norm_num, hL3_lintegral_lt⟩
    exact lt_of_le_of_lt hle hsum
  have hL2_lintegral_lt : (∫⁻ x in A, ENNReal.ofReal ((L x) ^ 2)) < ⊤ := by
    have hle : (∫⁻ x in A, ENNReal.ofReal ((L x) ^ 2)) ≤
        (∫⁻ x in A, (1 : ℝ≥0∞) + ENNReal.ofReal ((|L x|) ^ 3)) := by
      apply MeasureTheory.lintegral_mono
      intro x
      have ht : 0 ≤ |L x| := abs_nonneg (L x)
      have hreal := t_sq_le_one_add_cube (|L x|) ht
      calc ENNReal.ofReal ((L x) ^ 2)
          = ENNReal.ofReal ((|L x|) ^ 2) := by rw [sq_abs]
        _ ≤ ENNReal.ofReal (1 + (|L x|) ^ 3) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal 1 + ENNReal.ofReal ((|L x|) ^ 3) :=
            ENNReal.ofReal_add zero_le_one (pow_nonneg ht 3)
        _ = (1 : ℝ≥0∞) + ENNReal.ofReal ((|L x|) ^ 3) := by rw [ENNReal.ofReal_one]
    have hconst : (∫⁻ _ : ℝ in A, (1 : ℝ≥0∞)) = 1 := by
      rw [MeasureTheory.lintegral_const, one_mul]
      simp [A, Real.volume_Ioo]
    have hsum : (∫⁻ x in A, (1 : ℝ≥0∞) + ENNReal.ofReal ((|L x|) ^ 3)) < ⊤ := by
      rw [MeasureTheory.lintegral_add_left measurable_const, hconst]
      exact ENNReal.add_lt_top.mpr ⟨by norm_num, hL3_lintegral_lt⟩
    exact lt_of_le_of_lt hle hsum
  have hL1_int : IntegrableOn (fun x : ℝ => |L x|) A volume := by
    have hne : (∫⁻ x in A, ENNReal.ofReal (|L x|)) ≠ ⊤ := ne_of_lt hL1_lintegral_lt
    exact (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
      hLmeas.abs.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => abs_nonneg (L x)))).mp hne
  have hL2_int : IntegrableOn (fun x : ℝ => (L x) ^ 2) A volume := by
    have hne : (∫⁻ x in A, ENNReal.ofReal ((L x) ^ 2)) ≠ ⊤ := ne_of_lt hL2_lintegral_lt
    have hmeas2 : AEStronglyMeasurable (fun x : ℝ => (L x) ^ 2) (volume.restrict A) :=
      (hLmeas.pow (measurable_const : Measurable (fun _ : ℝ => (2 : ℕ)))).aestronglyMeasurable
    exact (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hmeas2
      (Filter.Eventually.of_forall (fun x => sq_nonneg (L x)))).mp hne
  have hLcube_int : IntegrableOn (fun x : ℝ => (|L x|) ^ 3) A volume := by
    have hne : (∫⁻ x in A, ENNReal.ofReal ((|L x|) ^ 3)) ≠ ⊤ := ne_of_lt hL3_lintegral_lt
    have hmeas3 : AEStronglyMeasurable (fun x : ℝ => (|L x|) ^ 3) (volume.restrict A) :=
      ((hLmeas.abs).pow (measurable_const : Measurable (fun _ : ℝ => (3 : ℕ)))).aestronglyMeasurable
    exact (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hmeas3
      (Filter.Eventually.of_forall (fun x => pow_nonneg (abs_nonneg (L x)) 3))).mp hne
  have h10 : IntegrableOn (fun x : ℝ => abs (Real.log (abs (deriv f x))))
      (Set.Ioo (0 : ℝ) 1) volume := by
    simpa [A, L] using hL1_int
  let P : ℝ → ℝ := fun x => max (-L x) 0
  let N : ℝ → ℝ := fun x => max (L x) 0
  have hPmeas : Measurable P := (hLmeas.neg).max measurable_const
  have hNmeas : Measurable N := hLmeas.max measurable_const
  have hPnonneg : ∀ x : ℝ, 0 ≤ P x := fun x => le_max_right _ _
  have hNnonneg : ∀ x : ℝ, 0 ≤ N x := fun x => le_max_right _ _
  have hP_le_abs : ∀ x : ℝ, P x ≤ |L x| := by
    intro x
    exact max_le (neg_le_abs (L x)) (abs_nonneg (L x))
  have hN_le_abs : ∀ x : ℝ, N x ≤ |L x| := by
    intro x
    exact max_le (le_abs_self (L x)) (abs_nonneg (L x))
  have hPint : IntegrableOn P A volume := by
    refine MeasureTheory.Integrable.mono hL1_int hPmeas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (hPnonneg x), Real.norm_of_nonneg (abs_nonneg (L x))]
    exact hP_le_abs x
  have hNint : IntegrableOn N A volume := by
    refine MeasureTheory.Integrable.mono hL1_int hNmeas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (hNnonneg x), Real.norm_of_nonneg (abs_nonneg (L x))]
    exact hN_le_abs x
  have hP_lintegral_eq : (∫⁻ x in A, klPosIntegrand f x) =
      (∫⁻ x in A, ENNReal.ofReal (P x)) := by
    apply MeasureTheory.lintegral_congr_ae
    filter_upwards [h3] with x hx
    simp [klPosIntegrand, L, P, hx.2]
  have hN_lintegral_eq : (∫⁻ x in A, klNegIntegrand f x) =
      (∫⁻ x in A, ENNReal.ofReal (N x)) := by
    apply MeasureTheory.lintegral_congr_ae
    filter_upwards [h3] with x hx
    simp [klNegIntegrand, L, N, hx.2]
  have hP_lintegral_lt : (∫⁻ x in A, ENNReal.ofReal (P x)) < ⊤ :=
    MeasureTheory.Integrable.lintegral_lt_top hPint
  have hN_lintegral_lt : (∫⁻ x in A, ENNReal.ofReal (N x)) < ⊤ :=
    MeasureTheory.Integrable.lintegral_lt_top hNint
  have hP_lintegral_ofReal : (∫⁻ x in A, ENNReal.ofReal (P x)) =
      ENNReal.ofReal (∫ x in A, P x) :=
    (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hPint
      (Filter.Eventually.of_forall hPnonneg)).symm
  have hN_lintegral_ofReal : (∫⁻ x in A, ENNReal.ofReal (N x)) =
      ENNReal.ofReal (∫ x in A, N x) :=
    (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hNint
      (Filter.Eventually.of_forall hNnonneg)).symm
  have hP_toReal : (∫⁻ x in A, klPosIntegrand f x).toReal = ∫ x in A, P x := by
    rw [hP_lintegral_eq, hP_lintegral_ofReal, ENNReal.toReal_ofReal]
    exact integral_nonneg hPnonneg
  have hN_toReal : (∫⁻ x in A, klNegIntegrand f x).toReal = ∫ x in A, N x := by
    rw [hN_lintegral_eq, hN_lintegral_ofReal, ENNReal.toReal_ofReal]
    exact integral_nonneg hNnonneg
  have hkl_def : kl f = ENNReal.ofReal
      ((∫⁻ x in A, klPosIntegrand f x).toReal -
        (∫⁻ x in A, klNegIntegrand f x).toReal) := by
    unfold kl
    have hPne : (∫⁻ x in A, klPosIntegrand f x) ≠ ⊤ := by
      rw [hP_lintegral_eq]
      exact ne_of_lt hP_lintegral_lt
    have hNne : (∫⁻ x in A, klNegIntegrand f x) ≠ ⊤ := by
      rw [hN_lintegral_eq]
      exact ne_of_lt hN_lintegral_lt
    have hPne' : (∫⁻ x in Set.Ioo (0 : ℝ) 1, klPosIntegrand f x) ≠ ⊤ := by
      simpa [A] using hPne
    have hNne' : (∫⁻ x in Set.Ioo (0 : ℝ) 1, klNegIntegrand f x) ≠ ⊤ := by
      simpa [A] using hNne
    simpa [A, hPne', hNne']
  have hPN_sub : (fun x : ℝ => P x - N x) = fun x : ℝ => -L x := by
    ext x
    dsimp [P, N]
    by_cases hx : 0 ≤ L x
    · rw [max_eq_right (neg_nonpos.mpr hx), max_eq_left hx]
      ring
    · have hx' : L x ≤ 0 := le_of_not_ge hx
      rw [max_eq_left (neg_nonneg.mpr hx'), max_eq_right hx']
      ring
  have hIntPN : (∫ x in A, P x) - (∫ x in A, N x) = -∫ x in A, L x := by
    rw [← integral_sub hPint hNint, hPN_sub, integral_neg]
  have hkl_L : kl f = ENNReal.ofReal (-∫ x in A, L x) := by
    rw [hkl_def, hP_toReal, hN_toReal, hIntPN]
  have h11 : kl f < (⊤ : ℝ≥0∞) := by
    rw [hkl_L]
    exact ENNReal.ofReal_lt_top
  have hκ2_eq : kappa2 f = (∫⁻ x in A, ENNReal.ofReal ((L x) ^ 2)) := by
    unfold kappa2
    apply MeasureTheory.lintegral_congr_ae
    filter_upwards [h3] with x hx
    simp [L, hx.2]
  have hIntL2 : kappa2 f = ENNReal.ofReal (∫ x in A, (L x) ^ 2) := by
    rw [hκ2_eq]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (μ := volume.restrict A) (f := fun x : ℝ => (L x) ^ 2) hL2_int
      (Filter.Eventually.of_forall (fun x => sq_nonneg (L x)))).symm
  have h12 : kappa2 f < (⊤ : ℝ≥0∞) := by
    rw [hIntL2]
    exact ENNReal.ofReal_lt_top
  haveI hfinA : IsFiniteMeasure (volume.restrict A) :=
    ⟨by simp [A, Real.volume_Ioo]⟩
  have hL_int : IntegrableOn L A volume := by
    refine MeasureTheory.Integrable.mono hL1_int hLmeas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (abs_nonneg (L x))]
  have hIntOne : (∫ _ : ℝ in A, (1 : ℝ)) = 1 := by
    simp [A, Real.volume_Ioo]
  have hconst_one_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) A volume :=
    integrable_const (1 : ℝ)
  have hIntL_nonpos : (∫ x in A, L x) ≤ 0 := by
    have hRHS_int : IntegrableOn (fun x : ℝ => -deriv f x - 1) A volume :=
      MeasureTheory.Integrable.sub hint_negderiv_Ioo hconst_one_int
    have hbound : L ≤ᵐ[volume.restrict A] (fun x : ℝ => -deriv f x - 1) := by
      filter_upwards [h3] with x hx
      have hdneg : deriv f x < 0 := lt_of_le_of_ne hx.1 hx.2
      have hpos : 0 < -deriv f x := by linarith
      have habs : |deriv f x| = -deriv f x := abs_of_neg hdneg
      have hlog := Real.log_le_sub_one_of_pos hpos
      simpa [L, habs] using hlog
    have hle := integral_mono_ae hL_int hRHS_int hbound
    have hIntRHS : (∫ x in A, -deriv f x - 1) = 0 := by
      rw [integral_sub hint_negderiv_Ioo hconst_one_int, hInt_negderiv_A, hIntOne]
      norm_num
    simpa [hIntRHS] using hle
  have hlog_ae : (fun x : ℝ => Real.log (-deriv f (1 - x)))
      =ᵐ[volume.restrict A] (fun x : ℝ => L (T x)) := by
    filter_upwards [h4] with x hx
    have hdneg : deriv f (1 - x) < 0 := by linarith [hx.2]
    have habs : |deriv f (1 - x)| = -deriv f (1 - x) := abs_of_neg hdneg
    simp [L, T, habs]
  have hIntLogRef : (∫ x in Set.Ioo (0 : ℝ) 1,
      Real.log (-deriv f (1 - x))) = (∫ x in A, L x) := by
    have h1 : (∫ x in A, Real.log (-deriv f (1 - x))) =
        (∫ x in A, L (T x)) := integral_congr_ae hlog_ae
    have h2 : (∫ x in A, L (T x)) = (∫ x in A, L x) :=
      hTmp.integral_comp hTemb L
    exact h1.trans h2
  let c : ℝ := (kl f).toReal
  have abs_add_cube_le : ∀ a b : ℝ,
      |a + b| ^ 3 ≤ 8 * |a| ^ 3 + 8 * |b| ^ 3 := by
    intro a b
    have ha : 0 ≤ |a| := abs_nonneg a
    have hb : 0 ≤ |b| := abs_nonneg b
    have hsum_nonneg : 0 ≤ |a| + |b| := add_nonneg ha hb
    have hcube_mono : |a + b| ^ 3 ≤ (|a| + |b|) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg (a + b)) (abs_add_le a b) 3
    by_cases hle_ab : |a| ≤ |b|
    · have h2 : |a| + |b| ≤ 2 * |b| := by linarith
      have hp2 : (|a| + |b|) ^ 3 ≤ (2 * |b|) ^ 3 :=
        pow_le_pow_left₀ hsum_nonneg h2 3
      have hrest : (2 * |b|) ^ 3 ≤ 8 * |a| ^ 3 + 8 * |b| ^ 3 := by
        have h3a : 0 ≤ |a| ^ 3 := pow_nonneg ha 3
        rw [show (2 * |b|) ^ 3 = 8 * |b| ^ 3 by ring]
        nlinarith
      exact hcube_mono.trans (hp2.trans hrest)
    · have hba : |b| ≤ |a| := le_of_not_ge hle_ab
      have h2 : |a| + |b| ≤ 2 * |a| := by linarith
      have hp2 : (|a| + |b|) ^ 3 ≤ (2 * |a|) ^ 3 :=
        pow_le_pow_left₀ hsum_nonneg h2 3
      have hrest : (2 * |a|) ^ 3 ≤ 8 * |a| ^ 3 + 8 * |b| ^ 3 := by
        have h3b : 0 ≤ |b| ^ 3 := pow_nonneg hb 3
        rw [show (2 * |a|) ^ 3 = 8 * |a| ^ 3 by ring]
        nlinarith
      exact hcube_mono.trans (hp2.trans hrest)
  have hLcube8_int : IntegrableOn (fun x : ℝ => 8 * |L x| ^ 3) A volume :=
    hLcube_int.const_mul 8
  have hconst_cube_int : IntegrableOn (fun _ : ℝ => 8 * |c| ^ 3) A volume :=
    integrable_const (8 * |c| ^ 3)
  have hLc_major_int : IntegrableOn
      (fun x : ℝ => 8 * |L x| ^ 3 + 8 * |c| ^ 3) A volume :=
    MeasureTheory.Integrable.add hLcube8_int hconst_cube_int
  have hLc_meas : Measurable (fun x : ℝ => (|L x + c|) ^ 3) :=
    ((hLmeas.add measurable_const).abs).pow
      (measurable_const : Measurable (fun _ : ℝ => (3 : ℕ)))
  have hLc_cube_int : IntegrableOn (fun x : ℝ => (|L x + c|) ^ 3) A volume := by
    refine MeasureTheory.Integrable.mono hLc_major_int hLc_meas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg (L x + c)) 3)]
    have hmajnonneg : 0 ≤ 8 * |L x| ^ 3 + 8 * |c| ^ 3 := by positivity
    rw [Real.norm_of_nonneg hmajnonneg]
    exact abs_add_cube_le (L x) c
  have hbarc_eq : barKappa3 f =
      (∫⁻ x in A, ENNReal.ofReal ((|L x + c|) ^ 3)) := by
    unfold barKappa3
    have hkl_ne_top : kl f ≠ (⊤ : ℝ≥0∞) := ne_of_lt h11
    simp only [hkl_ne_top, if_false]
    apply MeasureTheory.lintegral_congr_ae
    filter_upwards [h3] with x hx
    simp [L, c, hx.2]
  have hbar_ofReal : barKappa3 f =
      ENNReal.ofReal (∫ x in A, (|L x + c|) ^ 3) := by
    rw [hbarc_eq]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hLc_cube_int
      (Filter.Eventually.of_forall
        (fun x => pow_nonneg (abs_nonneg (L x + c)) 3))).symm
  have h13 : barKappa3 f < (⊤ : ℝ≥0∞) := by
    rw [hbar_ofReal]
    exact ENNReal.ofReal_lt_top
  have h14 : kl f = ENNReal.ofReal
      (-∫ x in Set.Ioo (0 : ℝ) 1,
          Real.log (-deriv f (1 - x))) := by
    rw [hkl_L, hIntLogRef]
  have h15 : (0 ≤ -∫ x in Set.Ioo (0 : ℝ) 1,
      Real.log (-deriv f (1 - x))) := by
    rw [hIntLogRef]
    linarith [hIntL_nonpos]
  have h16 : kappa2 f = ENNReal.ofReal
      (∫ x in Set.Ioo (0 : ℝ) 1,
          (Real.log (-deriv f (1 - x))) ^ 2) := by
    have hcompEq : (fun x : ℝ => (Real.log (-deriv f (1 - x))) ^ 2)
        =ᵐ[volume.restrict A] (fun x : ℝ => (L (T x)) ^ 2) := by
      filter_upwards [h4] with x hx
      have hdneg : deriv f (1 - x) < 0 := by linarith [hx.2]
      have habs : |deriv f (1 - x)| = -deriv f (1 - x) := abs_of_neg hdneg
      simp [L, T, habs]
    have hIntTarget : (∫ x in Set.Ioo (0 : ℝ) 1,
          (Real.log (-deriv f (1 - x))) ^ 2) = (∫ x in A, (L x) ^ 2) := by
      have h1 : (∫ x in Set.Ioo (0 : ℝ) 1,
            (Real.log (-deriv f (1 - x))) ^ 2) =
          (∫ x in A, (L (T x)) ^ 2) := integral_congr_ae hcompEq
      have h2 : (∫ x in A, (L (T x)) ^ 2) = (∫ x in A, (L x) ^ 2) :=
        hTmp.integral_comp hTemb (fun y : ℝ => (L y) ^ 2)
      exact h1.trans h2
    rw [hIntL2, hIntTarget]
  have h17 : barKappa3 f = ENNReal.ofReal
      (∫ x in Set.Ioo (0 : ℝ) 1,
          (abs (Real.log (-deriv f (1 - x)) + (kl f).toReal)) ^ 3) := by
    have hbarcomp : (fun x : ℝ =>
          (abs (Real.log (-deriv f (1 - x)) + c)) ^ 3)
        =ᵐ[volume.restrict A] (fun x : ℝ => (|L (T x) + c|) ^ 3) := by
      filter_upwards [h4] with x hx
      have hdneg : deriv f (1 - x) < 0 := by linarith [hx.2]
      have habs : |deriv f (1 - x)| = -deriv f (1 - x) := abs_of_neg hdneg
      simp [L, T, habs]
    have hIntBarTarget : (∫ x in Set.Ioo (0 : ℝ) 1,
          (abs (Real.log (-deriv f (1 - x)) + (kl f).toReal)) ^ 3) =
        (∫ x in A, (|L x + c|) ^ 3) := by
      have h1 : (∫ x in Set.Ioo (0 : ℝ) 1,
            (abs (Real.log (-deriv f (1 - x)) + c)) ^ 3) =
          (∫ x in A, (|L (T x) + c|) ^ 3) := integral_congr_ae hbarcomp
      have h2 : (∫ x in A, (|L (T x) + c|) ^ 3) =
          (∫ x in A, (|L x + c|) ^ 3) :=
        hTmp.integral_comp hTemb (fun y : ℝ => (|L y + c|) ^ 3)
      exact h1.trans h2
    rw [hbar_ofReal, hIntBarTarget]
  have h18 : (0 ≤ (kl f).toReal ∧ 0 ≤ (kappa2 f).toReal ∧ 0 ≤ (barKappa3 f).toReal) :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
  /- @proof-region region.target-node.session.23f94ba031d3446c end -/

end Statlib.Imported

