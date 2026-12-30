import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_1682358022_8c941e8b_4923785b
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_2480551479_08a6e720_a9d1b3a4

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
theorem canonical_density_tradeoff_identification_513609b3 : ∀ (f : ℝ → ℝ)
    (hf_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hf_anti : AntitoneOn f (Set.Icc (0 : ℝ) 1))
    (hf0 : f 0 = 1)
    (hf1 : f 1 = 0)
    (hQprob : IsProbabilityMeasure
      (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).withDensity
        (fun x : ℝ => ENNReal.ofReal (max (-(deriv f (1 - x))) 0))))
    (hcdf : ∀ h : ℝ, h ∈ Set.Icc (0 : ℝ) 1 →
      ∫ x in Set.Ioc (0 : ℝ) h, (-(deriv f (1 - x))) ∂volume = f (1 - h)),
    ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
      tradeOff ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).withDensity
          (fun x : ℝ => ENNReal.ofReal (max (-(deriv f (1 - x))) 0))) α = f α := by
  /- @proof-region region.target-node.session.b9fed4cd918a6c9b begin -/
  intro f hf_conv hf_cont hf_anti hf0 hf1 hQprob hcdf α hα
  let U : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  let g : ℝ → ℝ := fun x : ℝ => max (-(deriv f (1 - x))) 0
  let dens : ℝ → ℝ≥0∞ := fun x : ℝ => ENNReal.ofReal (g x)
  change tradeOff U (U.withDensity dens) α = f α
  have hf_conv_rev : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ => f (1 - x)) := by
    let A : ℝ →ᵃ[ℝ] ℝ :=
      AffineMap.mk' (fun x : ℝ => 1 - x) (-LinearMap.id) (0 : ℝ) (by
        intro x
        simp
        ring)
    have hcomp := hf_conv.comp_affineMap A
    have hpre : (fun x : ℝ => A x) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
      ext x
      change (1 - x ∈ Set.Icc (0 : ℝ) 1) ↔ (x ∈ Set.Icc (0 : ℝ) 1)
      constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
    rw [hpre] at hcomp
    simpa [Function.comp] using hcomp
  have hf_cont_rev : ContinuousOn (fun x : ℝ => f (1 - x)) (Set.Icc (0 : ℝ) 1) := by
    have hinner : Continuous (fun x : ℝ => 1 - x) := continuous_const.sub continuous_id
    exact hf_cont.comp hinner.continuousOn (fun x hx => by
      constructor <;> linarith [hx.1, hx.2])
  have hdiff_rev_zero :
      volume {x : ℝ | x ∈ Set.Ioo (0 : ℝ) 1 ∧
        ¬ DifferentiableAt ℝ (fun t : ℝ => f (1 - t)) x} = 0 :=
    convex_continuous_ae_differentiable_ioo_08a6e720
      (fun t : ℝ => f (1 - t)) hf_conv_rev hf_cont_rev
  have hdiff_reflect_ae : ∀ᵐ x ∂(volume : Measure ℝ),
      x ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ f (1 - x) := by
    rw [MeasureTheory.ae_iff]
    refine measure_mono_null ?_ hdiff_rev_zero
    intro x hx
    push_neg at hx
    rcases hx with ⟨hxI, hxnot⟩
    refine ⟨hxI, ?_⟩
    intro hdR
    apply hxnot
    have hdR' : DifferentiableAt ℝ (fun t : ℝ => f (1 - t)) (1 - (1 - x)) := by
      simpa using hdR
    have hcomp : DifferentiableAt ℝ
        ((fun t : ℝ => f (1 - t)) ∘ fun y : ℝ => 1 - y) (1 - x) :=
      hdR'.comp (1 - x) ((differentiableAt_const (1 : ℝ)).sub differentiableAt_id)
    have hfun : ((fun t : ℝ => f (1 - t)) ∘ fun y : ℝ => 1 - y) = f := by
      funext y
      change f (1 - (1 - y)) = f y
      congr 1
      ring
    rwa [hfun] at hcomp
  have hq_int_Ioc : IntegrableOn (fun x : ℝ => -(deriv f (1 - x))) (Set.Ioc (0 : ℝ) 1) volume := by
    by_contra h_int
    have hzero :
        (∫ x in Set.Ioc (0 : ℝ) 1, (-(deriv f (1 - x))) ∂volume) = 0 := by
      simpa using (MeasureTheory.integral_undef
        (μ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) h_int)
    have hc1 := hcdf 1 (by norm_num : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    rw [hzero, sub_self, hf0] at hc1
    norm_num at hc1
  have hq_int_Icc : IntegrableOn (fun x : ℝ => -(deriv f (1 - x))) (Set.Icc (0 : ℝ) 1) volume := by
    have hne0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
      rw [MeasureTheory.ae_iff]
      simpa using (measure_singleton (0 : ℝ))
    have hset_ae : (Set.Ioc (0 : ℝ) 1 : Set ℝ) =ᶠ[ae volume] Set.Icc (0 : ℝ) 1 := by
      refine hne0.mono ?_
      intro x hx
      apply propext
      constructor
      · intro h
        exact ⟨le_of_lt h.1, h.2⟩
      · intro h
        refine ⟨lt_of_le_of_ne h.1 (Ne.symm hx), h.2⟩
    exact (MeasureTheory.integrableOn_congr_set_ae hset_ae).mp hq_int_Ioc
  have h_ae_Ioo : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [MeasureTheory.ae_iff, MeasureTheory.Measure.restrict_apply]
    · refine measure_mono_null (t := ({0, 1} : Set ℝ)) ?_ ?_
      · intro x hx
        rcases hx with ⟨hxnot, hxI⟩
        by_cases hx0 : x = 0
        · simp [hx0]
        · right
          have hxpos : 0 < x := lt_of_le_of_ne hxI.1 (Ne.symm hx0)
          have hxone : x = 1 := by
            by_contra hne1
            exact hxnot ⟨hxpos, lt_of_le_of_ne hxI.2 hne1⟩
          exact hxone
      · have h0 : (volume : Measure ℝ) ({0} : Set ℝ) = 0 :=
          measure_singleton (0 : ℝ)
        have h1 : (volume : Measure ℝ) ({1} : Set ℝ) = 0 :=
          measure_singleton (1 : ℝ)
        have hpair : ({0, 1} : Set ℝ) = ({0} : Set ℝ) ∪ ({1} : Set ℝ) := by
          ext z; simp [or_comm]
        rw [hpair]
        exact measure_union_null h0 h1
    · exact measurableSet_Ioo.compl
  have hq_nonneg_ae : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      0 ≤ -(deriv f (1 - x)) := by
    refine h_ae_Ioo.mono ?_
    intro x hx
    have hy : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor <;> linarith [hx.1, hx.2]
    have hy_nhds : Set.Icc (0 : ℝ) 1 ∈ nhds (1 - x) :=
      mem_of_superset (isOpen_Ioo.mem_nhds hy)
        (fun z hz => ⟨le_of_lt hz.1, le_of_lt hz.2⟩)
    have hd := AntitoneOn.derivWithin_nonpos
      (s := Set.Icc (0 : ℝ) 1) (x := 1 - x) hf_anti
    rw [derivWithin_of_mem_nhds hy_nhds] at hd
    linarith
  let gm : ℝ → ℝ := fun x : ℝ =>
    max (-(derivWithin f (Set.Iio (1 - x)) (1 - x))) 0
  have hgm_nonneg : ∀ x : ℝ, 0 < x → x < 1 → 0 ≤ gm x := by
    intro x hx0 hx1
    exact le_max_right _ _
  have hgm_mono : ∀ x y : ℝ, 0 < x → x ≤ y → y < 1 → gm x ≤ gm y := by
    intro x y hx0 hxy hy1
    have hleft : MonotoneOn (fun z : ℝ => derivWithin f (Set.Iio z) z)
        (Set.Ioo (0 : ℝ) 1) := by
      simpa [interior_Icc] using hf_conv.monotoneOn_leftDeriv
    have hy2mem : 1 - y ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor <;> linarith
    have hy1mem : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor <;> linarith
    have hsub : 1 - y ≤ 1 - x := by linarith
    have hm := hleft hy2mem hy1mem hsub
    have hneg : -(derivWithin f (Set.Iio (1 - x)) (1 - x)) ≤
        -(derivWithin f (Set.Iio (1 - y)) (1 - y)) := by linarith
    simpa [gm] using max_le_max hneg (le_refl (0 : ℝ))
  have hgm_eq_g_ae : gm =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g := by
    have hdiff_restrict : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        x ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ f (1 - x) := by
      have hnull : volume {x : ℝ | ¬ (x ∈ Set.Ioo (0 : ℝ) 1 →
          DifferentiableAt ℝ f (1 - x))} = 0 :=
        MeasureTheory.ae_iff.mp hdiff_reflect_ae
      rw [MeasureTheory.ae_iff]
      apply le_antisymm
      · calc
          (volume.restrict (Set.Icc (0 : ℝ) 1))
              {x : ℝ | ¬ (x ∈ Set.Ioo (0 : ℝ) 1 →
                DifferentiableAt ℝ f (1 - x))}
              ≤ (volume : Measure ℝ) {x : ℝ | ¬ (x ∈ Set.Ioo (0 : ℝ) 1 →
                DifferentiableAt ℝ f (1 - x))} := by
                exact MeasureTheory.Measure.restrict_le_self
                  {x : ℝ | ¬ (x ∈ Set.Ioo (0 : ℝ) 1 →
                    DifferentiableAt ℝ f (1 - x))}
          _ = 0 := hnull
      · exact zero_le _
    filter_upwards [h_ae_Ioo, hdiff_restrict] with x hxI hxDiff
    have hd := hxDiff hxI
    have hDw : derivWithin f (Set.Iio (1 - x)) (1 - x) = deriv f (1 - x) := by
      have hWithin := hd.hasDerivAt.hasDerivWithinAt (s := Set.Iio (1 - x))
      exact hWithin.derivWithin (uniqueDiffWithinAt_Iio (1 - x))
    simp [gm, g, hDw]
  have hgm_setIntegral_eq : ∀ s : Set ℝ, MeasurableSet s →
      s ⊆ Set.Icc (0 : ℝ) 1 →
      ∫ x in s, gm x ∂volume = ∫ x in s, g x ∂volume := by
    intro s hs hsub
    have h_ae_restrict : gm =ᵐ[U.restrict s] g := by
      have hzero : U {x : ℝ | ¬ (gm x = g x)} = 0 :=
        MeasureTheory.ae_iff.mp hgm_eq_g_ae
      change ∀ᵐ x ∂(U.restrict s), gm x = g x
      rw [MeasureTheory.ae_iff]
      apply le_antisymm
      · calc
          (U.restrict s) {x : ℝ | ¬ (gm x = g x)}
              ≤ U {x : ℝ | ¬ (gm x = g x)} :=
                MeasureTheory.Measure.restrict_le_self _
          _ = 0 := hzero
      · exact zero_le _
    have hUres : U.restrict s = volume.restrict s := by
      dsimp [U]
      rw [MeasureTheory.Measure.restrict_restrict hs]
      congr 1
      ext x
      constructor
      · intro hx; exact hx.1
      · intro hx; exact ⟨hx, hsub hx⟩
    have h_ae_sub : gm =ᵐ[volume.restrict s] g := by
      rwa [hUres] at h_ae_restrict
    change (∫ x, gm x ∂(volume.restrict s)) =
      ∫ x, g x ∂(volume.restrict s)
    exact MeasureTheory.integral_congr_ae h_ae_sub
  have hg_int : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume := by
    refine MeasureTheory.IntegrableOn.congr_fun_ae hq_int_Icc ?_
    refine hq_nonneg_ae.mono ?_
    intro x hx
    simp [g, hx]
  have hgm_int : IntegrableOn gm (Set.Icc (0 : ℝ) 1) volume :=
    (MeasureTheory.integrableOn_congr_fun_ae hgm_eq_g_ae).mpr hg_int
  have hIoo_Icc_ae : (Set.Ioo (0 : ℝ) 1 : Set ℝ) =ᶠ[ae volume] Set.Icc (0 : ℝ) 1 := by
    have hne0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
      rw [MeasureTheory.ae_iff]
      simpa using (measure_singleton (0 : ℝ))
    have hne1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
      rw [MeasureTheory.ae_iff]
      simpa using (measure_singleton (1 : ℝ))
    filter_upwards [hne0, hne1] with x hx0 hx1
    apply propext
    constructor
    · intro h
      exact ⟨le_of_lt h.1, le_of_lt h.2⟩
    · intro h
      exact ⟨lt_of_le_of_ne h.1 (Ne.symm hx0), lt_of_le_of_ne h.2 hx1⟩
  have hgm_aemeas_Ioo : AEMeasurable gm (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine aemeasurable_restrict_of_monotoneOn measurableSet_Ioo ?_
    intro x hx y hy hxy
    exact hgm_mono x y hx.1 hxy hy.2
  have hgm_aemeas_U : AEMeasurable gm U := by
    change AEMeasurable gm (volume.restrict (Set.Icc (0 : ℝ) 1))
    rw [← MeasureTheory.Measure.restrict_congr_set hIoo_Icc_ae]
    exact hgm_aemeas_Ioo
  have hg_aemeas_U : AEMeasurable g U := hgm_aemeas_U.congr hgm_eq_g_ae
  have hdens_aemeas_U : AEMeasurable dens U := by
    simpa [dens] using ENNReal.measurable_ofReal.comp_aemeasurable hg_aemeas_U
  obtain ⟨D, hD_meas, hD_nonneg, hdens_D_ae⟩ :=
    hdens_aemeas_U.exists_measurable_nonneg (Filter.Eventually.of_forall fun x => zero_le (dens x))
  have hQ_eq : U.withDensity dens = U.withDensity D :=
    MeasureTheory.withDensity_congr_ae hdens_D_ae
  have hD_lt_top : ∀ᵐ x ∂U, D x < ⊤ := by
    filter_upwards [hdens_D_ae] with x hx
    rw [← hx]
    simp [dens]
  have hQ_integral : ∀ φ : ℝ → ℝ,
      ∫ x, φ x ∂(U.withDensity dens) = ∫ x, φ x * g x ∂U := by
    intro φ
    rw [hQ_eq, integral_withDensity_eq_integral_toReal_smul hD_meas hD_lt_top]
    simp only [smul_eq_mul]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hdens_D_ae] with x hx
    rw [← hx]
    change (ENNReal.ofReal (g x)).toReal * φ x = φ x * g x
    rw [ENNReal.toReal_ofReal (by simp [g])]
    ring
  have h_g_prefix : ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
      ∫ x in Set.Ioc (0 : ℝ) h, g x ∂volume = f (1 - h) := by
    intro h hh0 hh1
    have hg_eq_q_ae_U : g =ᵐ[U] fun x : ℝ => -(deriv f (1 - x)) := by
      refine hq_nonneg_ae.mono ?_
      intro x hx
      exact max_eq_left hx
    have h_ae_Urestrict : g =ᵐ[U.restrict (Set.Ioc (0 : ℝ) h)]
        fun x : ℝ => -(deriv f (1 - x)) := by
      have hzero : U {x : ℝ | ¬ (g x = -(deriv f (1 - x)))} = 0 :=
        MeasureTheory.ae_iff.mp hg_eq_q_ae_U
      change ∀ᵐ x ∂(U.restrict (Set.Ioc (0 : ℝ) h)),
        g x = -(deriv f (1 - x))
      rw [MeasureTheory.ae_iff]
      apply le_antisymm
      · calc
          (U.restrict (Set.Ioc (0 : ℝ) h))
              {x : ℝ | ¬ (g x = -(deriv f (1 - x)))}
              ≤ U {x : ℝ | ¬ (g x = -(deriv f (1 - x)))} :=
                MeasureTheory.Measure.restrict_le_self _
          _ = 0 := hzero
      · exact zero_le _
    have hUres_eq : U.restrict (Set.Ioc (0 : ℝ) h) =
        volume.restrict (Set.Ioc (0 : ℝ) h) := by
      have hsub : Set.Ioc (0 : ℝ) h ⊆ Set.Icc (0 : ℝ) 1 := by
        intro x hx
        exact ⟨le_of_lt hx.1, le_trans hx.2 hh1⟩
      dsimp [U]
      rw [MeasureTheory.Measure.restrict_restrict measurableSet_Ioc]
      congr 1
      ext x
      constructor
      · intro hx; exact hx.1
      · intro hx; exact ⟨hx, hsub hx⟩
    have h_ae_sub : g =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) h)]
        fun x : ℝ => -(deriv f (1 - x)) := by
      rwa [hUres_eq] at h_ae_Urestrict
    have hint_eq :
        (∫ x in Set.Ioc (0 : ℝ) h, g x ∂volume) =
          ∫ x in Set.Ioc (0 : ℝ) h, (-(deriv f (1 - x))) ∂volume := by
      change (∫ x, g x ∂(volume.restrict (Set.Ioc (0 : ℝ) h))) =
        ∫ x, (-(deriv f (1 - x))) ∂(volume.restrict (Set.Ioc (0 : ℝ) h))
      exact MeasureTheory.integral_congr_ae h_ae_sub
    rw [hint_eq]
    exact hcdf h ⟨hh0, hh1⟩
  have h_g_total : ∫ x, g x ∂U = 1 := by
    have h_one_Q : (∫ x, (1 : ℝ) ∂(U.withDensity dens)) = 1 := by
      rw [integral_const, smul_eq_mul, mul_one]
      simp
    have h := hQ_integral (fun _ : ℝ => (1 : ℝ))
    rw [h_one_Q] at h
    simpa using h.symm
  have htail_h0 : 0 ≤ 1 - α := by linarith [hα.2]
  have htail_h1 : 1 - α ≤ 1 := by linarith [hα.1]
  have hprefix : ∫ x in Set.Ioc (0 : ℝ) (1 - α), g x ∂volume = f α := by
    simpa using h_g_prefix (1 - α) htail_h0 htail_h1
  have htotalIoc : ∫ x in Set.Ioc (0 : ℝ) 1, g x ∂volume = 1 := by
    simpa [hf0] using h_g_prefix 1 (by norm_num) (by norm_num)
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 - α)) (Set.Ioc (1 - α) 1) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  have hg_int_left : IntegrableOn g (Set.Ioc (0 : ℝ) (1 - α)) volume :=
    hg_int.mono_set (fun x hx =>
      ⟨le_of_lt hx.1, le_trans hx.2 htail_h1⟩)
  have hg_int_right : IntegrableOn g (Set.Ioc (1 - α) 1) volume :=
    hg_int.mono_set (fun x hx =>
      ⟨by linarith [htail_h0, hx.1], hx.2⟩)
  have hunion_g :
      (∫ x in Set.Ioc (0 : ℝ) (1 - α) ∪ Set.Ioc (1 - α) 1, g x ∂volume) =
        (∫ x in Set.Ioc (0 : ℝ) (1 - α), g x ∂volume) +
          ∫ x in Set.Ioc (1 - α) 1, g x ∂volume :=
    MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hg_int_left hg_int_right
  have htail_Ioc : ∫ x in Set.Ioc (1 - α) 1, g x ∂volume = 1 - f α := by
    have hsum :
        (∫ x in Set.Ioc (0 : ℝ) (1 - α), g x ∂volume) +
          ∫ x in Set.Ioc (1 - α) 1, g x ∂volume = 1 := by
      rw [← hunion_g, Set.Ioc_union_Ioc_eq_Ioc htail_h0 htail_h1, htotalIoc]
    linarith
  have htail_ae : (Set.Ioc (1 - α : ℝ) 1 : Set ℝ) =ᶠ[ae volume] Set.Icc (1 - α) 1 := by
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 - α := by
      rw [MeasureTheory.ae_iff]
      simpa using (measure_singleton (1 - α : ℝ))
    filter_upwards [hne] with x hx
    apply propext
    constructor
    · intro h; exact ⟨le_of_lt h.1, h.2⟩
    · intro h; exact ⟨lt_of_le_of_ne h.1 (Ne.symm hx), h.2⟩
  have htail_g_Icc : ∫ x in Set.Icc (1 - α) 1, g x ∂volume = 1 - f α := by
    rw [← MeasureTheory.setIntegral_congr_set htail_ae]
    exact htail_Ioc
  have htail_gm_Icc : ∫ x in Set.Icc (1 - α) 1, gm x ∂volume = 1 - f α := by
    rw [hgm_setIntegral_eq (Set.Icc (1 - α) 1) measurableSet_Icc
      (fun x hx => ⟨le_trans htail_h0 hx.1, hx.2⟩)]
    exact htail_g_Icc
  apply le_antisymm
  · change sInf {y : ℝ | ∃ φ : ℝ → ℝ, Measurable φ ∧
      (∀ ω : ℝ, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
      (∫ ω, φ ω ∂U) ≤ α ∧
      y = 1 - ∫ ω, φ ω ∂(U.withDensity dens)} ≤ f α
    let φU : ℝ → ℝ := Set.indicator (Set.Ici (1 - α)) (fun _ : ℝ => (1 : ℝ))
    have hφU_meas : Measurable φU := by
      dsimp [φU]
      exact measurable_const.indicator measurableSet_Ici
    have hφU_range : ∀ x : ℝ, 0 ≤ φU x ∧ φU x ≤ 1 := by
      intro x
      by_cases hx : x ∈ Set.Ici (1 - α)
      · simp [φU, hx]
      · simp [φU, hx]
    have hφU_int_U : ∫ x, φU x ∂U = α := by
      dsimp [φU]
      rw [MeasureTheory.integral_indicator_const (1 : ℝ) measurableSet_Ici]
      rw [smul_eq_mul, mul_one]
      rw [MeasureTheory.measureReal_def]
      dsimp [U]
      rw [MeasureTheory.Measure.restrict_apply measurableSet_Ici]
      have hinter : Set.Ici (1 - α : ℝ) ∩ Set.Icc (0 : ℝ) 1 =
          Set.Icc (1 - α) 1 := by
        ext x
        constructor
        · intro hx
          exact ⟨hx.1, hx.2.2⟩
        · intro hx
          exact ⟨hx.1, ⟨le_trans htail_h0 hx.1, hx.2⟩⟩
      rw [hinter, Real.volume_Icc]
      rw [ENNReal.toReal_ofReal (by linarith [hα.1])]
      ring
    have hφU_Q : ∫ x, φU x ∂(U.withDensity dens) = 1 - f α := by
      rw [hQ_integral φU]
      change (∫ x in Set.Icc (0 : ℝ) 1, φU x * g x ∂volume) = 1 - f α
      have hfun : (fun x : ℝ => φU x * g x) =
          (Set.Ici (1 - α)).indicator g := by
        funext x
        by_cases hx : x ∈ Set.Ici (1 - α)
        · simp [φU, hx]
        · simp [φU, hx]
      rw [hfun, MeasureTheory.setIntegral_indicator measurableSet_Ici]
      have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Ici (1 - α : ℝ) =
          Set.Icc (1 - α) 1 := by
        ext x
        constructor
        · intro hx
          exact ⟨hx.2, hx.1.2⟩
        · intro hx
          exact ⟨⟨le_trans htail_h0 hx.1, hx.2⟩, hx.1⟩
      rw [hinter, htail_g_Icc]
    have hbdd : BddBelow {y : ℝ | ∃ φ : ℝ → ℝ, Measurable φ ∧
        (∀ ω : ℝ, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
        (∫ ω, φ ω ∂U) ≤ α ∧
        y = 1 - ∫ ω, φ ω ∂(U.withDensity dens)} := by
      refine ⟨0, ?_⟩
      intro y hy
      rcases hy with ⟨φ, hφ_meas, hφ_range, hφ_size, rfl⟩
      have hφQ_int : Integrable φ (U.withDensity dens) := by
        refine MeasureTheory.Integrable.of_bound hφ_meas.aestronglyMeasurable 1 ?_
        refine Filter.Eventually.of_forall ?_
        intro x
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [(hφ_range x).1], (hφ_range x).2⟩
      have hconst_int : Integrable (fun _ : ℝ => (1 : ℝ))
          (U.withDensity dens) := integrable_const _
      have hle_int : ∫ x, φ x ∂(U.withDensity dens) ≤
          ∫ x, (1 : ℝ) ∂(U.withDensity dens) :=
        MeasureTheory.integral_mono_ae hφQ_int hconst_int
          (Filter.Eventually.of_forall fun x => (hφ_range x).2)
      have h_one : (∫ x, (1 : ℝ) ∂(U.withDensity dens)) = 1 := by
        rw [integral_const, smul_eq_mul, mul_one]
        simp
      linarith
    have hmem : f α ∈ {y : ℝ | ∃ φ : ℝ → ℝ, Measurable φ ∧
        (∀ ω : ℝ, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
        (∫ ω, φ ω ∂U) ≤ α ∧
        y = 1 - ∫ ω, φ ω ∂(U.withDensity dens)} := by
      refine ⟨φU, hφU_meas, hφU_range, le_of_eq hφU_int_U, ?_⟩
      rw [hφU_Q]
      ring
    exact csInf_le hbdd hmem
  · change f α ≤ sInf {y : ℝ | ∃ φ : ℝ → ℝ, Measurable φ ∧
      (∀ ω : ℝ, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
      (∫ ω, φ ω ∂U) ≤ α ∧
      y = 1 - ∫ ω, φ ω ∂(U.withDensity dens)}
    refine le_csInf ?nonempty ?lower
    · refine ⟨1, fun _ : ℝ => 0, measurable_const, ?_, ?_, ?_⟩
      · intro ω; simp
      · simp [hα.1]
      · simp
    · intro y hy
      rcases hy with ⟨φ, hφ_meas, hφ_range, hφ_size, rfl⟩
      have hφg_eq_φgm : (fun x : ℝ => φ x * g x) =ᵐ[U]
          fun x : ℝ => φ x * gm x := by
        refine hgm_eq_g_ae.mono ?_
        intro x hx
        change φ x * g x = φ x * gm x
        rw [← hx]
      have hQφ : ∫ x, φ x ∂(U.withDensity dens) =
          ∫ x, φ x * gm x ∂U := by
        rw [hQ_integral φ]
        exact MeasureTheory.integral_congr_ae hφg_eq_φgm
      have hchild := monotone_density_rearrangement_bound_8c941e8b
        gm φ α hα.1 hα.2 hgm_nonneg hgm_mono hgm_int hφ_meas hφ_range hφ_size
      have hchild' : ∫ x, φ x * gm x ∂U ≤
          ∫ x in Set.Icc (1 - α) 1, gm x ∂volume := by
        simpa [U] using hchild
      rw [htail_gm_Icc] at hchild'
      rw [hQφ]
      linarith
  /- @proof-region region.target-node.session.b9fed4cd918a6c9b end -/

end Statlib.Imported

