import Lean
import ProverJobs.job_paper_d2aa8a9862674b06987cb55e1e55457e.Vocabulary
import ProverJobs.job_paper_d2aa8a9862674b06987cb55e1e55457e.ProvedNodes
import ProverJobs.job_paper_d2aa8a9862674b06987cb55e1e55457e.Base

namespace PaperProofTasks.job_paper_d2aa8a9862674b06987cb55e1e55457e

open MeasureTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

theorem paper_d2aa8a9862674b06987cb55e1e55457e
    (f : ℝ → ℝ)
    (hf_range : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ 1) :
    IsTradeOffFunction.{u} f ↔
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f ∧
      ContinuousOn f (Set.Icc (0 : ℝ) 1) ∧
      AntitoneOn f (Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ 1 - x)
:= by
  /- @proof-region region.root.74fd9e0823e1 begin -/
  constructor
  · rintro ⟨Ω, mΩ, P, Q, hP, hQ, hfT⟩
    letI : MeasurableSpace Ω := mΩ
    haveI : IsProbabilityMeasure P := hP
    haveI : IsProbabilityMeasure Q := hQ
    let A : ℝ → Set ℝ := fun α =>
      {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧ (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
        (∫ ω, φ ω ∂P) ≤ α ∧ y = 1 - ∫ ω, φ ω ∂Q}
    have hA_eq : ∀ α, tradeOff P Q α = sInf (A α) := fun α => rfl
    have hBdd : ∀ α, BddBelow (A α) := by
      intro α
      refine ⟨0, ?_⟩
      rintro y ⟨φ, hφ, hran, -, rfl⟩
      have hIntφ : Integrable φ Q := by
        refine Integrable.of_bound hφ.aestronglyMeasurable 1 ?_
        refine Filter.Eventually.of_forall fun ω => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hran ω).1]
        exact (hran ω).2
      have hInt1 : Integrable (fun _ : Ω => (1 : ℝ)) Q := integrable_const 1
      have hle1 : (∫ ω, φ ω ∂Q) ≤ 1 := by
        calc
          (∫ ω, φ ω ∂Q) ≤ ∫ _ω : Ω, (1 : ℝ) ∂Q :=
            integral_mono hIntφ hInt1 (fun ω => (hran ω).2)
          _ = 1 := by simp
      exact sub_nonneg.mpr hle1
    have hmem_const : ∀ α ∈ Set.Icc (0 : ℝ) 1, (1 - α) ∈ A α := by
      intro α hα
      refine ⟨fun _ => α, measurable_const, ?_, ?_, ?_⟩
      · intro ω
        exact hα
      · simpa using (show (∫ _ω : Ω, α ∂P) ≤ α from by simp)
      · simp
    have hdiagT : ∀ α ∈ Set.Icc (0 : ℝ) 1, tradeOff P Q α ≤ 1 - α := by
      intro α hα
      exact csInf_le (hBdd α) (hmem_const α hα)
    have hantiT : AntitoneOn (tradeOff P Q) (Set.Icc (0 : ℝ) 1) := by
      intro α hα β hβ hαβ
      have hsub : A α ⊆ A β := by
        rintro y ⟨φ, hφ, hran, hint, rfl⟩
        exact ⟨φ, hφ, hran, le_trans hint hαβ, rfl⟩
      exact csInf_le_csInf (hBdd β) ⟨1 - α, hmem_const α hα⟩ hsub
    have hanti : AntitoneOn f (Set.Icc (0 : ℝ) 1) := by
      intro α hα β hβ hαβ
      rw [hfT α hα, hfT β hβ]
      exact hantiT hα hβ hαβ
    have hconvT : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (tradeOff P Q) :=
      tradeoff_convexity_d526806c P Q
    have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f := by
      refine ⟨convex_Icc (0 : ℝ) 1, ?_⟩
      intro x hx y hy a b ha hb hab
      have hz : a • x + b • y ∈ Set.Icc (0 : ℝ) 1 := by
        simpa using (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
      rw [hfT (a • x + b • y) hz, hfT x hx, hfT y hy]
      simpa using hconvT.2 hx hy ha hb hab
    have hf1_zero : f 1 = 0 := by
      have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
      have hle : f 1 ≤ 0 := by
        rw [hfT 1 h1]
        simpa using hdiagT 1 h1
      have hge : 0 ≤ f 1 := (hf_range 1 h1).1
      linarith
    have hcont0 : ContinuousWithinAt f (Set.Icc (0 : ℝ) 1) 0 := by
      refine (tradeoff_zero_continuity_91d2226f P Q).congr ?_ ?_
      · intro y hy
        exact hfT y hy
      · exact hfT 0 (by simp)
    have hcont1 : ContinuousWithinAt f (Set.Icc (0 : ℝ) 1) 1 := by
      let u : ℝ → ℝ := fun x => if x ∈ Set.Icc (0 : ℝ) 1 then f x else 0
      let v : ℝ → ℝ := fun x => max (1 - x) 0
      have hu_tend : Filter.Tendsto u (nhdsWithin (1 : ℝ) (Set.Icc (0 : ℝ) 1)) (nhds 0) := by
        refine squeeze_zero (f := u) (g := v) ?_ ?_ ?_
        · intro x
          dsimp [u]
          split_ifs with hx
          · exact (hf_range x hx).1
          · exact le_rfl
        · intro x
          dsimp [u, v]
          split_ifs with hx
          · exact le_trans (by
              have := hfT x hx
              rw [this]
              exact hdiagT x hx) (le_max_left _ _)
          · exact le_max_right _ _
        · have hv_cont : Continuous v := by
            dsimp [v]
            fun_prop
          have hv0 : v 1 = 0 := by
            dsimp [v]
            norm_num
          have h : Filter.Tendsto v (nhdsWithin (1 : ℝ) (Set.Icc (0 : ℝ) 1)) (nhds (v 1)) :=
            (hv_cont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Icc (0 : ℝ) 1))
          simpa [hv0] using h
      have hu_eq : u =ᶠ[nhdsWithin (1 : ℝ) (Set.Icc (0 : ℝ) 1)] f := by
        refine Filter.eventually_of_mem self_mem_nhdsWithin ?_
        intro x hx
        dsimp [u]
        simp [hx]
      have hf_tend : Filter.Tendsto f (nhdsWithin (1 : ℝ) (Set.Icc (0 : ℝ) 1)) (nhds 0) :=
        (Filter.Tendsto.congr' hu_eq hu_tend)
      simpa [ContinuousWithinAt, hf1_zero] using hf_tend
    have hcontInt : ContinuousOn f (interior (Set.Icc (0 : ℝ) 1)) :=
      hconv.continuousOn_interior
    have hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
      intro x hx
      by_cases hx0 : x = 0
      · subst x
        exact hcont0
      · by_cases hx1 : x = 1
        · subst x
          exact hcont1
        · have hxo : x ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩
          have hxint : x ∈ interior (Set.Icc (0 : ℝ) 1) := by
            simpa [interior_Icc] using hxo
          exact (hcontInt.continuousAt (isOpen_interior.mem_nhds hxint)).continuousWithinAt
    refine ⟨hconv, hcont, hanti, ?_⟩
    intro x hx
    rw [hfT x hx]
    exact hdiagT x hx
  · rintro ⟨hconv, hcont, hanti, hdiag⟩
    have hf1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
    have hf1_zero : f 1 = 0 := by
      have hle : f 1 ≤ 0 := by simpa using hdiag 1 hf1_mem
      have hge : 0 ≤ f 1 := (hf_range 1 hf1_mem).1
      linarith
    have hf0_range : 0 ≤ f 0 ∧ f 0 ≤ 1 := hf_range 0 (by simp)
    have hderiv := convex_right_derivative_integral_091d1f16 f hconv hcont hanti
    rcases hderiv with ⟨hHasDeriv, hr_meas, hr_mono, hr_nonpos, hr_int⟩
    let r : ℝ → ℝ := fun u => derivWithin f (Set.Ioi u) u
    let g : ℝ → ℝ := fun x => -r (1 - x)
    have hr_meas' : Measurable (fun u : Set.Ioo (0 : ℝ) 1 => r u.1) := by
      simpa [r] using hr_meas
    have hrm : MonotoneOn r (Set.Ioo (0 : ℝ) 1) := by
      simpa [r] using hr_mono
    have hrn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, r u ≤ 0 := by
      intro u hu
      simpa [r] using hr_nonpos u hu
    have hreflect_mem : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 1 - x ∈ Set.Ioo (0 : ℝ) 1 := by
      intro x hx
      constructor <;> linarith [hx.1, hx.2]
    have hrefl_under : Measurable (fun x : Set.Ioo (0 : ℝ) 1 => (1 - x.1 : ℝ)) := by
      exact measurable_const.sub measurable_subtype_coe
    have hrefl : Measurable (fun x : Set.Ioo (0 : ℝ) 1 =>
        (⟨1 - x.1, hreflect_mem x.1 x.2⟩ : Set.Ioo (0 : ℝ) 1)) :=
      hrefl_under.subtype_mk
    have hg_meas : Measurable (fun x : Set.Ioo (0 : ℝ) 1 => g x.1) := by
      have hcomp : Measurable (fun x : Set.Ioo (0 : ℝ) 1 => r (1 - x.1)) :=
        hr_meas'.comp hrefl
      simpa [g] using hcomp.neg
    have hg_nonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g x := by
      intro x hx
      have hx' := hreflect_mem x hx
      have := hrn (1 - x) hx'
      dsimp [g]
      linarith
    have hg_mono : MonotoneOn g (Set.Ioo (0 : ℝ) 1) := by
      intro x hx y hy hxy
      have hx' := hreflect_mem x hx
      have hy' := hreflect_mem y hy
      have hle : 1 - y ≤ 1 - x := by linarith
      have := hrm hy' hx' hle
      dsimp [g]
      linarith
    have hrint01 := hr_int 0 1 (by norm_num) (by norm_num) (by norm_num)
    have hr_IntOn : IntegrableOn r (Set.Ioo (0 : ℝ) 1) volume := by
      simpa [r, IntegrableOn] using hrint01.1
    have h_indR : Integrable ((Set.Ioo (0 : ℝ) 1).indicator r) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hr_IntOn
    have h_compR : Integrable (fun x : ℝ => ((Set.Ioo (0 : ℝ) 1).indicator r) (1 - x)) volume := by
      exact (MeasureTheory.integrable_comp_sub_left
        (μ := (volume : Measure ℝ)) (f := (Set.Ioo (0 : ℝ) 1).indicator r) (g := (1 : ℝ))).mpr h_indR
    have h_ind_eq : ((Set.Ioo (0 : ℝ) 1).indicator g) =
        fun x : ℝ => - (((Set.Ioo (0 : ℝ) 1).indicator r) (1 - x)) := by
      funext x
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
      · have hx' := hreflect_mem x hx
        simp [Set.indicator, hx, hx', g, r]
      · have hx' : 1 - x ∉ Set.Ioo (0 : ℝ) 1 := by
          intro h
          apply hx
          have := hreflect_mem (1 - x) h
          simpa using this
        simp [Set.indicator, hx, hx', g]
    have h_indG : Integrable ((Set.Ioo (0 : ℝ) 1).indicator g) volume := by
      rw [h_ind_eq]
      exact h_compR.neg
    have hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mp h_indG
    have hIntSub : (∫ x : ℝ, ((Set.Ioo (0 : ℝ) 1).indicator r) (1 - x) ∂(volume : Measure ℝ)) =
        ∫ u : ℝ, ((Set.Ioo (0 : ℝ) 1).indicator r) u ∂(volume : Measure ℝ) :=
      MeasureTheory.integral_sub_left_eq_self ((Set.Ioo (0 : ℝ) 1).indicator r) (volume : Measure ℝ) 1
    have hrint_val : (∫ u in Set.Ioo (0 : ℝ) 1, r u) = f 1 - f 0 := by
      simpa [r] using hrint01.2.symm
    have hg_integral : (∫ x in Set.Ioo (0 : ℝ) 1, g x) = f 0 := by
      calc
        (∫ x in Set.Ioo (0 : ℝ) 1, g x)
            = ∫ x : ℝ, ((Set.Ioo (0 : ℝ) 1).indicator g) x ∂(volume : Measure ℝ) := by
                rw [MeasureTheory.integral_indicator measurableSet_Ioo]
        _ = ∫ x : ℝ, -(((Set.Ioo (0 : ℝ) 1).indicator r) (1 - x)) ∂(volume : Measure ℝ) := by
                rw [h_ind_eq]
        _ = -∫ x : ℝ, ((Set.Ioo (0 : ℝ) 1).indicator r) (1 - x) ∂(volume : Measure ℝ) := by
                rw [integral_neg]
        _ = -∫ u : ℝ, ((Set.Ioo (0 : ℝ) 1).indicator r) u ∂(volume : Measure ℝ) := by
                rw [hIntSub]
        _ = -∫ u in Set.Ioo (0 : ℝ) 1, r u := by
                rw [MeasureTheory.integral_indicator measurableSet_Ioo]
        _ = f 0 := by
                rw [hrint_val, hf1_zero]
                ring
    let μ0 : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
    let gamma : ℝ := 1 - f 0
    have hgamma : 0 ≤ gamma := by
      dsimp [gamma]
      linarith [hf0_range.2]
    let gext : ℝ → ℝ :=
      Function.extend (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ)
        (fun x : Set.Ioo (0 : ℝ) 1 => g x.1) (fun _ => 0)
    have hgext_meas : Measurable gext := by
      exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurable_extend
        hg_meas measurable_const
    have hgext_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, gext x = g x := by
      intro x hx
      dsimp [gext]
      exact Function.extend_val_apply hx
    let dens : ℝ → ENNReal := fun x => ENNReal.ofReal (gext x)
    have hdens_meas : Measurable dens := by
      dsimp [dens]
      measurability
    let atom : Measure ℝ := ENNReal.ofReal gamma • Measure.dirac (1 : ℝ)
    let Q0 : Measure ℝ := μ0.withDensity dens + atom
    let P0 : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    have hg_int_μ0 : Integrable g μ0 := by
      simpa [μ0, IntegrableOn] using hg_int
    have hg_nonneg_ae : 0 ≤ᵐ[μ0] g := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hg_nonneg x hx
    have hdens_ae : dens =ᵐ[μ0] fun x => ENNReal.ofReal (g x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      dsimp [dens]
      rw [hgext_eq x hx]
    have hg_integral_μ0 : (∫ x, g x ∂μ0) = f 0 := by
      simpa [μ0] using hg_integral
    have hlintegral_dens : (∫⁻ x, dens x ∂μ0) = ENNReal.ofReal (f 0) := by
      calc
        (∫⁻ x, dens x ∂μ0)
            = ∫⁻ x, ENNReal.ofReal (g x) ∂μ0 := lintegral_congr_ae hdens_ae
        _ = ENNReal.ofReal (∫ x, g x ∂μ0) :=
              (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int_μ0 hg_nonneg_ae).symm
        _ = ENNReal.ofReal (f 0) := by rw [hg_integral_μ0]
    have hmuG_univ : (μ0.withDensity dens) Set.univ = ENNReal.ofReal (f 0) := by
      rw [withDensity_apply dens MeasurableSet.univ]
      simpa using hlintegral_dens
    have hatom_univ : atom Set.univ = ENNReal.ofReal gamma := by
      dsimp [atom]
      simp
    have hsum : ENNReal.ofReal (f 0) + ENNReal.ofReal gamma = 1 := by
      rw [← ENNReal.ofReal_add hf0_range.1 hgamma]
      have hfg : f 0 + gamma = 1 := by
        dsimp [gamma]
        ring
      rw [hfg]
      simp
    haveI : IsProbabilityMeasure P0 := by
      constructor
      dsimp [P0]
      rw [Measure.restrict_apply_univ]
      norm_num [Real.volume_Icc]
    haveI : IsProbabilityMeasure Q0 := by
      constructor
      dsimp [Q0]
      rw [hmuG_univ, hatom_univ, hsum]
    haveI : IsFiniteMeasure (μ0.withDensity dens) :=
      ⟨by rw [hmuG_univ]; exact ENNReal.ofReal_lt_top⟩
    haveI : IsFiniteMeasure atom :=
      ⟨by rw [hatom_univ]; exact ENNReal.ofReal_lt_top⟩
    have hQ0_integral : ∀ (φ : ℝ → ℝ), Measurable φ →
        (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
        (∫ x, φ x ∂Q0) =
          (∫ x in Set.Ioo (0 : ℝ) 1, φ x * g x) + gamma * φ 1 := by
      intro φ hφmes hφran
      have hφ_int_muG : Integrable φ (μ0.withDensity dens) := by
        refine Integrable.of_bound hφmes.aestronglyMeasurable 1 ?_
        refine Filter.Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hφran x).1]
        exact (hφran x).2
      have hφ_int_atom : Integrable φ atom := by
        refine Integrable.of_bound hφmes.aestronglyMeasurable 1 ?_
        refine Filter.Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hφran x).1]
        exact (hφran x).2
      have hIntMuG : (∫ x, φ x ∂(μ0.withDensity dens)) =
          ∫ x, (dens x).toReal • φ x ∂μ0 := by
        exact integral_withDensity_eq_integral_toReal_smul hdens_meas
          (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top) φ
      have hIntAtom : (∫ x, φ x ∂atom) = gamma * φ 1 := by
        dsimp [atom]
        rw [integral_smul_measure, integral_dirac]
        have htoReal : (ENNReal.ofReal gamma).toReal = gamma :=
          ENNReal.toReal_ofReal hgamma
        rw [htoReal]
        simp [smul_eq_mul]
      have hdens_toReal_ae : (fun x => (dens x).toReal) =ᵐ[μ0] g := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        dsimp [dens]
        rw [hgext_eq x hx]
        exact ENNReal.toReal_ofReal (hg_nonneg x hx)
      have hdens_integrand_ae :
          (fun x => (dens x).toReal • φ x) =ᵐ[μ0] fun x => g x * φ x := by
        filter_upwards [hdens_toReal_ae] with x hx
        rw [hx, smul_eq_mul]
      calc
        (∫ x, φ x ∂Q0)
            = (∫ x, φ x ∂(μ0.withDensity dens)) + (∫ x, φ x ∂atom) := by
                dsimp [Q0]
                exact integral_add_measure hφ_int_muG hφ_int_atom
        _ = (∫ x, (dens x).toReal • φ x ∂μ0) + gamma * φ 1 := by
                rw [hIntMuG, hIntAtom]
        _ = (∫ x, g x * φ x ∂μ0) + gamma * φ 1 := by
                rw [integral_congr_ae hdens_integrand_ae]
        _ = (∫ x in Set.Ioo (0 : ℝ) 1, φ x * g x) + gamma * φ 1 := by
                have hmul : (fun x => g x * φ x) = fun x => φ x * g x := by
                  funext x
                  ring
                rw [hmul]
    have htail_integral : ∀ h ∈ Set.Icc (0 : ℝ) 1,
        (∫ x in Set.Ioo h 1, g x) = f 0 - f (1 - h) := by
      intro h hh
      by_cases hh1 : h = 1
      · subst h
        simp
      · have hlt : h < 1 := lt_of_le_of_ne hh.2 hh1
        have h0 : 0 < 1 - h := by linarith [hh.1]
        have hrsub := hr_int 0 (1 - h) (by norm_num) h0 (by linarith [hh.1])
        have hrint_t : (∫ u in Set.Ioo (0 : ℝ) (1 - h), r u) = f (1 - h) - f 0 := by
          simpa [r] using hrsub.2.symm
        have hmem_refl : ∀ x : ℝ,
            x ∈ Set.Ioo h 1 ↔ 1 - x ∈ Set.Ioo (0 : ℝ) (1 - h) := by
          intro x
          constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
        have hind_eq : (Set.Ioo h 1).indicator g =
            fun x : ℝ => -((Set.Ioo (0 : ℝ) (1 - h)).indicator r) (1 - x) := by
          funext x
          by_cases hx : x ∈ Set.Ioo h 1
          · have hx' : 1 - x ∈ Set.Ioo (0 : ℝ) (1 - h) := (hmem_refl x).mp hx
            simp [Set.indicator, hx, hx', g]
          · have hx' : 1 - x ∉ Set.Ioo (0 : ℝ) (1 - h) := by
              intro hcon
              exact hx ((hmem_refl x).mpr hcon)
            simp [Set.indicator, hx, hx']
        have hIntRefl : (∫ x : ℝ, ((Set.Ioo (0 : ℝ) (1 - h)).indicator r) (1 - x)
              ∂(volume : Measure ℝ)) =
            ∫ u : ℝ, ((Set.Ioo (0 : ℝ) (1 - h)).indicator r) u ∂(volume : Measure ℝ) :=
          MeasureTheory.integral_sub_left_eq_self
            ((Set.Ioo (0 : ℝ) (1 - h)).indicator r) (volume : Measure ℝ) 1
        calc
          (∫ x in Set.Ioo h 1, g x)
              = ∫ x : ℝ, ((Set.Ioo h 1).indicator g) x ∂(volume : Measure ℝ) := by
                  rw [MeasureTheory.integral_indicator measurableSet_Ioo]
          _ = ∫ x : ℝ, -(((Set.Ioo (0 : ℝ) (1 - h)).indicator r) (1 - x))
                ∂(volume : Measure ℝ) := by
                  rw [hind_eq]
          _ = -∫ x : ℝ, ((Set.Ioo (0 : ℝ) (1 - h)).indicator r) (1 - x)
                ∂(volume : Measure ℝ) := by
                  rw [integral_neg]
          _ = -∫ u : ℝ, ((Set.Ioo (0 : ℝ) (1 - h)).indicator r) u
                ∂(volume : Measure ℝ) := by
                  rw [hIntRefl]
          _ = -∫ u in Set.Ioo (0 : ℝ) (1 - h), r u := by
                  rw [MeasureTheory.integral_indicator measurableSet_Ioo]
          _ = -(f (1 - h) - f 0) := by rw [hrint_t]
          _ = f 0 - f (1 - h) := by ring
    let A0 : ℝ → Set ℝ := fun α =>
      {y : ℝ | ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
        (∫ x, φ x ∂P0) ≤ α ∧ y = 1 - ∫ x, φ x ∂Q0}
    have hBddA0 : ∀ α, BddBelow (A0 α) := by
      intro α
      refine ⟨0, ?_⟩
      rintro y ⟨φ, hφ, hran, -, rfl⟩
      have hIntφ : Integrable φ Q0 := by
        refine Integrable.of_bound hφ.aestronglyMeasurable 1 ?_
        refine Filter.Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hran x).1]
        exact (hran x).2
      have hInt1 : Integrable (fun _ : ℝ => (1 : ℝ)) Q0 := integrable_const 1
      have hle1 : (∫ x, φ x ∂Q0) ≤ 1 := by
        calc
          (∫ x, φ x ∂Q0) ≤ ∫ _x : ℝ, (1 : ℝ) ∂Q0 :=
            integral_mono hIntφ hInt1 (fun x => (hran x).2)
          _ = 1 := by simp
      exact sub_nonneg.mpr hle1
    have hupper : ∀ α ∈ Set.Icc (0 : ℝ) 1, tradeOff P0 Q0 α ≤ f α := by
      intro α hα
      let h : ℝ := 1 - α
      have hh : h ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp [h]
        constructor <;> linarith [hα.1, hα.2]
      let S : Set ℝ := Set.Ioo h 1 ∪ {1}
      have hS_meas : MeasurableSet S :=
        measurableSet_Ioo.union (measurableSet_singleton 1)
      let ψ : ℝ → ℝ := S.indicator (1 : ℝ → ℝ)
      have hψ_meas : Measurable ψ :=
        (measurable_const : Measurable fun _ : ℝ => (1 : ℝ)).indicator hS_meas
      have hψ_range : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := by
        intro x
        dsimp [ψ]
        by_cases hx : x ∈ S
        · simp [Set.indicator, hx]
        · simp [Set.indicator, hx]
      have hS_sub_Icc : S ∩ Set.Icc (0 : ℝ) 1 = S := by
        rw [Set.inter_eq_left]
        intro x hx
        rcases hx with hx | hx
        · exact ⟨le_trans hh.1 (le_of_lt hx.1), le_of_lt hx.2⟩
        · rw [Set.mem_singleton_iff] at hx
          subst x
          simp
      have hdisj : Disjoint (Set.Ioo h 1) ({1} : Set ℝ) := by
        refine Set.disjoint_left.mpr ?_
        intro x hx hx1
        rw [Set.mem_singleton_iff] at hx1
        subst x
        linarith [hx.2]
      have hP0_S : P0 S = ENNReal.ofReal (1 - h) := by
        dsimp [P0]
        rw [Measure.restrict_apply hS_meas, hS_sub_Icc]
        dsimp [S]
        rw [MeasureTheory.measure_union hdisj (measurableSet_singleton 1)]
        rw [Real.volume_Ioo]
        have hsingle : (volume : Measure ℝ) ({1} : Set ℝ) = 0 := by simp
        rw [hsingle, add_zero]
      have hψ_int_P : (∫ x, ψ x ∂P0) = 1 - h := by
        change (∫ x : ℝ, S.indicator (1 : ℝ → ℝ) x ∂P0) = 1 - h
        rw [MeasureTheory.integral_indicator_one hS_meas]
        change (P0 S).toReal = 1 - h
        rw [hP0_S, ENNReal.toReal_ofReal (sub_nonneg.mpr hh.2)]
      have hψ_one : ψ 1 = 1 := by
        dsimp [ψ, S]
        simp [Set.indicator]
      have hcong_ψ : (fun x => ψ x * g x) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
          ((Set.Ioo h 1).indicator g) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hx1 : x ≠ 1 := ne_of_lt hx.2
        by_cases hxh : x ∈ Set.Ioo h 1
        · have hxS : x ∈ S := Or.inl hxh
          simp [ψ, Set.indicator, hxS, hxh]
        · have hxS : x ∉ S := by
            intro hs
            rcases hs with hs | hs
            · exact hxh hs
            · exact hx1 (by simpa using hs)
          simp [ψ, Set.indicator, hxS, hxh]
      have hsub_Ioo : Set.Ioo h 1 ⊆ Set.Ioo (0 : ℝ) 1 := by
        intro x hx
        exact ⟨by linarith [hh.1, hx.1], hx.2⟩
      have hInt_ψg : (∫ x in Set.Ioo (0 : ℝ) 1, ψ x * g x) =
          ∫ x in Set.Ioo h 1, g x := by
        calc
          (∫ x in Set.Ioo (0 : ℝ) 1, ψ x * g x)
              = ∫ x : ℝ, ψ x * g x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)) := rfl
          _ = ∫ x : ℝ, ((Set.Ioo h 1).indicator g) x
                ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)) := integral_congr_ae hcong_ψ
          _ = ∫ x in Set.Ioo (0 : ℝ) 1, ((Set.Ioo h 1).indicator g) x := rfl
          _ = ∫ x in (Set.Ioo (0 : ℝ) 1) ∩ Set.Ioo h 1, g x := by
                rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo]
          _ = ∫ x in Set.Ioo h 1, g x := by
                rw [Set.inter_eq_right.mpr hsub_Ioo]
      have hψ_int_Q : (∫ x, ψ x ∂Q0) = 1 - f α := by
        rw [hQ0_integral ψ hψ_meas hψ_range]
        rw [hInt_ψg, htail_integral h hh, hψ_one]
        have h1h : 1 - h = α := by
          dsimp [h]
          ring
        rw [h1h]
        dsimp [gamma]
        ring
      have hψ_feas : (∫ x, ψ x ∂P0) ≤ α := by
        rw [hψ_int_P]
        have h1h : 1 - h = α := by
          dsimp [h]
          ring
        rw [h1h]
      have hmemA : (1 - ∫ x, ψ x ∂Q0) ∈ A0 α :=
        ⟨ψ, hψ_meas, hψ_range, hψ_feas, rfl⟩
      have hy : (1 - ∫ x, ψ x ∂Q0) = f α := by
        rw [hψ_int_Q]
        ring
      have hle := csInf_le (hBddA0 α) hmemA
      simpa [A0, hy] using hle
    have hlower : ∀ α ∈ Set.Icc (0 : ℝ) 1, f α ≤ tradeOff P0 Q0 α := by
      intro α hα
      refine le_csInf ?_ ?_
      · refine ⟨1, ?_⟩
        refine ⟨fun _ : ℝ => (0 : ℝ), measurable_const, ?_, ?_, ?_⟩
        · intro x
          norm_num
        · simp
          exact hα.1
        · simp
      · rintro y ⟨φ, hφ_meas, hφ_range, hφ_feas, rfl⟩
        let h : ℝ := 1 - α
        have hh : h ∈ Set.Icc (0 : ℝ) 1 := by
          dsimp [h]
          constructor <;> linarith [hα.1, hα.2]
        have hφ_Icc_meas : Measurable (fun x : Set.Icc (0 : ℝ) 1 => φ x.1) :=
          hφ_meas.comp measurable_subtype_coe
        have hφ_Icc_range : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ x ∧ φ x ≤ 1 := by
          intro x hx
          exact hφ_range x
        have hφ_int_P0 : Integrable φ P0 := by
          refine Integrable.of_bound hφ_meas.aestronglyMeasurable 1 ?_
          refine Filter.Eventually.of_forall fun x => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ_range x).1]
          exact (hφ_range x).2
        have hmonoSet : (∫ x in Set.Ioo (0 : ℝ) 1, φ x) ≤
            ∫ x in Set.Icc (0 : ℝ) 1, φ x := by
          refine setIntegral_mono_set ?_ ?_ ?_
          · simpa [P0, IntegrableOn] using hφ_int_P0
          · exact Filter.Eventually.of_forall fun x => (hφ_range x).1
          · exact Filter.Eventually.of_forall fun x hx =>
              ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        have hφ_Ioo_le_α : (∫ x in Set.Ioo (0 : ℝ) 1, φ x) ≤ α := by
          have h1 : (∫ x in Set.Ioo (0 : ℝ) 1, φ x) ≤ ∫ x, φ x ∂P0 := by
            simpa [P0] using hmonoSet
          exact le_trans h1 hφ_feas
        have h1h : 1 - h = α := by
          dsimp [h]
          ring
        have hφ_Ioo_le : (∫ x in Set.Ioo (0 : ℝ) 1, φ x) ≤ 1 - h := by
          rwa [h1h]
        have hthr := monotone_density_threshold_0bb39661
          g hg_meas hg_nonneg hg_mono hg_int gamma hgamma h hh φ
          hφ_Icc_meas hφ_Icc_range hφ_Ioo_le
        have hφQ := hQ0_integral φ hφ_meas hφ_range
        have hQ_le : (∫ x, φ x ∂Q0) ≤ 1 - f α := by
          rw [hφQ]
          have htail := htail_integral h hh
          have hRhs : (∫ x in Set.Ioo h 1, g x) + gamma = 1 - f α := by
            rw [htail, h1h]
            dsimp [gamma]
            ring
          calc
            (∫ x in Set.Ioo (0 : ℝ) 1, φ x * g x) + gamma * φ 1
                ≤ (∫ x in Set.Ioo h 1, g x) + gamma := hthr
            _ = 1 - f α := hRhs
        have hy : f α ≤ 1 - ∫ x, φ x ∂Q0 := by
          linarith
        exact hy
    have htrade : ∀ α ∈ Set.Icc (0 : ℝ) 1, tradeOff P0 Q0 α = f α := by
      intro α hα
      have h1 := hupper α hα
      have h2 := hlower α hα
      linarith
    let e : ℝ ≃ᵐ ULift.{u} ℝ :=
      (MeasurableEquiv.ulift : ULift.{u} ℝ ≃ᵐ ℝ).symm
    let Pu : Measure (ULift.{u} ℝ) := Measure.map e P0
    let Qu : Measure (ULift.{u} ℝ) := Measure.map e Q0
    have hPu : IsProbabilityMeasure Pu :=
      Measure.isProbabilityMeasure_map e.measurable.aemeasurable
    have hQu : IsProbabilityMeasure Qu :=
      Measure.isProbabilityMeasure_map e.measurable.aemeasurable
    let AU : ℝ → Set ℝ := fun α =>
      {y : ℝ | ∃ φ : ULift.{u} ℝ → ℝ, Measurable φ ∧ (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
        (∫ ω, φ ω ∂Pu) ≤ α ∧ y = 1 - ∫ ω, φ ω ∂Qu}
    have hAU_eq : ∀ α, AU α = A0 α := by
      intro α
      ext y
      constructor
      · rintro ⟨φ, hφ, hran, hfeas, hyeq⟩
        let ψ : ℝ → ℝ := fun x => φ (e x)
        have hψ : Measurable ψ := hφ.comp e.measurable
        have hψran : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x => hran (e x)
        have hIntP : (∫ x, ψ x ∂P0) = ∫ z, φ z ∂Pu := by
          exact (MeasureTheory.integral_map (μ := P0) (φ := e)
            e.measurable.aemeasurable (f := φ) hφ.aestronglyMeasurable).symm
        have hIntQ : (∫ x, ψ x ∂Q0) = ∫ z, φ z ∂Qu := by
          exact (MeasureTheory.integral_map (μ := Q0) (φ := e)
            e.measurable.aemeasurable (f := φ) hφ.aestronglyMeasurable).symm
        refine ⟨ψ, hψ, hψran, ?_, ?_⟩
        · rw [hIntP]
          exact hfeas
        · rw [hIntQ]
          exact hyeq
      · rintro ⟨ψ, hψ, hψran, hfeas, hyeq⟩
        let φ : ULift.{u} ℝ → ℝ := fun z => ψ (e.symm z)
        have hφ : Measurable φ := hψ.comp e.symm.measurable
        have hφran : ∀ z, 0 ≤ φ z ∧ φ z ≤ 1 := fun z => hψran (e.symm z)
        have hcomp : (fun x : ℝ => φ (e x)) = ψ := by
          funext x
          simp [φ]
        have hIntP : (∫ z, φ z ∂Pu) = ∫ x, ψ x ∂P0 := by
          have hmap := MeasureTheory.integral_map (μ := P0) (φ := e)
            e.measurable.aemeasurable (f := φ) hφ.aestronglyMeasurable
          simpa [Pu, hcomp] using hmap
        have hIntQ : (∫ z, φ z ∂Qu) = ∫ x, ψ x ∂Q0 := by
          have hmap := MeasureTheory.integral_map (μ := Q0) (φ := e)
            e.measurable.aemeasurable (f := φ) hφ.aestronglyMeasurable
          simpa [Qu, hcomp] using hmap
        refine ⟨φ, hφ, hφran, ?_, ?_⟩
        · rw [hIntP]
          exact hfeas
        · rw [hIntQ]
          exact hyeq
    have htrade_u : ∀ α, tradeOff Pu Qu α = tradeOff P0 Q0 α := by
      intro α
      change sInf (AU α) = sInf (A0 α)
      rw [hAU_eq α]
    refine ⟨ULift.{u} ℝ, inferInstance, Pu, Qu, hPu, hQu, ?_⟩
    intro α hα
    rw [htrade_u α]
    exact (htrade α hα).symm
  /- @proof-region region.root.74fd9e0823e1 end -/

end Statlib.Imported

