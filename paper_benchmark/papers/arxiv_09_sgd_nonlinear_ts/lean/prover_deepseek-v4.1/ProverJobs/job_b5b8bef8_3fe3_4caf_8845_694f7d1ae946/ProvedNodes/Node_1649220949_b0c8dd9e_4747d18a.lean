import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem random_input_e_lp_norm_contraction_b0c8dd9e : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {Ω : Type*} [MeasurableSpace Ω]
    (dataDist : Measure 𝒳) [IsProbabilityMeasure dataDist]
    (μΩ : Measure Ω) [IsProbabilityMeasure μΩ]
    (p r γ : ℝ) (hp : 1 < p) (hr : 0 ≤ r)
    (G : Vec d → 𝒳 → Vec d)
    (hG_meas : Measurable (fun q : Vec d × 𝒳 => G q.1 q.2))
    (hcont : ∀ θ θ' : Vec d,
      eLpNorm (fun x : 𝒳 =>
          sgdUpdate G γ x θ - sgdUpdate G γ x θ')
        (ENNReal.ofReal p) dataDist
        ≤ ENNReal.ofReal (r * ‖θ - θ'‖))
    (U V : Ω → Vec d)
    (hU : AEMeasurable U μΩ) (hV : AEMeasurable V μΩ),
    AEMeasurable (fun q : Ω × 𝒳 => sgdUpdate G γ q.2 (U q.1)) (μΩ.prod dataDist) ∧
    AEMeasurable (fun q : Ω × 𝒳 => sgdUpdate G γ q.2 (V q.1)) (μΩ.prod dataDist) ∧
    eLpNorm
      (fun q : Ω × 𝒳 =>
        sgdUpdate G γ q.2 (U q.1) - sgdUpdate G γ q.2 (V q.1))
      (ENNReal.ofReal p) (μΩ.prod dataDist)
      ≤ ENNReal.ofReal r *
          eLpNorm (fun ω => U ω - V ω) (ENNReal.ofReal p) μΩ := by
  /- @proof-region region.target-node.session.cbdcd344fb52a57f begin -/
  intro d hd 𝒳 _ Ω _ dataDist _ μΩ _ p r γ hp hr G hG_meas hcont U V hU hV
  have hH : Measurable (fun q : Vec d × 𝒳 => sgdUpdate G γ q.2 q.1) := by
    unfold sgdUpdate
    exact measurable_fst.sub (hG_meas.const_smul γ)
  let u : Ω → Vec d := AEMeasurable.mk U hU
  have hu_meas : Measurable u := AEMeasurable.measurable_mk hU
  have hU_ae : (fun q : Ω × 𝒳 => U q.1) =ᵐ[μΩ.prod dataDist]
      (fun q => u q.1) :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (AEMeasurable.ae_eq_mk hU)
  have hcompU_meas : Measurable (fun q : Ω × 𝒳 => sgdUpdate G γ q.2 (u q.1)) :=
    hH.comp (Measurable.prod (f := fun q : Ω × 𝒳 => (u q.1, q.2))
      (hu_meas.comp measurable_fst) measurable_snd)
  have hAEmU : AEMeasurable (fun q : Ω × 𝒳 => sgdUpdate G γ q.2 (U q.1))
      (μΩ.prod dataDist) := by
    refine hcompU_meas.aemeasurable.congr ?_
    filter_upwards [hU_ae] with q hq
    rw [hq]
  let v : Ω → Vec d := AEMeasurable.mk V hV
  have hv_meas : Measurable v := AEMeasurable.measurable_mk hV
  have hV_ae : (fun q : Ω × 𝒳 => V q.1) =ᵐ[μΩ.prod dataDist]
      (fun q => v q.1) :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (AEMeasurable.ae_eq_mk hV)
  have hcompV_meas : Measurable (fun q : Ω × 𝒳 => sgdUpdate G γ q.2 (v q.1)) :=
    hH.comp (Measurable.prod (f := fun q : Ω × 𝒳 => (v q.1, q.2))
      (hv_meas.comp measurable_fst) measurable_snd)
  have hAEmV : AEMeasurable (fun q : Ω × 𝒳 => sgdUpdate G γ q.2 (V q.1))
      (μΩ.prod dataDist) := by
    refine hcompV_meas.aemeasurable.congr ?_
    filter_upwards [hV_ae] with q hq
    rw [hq]
  have hp_pos : 0 < p := by linarith
  have hP_ne_zero : ENNReal.ofReal p ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hP_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpow_left : ∀ A : ENNReal, (A ^ (1 / p)) ^ p = A := by
    intro A
    simpa [one_div] using (ENNReal.rpow_inv_rpow (y := p) hp_pos.ne' A)
  have hpow_right : ∀ θ θ' : Vec d,
      (ENNReal.ofReal (r * ‖θ - θ'‖)) ^ p
        = ENNReal.ofReal (r ^ p) * ‖θ - θ'‖ₑ ^ p := by
    intro θ θ'
    have hnorm_nonneg : 0 ≤ ‖θ - θ'‖ := norm_nonneg _
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hr hnorm_nonneg) hp_pos.le]
    rw [Real.mul_rpow hr hnorm_nonneg]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr p)]
    rw [← ENNReal.ofReal_rpow_of_nonneg hnorm_nonneg hp_pos.le]
    rw [ofReal_norm_eq_enorm]
  have hcont_int : ∀ θ θ' : Vec d,
      ∫⁻ x : 𝒳, ‖sgdUpdate G γ x θ - sgdUpdate G γ x θ'‖ₑ ^ p ∂dataDist
        ≤ ENNReal.ofReal (r ^ p) * ‖θ - θ'‖ₑ ^ p := by
    intro θ θ'
    have hle := ENNReal.rpow_le_rpow (hcont θ θ') hp_pos.le
    rw [eLpNorm_eq_lintegral_rpow_enorm hP_ne_zero hP_ne_top] at hle
    rw [ENNReal.toReal_ofReal hp_pos.le] at hle
    rw [hpow_left] at hle
    rw [hpow_right θ θ'] at hle
    exact hle
  have hD_aem : AEMeasurable
      (fun q : Ω × 𝒳 =>
        sgdUpdate G γ q.2 (U q.1) - sgdUpdate G γ q.2 (V q.1))
      (μΩ.prod dataDist) :=
    hAEmU.sub hAEmV
  have hNorm_aem : AEMeasurable
      (fun q : Ω × 𝒳 =>
        ‖sgdUpdate G γ q.2 (U q.1) - sgdUpdate G γ q.2 (V q.1)‖)
      (μΩ.prod dataDist) :=
    measurable_norm.comp_aemeasurable hD_aem
  have hPow_aem : AEMeasurable
      (fun q : Ω × 𝒳 =>
        ‖sgdUpdate G γ q.2 (U q.1) - sgdUpdate G γ q.2 (V q.1)‖ ^ p)
      (μΩ.prod dataDist) :=
    (continuous_id.rpow_const (fun x : ℝ => Or.inr hp_pos.le)).measurable.comp_aemeasurable
      hNorm_aem
  have hOfReal_aem : AEMeasurable
      (fun q : Ω × 𝒳 =>
        ENNReal.ofReal
          (‖sgdUpdate G γ q.2 (U q.1) - sgdUpdate G γ q.2 (V q.1)‖ ^ p))
      (μΩ.prod dataDist) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hPow_aem
  have hEnormPow_aem : AEMeasurable
      (fun q : Ω × 𝒳 =>
        ‖sgdUpdate G γ q.2 (U q.1) - sgdUpdate G γ q.2 (V q.1)‖ₑ ^ p)
      (μΩ.prod dataDist) := by
    refine hOfReal_aem.congr ?_
    filter_upwards with q
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
      ofReal_norm_eq_enorm]
  have hIntBound :
      ∫⁻ q : Ω × 𝒳,
        ‖sgdUpdate G γ q.2 (U q.1) - sgdUpdate G γ q.2 (V q.1)‖ₑ ^ p
          ∂(μΩ.prod dataDist)
        ≤ ENNReal.ofReal (r ^ p) *
          ∫⁻ ω : Ω, ‖U ω - V ω‖ₑ ^ p ∂μΩ := by
    rw [lintegral_prod _ hEnormPow_aem]
    calc
      ∫⁻ ω : Ω,
          (∫⁻ x : 𝒳,
            ‖sgdUpdate G γ x (U ω) - sgdUpdate G γ x (V ω)‖ₑ ^ p
              ∂dataDist) ∂μΩ
          ≤ ∫⁻ ω : Ω,
              ENNReal.ofReal (r ^ p) * ‖U ω - V ω‖ₑ ^ p ∂μΩ := by
            apply lintegral_mono
            intro ω
            exact hcont_int (U ω) (V ω)
      _ = ENNReal.ofReal (r ^ p) *
            ∫⁻ ω : Ω, ‖U ω - V ω‖ₑ ^ p ∂μΩ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hexp_pos : 0 < 1 / p := one_div_pos.mpr hp_pos
  have hexp_nonneg : 0 ≤ 1 / p := hexp_pos.le
  have hzero_rpow_inv : (0 : ENNReal) ^ (1 / p) = 0 :=
    ENNReal.zero_rpow_of_pos hexp_pos
  have htop_rpow_inv : (⊤ : ENNReal) ^ (1 / p) = ⊤ :=
    ENNReal.top_rpow_of_pos hexp_pos
  have hroot_bound :
      (∫⁻ q : Ω × 𝒳,
        ‖sgdUpdate G γ q.2 (U q.1) - sgdUpdate G γ q.2 (V q.1)‖ₑ ^ p
          ∂(μΩ.prod dataDist)) ^ (1 / p)
        ≤ ENNReal.ofReal r *
          (∫⁻ ω : Ω, ‖U ω - V ω‖ₑ ^ p ∂μΩ) ^ (1 / p) := by
    by_cases hr0 : r = 0
    · have hI_le :
          (∫⁻ q : Ω × 𝒳,
            ‖sgdUpdate G γ q.2 (U q.1) - sgdUpdate G γ q.2 (V q.1)‖ₑ ^ p
              ∂(μΩ.prod dataDist)) ≤ 0 := by
        have hzero_exp : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp_pos.ne'
        have h := hIntBound
        rw [hr0, hzero_exp] at h
        simpa using h
      have hI0 :
          (∫⁻ q : Ω × 𝒳,
            ‖sgdUpdate G γ q.2 (U q.1) - sgdUpdate G γ q.2 (V q.1)‖ₑ ^ p
              ∂(μΩ.prod dataDist)) = 0 :=
        le_antisymm hI_le (zero_le _)
      rw [hI0, hr0, hzero_rpow_inv]
      simp
    · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      by_cases hA :
          (∫⁻ ω : Ω, ‖U ω - V ω‖ₑ ^ p ∂μΩ) = ⊤
      · have hmul_top : ENNReal.ofReal r * ⊤ = ⊤ :=
          ENNReal.mul_eq_top.mpr
            (Or.inl ⟨(ENNReal.ofReal_pos.mpr hrpos).ne', rfl⟩)
        rw [hA, htop_rpow_inv, hmul_top]
        exact le_top
      · have hmono := ENNReal.rpow_le_rpow hIntBound hexp_nonneg
        refine le_trans hmono ?_
        have hC_ne_top : ENNReal.ofReal (r ^ p) ≠ ⊤ := ENNReal.ofReal_ne_top
        have hCA_ne_top :
            ENNReal.ofReal (r ^ p) *
              (∫⁻ ω : Ω, ‖U ω - V ω‖ₑ ^ p ∂μΩ) ≠ ⊤ :=
          ENNReal.mul_ne_top hC_ne_top hA
        have hX_ne_top :
            (ENNReal.ofReal (r ^ p) *
              (∫⁻ ω : Ω, ‖U ω - V ω‖ₑ ^ p ∂μΩ)) ^ (1 / p) ≠ ⊤ := by
          intro htop
          rcases ENNReal.rpow_eq_top_iff.mp htop with ⟨_, hneg⟩ | ⟨ht, _⟩
          · linarith
          · exact hCA_ne_top ht
        have hAroot_ne_top :
            (∫⁻ ω : Ω, ‖U ω - V ω‖ₑ ^ p ∂μΩ) ^ (1 / p) ≠ ⊤ := by
          intro htop
          rcases ENNReal.rpow_eq_top_iff.mp htop with ⟨_, hneg⟩ | ⟨ht, _⟩
          · linarith
          · exact hA ht
        have hY_ne_top :
            ENNReal.ofReal r *
              (∫⁻ ω : Ω, ‖U ω - V ω‖ₑ ^ p ∂μΩ) ^ (1 / p) ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAroot_ne_top
        refine le_of_eq ?_
        refine (ENNReal.toReal_eq_toReal_iff' hX_ne_top hY_ne_top).mp ?_
        have hrpow : (r ^ p) ^ (1 / p) = r := by
          rw [← Real.rpow_mul hr]
          have hmul : p * (1 / p) = 1 := by field_simp [hp_pos.ne']
          rw [hmul, Real.rpow_one]
        calc
          ((ENNReal.ofReal (r ^ p) *
              (∫⁻ ω : Ω, ‖U ω - V ω‖ₑ ^ p ∂μΩ)) ^ (1 / p)).toReal
              = (ENNReal.ofReal (r ^ p) *
                  (∫⁻ ω : Ω, ‖U ω - V ω‖ₑ ^ p ∂μΩ)).toReal ^ (1 / p) :=
                (ENNReal.toReal_rpow _ _).symm
          _ = (r ^ p *
                (∫⁻ ω : Ω, ‖U ω - V ω‖ₑ ^ p ∂μΩ).toReal) ^ (1 / p) := by
                rw [ENNReal.toReal_mul,
                  ENNReal.toReal_ofReal (Real.rpow_nonneg hr p)]
          _ = (r ^ p) ^ (1 / p) *
                (∫⁻ ω : Ω, ‖U ω - V ω‖ₑ ^ p ∂μΩ).toReal ^ (1 / p) :=
                Real.mul_rpow (Real.rpow_nonneg hr p) ENNReal.toReal_nonneg
          _ = r *
                (∫⁻ ω : Ω, ‖U ω - V ω‖ₑ ^ p ∂μΩ).toReal ^ (1 / p) := by
                rw [hrpow]
          _ = r *
                ((∫⁻ ω : Ω, ‖U ω - V ω‖ₑ ^ p ∂μΩ) ^ (1 / p)).toReal := by
                rw [ENNReal.toReal_rpow]
          _ = (ENNReal.ofReal r *
                (∫⁻ ω : Ω, ‖U ω - V ω‖ₑ ^ p ∂μΩ) ^ (1 / p)).toReal := by
                rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr]
  refine ⟨hAEmU, hAEmV, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm hP_ne_zero hP_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm hP_ne_zero hP_ne_top,
    ENNReal.toReal_ofReal hp_pos.le]
  exact hroot_bound
  /- @proof-region region.target-node.session.cbdcd344fb52a57f end -/

end Statlib.Imported

