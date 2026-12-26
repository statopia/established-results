import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_3045915189_353b11ca_928a7a5d
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_996111575_5c9dda18_b5a28315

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
theorem rho_step_range_and_one_step_contraction_119b3b38 : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    (dataDist : Measure 𝒳) [IsProbabilityMeasure dataDist]
    (gradG : Vec d → 𝒳 → Vec d)
    (hH_meas : Measurable (fun q : Vec d × 𝒳 => gradG q.1 q.2))
    (hH_int : ∀ θ : Vec d, Integrable (fun x => gradG θ x) dataDist)
    (μ : ℝ) (hμ_pos : 0 < μ)
    (p : ℝ) (hp : 1 < p)
    (Lp : ℝ) (hL_pos : 0 < Lp)
    (hμ_conv : ∀ θ θ' : Vec d,
      μ * ‖θ - θ'‖ ^ (2 : ℕ) ≤
        inner ℝ (meanGrad dataDist gradG θ - meanGrad dataDist gradG θ') (θ - θ'))
    (hL_lip : ∀ θ θ' : Vec d,
      eLpNorm (fun x => gradG θ x - gradG θ' x) (ENNReal.ofReal p) dataDist
        ≤ ENNReal.ofReal (Lp * ‖θ - θ'‖)),
    ∀ γ : ℝ, 0 < γ → γ < gammaBound p μ Lp →
      0 ≤ rhoPow p μ Lp γ ∧
      rhoPow p μ Lp γ < 1 ∧
      (rhoVal p μ Lp γ) ^ p = rhoPow p μ Lp γ ∧
      0 ≤ rhoVal p μ Lp γ ∧
      rhoVal p μ Lp γ < 1 ∧
      (∀ θ θ' : Vec d,
        eLpNorm (fun x => sgdUpdate gradG γ x θ - sgdUpdate gradG γ x θ')
          (ENNReal.ofReal p) dataDist
          ≤ ENNReal.ofReal (rhoVal p μ Lp γ * ‖θ - θ'‖)) := by
  /- @proof-region region.target-node.session.f3306e1305860497 begin -/
  intro d hd 𝒳 _ dataDist _ gradG hH_meas hH_int μ hμ_pos p hp Lp hL_pos hμ_conv hL_lip
    γ hγ_pos hγ_lt
  have hp_pos : 0 < p := by linarith
  let i0 : Fin d := ⟨0, hd⟩
  let θ0 : Vec d := EuclideanSpace.single i0 (1 : ℝ)
  have hθ0_norm : ‖θ0‖ = 1 := by
    dsimp [θ0]
    rw [EuclideanSpace.norm_single]
    norm_num
  have hμ_le_L : μ ≤ Lp := by
    let Z : 𝒳 → Vec d := fun x => gradG θ0 x - gradG (0 : Vec d) x
    have hmeas_θ0 : Measurable (fun x : 𝒳 => gradG θ0 x) :=
      hH_meas.comp (Measurable.prod (f := fun x : 𝒳 => (θ0, x))
        measurable_const measurable_id)
    have hmeas_0 : Measurable (fun x : 𝒳 => gradG (0 : Vec d) x) :=
      hH_meas.comp (Measurable.prod (f := fun x : 𝒳 => ((0 : Vec d), x))
        measurable_const measurable_id)
    have hmeasZ : AEStronglyMeasurable Z dataDist :=
      (hmeas_θ0.sub hmeas_0).aestronglyMeasurable
    have hIntZ : Integrable Z dataDist := (hH_int θ0).sub (hH_int 0)
    have hLip : eLpNorm Z (ENNReal.ofReal p) dataDist ≤ ENNReal.ofReal Lp := by
      simpa [Z, hθ0_norm] using hL_lip θ0 0
    have hmono : eLpNorm Z (1 : ENNReal) dataDist
        ≤ eLpNorm Z (ENNReal.ofReal p) dataDist := by
      refine MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le ?_ hmeasZ
      simpa using ENNReal.ofReal_le_ofReal (le_of_lt hp)
    have h_eLpNorm_eq :
        eLpNorm Z (1 : ENNReal) dataDist
          = ENNReal.ofReal (∫ x, ‖Z x‖ ∂dataDist) := by
      rw [MeasureTheory.eLpNorm_one_eq_lintegral_enorm]
      exact (MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm hIntZ).symm
    have h_int_le_L : ∫ x, ‖Z x‖ ∂dataDist ≤ Lp := by
      have hmid : ENNReal.ofReal (∫ x, ‖Z x‖ ∂dataDist)
          ≤ ENNReal.ofReal Lp := by
        rw [← h_eLpNorm_eq]
        exact le_trans hmono hLip
      exact (ENNReal.ofReal_le_ofReal_iff hL_pos.le).mp hmid
    have hconv := hμ_conv θ0 (0 : Vec d)
    have hconv_simp :
        μ ≤ inner ℝ
          (meanGrad dataDist gradG θ0 - meanGrad dataDist gradG 0) θ0 := by
      simpa [hθ0_norm] using hconv
    have hinner_le :
        inner ℝ (meanGrad dataDist gradG θ0 - meanGrad dataDist gradG 0) θ0
          ≤ ‖meanGrad dataDist gradG θ0 - meanGrad dataDist gradG 0‖ := by
      have h := real_inner_le_norm
        (meanGrad dataDist gradG θ0 - meanGrad dataDist gradG 0) θ0
      simpa [hθ0_norm] using h
    have hmean_sub :
        meanGrad dataDist gradG θ0 - meanGrad dataDist gradG 0
          = ∫ x, Z x ∂dataDist := by
      rw [meanGrad, meanGrad, ← MeasureTheory.integral_sub (hH_int θ0) (hH_int 0)]
    have hnorm_mean_le :
        ‖meanGrad dataDist gradG θ0 - meanGrad dataDist gradG 0‖
          ≤ ∫ x, ‖Z x‖ ∂dataDist := by
      rw [hmean_sub]
      exact MeasureTheory.norm_integral_le_integral_norm Z
    exact le_trans (le_trans hconv_simp hinner_le) (le_trans hnorm_mean_le h_int_le_L)
  have hpow_range :=
    rho_pow_range_from_step_size_353b11ca μ Lp p γ hμ_pos hL_pos hp hμ_le_L hγ_pos hγ_lt
  have hpow_nonneg : 0 ≤ rhoPow p μ Lp γ := hpow_range.1
  have hpow_lt : rhoPow p μ Lp γ < 1 := hpow_range.2
  have hval_nonneg : 0 ≤ rhoVal p μ Lp γ := by
    rw [rhoVal]
    exact Real.rpow_nonneg hpow_nonneg _
  have hval_pow : (rhoVal p μ Lp γ) ^ p = rhoPow p μ Lp γ := by
    rw [rhoVal, ← Real.rpow_mul hpow_nonneg]
    have hpmul : (1 / p) * p = 1 := by
      field_simp [show p ≠ 0 by positivity]
    rw [hpmul, Real.rpow_one]
  have hval_lt : rhoVal p μ Lp γ < 1 := by
    rw [rhoVal]
    exact Real.rpow_lt_one hpow_nonneg hpow_lt (by positivity)
  refine ⟨hpow_nonneg, hpow_lt, hval_pow, hval_nonneg, hval_lt, ?_⟩
  · intro θ θ'
    exact sgd_e_lp_norm_contraction_step_5c9dda18 hd dataDist gradG hH_meas hH_int
      μ hμ_pos hμ_conv p hp Lp hL_pos hL_lip γ hγ_pos hpow_nonneg θ θ'
  /- @proof-region region.target-node.session.f3306e1305860497 end -/

end Statlib.Imported

