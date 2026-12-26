import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_2640405611_e1a76690_5a575e56
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_4092322258_f03c880c_cd2d18de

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
theorem sgd_e_lp_norm_contraction_step_5c9dda18 : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    (dataDist : Measure 𝒳) [IsProbabilityMeasure dataDist]
    (H : Vec d → 𝒳 → Vec d)
    (hH_meas : Measurable (fun q : Vec d × 𝒳 => H q.1 q.2))
    (hH_int : ∀ θ : Vec d, Integrable (fun x => H θ x) dataDist)
    (μ : ℝ) (hμ_pos : 0 < μ)
    (hμ_conv : ∀ θ θ' : Vec d,
      μ * ‖θ - θ'‖ ^ (2 : ℕ) ≤
        inner ℝ (meanGrad dataDist H θ - meanGrad dataDist H θ') (θ - θ'))
    (p : ℝ) (hp : 1 < p)
    (Lp : ℝ) (hL_pos : 0 < Lp)
    (hL_lip : ∀ θ θ' : Vec d,
      eLpNorm (fun x => H θ x - H θ' x) (ENNReal.ofReal p) dataDist
        ≤ ENNReal.ofReal (Lp * ‖θ - θ'‖))
    (γ : ℝ) (hγ_pos : 0 < γ)
    (hrho_nonneg : 0 ≤ rhoPow p μ Lp γ),
    ∀ θ θ' : Vec d,
      eLpNorm (fun x => sgdUpdate H γ x θ - sgdUpdate H γ x θ')
        (ENNReal.ofReal p) dataDist
        ≤ ENNReal.ofReal (rhoVal p μ Lp γ * ‖θ - θ'‖) := by
  /- @proof-region region.target-node.session.0e9af0ebba70e076 begin -/
  intro d hd 𝒳 _ dataDist _ H hH_meas hH_int μ hμ_pos hμ_conv p hp Lp hL_pos hL_lip γ hγ_pos hrho_nonneg
  intro θ θ'
  by_cases hθ : θ = θ'
  · subst θ'
    simp [sgdUpdate]
  · let u : Vec d := θ - θ'
    let Z : 𝒳 → Vec d := fun x => H θ x - H θ' x
    let a : ℝ := ‖u‖
    have ha_pos : 0 < a := by
      simp [a, u, norm_pos_iff, sub_ne_zero, hθ]
    have hHθ_meas : Measurable (fun x : 𝒳 => H θ x) := by
      fun_prop
    have hHθ'_meas : Measurable (fun x : 𝒳 => H θ' x) := by
      fun_prop
    have hZ_meas : AEStronglyMeasurable Z dataDist :=
      (hHθ_meas.sub hHθ'_meas).aestronglyMeasurable
    have hZ_int : Integrable Z dataDist :=
      (hH_int θ).sub (hH_int θ')
    have hZ_memLp : MemLp Z (ENNReal.ofReal p) dataDist :=
      ⟨hZ_meas, lt_of_le_of_lt (hL_lip θ θ') ENNReal.ofReal_lt_top⟩
    have hZ_moment : ∫ x, ‖Z x‖ ^ p ∂dataDist ≤ Lp ^ p * a ^ p := by
      let M : ℝ := ∫ x, ‖Z x‖ ^ p ∂dataDist
      have hp_nonneg : 0 ≤ p := le_of_lt (lt_trans zero_lt_one hp)
      have hp_ne_zero : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp)
      have hM_nonneg : 0 ≤ M := by
        refine integral_nonneg ?_
        intro x
        exact Real.rpow_nonneg (norm_nonneg _) p
      have hpE_ne_zero : ENNReal.ofReal p ≠ 0 := by
        have hpos : 0 < ENNReal.ofReal p := ENNReal.ofReal_pos.mpr (lt_trans zero_lt_one hp)
        exact ne_of_gt hpos
      have hZ_lp_eq :
          eLpNorm Z (ENNReal.ofReal p) dataDist =
            ENNReal.ofReal (M ^ (1 / p)) := by
        have htmp := hZ_memLp.eLpNorm_eq_integral_rpow_norm hpE_ne_zero ENNReal.ofReal_ne_top
        have hto : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_nonneg
        simpa [M, hto] using htmp
      have hroot_le : M ^ (1 / p) ≤ Lp * a := by
        have hle : ENNReal.ofReal (M ^ (1 / p)) ≤ ENNReal.ofReal (Lp * a) := by
          rw [← hZ_lp_eq]
          simpa [a] using hL_lip θ θ'
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_of_lt hL_pos) (le_of_lt ha_pos))).mp hle
      have hpow_le : (M ^ (1 / p)) ^ p ≤ (Lp * a) ^ p :=
        Real.rpow_le_rpow (Real.rpow_nonneg hM_nonneg (1 / p)) hroot_le hp_nonneg
      have hleft : (M ^ (1 / p)) ^ p = M := by
        rw [← Real.rpow_mul hM_nonneg]
        have hcancel : (1 / p) * p = 1 := by field_simp [hp_ne_zero]
        rw [hcancel, Real.rpow_one]
      have hright : (Lp * a) ^ p = Lp ^ p * a ^ p :=
        Real.mul_rpow (le_of_lt hL_pos) (le_of_lt ha_pos)
      change M ≤ Lp ^ p * a ^ p
      rw [← hleft, ← hright]
      exact hpow_le
    have hIntZ : ∫ x, Z x ∂dataDist =
        meanGrad dataDist H θ - meanGrad dataDist H θ' := by
      simp [Z, meanGrad, integral_sub (hH_int θ) (hH_int θ')]
    have hinner_eq : ∫ x, inner ℝ (Z x) u ∂dataDist =
        inner ℝ (∫ x, Z x ∂dataDist) u := by
      simpa [real_inner_comm] using (integral_inner (μ := dataDist) (𝕜 := ℝ) hZ_int u)
    have hinner_nonneg : μ * a ^ (2 : ℕ) ≤ ∫ x, inner ℝ (Z x) u ∂dataDist := by
      calc
        μ * a ^ (2 : ℕ) = μ * ‖θ - θ'‖ ^ (2 : ℕ) := by simp [a, u]
        _ ≤ inner ℝ (meanGrad dataDist H θ - meanGrad dataDist H θ') (θ - θ') :=
          hμ_conv θ θ'
        _ = inner ℝ (∫ x, Z x ∂dataDist) u := by rw [hIntZ]
        _ = ∫ x, inner ℝ (Z x) u ∂dataDist := hinner_eq.symm
    have hdiff : (fun x => sgdUpdate H γ x θ - sgdUpdate H γ x θ')
        = fun x => u - γ • Z x := by
      funext x
      dsimp [sgdUpdate, u, Z]
      rw [smul_sub]
      abel
    have hion : ∫ x, ‖sgdUpdate H γ x θ - sgdUpdate H γ x θ'‖ ^ p ∂dataDist
        = ∫ x, ‖u - γ • Z x‖ ^ p ∂dataDist := by
      simp_rw [show ∀ x : 𝒳, sgdUpdate H γ x θ - sgdUpdate H γ x θ' = u - γ • Z x from
        fun x => congrFun hdiff x]
    have hmoment : ∫ x, ‖u - γ • Z x‖ ^ p ∂dataDist ≤ rhoPow p μ Lp γ * a ^ p := by
      by_cases hp2 : 2 ≤ p
      · have hchild :=
          sgd_moment_contraction_case_p_ge_two_f03c880c hd dataDist H hH_meas hH_int
            μ Lp γ p hμ_pos hL_pos hγ_pos hp2 hμ_conv hL_lip θ θ'
        rw [hion] at hchild
        simpa [a, u] using hchild
      · have hplt2 : p < 2 := lt_of_not_ge hp2
        have hchild :=
          sgd_moment_contraction_case_p_lt_two_e1a76690 hd dataDist H hH_meas hH_int
            μ Lp γ p hμ_pos hL_pos hγ_pos hp hplt2 hμ_conv hL_lip θ θ'
        rw [hion] at hchild
        simpa [a, u] using hchild
    rw [hdiff]
    have hp_nonneg : 0 ≤ p := le_of_lt (lt_trans zero_lt_one hp)
    have hp_ne_zero : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp)
    have hpE_ne_zero : ENNReal.ofReal p ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (lt_trans zero_lt_one hp))
    have hW_memLp : MemLp (fun x => u - γ • Z x) (ENNReal.ofReal p) dataDist := by
      have hconst : MemLp (fun _ : 𝒳 => u) (ENNReal.ofReal p) dataDist := memLp_const u
      have hγZ : MemLp (fun x : 𝒳 => γ • Z x) (ENNReal.ofReal p) dataDist :=
        hZ_memLp.const_smul γ
      simpa using hconst.sub hγZ
    have hW_eLp_eq :
        eLpNorm (fun x => u - γ • Z x) (ENNReal.ofReal p) dataDist =
          ENNReal.ofReal ((∫ x, ‖u - γ • Z x‖ ^ p ∂dataDist) ^ (1 / p)) := by
      have htmp := hW_memLp.eLpNorm_eq_integral_rpow_norm hpE_ne_zero ENNReal.ofReal_ne_top
      have hto : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_nonneg
      simpa [hto] using htmp
    let M : ℝ := ∫ x, ‖u - γ • Z x‖ ^ p ∂dataDist
    have hM_nonneg : 0 ≤ M := by
      refine integral_nonneg ?_
      intro x
      exact Real.rpow_nonneg (norm_nonneg _) p
    have hM_le : M ≤ rhoPow p μ Lp γ * ‖θ - θ'‖ ^ p := by
      change ∫ x, ‖u - γ • Z x‖ ^ p ∂dataDist ≤ rhoPow p μ Lp γ * ‖θ - θ'‖ ^ p
      simpa [a, u] using hmoment
    have hrhoVal_nonneg : 0 ≤ rhoVal p μ Lp γ := by
      unfold rhoVal
      exact Real.rpow_nonneg hrho_nonneg (1 / p)
    have hrhoVal_pow : (rhoVal p μ Lp γ) ^ p = rhoPow p μ Lp γ := by
      unfold rhoVal
      rw [← Real.rpow_mul hrho_nonneg]
      have hcancel : (1 / p) * p = 1 := by field_simp [hp_ne_zero]
      rw [hcancel, Real.rpow_one]
    have hleft : (M ^ (1 / p)) ^ p = M := by
      rw [← Real.rpow_mul hM_nonneg]
      have hcancel : (1 / p) * p = 1 := by field_simp [hp_ne_zero]
      rw [hcancel, Real.rpow_one]
    have hright : (rhoVal p μ Lp γ * ‖θ - θ'‖) ^ p =
        rhoPow p μ Lp γ * ‖θ - θ'‖ ^ p := by
      rw [Real.mul_rpow hrhoVal_nonneg (norm_nonneg _), hrhoVal_pow]
    have hroot : M ^ (1 / p) ≤ rhoVal p μ Lp γ * ‖θ - θ'‖ := by
      refine (Real.rpow_le_rpow_iff (Real.rpow_nonneg hM_nonneg (1 / p))
        (mul_nonneg hrhoVal_nonneg (norm_nonneg _)) (lt_trans zero_lt_one hp)).mp ?_
      rw [hleft, hright]
      exact hM_le
    rw [hW_eLp_eq]
    change ENNReal.ofReal (M ^ (1 / p)) ≤
      ENNReal.ofReal (rhoVal p μ Lp γ * ‖θ - θ'‖)
    exact ENNReal.ofReal_le_ofReal hroot
  /- @proof-region region.target-node.session.0e9af0ebba70e076 end -/

end Statlib.Imported

