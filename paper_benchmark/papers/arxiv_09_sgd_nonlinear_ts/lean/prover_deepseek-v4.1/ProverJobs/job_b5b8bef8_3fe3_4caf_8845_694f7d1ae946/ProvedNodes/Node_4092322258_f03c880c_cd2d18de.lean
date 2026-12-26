import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_1388174277_1186b142_a3da0e80
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.ProvedNodes.Node_2327240419_628710c4_5b3d355e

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
theorem sgd_moment_contraction_case_p_ge_two_f03c880c : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    (ν : Measure 𝒳) [IsProbabilityMeasure ν]
    (H : Vec d → 𝒳 → Vec d)
    (hH_meas : Measurable (fun q : Vec d × 𝒳 => H q.1 q.2))
    (hH_int : ∀ θ : Vec d, Integrable (fun x : 𝒳 => H θ x) ν)
    (μ L γ p : ℝ) (hμ_pos : 0 < μ) (hL_pos : 0 < L) (hγ_pos : 0 < γ) (hp : 2 ≤ p)
    (hμ_conv : ∀ θ θ' : Vec d,
      μ * ‖θ - θ'‖ ^ (2 : ℕ) ≤
        inner ℝ (meanGrad ν H θ - meanGrad ν H θ') (θ - θ'))
    (hL_lip : ∀ θ θ' : Vec d,
      eLpNorm (fun x : 𝒳 => H θ x - H θ' x) (ENNReal.ofReal p) ν
        ≤ ENNReal.ofReal (L * ‖θ - θ'‖)),
    ∀ θ θ' : Vec d,
      ∫ x : 𝒳, ‖sgdUpdate H γ x θ - sgdUpdate H γ x θ'‖ ^ p ∂ν
        ≤ rhoPow p μ L γ * ‖θ - θ'‖ ^ p := by
  /- @proof-region region.target-node.session.61c54a752e855cc9 begin -/
  intro d hd 𝒳 _ ν _ H hH_meas hH_int μ L γ p hμ_pos hL_pos hγ_pos hp hμ_conv hL_lip
  intro θ θ'
  let u : Vec d := θ - θ'
  let Z : 𝒳 → Vec d := fun x => H θ x - H θ' x
  have hHθ_meas : Measurable (fun x : 𝒳 => H θ x) :=
    hH_meas.comp (measurable_const.prodMk measurable_id)
  have hHθ'_meas : Measurable (fun x : 𝒳 => H θ' x) :=
    hH_meas.comp (measurable_const.prodMk measurable_id)
  have hZ_meas : Measurable Z := hHθ_meas.sub hHθ'_meas
  have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have h_eLp_lt_top : eLpNorm Z (ENNReal.ofReal p) ν < ⊤ :=
    lt_of_le_of_lt (hL_lip θ θ') ENNReal.ofReal_lt_top
  have h_memLp : MemLp Z (ENNReal.ofReal p) ν :=
    ⟨hZ_meas.aestronglyMeasurable, h_eLp_lt_top⟩
  have h_ofReal_p_ne_zero : ENNReal.ofReal p ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hp_pos)
  have h_ofReal_p_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have h_eLp_eq := h_memLp.eLpNorm_eq_integral_rpow_norm
    h_ofReal_p_ne_zero h_ofReal_p_ne_top
  simp only [ENNReal.toReal_ofReal hp_pos.le] at h_eLp_eq
  have h_root_le : (∫ x : 𝒳, ‖Z x‖ ^ p ∂ν) ^ p⁻¹ ≤ L * ‖u‖ := by
    have hle := hL_lip θ θ'
    rw [h_eLp_eq] at hle
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hL_pos.le (norm_nonneg u))).mp hle
  have h_int_nonneg : 0 ≤ ∫ x : 𝒳, ‖Z x‖ ^ p ∂ν :=
    integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg (Z x)) p)
  have h_pow_le :
      ((∫ x : 𝒳, ‖Z x‖ ^ p ∂ν) ^ p⁻¹) ^ p ≤ (L * ‖u‖) ^ p :=
    Real.rpow_le_rpow (Real.rpow_nonneg h_int_nonneg p⁻¹) h_root_le hp_pos.le
  have h_inv_pow : ((∫ x : 𝒳, ‖Z x‖ ^ p ∂ν) ^ p⁻¹) ^ p =
      ∫ x : 𝒳, ‖Z x‖ ^ p ∂ν := by
    have h := Real.rpow_rpow_inv h_int_nonneg (inv_ne_zero hp_pos.ne')
    simpa using h
  have h_int_le : ∫ x : 𝒳, ‖Z x‖ ^ p ∂ν ≤ (L * ‖u‖) ^ p := by
    rwa [h_inv_pow] at h_pow_le
  have hZ_moment_int : Integrable (fun x : 𝒳 => ‖Z x‖ ^ p) ν := by
    have h := h_memLp.integrable_norm_rpow h_ofReal_p_ne_zero h_ofReal_p_ne_top
    simpa [ENNReal.toReal_ofReal hp_pos.le] using h
  have hZ_moment : Integrable (fun x : 𝒳 => ‖Z x‖ ^ p) ν ∧
      ∫ x : 𝒳, ‖Z x‖ ^ p ∂ν ≤ (L * ‖u‖) ^ p :=
    ⟨hZ_moment_int, h_int_le⟩
  have hR := p_ge_two_remainder_integral_bound_628710c4 hd ν p hp ‖u‖
    (norm_nonneg u) L hL_pos γ hγ_pos Z hZ_meas hZ_moment
  have hR_nonneg : ∀ x : 𝒳,
      0 ≤ (‖u‖ + γ * ‖Z x‖) ^ p - ‖u‖ ^ p - p * ‖u‖ ^ (p - 1) * (γ * ‖Z x‖) :=
    hR.1
  have hR_int : Integrable (fun x : 𝒳 =>
      (‖u‖ + γ * ‖Z x‖) ^ p - ‖u‖ ^ p - p * ‖u‖ ^ (p - 1) * (γ * ‖Z x‖)) ν :=
    hR.2.2.1
  have hR_bound : ∫ x : 𝒳,
      ((‖u‖ + γ * ‖Z x‖) ^ p - ‖u‖ ^ p - p * ‖u‖ ^ (p - 1) * (γ * ‖Z x‖)) ∂ν
      ≤ ‖u‖ ^ p * ((1 + γ * L) ^ p - 1 - p * γ * L) :=
    hR.2.2.2
  by_cases hu : u = 0
  · have hθθ' : θ = θ' := sub_eq_zero.mp hu
    subst θ'
    have hpnot : ¬ p < 2 := by linarith
    simp [sgdUpdate, rhoPow, hpnot, Real.zero_rpow hp_pos.ne']
  · have ha_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hZ_int : Integrable Z ν := (hH_int θ).sub (hH_int θ')
    have hI_int : Integrable (fun x : 𝒳 => inner ℝ u (Z x)) ν := by
      have h := hZ_int.inner_const (𝕜 := ℝ) u
      simpa [real_inner_comm] using h
    have h_intinner_eq :
        ∫ x : 𝒳, inner ℝ u (Z x) ∂ν =
          inner ℝ u (meanGrad ν H θ - meanGrad ν H θ') := by
      rw [integral_inner hZ_int u]
      congr 1
      simp [Z, meanGrad]
      exact integral_sub (hH_int θ) (hH_int θ')
    have hinner_ge : μ * ‖u‖ ^ (2 : ℕ) ≤
        ∫ x : 𝒳, inner ℝ u (Z x) ∂ν := by
      rw [h_intinner_eq, real_inner_comm]
      simpa [u] using hμ_conv θ θ'
    have hpt : ∀ x : 𝒳,
        ‖sgdUpdate H γ x θ - sgdUpdate H γ x θ'‖ ^ p ≤
          ‖u‖ ^ p + p * ‖u‖ ^ (p - 2) *
            (-γ * inner ℝ u (Z x)) +
          ((‖u‖ + γ * ‖Z x‖) ^ p - ‖u‖ ^ p -
            p * ‖u‖ ^ (p - 1) * (γ * ‖Z x‖)) := by
      intro x
      have hupd : sgdUpdate H γ x θ - sgdUpdate H γ x θ' =
          u + (-γ) • Z x := by
        simp only [sgdUpdate, u, Z, smul_sub, neg_smul]
        abel
      have hnorm : ‖(-γ) • Z x‖ = γ * ‖Z x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hγ_pos]
      have hinner : inner ℝ u ((-γ) • Z x) =
          -γ * inner ℝ u (Z x) := by
        rw [real_inner_smul_right]
      have h := norm_rpow_second_order_remainder_vec_1186b142
        hd p hp u ((-γ) • Z x)
      rw [hnorm, hinner] at h
      rw [hupd]
      simpa [mul_assoc] using h
    let G : 𝒳 → ℝ := fun x =>
      ‖sgdUpdate H γ x θ - sgdUpdate H γ x θ'‖ ^ p
    let B : 𝒳 → ℝ := fun x =>
      ‖u‖ ^ p + p * ‖u‖ ^ (p - 2) * (-γ * inner ℝ u (Z x)) +
        ((‖u‖ + γ * ‖Z x‖) ^ p - ‖u‖ ^ p -
          p * ‖u‖ ^ (p - 1) * (γ * ‖Z x‖))
    have hsgdθ_meas : Measurable (fun x : 𝒳 => sgdUpdate H γ x θ) := by
      simpa [sgdUpdate] using measurable_const.sub (hHθ_meas.const_smul γ)
    have hsgdθ'_meas : Measurable (fun x : 𝒳 => sgdUpdate H γ x θ') := by
      simpa [sgdUpdate] using measurable_const.sub (hHθ'_meas.const_smul γ)
    have hG_meas : Measurable G := by
      dsimp [G]
      exact (((hsgdθ_meas.sub hsgdθ'_meas).norm).pow_const p)
    have hconst_int : Integrable (fun _ : 𝒳 => ‖u‖ ^ p) ν :=
      integrable_const (‖u‖ ^ p)
    have hterm_int : Integrable (fun x : 𝒳 =>
        p * ‖u‖ ^ (p - 2) * (-γ * inner ℝ u (Z x))) ν := by
      have h := hI_int.const_mul (p * ‖u‖ ^ (p - 2) * (-γ))
      simpa [mul_assoc] using h
    have hB_int : Integrable B ν := by
      dsimp [B]
      exact (hconst_int.add hterm_int).add hR_int
    have hG_nonneg : ∀ x : 𝒳, 0 ≤ G x := by
      intro x
      dsimp [G]
      exact Real.rpow_nonneg (norm_nonneg _) p
    have hG_int : Integrable G ν :=
      integrable_of_le_of_le hG_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall hG_nonneg)
        (Filter.Eventually.of_forall (by simpa [G, B] using hpt))
        (integrable_const (0 : ℝ)) hB_int
    have h_int_G_le_B : ∫ x : 𝒳, G x ∂ν ≤ ∫ x : 𝒳, B x ∂ν :=
      integral_mono_ae hG_int hB_int
        (Filter.Eventually.of_forall (by simpa [G, B] using hpt))
    have hterm_integral_eq :
        ∫ x : 𝒳, p * ‖u‖ ^ (p - 2) * (-γ * inner ℝ u (Z x)) ∂ν =
          (p * ‖u‖ ^ (p - 2) * (-γ)) *
            ∫ x : 𝒳, inner ℝ u (Z x) ∂ν := by
      rw [integral_const_mul (μ := ν) (p * ‖u‖ ^ (p - 2))
        (fun x : 𝒳 => -γ * inner ℝ u (Z x))]
      rw [integral_const_mul (μ := ν) (-γ)
        (fun x : 𝒳 => inner ℝ u (Z x))]
      ring
    have hB_eq :
        ∫ x : 𝒳, B x ∂ν =
          ‖u‖ ^ p +
            (p * ‖u‖ ^ (p - 2) * (-γ)) *
              ∫ x : 𝒳, inner ℝ u (Z x) ∂ν +
            ∫ x : 𝒳,
              ((‖u‖ + γ * ‖Z x‖) ^ p - ‖u‖ ^ p -
                p * ‖u‖ ^ (p - 1) * (γ * ‖Z x‖)) ∂ν := by
      dsimp [B]
      rw [integral_add (μ := ν)
        (f := fun x : 𝒳 =>
          ‖u‖ ^ p + p * ‖u‖ ^ (p - 2) * (-γ * inner ℝ u (Z x)))
        (g := fun x : 𝒳 =>
          (‖u‖ + γ * ‖Z x‖) ^ p - ‖u‖ ^ p -
            p * ‖u‖ ^ (p - 1) * (γ * ‖Z x‖))
        (hconst_int.add hterm_int) hR_int]
      rw [integral_add (μ := ν)
        (f := fun _ : 𝒳 => ‖u‖ ^ p)
        (g := fun x : 𝒳 =>
          p * ‖u‖ ^ (p - 2) * (-γ * inner ℝ u (Z x)))
        hconst_int hterm_int]
      rw [hterm_integral_eq, integral_const]
      simp
    have hpow_mul : ‖u‖ ^ (p - 2) * ‖u‖ ^ (2 : ℕ) = ‖u‖ ^ p := by
      have h := Real.rpow_add ha_pos (p - 2) (2 : ℝ)
      have h2 : ‖u‖ ^ (2 : ℝ) = ‖u‖ ^ (2 : ℕ) := Real.rpow_natCast ‖u‖ 2
      rw [h2] at h
      have hsum : (p - 2) + 2 = p := by ring
      simpa [hsum] using h.symm
    have hc_nonpos : p * ‖u‖ ^ (p - 2) * (-γ) ≤ 0 := by
      have hA : 0 ≤ ‖u‖ ^ (p - 2) :=
        Real.rpow_nonneg (norm_nonneg u) (p - 2)
      have hneg : -γ ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp_pos.le hA) hneg
    have hinner_term_le :
        (p * ‖u‖ ^ (p - 2) * (-γ)) *
            ∫ x : 𝒳, inner ℝ u (Z x) ∂ν ≤
          (p * ‖u‖ ^ (p - 2) * (-γ)) * (μ * ‖u‖ ^ (2 : ℕ)) :=
      mul_le_mul_of_nonpos_left hinner_ge hc_nonpos
    have hc_mu_eq :
        (p * ‖u‖ ^ (p - 2) * (-γ)) * (μ * ‖u‖ ^ (2 : ℕ)) =
          - (p * γ * μ) * ‖u‖ ^ p := by
      have hrearr :
          (p * ‖u‖ ^ (p - 2) * (-γ)) * (μ * ‖u‖ ^ (2 : ℕ)) =
            -(p * γ * μ) * (‖u‖ ^ (p - 2) * ‖u‖ ^ (2 : ℕ)) := by
        ring
      rw [hrearr, hpow_mul]
    have hB_le_target :
        ∫ x : 𝒳, B x ∂ν ≤
          ‖u‖ ^ p * ((1 + γ * L) ^ p - p * γ * L - p * μ * γ) := by
      calc
        ∫ x : 𝒳, B x ∂ν =
            ‖u‖ ^ p +
              (p * ‖u‖ ^ (p - 2) * (-γ)) *
                ∫ x : 𝒳, inner ℝ u (Z x) ∂ν +
              ∫ x : 𝒳,
                ((‖u‖ + γ * ‖Z x‖) ^ p - ‖u‖ ^ p -
                  p * ‖u‖ ^ (p - 1) * (γ * ‖Z x‖)) ∂ν := hB_eq
        _ ≤ ‖u‖ ^ p +
              (p * ‖u‖ ^ (p - 2) * (-γ)) * (μ * ‖u‖ ^ (2 : ℕ)) +
              ‖u‖ ^ p * ((1 + γ * L) ^ p - 1 - p * γ * L) := by
          exact add_le_add (add_le_add (le_refl (‖u‖ ^ p)) hinner_term_le) hR_bound
        _ = ‖u‖ ^ p * ((1 + γ * L) ^ p - p * γ * L - p * μ * γ) := by
          rw [hc_mu_eq]
          ring
    have hG_le_target :
        ∫ x : 𝒳, G x ∂ν ≤
          ‖u‖ ^ p * ((1 + γ * L) ^ p - p * γ * L - p * μ * γ) :=
      le_trans h_int_G_le_B hB_le_target
    have hpnot : ¬ p < 2 := by linarith
    have hG_le_target' := hG_le_target
    rw [mul_comm (‖u‖ ^ p)
      ((1 + γ * L) ^ p - p * γ * L - p * μ * γ)] at hG_le_target'
    simpa [G, rhoPow, hpnot, u] using hG_le_target'
  /- @proof-region region.target-node.session.61c54a752e855cc9 end -/

end Statlib.Imported

