import Lean
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.ExternalNodes.Node_6515c10a3b2a6920f75d
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.ExternalNodes.Node_d47f9308135b36cf49e7
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.ExternalNodes.Node_db4d645b77957b8d955d
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.Vocabulary
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.ProvedNodes
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.Base

namespace PaperProofTasks.job_paper_e358b3d817bb450bbb3be7e54a9337d8

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem paper_e358b3d817bb450bbb3be7e54a9337d8
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) :
    (∀ (k : ℕ → ℕ) (μ : ℕ → ℝ),
      (∀ᶠ m in atTop, 1 ≤ k m ∧ k m ≤ m) →
      (∀ m, 0 < μ m) →
      (∀ᶠ m in atTop,
        ((k m : ℝ) ^ 3) / (m : ℝ) ^ 2 ≤ (m : ℝ) ^ (-δ)) →
      (∀ᶠ m in atTop,
        μ m ≤ Real.sqrt (δ * (k m : ℝ)⁻¹ * Real.log (m : ℝ))) →
      ∃ C : ℝ, 0 < C ∧
        ∀ᶠ m in atTop, secondMoment m (k m) (μ m) ≤ ENNReal.ofReal C) ∧
    (∀ (k : ℕ → ℕ) (μ : ℕ → ℝ),
      (∀ᶠ m in atTop, 1 ≤ k m ∧ k m ≤ m) →
      (∀ m, 0 < μ m) →
      (∃ c₀ : ℝ, 0 < c₀ ∧
        ∀ᶠ m in atTop, c₀ ≤ ((k m : ℝ) ^ 3) / (m : ℝ) ^ 2) →
      (∃ C₀ : ℝ, 0 < C₀ ∧
        ∀ᶠ m in atTop, μ m ≤ C₀ * (m : ℝ) / ((k m : ℝ) ^ 2)) →
      ∃ C : ℝ, 0 < C ∧
        ∀ᶠ m in atTop, secondMoment m (k m) (μ m) ≤ ENNReal.ofReal C)
:= by
  /- @proof-region region.root.5f2008e156c4 begin -/
  constructor
  · intro k μ hk hμ hA hμbound
    refine ⟨Real.exp (1 / 2), Real.exp_pos _, ?_⟩
    filter_upwards [hk, hA, hμbound, eventually_ge_atTop 2] with m hkm hAm hμbm hm2
    have hk1 : 1 ≤ k m := hkm.1
    have hkm' : k m ≤ m := hkm.2
    have hkpos_nat : 0 < k m := by omega
    have hmpos_nat : 0 < m := by omega
    have hkpos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hkpos_nat
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos_nat
    have hmgt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
    have hlogpos : 0 < Real.log (m : ℝ) := Real.log_pos hmgt1
    have hθpos : 0 < δ * ((k m : ℝ)⁻¹) * Real.log (m : ℝ) := by positivity
    have hμpos : 0 < μ m := hμ m
    have hsq : (μ m) ^ 2 ≤ δ * ((k m : ℝ)⁻¹) * Real.log (m : ℝ) := by
      have hsqrt_sq := Real.sq_sqrt hθpos.le
      have hsqrt_nonneg : 0 ≤ Real.sqrt (δ * ((k m : ℝ)⁻¹) * Real.log (m : ℝ)) :=
        Real.sqrt_nonneg _
      nlinarith [hμbm, hμpos, hsqrt_sq, hsqrt_nonneg]
    have hkμ : (k m : ℝ) * (μ m) ^ 2 ≤ δ * Real.log (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsq hkpos.le
      have hcancel : (k m : ℝ) * (δ * ((k m : ℝ)⁻¹) * Real.log (m : ℝ)) =
          δ * Real.log (m : ℝ) := by
        field_simp [hkpos.ne']
      rw [hcancel] at hmul
      exact hmul
    have hδlogpos : 0 < δ * Real.log (m : ℝ) := mul_pos hδ0 hlogpos
    have hexp_le_mδ : Real.exp ((k m : ℝ) * (μ m) ^ 2) ≤ (m : ℝ) ^ δ := by
      calc
        Real.exp ((k m : ℝ) * (μ m) ^ 2) ≤ Real.exp (δ * Real.log (m : ℝ)) :=
          Real.exp_le_exp.mpr hkμ
        _ = (m : ℝ) ^ δ := by
          rw [Real.rpow_def_of_pos hmpos]
          congr 1
          ring
    have hmδ_ge1 : 1 ≤ (m : ℝ) ^ δ := by
      have h := Real.add_one_le_exp (δ * Real.log (m : ℝ))
      have heq : (m : ℝ) ^ δ = Real.exp (δ * Real.log (m : ℝ)) := by
        rw [Real.rpow_def_of_pos hmpos]
        congr 1
        ring
      rw [heq]
      linarith
    have hNnonneg : 0 ≤ Real.exp ((k m : ℝ) * (μ m) ^ 2) - 1 := by
      have hkμ_nonneg : 0 ≤ (k m : ℝ) * (μ m) ^ 2 := by positivity
      have h := Real.add_one_le_exp ((k m : ℝ) * (μ m) ^ 2)
      linarith
    have hNle : Real.exp ((k m : ℝ) * (μ m) ^ 2) - 1 ≤ (m : ℝ) ^ δ - 1 := by
      linarith
    have hN'nonneg : 0 ≤ (m : ℝ) ^ δ - 1 := by linarith
    let A : ℝ := (k m : ℝ) ^ 3 / (m : ℝ) ^ 2
    have hA_nonneg : 0 ≤ A := by
      dsimp [A]
      positivity
    have hAm' : A ≤ (m : ℝ) ^ (-δ) := hAm
    have hAN1 : A * (Real.exp ((k m : ℝ) * (μ m) ^ 2) - 1) ≤
        A * ((m : ℝ) ^ δ - 1) := mul_le_mul_of_nonneg_left hNle hA_nonneg
    have hAN2 : A * ((m : ℝ) ^ δ - 1) ≤
        (m : ℝ) ^ (-δ) * ((m : ℝ) ^ δ - 1) :=
      mul_le_mul_of_nonneg_right hAm' hN'nonneg
    have hmnegδ_pos : 0 < (m : ℝ) ^ (-δ) := Real.rpow_pos_of_pos hmpos (-δ)
    have hmulpow : (m : ℝ) ^ (-δ) * (m : ℝ) ^ δ = 1 := by
      have h := Real.rpow_add hmpos (-δ) δ
      rw [neg_add_cancel, Real.rpow_zero] at h
      exact h.symm
    have hhalf : (m : ℝ) ^ (-δ) * ((m : ℝ) ^ δ - 1) = 1 - (m : ℝ) ^ (-δ) := by
      nlinarith [hmulpow]
    have hRle_half_aux : A / 2 * (Real.exp ((k m : ℝ) * (μ m) ^ 2) - 1) ≤ 1 / 2 := by
      have hprod : A * (Real.exp ((k m : ℝ) * (μ m) ^ 2) - 1) ≤
          (m : ℝ) ^ (-δ) * ((m : ℝ) ^ δ - 1) := le_trans hAN1 hAN2
      have hhalfle : 1 - (m : ℝ) ^ (-δ) ≤ 1 := by linarith
      nlinarith [hprod, hhalf, hhalfle]
    have hRle_half : (k m : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2) *
        (Real.exp ((k m : ℝ) * (μ m) ^ 2) - 1) ≤ 1 / 2 := by
      have heq : (k m : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2) *
          (Real.exp ((k m : ℝ) * (μ m) ^ 2) - 1) =
          A / 2 * (Real.exp ((k m : ℝ) * (μ m) ^ 2) - 1) := by
        dsimp [A]
        ring
      rw [heq]
      exact hRle_half_aux
    calc
      secondMoment m (k m) (μ m) ≤
          ENNReal.ofReal (Real.exp ((k m : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2) *
            (Real.exp ((k m : ℝ) * (μ m) ^ 2) - 1))) :=
        second_moment_pointwise_exp_bound_887f2a49 m (k m) (μ m) hm2 hk1 hkm'
      _ ≤ ENNReal.ofReal (Real.exp (1 / 2)) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hRle_half)
  · intro k μ hk hμ hc hC
    rcases hc with ⟨c₀, hc0pos, hc_event⟩
    rcases hC with ⟨C₀, hC0pos, hC_event⟩
    let M : ℝ := C₀ ^ 2 / c₀
    let R₀ : ℝ := C₀ ^ 2 / 2 * Real.exp M
    refine ⟨Real.exp R₀, Real.exp_pos _, ?_⟩
    filter_upwards [hk, hc_event, hC_event, eventually_ge_atTop 2] with m hkm hcm hCm hm2
    have hk1 : 1 ≤ k m := hkm.1
    have hkm' : k m ≤ m := hkm.2
    have hkpos_nat : 0 < k m := by omega
    have hmpos_nat : 0 < m := by omega
    have hkpos : (0 : ℝ) < (k m : ℝ) := by exact_mod_cast hkpos_nat
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos_nat
    let A : ℝ := (k m : ℝ) ^ 3 / (m : ℝ) ^ 2
    have hAge : c₀ ≤ A := hcm
    have hApos : 0 < A := lt_of_lt_of_le hc0pos hAge
    let x : ℝ := C₀ ^ 2 / A
    have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
    have hx_le_M : x ≤ M := by
      dsimp [x, M]
      gcongr
    have hsq : (μ m) ^ 2 ≤ (C₀ * (m : ℝ) / (k m : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (hμ m).le hCm 2
    have hkμ1 : (k m : ℝ) * (μ m) ^ 2 ≤
        (k m : ℝ) * (C₀ * (m : ℝ) / (k m : ℝ) ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hkpos.le
    have hkμ2 : (k m : ℝ) * (C₀ * (m : ℝ) / (k m : ℝ) ^ 2) ^ 2 = x := by
      dsimp [x, A]
      field_simp [hkpos.ne', hmpos.ne'] <;> ring
    have hkμ : (k m : ℝ) * (μ m) ^ 2 ≤ x := by
      rw [hkμ2] at hkμ1
      exact hkμ1
    have hexp_ineq : Real.exp x - 1 ≤ x * Real.exp x := by
      have h1 : 1 - x ≤ Real.exp (-x) := by
        have h := Real.add_one_le_exp (-x)
        linarith
      have h2 : (1 - x) * Real.exp x ≤ 1 := by
        calc
          (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
          _ = 1 := by
            rw [← Real.exp_add]
            simp
      have h3 := Real.exp_pos x
      linarith
    have hNle : Real.exp ((k m : ℝ) * (μ m) ^ 2) - 1 ≤ Real.exp x - 1 := by
      have h := Real.exp_le_exp.mpr hkμ
      linarith
    have hA2_nonneg : 0 ≤ A / 2 := by positivity
    have h1 : A / 2 * (Real.exp ((k m : ℝ) * (μ m) ^ 2) - 1) ≤
        A / 2 * (Real.exp x - 1) :=
      mul_le_mul_of_nonneg_left hNle hA2_nonneg
    have h2 : A / 2 * (Real.exp x - 1) ≤ A / 2 * (x * Real.exp x) :=
      mul_le_mul_of_nonneg_left hexp_ineq hA2_nonneg
    have heq : A / 2 * (x * Real.exp x) = C₀ ^ 2 / 2 * Real.exp x := by
      dsimp [x]
      field_simp [hApos.ne'] <;> ring
    have h3 : C₀ ^ 2 / 2 * Real.exp x ≤ C₀ ^ 2 / 2 * Real.exp M :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx_le_M) (by positivity)
    have hRle_aux : A / 2 * (Real.exp ((k m : ℝ) * (μ m) ^ 2) - 1) ≤ R₀ := by
      calc
        A / 2 * (Real.exp ((k m : ℝ) * (μ m) ^ 2) - 1) ≤
            A / 2 * (Real.exp x - 1) := h1
        _ ≤ A / 2 * (x * Real.exp x) := h2
        _ = C₀ ^ 2 / 2 * Real.exp x := heq
        _ ≤ C₀ ^ 2 / 2 * Real.exp M := h3
        _ = R₀ := by dsimp [R₀]
    have hRle_R0 : (k m : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2) *
        (Real.exp ((k m : ℝ) * (μ m) ^ 2) - 1) ≤ R₀ := by
      have heqR : (k m : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2) *
          (Real.exp ((k m : ℝ) * (μ m) ^ 2) - 1) =
          A / 2 * (Real.exp ((k m : ℝ) * (μ m) ^ 2) - 1) := by
        dsimp [A]
        ring
      rw [heqR]
      exact hRle_aux
    calc
      secondMoment m (k m) (μ m) ≤
          ENNReal.ofReal (Real.exp ((k m : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2) *
            (Real.exp ((k m : ℝ) * (μ m) ^ 2) - 1))) :=
        second_moment_pointwise_exp_bound_887f2a49 m (k m) (μ m) hm2 hk1 hkm'
      _ ≤ ENNReal.ofReal (Real.exp R₀) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hRle_R0)
  /- @proof-region region.root.5f2008e156c4 end -/

end Statlib.Imported

