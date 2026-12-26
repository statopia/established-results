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
theorem rho_pow_range_ge_two_29758ec4 : ∀ (μ Lp p γ : ℝ)
    (hμ : 0 < μ) (hLp : 0 < Lp) (hp : 2 ≤ p) (hμL : μ ≤ Lp)
    (hγ : 0 < γ) (hγb : γ < gammaBound p μ Lp),
    0 ≤ rhoPow p μ Lp γ ∧ rhoPow p μ Lp γ < 1 := by
  /- @proof-region region.target-node.session.5123a1ada13e97e4 begin -/
  intro μ Lp p γ hμ hLp hp hμL hγ hγb
  have hp1 : 1 < p := by linarith
  have hp2 : ¬ p < 2 := by linarith
  have hgb : γ < sInf {t : ℝ | 0 < t ∧
      (1 + t * Lp) ^ p = 1 + p * t * Lp + p * μ * t} := by
    simpa only [gammaBound, if_pos hp1, if_neg hp2] using hγb
  have hrho : rhoPow p μ Lp γ =
      (1 + γ * Lp) ^ p - p * γ * Lp - p * μ * γ := by
    simp only [rhoPow, if_neg hp2]
  constructor
  · rw [hrho]
    have hlow : p * γ * Lp + p * μ * γ ≤ (1 + γ * Lp) ^ p := by
      have hp_ge1 : 1 ≤ p := by linarith
      have hqpos : 0 < p - 1 := by linarith
      have hq1 : 1 ≤ p - 1 := by linarith
      have hqne : p - 1 ≠ 0 := ne_of_gt hqpos
      have hinv_pos : 0 < (p - 1)⁻¹ := inv_pos.mpr hqpos
      have hinv_nonneg : 0 ≤ (p - 1)⁻¹ := le_of_lt hinv_pos
      let z : ℝ := (2 : ℝ) ^ (p - 1)⁻¹
      have hzpos : 0 < z := by
        dsimp [z]
        exact Real.rpow_pos_of_pos (by norm_num) _
      have hzpow : z ^ (p - 1) = 2 := by
        dsimp [z]
        exact Real.rpow_inv_rpow (x := (2 : ℝ)) (y := p - 1) (by norm_num) hqne
      have hzp : z ^ p = 2 * z := by
        have hp' : p = (p - 1) + 1 := by ring
        rw [hp', Real.rpow_add hzpos, hzpow, Real.rpow_one]
      have hbern : 2 ≤ (1 + (p - 1)⁻¹) ^ (p - 1) := by
        have h := one_add_mul_self_le_rpow_one_add
          (s := (p - 1)⁻¹) (p := p - 1) (by linarith) hq1
        rw [mul_inv_cancel₀ hqne] at h
        norm_num at h
        exact h
      have hz_le : z ≤ 1 + (p - 1)⁻¹ := by
        dsimp [z]
        have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2)
          hbern (le_of_lt hinv_pos)
        have ha_pos : 0 < 1 + (p - 1)⁻¹ := by positivity
        have hright : ((1 + (p - 1)⁻¹) ^ (p - 1)) ^ (p - 1)⁻¹ =
            1 + (p - 1)⁻¹ := by
          rw [← Real.rpow_mul (le_of_lt ha_pos)]
          rw [mul_inv_cancel₀ hqne, Real.rpow_one]
        rw [hright] at h
        exact h
      let x : ℝ := γ * Lp
      have hxpos : 0 < x := by
        dsimp [x]
        exact mul_pos hγ hLp
      have hx_nonneg : 0 ≤ x := le_of_lt hxpos
      let s : ℝ := (1 + x) / z - 1
      have hs : -1 ≤ s := by
        dsimp [s]
        have hdiv_nonneg : 0 ≤ (1 + x) / z :=
          div_nonneg (by linarith) (le_of_lt hzpos)
        linarith
      have hb := one_add_mul_self_le_rpow_one_add
        (s := s) (p := p) hs hp_ge1
      have h1s : 1 + s = (1 + x) / z := by
        dsimp [s]
        ring
      rw [h1s, Real.div_rpow (by linarith : (0 : ℝ) ≤ 1 + x)
        (le_of_lt hzpos) p] at hb
      have hzppos : 0 < z ^ p := Real.rpow_pos_of_pos hzpos p
      have hmulineq : z ^ p * (1 + p * s) ≤ (1 + x) ^ p := by
        have h := mul_le_mul_of_nonneg_left hb (le_of_lt hzppos)
        have hright : z ^ p * ((1 + x) ^ p / z ^ p) = (1 + x) ^ p := by
          field_simp [ne_of_gt hzppos]
        rw [hright] at h
        exact h
      have hcalc : z ^ p * (1 + p * s) =
          2 * p + 2 * p * x - 2 * (p - 1) * z := by
        dsimp [s]
        rw [hzp]
        field_simp [ne_of_gt hzpos]
        ring
      have hzle2 : (p - 1) * z ≤ p := by
        calc
          (p - 1) * z ≤ (p - 1) * (1 + (p - 1)⁻¹) :=
            mul_le_mul_of_nonneg_left hz_le (le_of_lt hqpos)
          _ = p := by
            rw [mul_add, mul_one, mul_inv_cancel₀ hqne]
            ring
      have htarget : 2 * p * x ≤ z ^ p * (1 + p * s) := by
        rw [hcalc]
        nlinarith [hzle2]
      have hmain : 2 * p * x ≤ (1 + x) ^ p := le_trans htarget hmulineq
      have hμγ : μ * γ ≤ Lp * γ :=
        mul_le_mul_of_nonneg_right hμL (le_of_lt hγ)
      have hpμγ : p * μ * γ ≤ p * Lp * γ := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left hμγ (by linarith : 0 ≤ p)
      calc
        p * γ * Lp + p * μ * γ
            ≤ p * γ * Lp + p * Lp * γ := by nlinarith [hpμγ]
        _ = 2 * p * x := by dsimp [x]; ring
        _ ≤ (1 + x) ^ p := hmain
        _ = (1 + γ * Lp) ^ p := by dsimp [x]
    linarith
  · rw [hrho]
    have hup : (1 + γ * Lp) ^ p - p * γ * Lp - p * μ * γ < 1 := by
      let f : ℝ → ℝ := fun t =>
        (1 + t * Lp) ^ p - 1 - (p * Lp) * t - (p * μ) * t
      have hlin : HasDerivAt (fun t : ℝ => 1 + t * Lp) Lp 0 := by
        simpa only [Pi.add_apply, id_eq, zero_add, one_mul] using
          (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
            ((hasDerivAt_id (0 : ℝ)).mul_const Lp)
      have hpow : HasDerivAt (fun t : ℝ => (1 + t * Lp) ^ p) (p * Lp) 0 := by
        have h := hlin.rpow_const (p := p)
          (Or.inl (by norm_num : (1 : ℝ) + (0 : ℝ) * Lp ≠ 0))
        simpa [Real.one_rpow, mul_comm, mul_left_comm, mul_assoc] using h
      have hterm2 : HasDerivAt (fun t : ℝ => (p * Lp) * t) (p * Lp) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (p * Lp)
      have hterm3 : HasDerivAt (fun t : ℝ => (p * μ) * t) (p * μ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (p * μ)
      have hfderiv0 : HasDerivAt f (p * Lp - 0 - p * Lp - p * μ) 0 := by
        dsimp [f]
        exact (((hpow.sub (hasDerivAt_const (0 : ℝ) (1 : ℝ))).sub hterm2).sub hterm3)
      have hfderiv : HasDerivAt f (-(p * μ)) 0 := by
        convert hfderiv0 using 1
        ring
      have hfneg : -(p * μ) < 0 := by
        have hpm : 0 < p * μ := mul_pos (by linarith) hμ
        linarith
      have htend := hfderiv.tendsto_slope_zero_right
      have hevneg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          t⁻¹ • (f (0 + t) - f 0) < 0 :=
        htend.eventually ((isOpen_Iio).mem_nhds hfneg)
      have hevpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := by
        simpa [Set.mem_Ioi] using
          (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ)))
      have hevlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < γ :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hγ)
      have hevall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          0 < t ∧ t < γ ∧ t⁻¹ • (f (0 + t) - f 0) < 0 :=
        hevpos.and (hevlt.and hevneg)
      haveI : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
      obtain ⟨δ, hδpos, hδltγ, hδslope⟩ := hevall.exists
      have hδslope' : δ⁻¹ * f δ < 0 := by
        simpa [f, Real.one_rpow] using hδslope
      have hfδ : f δ < 0 := by
        have hmul := mul_neg_of_pos_of_neg hδpos hδslope'
        have hcancel : δ * (δ⁻¹ * f δ) = f δ := by
          field_simp [ne_of_gt hδpos]
        simpa [hcancel] using hmul
      have hlincont : Continuous (fun t : ℝ => 1 + t * Lp) := by
        fun_prop
      have hpowcont : Continuous (fun t : ℝ => (1 + t * Lp) ^ p) :=
        hlincont.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ p))
      have hcont : Continuous f := by
        dsimp [f]
        exact (((hpowcont.sub continuous_const).sub (by fun_prop)).sub (by fun_prop))
      have hfγneg : f γ < 0 := by
        by_contra hnot
        have hfγ : 0 ≤ f γ := le_of_not_gt hnot
        have hδγ : δ ≤ γ := le_of_lt hδltγ
        have hiv := intermediate_value_Icc hδγ
          (hcont.continuousOn (s := Set.Icc δ γ))
        have hzero_mem : (0 : ℝ) ∈ Set.Icc (f δ) (f γ) := ⟨le_of_lt hfδ, hfγ⟩
        obtain ⟨t, htIcc, hft⟩ := hiv hzero_mem
        have htS : t ∈ {t : ℝ | 0 < t ∧
            (1 + t * Lp) ^ p = 1 + p * t * Lp + p * μ * t} := by
          refine ⟨lt_of_lt_of_le hδpos htIcc.1, ?_⟩
          dsimp [f] at hft
          linarith
        have hbdd : BddBelow {t : ℝ | 0 < t ∧
            (1 + t * Lp) ^ p = 1 + p * t * Lp + p * μ * t} := by
          refine ⟨0, ?_⟩
          intro t ht
          exact le_of_lt ht.1
        have hsinf_le : sInf {t : ℝ | 0 < t ∧
            (1 + t * Lp) ^ p = 1 + p * t * Lp + p * μ * t} ≤ t :=
          csInf_le hbdd htS
        linarith [hgb, hsinf_le, htIcc.2]
      dsimp [f] at hfγneg
      nlinarith [hfγneg]
    exact hup
  /- @proof-region region.target-node.session.5123a1ada13e97e4 end -/

end Statlib.Imported

