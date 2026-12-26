import Lean
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Vocabulary
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Base

namespace PaperProofTasks.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem huber_gradient_curvature_from_hessian_bound_09ecc3f0 : ∀ (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (betaStar w : Fin d → ℝ)
    (tau a0 r : ℝ) (htau : 0 < tau) (ha0 : 0 < a0) (hr : 0 < r)
    (hw : ell2Norm w ≤ r)
    (hcurv : ∀ (beta v : Fin d → ℝ),
      ell2Norm (beta - betaStar) ≤ r →
      a0 * Statlib.HighDim.Vocabulary.l2NormSq v ≤
        dotProduct v (fun j : Fin d => ∑ k : Fin d,
          ((n : ℝ)⁻¹ * ∑ i : Fin n, x i j * x i k *
            (if |y i - dotProduct (x i) beta| ≤ tau then (1 : ℝ) else 0)) * v k)), a0 * Statlib.HighDim.Vocabulary.l2NormSq w ≤
      dotProduct (fun j : Fin d =>
        (-(n : ℝ)⁻¹ * ∑ i : Fin n,
            x i j * (if 0 ≤ y i - dotProduct (x i) (betaStar + w) then
                       min (y i - dotProduct (x i) (betaStar + w)) tau
                     else max (y i - dotProduct (x i) (betaStar + w)) (-tau))) -
        (-(n : ℝ)⁻¹ * ∑ i : Fin n,
            x i j * (if 0 ≤ y i - dotProduct (x i) betaStar then
                       min (y i - dotProduct (x i) betaStar) tau
                     else max (y i - dotProduct (x i) betaStar) (-tau)))) w := by
  /- @proof-region region.target-node.session.041324f43d9484e6 begin -/
  intro n d hn hd x y betaStar w tau a0 r htau ha0 hr hw hcurv
  classical
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let clip : ℝ → ℝ := fun s => if 0 ≤ s then min s tau else max s (-tau)
  let q : Fin n → ℝ := fun i => dotProduct (x i) w
  let s0 : Fin n → ℝ := fun i => y i - dotProduct (x i) betaStar
  let beta : ℝ → Fin d → ℝ := fun t => betaStar + t • w
  have hl2_smul (t : ℝ) :
      Statlib.HighDim.Vocabulary.l2NormSq (t • w) =
        t ^ 2 * Statlib.HighDim.Vocabulary.l2NormSq w := by
    simp only [Statlib.HighDim.Vocabulary.l2NormSq, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hnorm (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      ell2Norm (beta t - betaStar) ≤ r := by
    have hdiff : beta t - betaStar = t • w := by
      simp [beta]
    rw [hdiff, ell2Norm, hl2_smul]
    calc
      Real.sqrt (t ^ 2 * Statlib.HighDim.Vocabulary.l2NormSq w)
          = Real.sqrt (t ^ 2) * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq w) := by
              rw [Real.sqrt_mul (sq_nonneg t)]
      _ = t * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq w) := by
              rw [Real.sqrt_sq ht0]
      _ ≤ 1 * Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq w) := by
              exact mul_le_mul_of_nonneg_right ht1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq w) := by rw [one_mul]
      _ ≤ r := hw
  let f : ℝ → ℝ := fun t => (n : ℝ)⁻¹ * ∑ i : Fin n, (q i) ^ 2 *
    (if |s0 i - t * q i| ≤ tau then (1 : ℝ) else 0)
  have hres (t : ℝ) (i : Fin n) :
      y i - dotProduct (x i) (beta t) = s0 i - t * q i := by
    have hdot :
        dotProduct (x i) (betaStar + t • w) =
          dotProduct (x i) betaStar + t * dotProduct (x i) w := by
      simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => by ring)
    simp [beta, s0, q, hdot]
    ring
  have hmat (I : Fin n → ℝ) :
      dotProduct w (fun j : Fin d => ∑ k : Fin d,
          ((n : ℝ)⁻¹ * ∑ i : Fin n, x i j * x i k * I i) * w k)
        = (n : ℝ)⁻¹ * ∑ i : Fin n, (q i) ^ 2 * I i := by
    simp only [dotProduct, q, Finset.mul_sum, Finset.sum_mul]
    let A : Fin d → Fin d → Fin n → ℝ := fun j k i =>
      w j * ((n : ℝ)⁻¹ * (x i j * x i k * I i) * w k)
    change (∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin n, A j k i) =
      ∑ i : Fin n, (n : ℝ)⁻¹ * ((∑ j : Fin d, x i j * w j) ^ 2 * I i)
    have h1 : (∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin n, A j k i) =
        ∑ j : Fin d, ∑ i : Fin n, ∑ k : Fin d, A j k i := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      exact Finset.sum_comm
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have h_inner (j : Fin d) :
        (∑ k : Fin d, A j k i) =
          (w j * (n : ℝ)⁻¹ * x i j * I i) * (∑ k : Fin d, x i k * w k) := by
      calc
        (∑ k : Fin d, A j k i)
            = ∑ k : Fin d,
                ((w j * (n : ℝ)⁻¹ * x i j * I i) * (x i k * w k)) := by
                refine Finset.sum_congr rfl ?_
                intro k hk
                simp [A]
                ring
        _ = (w j * (n : ℝ)⁻¹ * x i j * I i) *
              (∑ k : Fin d, x i k * w k) := by
                rw [← Finset.mul_sum]
    simp_rw [h_inner]
    rw [← Finset.sum_mul]
    have hC : (∑ j : Fin d, w j * (n : ℝ)⁻¹ * x i j * I i) =
        (∑ j : Fin d, x i j * w j) * ((n : ℝ)⁻¹ * I i) := by
      calc
        (∑ j : Fin d, w j * (n : ℝ)⁻¹ * x i j * I i)
            = ∑ j : Fin d, (x i j * w j) * ((n : ℝ)⁻¹ * I i) := by
                refine Finset.sum_congr rfl ?_
                intro j hj
                ring
        _ = (∑ j : Fin d, x i j * w j) * ((n : ℝ)⁻¹ * I i) := by
                rw [← Finset.sum_mul]
    rw [hC]
    ring
  have hcurv_t (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      a0 * Statlib.HighDim.Vocabulary.l2NormSq w ≤ f t := by
    have hc := hcurv (beta t) w (hnorm t ht0 ht1)
    let I : Fin n → ℝ := fun i => if |s0 i - t * q i| ≤ tau then (1 : ℝ) else 0
    have hIi : ∀ i : Fin n,
        (if |y i - dotProduct (x i) (beta t)| ≤ tau then (1 : ℝ) else 0) = I i := by
      intro i
      simp [I, hres t i]
    simp only [hIi] at hc
    rw [hmat I] at hc
    simpa [f, I] using hc
  let A0 : ℝ := a0 * Statlib.HighDim.Vocabulary.l2NormSq w
  have hf_meas : Measurable f := by
    change Measurable (fun t : ℝ => (n : ℝ)⁻¹ * ∑ i : Fin n, (q i) ^ 2 *
      (if |s0 i - t * q i| ≤ tau then (1 : ℝ) else 0))
    have hpred (i : Fin n) :
        MeasurableSet {t : ℝ | |s0 i - t * q i| ≤ tau} := by
      exact measurableSet_le
        ((continuous_const.sub (continuous_id.mul continuous_const)).abs).measurable
        measurable_const
    have hterm (i : Fin n) :
        Measurable (fun t : ℝ => (q i) ^ 2 *
          (if |s0 i - t * q i| ≤ tau then (1 : ℝ) else 0)) := by
      exact measurable_const.mul
        (Measurable.ite (hpred i) measurable_const measurable_const)
    have hsum_meas :
        Measurable (fun t : ℝ => ∑ i : Fin n, (q i) ^ 2 *
          (if |s0 i - t * q i| ≤ tau then (1 : ℝ) else 0)) := by
      exact Finset.measurable_sum Finset.univ (fun i _ => hterm i)
    exact measurable_const.mul hsum_meas
  have hf_bound (t : ℝ) :
      ‖f t‖ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (q i) ^ 2 := by
    have hind_nonneg (i : Fin n) :
        0 ≤ (if |s0 i - t * q i| ≤ tau then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, (q i) ^ 2 *
        (if |s0 i - t * q i| ≤ tau then (1 : ℝ) else 0) := by
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (hind_nonneg i))
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hnR.le), abs_of_nonneg hsum_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hnR.le)
    calc
      (∑ i : Fin n, (q i) ^ 2 *
          (if |s0 i - t * q i| ≤ tau then (1 : ℝ) else 0))
          ≤ ∑ i : Fin n, (q i) ^ 2 * 1 := by
              refine Finset.sum_le_sum ?_
              intro i hi
              exact mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (sq_nonneg _)
      _ = ∑ i : Fin n, (q i) ^ 2 := by simp
  have hf_int : IntervalIntegrable f MeasureTheory.volume 0 1 := by
    apply MeasureTheory.IntegrableOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    have hvol_fin : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) < ⊤ := by simp
    exact MeasureTheory.IntegrableOn.of_bound hvol_fin
      (hf_meas.aestronglyMeasurable)
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (q i) ^ 2)
      (Filter.Eventually.of_forall hf_bound)
  have hray (c : ℝ) :
      (∫ t in (0 : ℝ)..1, (if t ≤ c then (1 : ℝ) else 0)) =
        min (max c 0) 1 := by
    let d : ℝ := min (max c 0) 1
    have hd0 : 0 ≤ d := le_min (le_max_right c 0) zero_le_one
    have hd1 : d ≤ 1 := min_le_right _ _
    change (∫ t in (0 : ℝ)..1, (if t ≤ c then (1 : ℝ) else 0)) = d
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hcongr :
        (∫ t in Set.Ioc (0 : ℝ) 1, (if t ≤ c then (1 : ℝ) else 0)) =
          ∫ t in Set.Ioc (0 : ℝ) 1,
            (Set.Iic d).indicator (1 : ℝ → ℝ) t := by
      refine setIntegral_congr_fun measurableSet_Ioc ?_
      intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have hequiv : t ≤ c ↔ t ≤ d := by
        change t ≤ c ↔ t ≤ min (max c 0) 1
        by_cases hc0 : c ≤ 0
        · rw [max_eq_right hc0, min_eq_left zero_le_one]
          constructor <;> intro h <;> linarith
        · by_cases hc1 : c ≤ 1
          · rw [max_eq_left (le_of_not_ge hc0), min_eq_left hc1]
          · have hc1' : 1 ≤ c := le_of_not_ge hc1
            have hmax : max c 0 = c := max_eq_left (le_of_not_ge hc0)
            rw [hmax, min_eq_right hc1']
            constructor
            · intro _
              exact ht1
            · intro _
              linarith
      by_cases htc : t ≤ c
      · have htd : t ≤ d := hequiv.mp htc
        simp [htc, htd]
      · have htd : ¬ t ≤ d := fun h => htc (hequiv.mpr h)
        simp [htc, htd]
    rw [hcongr]
    change (∫ t : ℝ, (Set.Iic d).indicator (1 : ℝ → ℝ) t
      ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) = d
    rw [MeasureTheory.integral_indicator measurableSet_Iic]
    change (∫ x : ℝ in Set.Iic d, (1 : ℝ)
      ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))) = d
    rw [MeasureTheory.setIntegral_const]
    simp only [smul_eq_mul, mul_one]
    change (((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) (Set.Iic d)).toReal) = d
    rw [MeasureTheory.Measure.restrict_apply measurableSet_Iic]
    have hset : Set.Iic d ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) d := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro ⟨htd, ht0, _⟩
        exact ⟨ht0, htd⟩
      · rintro ⟨ht0, htd⟩
        exact ⟨htd, ht0, htd.trans hd1⟩
    rw [hset]
    change MeasureTheory.volume.real (Set.Ioc (0 : ℝ) d) = d
    rw [Real.volume_real_Ioc_of_le hd0]
    ring
  have hInt_ge : A0 ≤ ∫ t in (0 : ℝ)..1, f t := by
    have hconst : (∫ t in (0 : ℝ)..1, A0) = A0 := by
      rw [intervalIntegral.integral_const]
      simp [A0]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on zero_le_one
      intervalIntegral.intervalIntegrable_const hf_int
      (fun t ht => hcurv_t t ht.1 ht.2)
  have hscale (x q : ℝ) (hq : 0 < q) :
      q * (min (max (x / q) 0) 1) = min (max x 0) q := by
    have hqne : q ≠ 0 := ne_of_gt hq
    by_cases h0 : x / q ≤ 0
    · have hx0 : x ≤ 0 := by
        have := (div_le_iff₀ hq).mp h0
        simpa using this
      rw [max_eq_right h0, min_eq_left zero_le_one, max_eq_right hx0,
        min_eq_left hq.le]
      ring
    · have hxpos : 0 < x / q := lt_of_not_ge h0
      have hx0 : 0 ≤ x := by
        have hpos : 0 < x := by
          have := mul_pos hxpos hq
          have hmul : x / q * q = x := div_mul_cancel₀ x hqne
          rwa [hmul] at this
        exact le_of_lt hpos
      rw [max_eq_left (le_of_lt hxpos)]
      by_cases h1 : x / q ≤ 1
      · have hxq : x ≤ q := by
          have := (div_le_iff₀ hq).mp h1
          simpa using this
        rw [min_eq_left h1, max_eq_left hx0, min_eq_left hxq]
        field_simp [hqne]
      · have hqx : q ≤ x := by
          have hlt : 1 < x / q := lt_of_not_ge h1
          have := mul_lt_mul_of_pos_right hlt hq
          have hmul : x / q * q = x := div_mul_cancel₀ x hqne
          rw [hmul] at this
          simpa using le_of_lt this
        rw [min_eq_right (le_of_not_ge h1), max_eq_left hx0, min_eq_right hqx]
        ring
  have hclip_core (s q : ℝ) (hq : 0 < q) :
      clip s - clip (s - q) =
        min (max (s + tau) 0) q - min (max (s - tau) 0) q := by
    dsimp [clip]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  have hclip_pos (s q : ℝ) (hq : 0 < q) :
      q * (clip s - clip (s - q)) =
        q ^ 2 * (min (max ((s + tau) / q) 0) 1 -
          min (max ((s - tau) / q) 0) 1) := by
    calc
      q * (clip s - clip (s - q))
          = q * (min (max (s + tau) 0) q -
              min (max (s - tau) 0) q) := by rw [hclip_core s q hq]
      _ = q * (q * (min (max ((s + tau) / q) 0) 1) -
            q * (min (max ((s - tau) / q) 0) 1)) := by
              rw [hscale (s + tau) q hq, hscale (s - tau) q hq]
      _ = q ^ 2 * (min (max ((s + tau) / q) 0) 1 -
            min (max ((s - tau) / q) 0) 1) := by ring
  have hstep_int (c : ℝ) :
      IntervalIntegrable (fun t : ℝ => (if t ≤ c then (1 : ℝ) else 0))
        MeasureTheory.volume 0 1 := by
    apply MeasureTheory.IntegrableOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    have hvol_fin : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) < ⊤ := by simp
    have hpred : MeasurableSet {t : ℝ | t ≤ c} :=
      measurableSet_le measurable_id measurable_const
    have hm : Measurable (fun t : ℝ => (if t ≤ c then (1 : ℝ) else 0)) :=
      Measurable.ite hpred measurable_const measurable_const
    exact MeasureTheory.IntegrableOn.of_bound hvol_fin
      hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun t => by split_ifs <;> norm_num))
  have hterm_pos (s q : ℝ) (hq : 0 < q) :
      (∫ t in (0 : ℝ)..1,
        q ^ 2 * (if |s - t * q| ≤ tau then (1 : ℝ) else 0)) =
        q * (clip s - clip (s - q)) := by
    let a : ℝ := (s - tau) / q
    let b : ℝ := (s + tau) / q
    have hab : a ≤ b := by
      dsimp [a, b]
      exact div_le_div_of_nonneg_right (by linarith [htau]) hq.le
    have hcond : ∀ t : ℝ, |s - t * q| ≤ tau ↔ (a ≤ t ∧ t ≤ b) := by
      intro t
      dsimp [a, b]
      rw [abs_le]
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · rw [div_le_iff₀ hq]
          linarith
        · rw [le_div_iff₀ hq]
          linarith
      · rintro ⟨h1, h2⟩
        constructor
        · have := (le_div_iff₀ hq).mp h2
          linarith
        · have := (div_le_iff₀ hq).mp h1
          linarith
    have hclosed :
        (∫ t in (0 : ℝ)..1, q ^ 2 *
          (if |s - t * q| ≤ tau then (1 : ℝ) else 0)) =
        q ^ 2 * (∫ t in (0 : ℝ)..1,
          (if a ≤ t ∧ t ≤ b then (1 : ℝ) else 0)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr ?_
      intro t ht
      simp only [hcond t]
    have hrays :
        (∫ t in (0 : ℝ)..1,
          (if a ≤ t ∧ t ≤ b then (1 : ℝ) else 0)) =
        min (max b 0) 1 - min (max a 0) 1 := by
      have hae1 : ∀ᵐ t : ℝ ∂MeasureTheory.volume,
          t ∈ Set.Ioc (0 : ℝ) 1 →
            (if a ≤ t ∧ t ≤ b then (1 : ℝ) else 0) =
              (if t ≤ b then (1 : ℝ) else 0) - (if t ≤ a then (1 : ℝ) else 0) := by
        rw [MeasureTheory.ae_iff]
        apply measure_mono_null ?_ (by simp : MeasureTheory.volume ({a} : Set ℝ) = 0)
        intro t ht
        by_contra hne
        apply ht
        intro _
        have htb : (if a ≤ t ∧ t ≤ b then (1 : ℝ) else 0) =
            (if t ≤ b then (1 : ℝ) else 0) - (if t ≤ a then (1 : ℝ) else 0) := by
          by_cases hta : t ≤ a
          · have hlt : t < a := lt_of_le_of_ne hta hne
            have hnot : ¬ a ≤ t := not_le.mpr hlt
            have htb' : t ≤ b := le_trans hta hab
            simp [hnot, hta, htb']
          · have hta' : a ≤ t := le_of_lt (lt_of_not_ge hta)
            simp [hta', hta]
        exact htb
      have hae2 : ∀ᵐ t : ℝ ∂MeasureTheory.volume,
          t ∈ Set.Ioc (1 : ℝ) 0 →
            (if a ≤ t ∧ t ≤ b then (1 : ℝ) else 0) =
              (if t ≤ b then (1 : ℝ) else 0) - (if t ≤ a then (1 : ℝ) else 0) := by
        rw [MeasureTheory.ae_iff]
        simp [Set.mem_Ioc]
      have hsub :
          (∫ t in (0 : ℝ)..1,
            ((if t ≤ b then (1 : ℝ) else 0) - (if t ≤ a then (1 : ℝ) else 0))) =
          min (max b 0) 1 - min (max a 0) 1 := by
        rw [intervalIntegral.integral_sub (hstep_int b) (hstep_int a)]
        rw [hray b, hray a]
      rw [intervalIntegral.integral_congr_ae' hae1 hae2]
      exact hsub
    rw [hclosed, hrays]
    rw [← hclip_pos s q hq]
  have hterm_all (s q : ℝ) :
      (∫ t in (0 : ℝ)..1,
        q ^ 2 * (if |s - t * q| ≤ tau then (1 : ℝ) else 0)) =
        q * (clip s - clip (s - q)) := by
    rcases lt_trichotomy q 0 with hneg | hzero | hpos
    · have hqpos : 0 < -q := neg_pos.mpr hneg
      let fpos : ℝ → ℝ := fun u => (-q) ^ 2 *
        (if |(s - q) - u * (-q)| ≤ tau then (1 : ℝ) else 0)
      have hsymm :
          (∫ t in (0 : ℝ)..1,
            q ^ 2 * (if |s - t * q| ≤ tau then (1 : ℝ) else 0)) =
          ∫ u in (0 : ℝ)..1, fpos u := by
        calc
          (∫ t in (0 : ℝ)..1,
              q ^ 2 * (if |s - t * q| ≤ tau then (1 : ℝ) else 0))
              = ∫ t in (0 : ℝ)..1, fpos (1 - t) := by
                refine intervalIntegral.integral_congr ?_
                intro t ht
                dsimp [fpos]
                have harg : s - t * q = (s - q) - (1 - t) * (-q) := by ring
                have hsq : q ^ 2 = (-q) ^ 2 := by ring
                rw [harg, hsq]
          _ = ∫ u in (0 : ℝ)..1, fpos u := by
                simpa using (intervalIntegral.integral_comp_sub_left fpos 1)
      rw [hsymm]
      have hp := hterm_pos (s - q) (-q) hqpos
      have hp' : (∫ u in (0 : ℝ)..1, fpos u) =
          (-q) * (clip (s - q) - clip s) := by
        simpa [fpos, sub_neg_eq_add] using hp
      rw [hp']
      ring
    · subst q
      simp
    · exact hterm_pos s q hpos
  have hterm_int (i : Fin n) :
      IntervalIntegrable (fun t : ℝ => (q i) ^ 2 *
        (if |s0 i - t * q i| ≤ tau then (1 : ℝ) else 0))
        MeasureTheory.volume 0 1 := by
    apply MeasureTheory.IntegrableOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    have hvol_fin : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) < ⊤ := by simp
    have hpred : MeasurableSet {t : ℝ | |s0 i - t * q i| ≤ tau} :=
      measurableSet_le
        ((continuous_const.sub (continuous_id.mul continuous_const)).abs).measurable
        measurable_const
    have hm : Measurable (fun t : ℝ => (q i) ^ 2 *
        (if |s0 i - t * q i| ≤ tau then (1 : ℝ) else 0)) :=
      measurable_const.mul (Measurable.ite hpred measurable_const measurable_const)
    apply MeasureTheory.IntegrableOn.of_bound hvol_fin
      hm.aestronglyMeasurable ((q i) ^ 2)
    refine Filter.Eventually.of_forall ?_
    intro t
    rw [Real.norm_eq_abs]
    by_cases h : |s0 i - t * q i| ≤ tau
    · simp [h, abs_of_nonneg (sq_nonneg (q i))]
    · have hq2 : 0 ≤ (q i) ^ 2 := sq_nonneg _
      simpa [h] using hq2
  have hInt_decomp :
      (∫ t in (0 : ℝ)..1, f t) =
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ∫ t in (0 : ℝ)..1,
            (q i) ^ 2 *
              (if |s0 i - t * q i| ≤ tau then (1 : ℝ) else 0) := by
    dsimp [f]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_finset_sum]
    intro i hi
    exact hterm_int i
  have hInt_eval :
      (∫ t in (0 : ℝ)..1, f t) =
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          q i * (clip (s0 i) - clip (s0 i - q i)) := by
    rw [hInt_decomp]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact hterm_all (s0 i) (q i)
  have hres1 (i : Fin n) :
      y i - dotProduct (x i) (betaStar + w) = s0 i - q i := by
    simpa [beta] using hres 1 i
  have hRHS :
      dotProduct (fun j : Fin d =>
        (-(n : ℝ)⁻¹ * ∑ i : Fin n,
            x i j * (if 0 ≤ y i - dotProduct (x i) (betaStar + w) then
                       min (y i - dotProduct (x i) (betaStar + w)) tau
                     else max (y i - dotProduct (x i) (betaStar + w)) (-tau))) -
        (-(n : ℝ)⁻¹ * ∑ i : Fin n,
            x i j * (if 0 ≤ y i - dotProduct (x i) betaStar then
                       min (y i - dotProduct (x i) betaStar) tau
                     else max (y i - dotProduct (x i) betaStar) (-tau)))) w
        = (n : ℝ)⁻¹ * ∑ i : Fin n,
            q i * (clip (s0 i) - clip (s0 i - q i)) := by
    have hcoord (j : Fin d) :
        (-(n : ℝ)⁻¹ * ∑ i : Fin n,
            x i j * (if 0 ≤ y i - dotProduct (x i) (betaStar + w) then
                       min (y i - dotProduct (x i) (betaStar + w)) tau
                     else max (y i - dotProduct (x i) (betaStar + w)) (-tau))) -
        (-(n : ℝ)⁻¹ * ∑ i : Fin n,
            x i j * (if 0 ≤ y i - dotProduct (x i) betaStar then
                       min (y i - dotProduct (x i) betaStar) tau
                     else max (y i - dotProduct (x i) betaStar) (-tau)))
        = (n : ℝ)⁻¹ * ∑ i : Fin n,
            x i j * (clip (s0 i) - clip (s0 i - q i)) := by
      have hcw : ∀ i : Fin n,
          (if 0 ≤ y i - dotProduct (x i) (betaStar + w) then
              min (y i - dotProduct (x i) (betaStar + w)) tau
            else max (y i - dotProduct (x i) (betaStar + w)) (-tau)) =
            clip (s0 i - q i) := by
        intro i
        rw [hres1 i]
      have hc0 : ∀ i : Fin n,
          (if 0 ≤ y i - dotProduct (x i) betaStar then
              min (y i - dotProduct (x i) betaStar) tau
            else max (y i - dotProduct (x i) betaStar) (-tau)) =
            clip (s0 i) := by
        intro i
        rfl
      simp_rw [hcw, hc0]
      calc
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, x i j * clip (s0 i - q i)) -
            (-(n : ℝ)⁻¹ * ∑ i : Fin n, x i j * clip (s0 i))
            = (n : ℝ)⁻¹ * (∑ i : Fin n, x i j * clip (s0 i) -
                ∑ i : Fin n, x i j * clip (s0 i - q i)) := by ring
        _ = (n : ℝ)⁻¹ * ∑ i : Fin n,
              (x i j * clip (s0 i) - x i j * clip (s0 i - q i)) := by
                rw [Finset.sum_sub_distrib]
        _ = (n : ℝ)⁻¹ * ∑ i : Fin n,
              x i j * (clip (s0 i) - clip (s0 i - q i)) := by
                congr 1
                refine Finset.sum_congr rfl ?_
                intro i hi
                ring
    have hfun :
        (fun j : Fin d =>
          (-(n : ℝ)⁻¹ * ∑ i : Fin n,
              x i j * (if 0 ≤ y i - dotProduct (x i) (betaStar + w) then
                         min (y i - dotProduct (x i) (betaStar + w)) tau
                       else max (y i - dotProduct (x i) (betaStar + w)) (-tau))) -
          (-(n : ℝ)⁻¹ * ∑ i : Fin n,
              x i j * (if 0 ≤ y i - dotProduct (x i) betaStar then
                         min (y i - dotProduct (x i) betaStar) tau
                       else max (y i - dotProduct (x i) betaStar) (-tau)))) =
        (fun j : Fin d => (n : ℝ)⁻¹ * ∑ i : Fin n,
            x i j * (clip (s0 i) - clip (s0 i - q i))) := by
      funext j
      exact hcoord j
    rw [hfun]
    simp only [dotProduct]
    calc
      (∑ j : Fin d, ((n : ℝ)⁻¹ * ∑ i : Fin n,
          x i j * (clip (s0 i) - clip (s0 i - q i))) * w j)
          = (n : ℝ)⁻¹ * ∑ j : Fin d,
              (∑ i : Fin n,
                x i j * (clip (s0 i) - clip (s0 i - q i))) * w j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl ?_
                intro j hj
                ring
      _ = (n : ℝ)⁻¹ * ∑ j : Fin d, ∑ i : Fin n,
              x i j * (clip (s0 i) - clip (s0 i - q i)) * w j := by
                congr 1
                refine Finset.sum_congr rfl ?_
                intro j hj
                rw [Finset.sum_mul]
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin d,
              x i j * (clip (s0 i) - clip (s0 i - q i)) * w j := by
                congr 1
                rw [Finset.sum_comm]
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n,
              q i * (clip (s0 i) - clip (s0 i - q i)) := by
                congr 1
                refine Finset.sum_congr rfl ?_
                intro i hi
                calc
                  (∑ j : Fin d,
                      x i j * (clip (s0 i) - clip (s0 i - q i)) * w j)
                      = ∑ j : Fin d, (x i j * w j) *
                          (clip (s0 i) - clip (s0 i - q i)) := by
                          refine Finset.sum_congr rfl ?_
                          intro j hj
                          ring
                  _ = (∑ j : Fin d, x i j * w j) *
                        (clip (s0 i) - clip (s0 i - q i)) := by
                          rw [← Finset.sum_mul]
                  _ = q i * (clip (s0 i) - clip (s0 i - q i)) := by rfl
  change A0 ≤ dotProduct (fun j : Fin d =>
        (-(n : ℝ)⁻¹ * ∑ i : Fin n,
            x i j * (if 0 ≤ y i - dotProduct (x i) (betaStar + w) then
                       min (y i - dotProduct (x i) (betaStar + w)) tau
                     else max (y i - dotProduct (x i) (betaStar + w)) (-tau))) -
        (-(n : ℝ)⁻¹ * ∑ i : Fin n,
            x i j * (if 0 ≤ y i - dotProduct (x i) betaStar then
                       min (y i - dotProduct (x i) betaStar) tau
                     else max (y i - dotProduct (x i) betaStar) (-tau)))) w
  rw [hRHS, ← hInt_eval]
  exact hInt_ge
  /- @proof-region region.target-node.session.041324f43d9484e6 end -/

end Statlib.Imported

