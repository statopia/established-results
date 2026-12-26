import AppendixB
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal

namespace LassoFDR
noncomputable section

set_option maxHeartbeats 100000

instance designMeasure_isProbability_t (n p : ℕ) : IsProbabilityMeasure (designMeasure n p) := by
  unfold designMeasure
  infer_instance

instance noiseMeasure_isProbability_t (n : ℕ) (σ : ℝ) : IsProbabilityMeasure (noiseMeasure n σ) := by
  unfold noiseMeasure
  infer_instance

instance priorMeasure_isProbability_t (p : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (priorMeasure p ν) := by
  unfold priorMeasure
  infer_instance

instance priorNoiseMeasure_isProbability_t (p n : ℕ) (σ : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure ((priorMeasure p ν).prod (noiseMeasure n σ)) := by
  infer_instance

lemma wlln_pi_sq_t {r : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ2 : Integrable (fun x : ℝ => x ^ 2) μ) (hr : Tendsto r atTop atTop) :
    TendstoInProb (Ω := fun k => Fin (r k) → ℝ)
      (fun k => Measure.pi (fun _ : Fin (r k) => μ))
      (fun k (x : Fin (r k) → ℝ) => ‖WithLp.toLp 2 x‖ ^ 2 / (r k : ℝ))
      (∫ x, x ^ 2 ∂μ) := by
  have hw : TendstoInProb (Ω := fun r => Fin r → ℝ)
      (fun r => Measure.pi (fun _ : Fin r => μ))
      (fun r (x : Fin r → ℝ) => (r : ℝ)⁻¹ * ∑ i : Fin r, x i ^ 2)
      (∫ x, x ^ 2 ∂μ) := by
    simpa using wlln_pi_nonneg (μ := μ) (f := fun x : ℝ => x ^ 2)
      (by fun_prop) (fun x => sq_nonneg x) hμ2
  have hw' := TendstoInProb.comp_atTop (r := r) hr hw
  refine TendstoInProb.congr_eventually ?_ hw'
  filter_upwards [hr.eventually (Ioi_mem_atTop 0)] with k _
  intro x
  rw [norm_sq_eq_sum_sq]
  simp
  rw [div_eq_mul_inv, mul_comm]

lemma TendstoInProb.congr_measure_eventually {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ μ' : ∀ k, Measure (Ω k)} {f : ∀ k, Ω k → ℝ} {c : ℝ}
    (hμ : ∀ᶠ k in atTop, μ k = μ' k)
    (h : TendstoInProb μ f c) : TendstoInProb μ' f c := by
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards [hμ] with k hk
  rw [hk]

lemma TendstoInProb.mul {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {f g : ∀ k, Ω k → ℝ} {a b : ℝ}
    (hf : TendstoInProb μ f a) (hg : TendstoInProb μ g b) :
    TendstoInProb μ (fun k ω => f k ω * g k ω) (a * b) := by
  intro ε hε
  let δf : ℝ := ε / (4 * (|b| + 1))
  let δg : ℝ := min 1 (ε / (4 * (|a| + 1)))
  have hδf : 0 < δf := by dsimp [δf]; positivity
  have hδg : 0 < δg := by
    dsimp [δg]
    exact lt_min zero_lt_one (by positivity)
  have hf' := hf δf hδf
  have hg' := hg δg hδg
  have hlim : Tendsto (fun k => (μ k {ω : Ω k | δf ≤ |f k ω - a|}).toReal +
      (μ k {ω : Ω k | δg ≤ |g k ω - b|}).toReal) atTop (𝓝 0) := by
    simpa using hf'.add hg'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ))) hlim ?_ ?_
  · exact Eventually.of_forall fun k => ENNReal.toReal_nonneg
  · refine Eventually.of_forall fun k => ?_
    have hsub : {ω : Ω k | ε ≤ |f k ω * g k ω - a * b|} ⊆
        {ω : Ω k | δf ≤ |f k ω - a|} ∪ {ω : Ω k | δg ≤ |g k ω - b|} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hnot
      have hfdist : |f k ω - a| < δf := hnot.1
      have hgdist : |g k ω - b| < δg := hnot.2
      have hg1 : |g k ω - b| < 1 := lt_of_lt_of_le hgdist (min_le_left _ _)
      have hg2 : |g k ω - b| < ε / (4 * (|a| + 1)) :=
        lt_of_lt_of_le hgdist (min_le_right _ _)
      have hidentity : f k ω * g k ω - a * b =
          (f k ω - a) * (g k ω - b) + a * (g k ω - b) + b * (f k ω - a) := by ring
      have htri : |(f k ω - a) * (g k ω - b) + a * (g k ω - b) + b * (f k ω - a)| ≤
          |f k ω - a| * |g k ω - b| + |a| * |g k ω - b| + |b| * |f k ω - a| := by
        calc
          |(f k ω - a) * (g k ω - b) + a * (g k ω - b) + b * (f k ω - a)|
              ≤ |(f k ω - a) * (g k ω - b) + a * (g k ω - b)| + |b * (f k ω - a)| := abs_add_le _ _
          _ ≤ |(f k ω - a) * (g k ω - b)| + |a * (g k ω - b)| + |b * (f k ω - a)| := by
                have hxy : |(f k ω - a) * (g k ω - b) + a * (g k ω - b)| ≤
                    |(f k ω - a) * (g k ω - b)| + |a * (g k ω - b)| := abs_add_le _ _
                exact add_le_add_left hxy _
          _ = |f k ω - a| * |g k ω - b| + |a| * |g k ω - b| + |b| * |f k ω - a| := by
                simp [abs_mul]
      have hprod : |f k ω - a| * |g k ω - b| < δf := by
        calc
          |f k ω - a| * |g k ω - b| ≤ |f k ω - a| * 1 :=
            mul_le_mul_of_nonneg_left hg1.le (abs_nonneg _)
          _ = |f k ω - a| := mul_one _
          _ < δf := hfdist
      have ha_term : |a| * |g k ω - b| < ε / 4 := by
        by_cases ha0 : |a| = 0
        · rw [ha0, zero_mul]
          positivity
        · have ha_pos : 0 < |a| := lt_of_le_of_ne (abs_nonneg a) (Ne.symm ha0)
          have h1 := mul_lt_mul_of_pos_left hg2 ha_pos
          have hden : 0 < |a| + 1 := by positivity
          have hlt : |a| / (|a| + 1) < 1 := by
            rw [div_lt_one hden]
            linarith [abs_nonneg a]
          have hpos : 0 < ε / 4 := by positivity
          have h2 := mul_lt_mul_of_pos_right hlt hpos
          have heq : |a| / (|a| + 1) * (ε / 4) = |a| * (ε / (4 * (|a| + 1))) := by
            field_simp [hden.ne']
          rw [heq] at h2
          simpa using lt_trans h1 h2
      have hb_term : |b| * |f k ω - a| ≤ |b| * δf := by
        by_cases hb0 : |b| = 0
        · simp [hb0]
        · have hb_pos : 0 < |b| := lt_of_le_of_ne (abs_nonneg b) (Ne.symm hb0)
          exact (mul_lt_mul_of_pos_left hfdist hb_pos).le
      have hδf_eq : δf = ε / (4 * (|b| + 1)) := rfl
      have hsum1 : (|b| + 1) * δf = ε / 4 := by
        dsimp [δf]
        field_simp [show (|b| + 1) ≠ 0 by positivity]
      have hb_bound : |b| * δf + δf = ε / 4 := by
        calc
          |b| * δf + δf = (|b| + 1) * δf := by ring
          _ = ε / 4 := hsum1
      have htotal : |f k ω - a| * |g k ω - b| + |a| * |g k ω - b| + |b| * |f k ω - a| <
          ε / 2 := by
        have h3 : |f k ω - a| * |g k ω - b| + |b| * |f k ω - a| <
            δf + |b| * δf := add_lt_add_of_lt_of_le hprod hb_term
        have h4 : δf + |b| * δf = ε / 4 := by linarith [hb_bound]
        linarith [ha_term, h3, h4]
      have habs : |f k ω * g k ω - a * b| < ε / 2 := by
        rw [hidentity]
        exact lt_of_le_of_lt htri htotal
      simp only [Set.mem_setOf_eq] at hω
      rw [hidentity] at hω
      linarith
    calc
      (μ k {ω : Ω k | ε ≤ |f k ω * g k ω - a * b|}).toReal
          ≤ (μ k ({ω : Ω k | δf ≤ |f k ω - a|} ∪
              {ω : Ω k | δg ≤ |g k ω - b|})).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ ≤ (μ k {ω : Ω k | δf ≤ |f k ω - a|}).toReal +
            (μ k {ω : Ω k | δg ≤ |g k ω - b|}).toReal :=
            toReal_measure_union_le (μ k)

lemma TendstoInProb.sq {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {f : ∀ k, Ω k → ℝ} {a : ℝ} (h : TendstoInProb μ f a) :
    TendstoInProb μ (fun k ω => (f k ω) ^ 2) (a ^ 2) := by
  simpa [pow_two] using h.mul h

lemma prior_t {p : ℕ → ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x : ℝ => x ^ 2) ν) (hp : Tendsto p atTop atTop) :
    TendstoInProb (fun k => priorMeasure (p k) ν)
      (fun k (x : Fin (p k) → ℝ) => ‖WithLp.toLp 2 x‖ ^ 2 / (p k : ℝ))
      (∫ x, x ^ 2 ∂ν) := by
  exact TendstoInProb.congr_measure_eventually
    (μ := fun k => Measure.pi (fun _ : Fin (p k) => ν))
    (μ' := fun k => priorMeasure (p k) ν)
    (Eventually.of_forall fun k => rfl) (wlln_pi_sq_t (r := p) hν2 hp)

lemma inner_t {n p : ℕ → ℕ} {σ : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x : ℝ => x ^ 2) ν)
    (hp : Tendsto p atTop atTop) :
    TendstoInProb
      (fun k => (priorMeasure (p k) ν).prod (noiseMeasure (n k) σ))
      (fun k (q : (Fin (p k) → ℝ) × (Fin (n k) → ℝ)) =>
        ‖WithLp.toLp 2 q.1‖ ^ 2 / (p k : ℝ))
      (∫ x, x ^ 2 ∂ν) := by
  have hprior : TendstoInProb (Ω := fun k => Fin (p k) → ℝ)
      (fun k => priorMeasure (p k) ν)
      (fun k (x : Fin (p k) → ℝ) => ‖WithLp.toLp 2 x‖ ^ 2 / (p k : ℝ))
      (∫ x, x ^ 2 ∂ν) := by
    exact prior_t (p := p) (ν := ν) hν2 hp
  let μ : ∀ k, Measure (Fin (p k) → ℝ) := fun k => priorMeasure (p k) ν
  let μ' : ∀ k, Measure (Fin (n k) → ℝ) := fun k => noiseMeasure (n k) σ
  have h := TendstoInProb.lift_fst_prod
    (Ω := fun k => Fin (p k) → ℝ)
    (α := fun k => Fin (p k) → ℝ)
    (β := fun k => Fin (n k) → ℝ)
    (μ := μ) (ν := μ') hprior
  exact h

lemma outer_t {n p : ℕ → ℕ} {σ : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x : ℝ => x ^ 2) ν)
    (hp : Tendsto p atTop atTop) :
    TendstoInProb
      (fun k => (designMeasure (n k) (p k)).prod
        ((priorMeasure (p k) ν).prod (noiseMeasure (n k) σ)))
      (fun k (ω : (Fin (n k) × Fin (p k) → ℝ) × (Fin (p k) → ℝ) × (Fin (n k) → ℝ)) =>
        ‖WithLp.toLp 2 ω.2.1‖ ^ 2 / (p k : ℝ))
      (∫ x, x ^ 2 ∂ν) := by
  have hinner := inner_t (n := n) (p := p) (σ := σ) (ν := ν) hν2 hp
  let μ : ∀ k, Measure (Fin (n k) × Fin (p k) → ℝ) := fun k => designMeasure (n k) (p k)
  let μ' : ∀ k, Measure ((Fin (p k) → ℝ) × (Fin (n k) → ℝ)) :=
    fun k => (priorMeasure (p k) ν).prod (noiseMeasure (n k) σ)
  have h := TendstoInProb.lift_snd_prod
    (Ω := fun k => (Fin (p k) → ℝ) × (Fin (n k) → ℝ))
    (α := fun k => Fin (n k) × Fin (p k) → ℝ)
    (μ := μ)
    (ν := fun k => (Fin (p k) → ℝ) × (Fin (n k) → ℝ))
    (μ' := μ') hinner
  exact h

lemma model_t {n p : ℕ → ℕ} {σ : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x : ℝ => x ^ 2) ν)
    (hp : Tendsto p atTop atTop) :
    TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => ‖betaOf ω‖ ^ 2 / (p k : ℝ))
      (∫ x, x ^ 2 ∂ν) := by
  have h := outer_t (n := n) (p := p) (σ := σ) (ν := ν) hν2 hp
  have hmodel : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => ‖WithLp.toLp 2 ω.2.1‖ ^ 2 / (p k : ℝ))
      (∫ x, x ^ 2 ∂ν) :=
    TendstoInProb.congr_measure_eventually
      (μ := fun k => (designMeasure (n k) (p k)).prod
        ((priorMeasure (p k) ν).prod (noiseMeasure (n k) σ)))
      (μ' := fun k => modelMeasure (n k) (p k) σ ν)
      (Eventually.of_forall fun k => rfl) h
  exact TendstoInProb.congr (fun k ω => by rfl) rfl hmodel

end
end LassoFDR
