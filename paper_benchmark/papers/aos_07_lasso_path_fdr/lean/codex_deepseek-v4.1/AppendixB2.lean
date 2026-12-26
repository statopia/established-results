import AppendixB
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section


/-! ### Probability instances and elementary closure properties -/

instance designMeasure_isProbability (n p : ℕ) : IsProbabilityMeasure (designMeasure n p) := by
  unfold designMeasure
  infer_instance

instance noiseMeasure_isProbability (n : ℕ) (σ : ℝ) : IsProbabilityMeasure (noiseMeasure n σ) := by
  unfold noiseMeasure
  infer_instance

instance priorMeasure_isProbability (p : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (priorMeasure p ν) := by
  unfold priorMeasure
  infer_instance

instance priorNoiseMeasure_isProbability (p n : ℕ) (σ : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure ((priorMeasure p ν).prod (noiseMeasure n σ)) := by
  infer_instance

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

lemma TendstoInProb.congr_measure_eventually {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ μ' : ∀ k, Measure (Ω k)} {f : ∀ k, Ω k → ℝ} {c : ℝ}
    (hμ : ∀ᶠ k in atTop, μ k = μ' k)
    (h : TendstoInProb μ f c) : TendstoInProb μ' f c := by
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards [hμ] with k hk
  rw [hk]

/-! ### Gaussian second moments and laws of large numbers -/

lemma integral_sq_gaussianReal_zero (σ : ℝ) :
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (noiseVar σ)) = σ ^ 2 := by
  have hv := ProbabilityTheory.variance_eq_integral
    (μ := gaussianReal 0 (noiseVar σ)) (X := fun x : ℝ => x) measurable_id.aemeasurable
  have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := noiseVar σ)
  rw [hvar] at hv
  simp only [integral_id_gaussianReal, sub_zero] at hv
  simpa [noiseVar] using hv.symm

lemma integrable_sq_gaussianReal_zero (σ : ℝ) :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 (noiseVar σ)) := by
  exact MeasureTheory.MemLp.integrable_sq
    (ProbabilityTheory.memLp_id_gaussianReal (μ := (0 : ℝ)) (v := noiseVar σ) 2)

lemma wlln_pi_sq {r : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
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

lemma wlln_beta_sq_prior {p : ℕ → ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x : ℝ => x ^ 2) ν)
    (hp : Tendsto p atTop atTop) :
    TendstoInProb (fun k => priorMeasure (p k) ν)
      (fun k (x : Fin (p k) → ℝ) => ‖WithLp.toLp 2 x‖ ^ 2 / (p k : ℝ))
      (∫ x, x ^ 2 ∂ν) := by
  exact TendstoInProb.congr_measure_eventually
    (μ := fun k => Measure.pi (fun _ : Fin (p k) => ν))
    (μ' := fun k => priorMeasure (p k) ν)
    (Eventually.of_forall fun k => rfl) (wlln_pi_sq (r := p) hν2 hp)

lemma wlln_beta_sq_inner {n p : ℕ → ℕ} {σ : ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν]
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
    exact wlln_beta_sq_prior (p := p) (ν := ν) hν2 hp
  let μ : ∀ k, Measure (Fin (p k) → ℝ) := fun k => priorMeasure (p k) ν
  let μ' : ∀ k, Measure (Fin (n k) → ℝ) := fun k => noiseMeasure (n k) σ
  have h := TendstoInProb.lift_fst_prod
    (Ω := fun k => Fin (p k) → ℝ)
    (α := fun k => Fin (p k) → ℝ)
    (β := fun k => Fin (n k) → ℝ)
    (μ := μ) (ν := μ') hprior
  exact h

lemma wlln_beta_sq_raw {n p : ℕ → ℕ} {σ : ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x : ℝ => x ^ 2) ν)
    (hp : Tendsto p atTop atTop) :
    TendstoInProb
      (fun k => (designMeasure (n k) (p k)).prod
        ((priorMeasure (p k) ν).prod (noiseMeasure (n k) σ)))
      (fun k (ω : (Fin (n k) × Fin (p k) → ℝ) × (Fin (p k) → ℝ) × (Fin (n k) → ℝ)) =>
        ‖WithLp.toLp 2 ω.2.1‖ ^ 2 / (p k : ℝ))
      (∫ x, x ^ 2 ∂ν) := by
  have hinner : TendstoInProb
      (fun k => (priorMeasure (p k) ν).prod (noiseMeasure (n k) σ))
      (fun k (q : (Fin (p k) → ℝ) × (Fin (n k) → ℝ)) =>
        ‖WithLp.toLp 2 q.1‖ ^ 2 / (p k : ℝ))
      (∫ x, x ^ 2 ∂ν) :=
    wlln_beta_sq_inner (n := n) (p := p) (σ := σ) (ν := ν) hν2 hp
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

lemma wlln_beta_sq_model {n p : ℕ → ℕ} {σ : ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun x : ℝ => x ^ 2) ν)
    (hp : Tendsto p atTop atTop) :
    TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => ‖betaOf ω‖ ^ 2 / (p k : ℝ))
      (∫ x, x ^ 2 ∂ν) := by
  have houter_raw := wlln_beta_sq_raw (n := n) (p := p) (σ := σ) (ν := ν) hν2 hp
  have hmodel : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => ‖WithLp.toLp 2 ω.2.1‖ ^ 2 / (p k : ℝ))
      (∫ x, x ^ 2 ∂ν) :=
    TendstoInProb.congr_measure_eventually
      (μ := fun k => (designMeasure (n k) (p k)).prod
        ((priorMeasure (p k) ν).prod (noiseMeasure (n k) σ)))
      (μ' := fun k => modelMeasure (n k) (p k) σ ν)
      (Eventually.of_forall fun k => rfl) houter_raw
  exact TendstoInProb.congr (fun k ω => by rfl) rfl hmodel

lemma wlln_noise_avg_sq {r : ℕ → ℕ} (σ : ℝ) (hr : Tendsto r atTop atTop) :
    TendstoInProb (fun k => noiseMeasure (r k) σ)
      (fun k (z : Fin (r k) → ℝ) => ‖WithLp.toLp 2 z‖ ^ 2 / (r k : ℝ))
      (σ ^ 2) := by
  haveI : IsProbabilityMeasure (gaussianReal 0 (noiseVar σ)) := by infer_instance
  have h := wlln_pi_sq (r := r) (μ := gaussianReal 0 (noiseVar σ))
    (integrable_sq_gaussianReal_zero σ) hr
  rw [integral_sq_gaussianReal_zero σ] at h
  exact TendstoInProb.congr_measure_eventually
    (μ := fun k => Measure.pi (fun _ : Fin (r k) => gaussianReal 0 (noiseVar σ)))
    (μ' := fun k => noiseMeasure (r k) σ)
    (Eventually.of_forall fun k => rfl) h

lemma wlln_noise_scaled_sq {n p : ℕ → ℕ} {δ σ : ℝ}
    (hδ : 0 < δ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop) :
    TendstoInProb (fun k => noiseMeasure (n k) σ)
      (fun k (z : Fin (n k) → ℝ) => ‖WithLp.toLp 2 z‖ ^ 2 / (p k : ℝ))
      (δ * σ ^ 2) := by
  have hn_real := tendsto_natCast_atTop_of_ratio hδ hnp hp
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_iff.mp hn_real
  have hnoise := wlln_noise_avg_sq (r := n) σ hn
  have hratio : TendstoInProb (fun k => noiseMeasure (n k) σ)
      (fun k (_ : Fin (n k) → ℝ) => (n k : ℝ) / (p k : ℝ)) δ :=
    TendstoInProb.of_tendsto hnp
  have hmul := hnoise.mul hratio
  have hmul' : TendstoInProb (fun k => noiseMeasure (n k) σ)
      (fun k (z : Fin (n k) → ℝ) =>
        (‖WithLp.toLp 2 z‖ ^ 2 / (n k : ℝ)) * ((n k : ℝ) / (p k : ℝ)))
      (σ ^ 2 * δ) := hmul
  have hmul'' : TendstoInProb (fun k => noiseMeasure (n k) σ)
      (fun k (z : Fin (n k) → ℝ) =>
        (‖WithLp.toLp 2 z‖ ^ 2 / (n k : ℝ)) * ((n k : ℝ) / (p k : ℝ)))
      (δ * σ ^ 2) := by simpa [mul_comm] using hmul'
  refine TendstoInProb.congr_eventually ?_ hmul''
  filter_upwards [hp.eventually (Ioi_mem_atTop 0), hn.eventually (Ioi_mem_atTop 0)] with k hp0 hn0
  intro z
  have hpR : (0 : ℝ) < (p k : ℝ) := by exact_mod_cast hp0
  have hnR : (0 : ℝ) < (n k : ℝ) := by exact_mod_cast hn0
  field_simp [hnR.ne', hpR.ne']

/-! ### Deterministic row-space decomposition and finite-dimensional bounds -/

def nullspace {n p : ℕ} (X : Mat n p) : Submodule ℝ (Vec p) :=
  LinearMap.ker (Matrix.toEuclideanLin X)

lemma matVec_nullspace_eq_zero {n p : ℕ} (X : Mat n p) {v : Vec p}
    (hv : v ∈ nullspace X) : matVec X v = 0 := by
  exact LinearMap.mem_ker.mp hv

lemma l1Norm_sub_le {p : ℕ} (v w : Vec p) :
    l1Norm (v - w) ≤ l1Norm v + l1Norm w := by
  unfold l1Norm
  calc
    ∑ j, |(v - w) j| ≤ ∑ j, (|v j| + |w j|) := by
      apply Finset.sum_le_sum
      intro j _
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le (v j) (-w j)
    _ = ∑ j, |v j| + ∑ j, |w j| := Finset.sum_add_distrib

lemma l1Norm_le_sqrt_mul_norm {p : ℕ} (v : Vec p) :
    l1Norm v ≤ Real.sqrt (p : ℝ) * ‖v‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (s := (Finset.univ : Finset (Fin p)))
    (f := fun j => |v j|) (g := fun _ => (1 : ℝ))
  have hnorm : Real.sqrt (∑ x : Fin p, |v x| ^ 2) = ‖v‖ := by
    simp_rw [sq_abs]
    rw [← norm_sq_eq_sum_sq]
    exact Real.sqrt_sq (norm_nonneg v)
  rw [hnorm] at h
  simpa [l1Norm, sq_abs, mul_comm] using h

lemma l1Norm_projection_orthogonal_le {p : ℕ} (K : Submodule ℝ (Vec p)) (v : Vec p) :
    l1Norm (K.starProjection v) ≤ l1Norm v + l1Norm (Kᗮ.starProjection v) := by
  have hEq : K.starProjection v = v - Kᗮ.starProjection v := by
    have h := K.starProjection_add_starProjection_orthogonal v
    exact eq_sub_of_add_eq h
  rw [hEq]
  exact l1Norm_sub_le v (Kᗮ.starProjection v)

lemma norm_sq_starProjection_add {p : ℕ} (K : Submodule ℝ (Vec p)) (v : Vec p) :
    ‖v‖ ^ 2 = ‖K.starProjection v‖ ^ 2 + ‖Kᗮ.starProjection v‖ ^ 2 :=
  Submodule.norm_sq_eq_add_norm_sq_starProjection v K

set_option maxHeartbeats 1000000 in
lemma kashin_rowspace_decomp {n p : ℕ} (X : Mat n p) (K : Submodule ℝ (Vec p))
    (hK : K ≤ nullspace X) {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2) (hp : 0 < p) (v : Vec p)
    (hKashin : ‖K.starProjection v‖ ^ 2 ≤ c1 * (l1Norm (K.starProjection v)) ^ 2 / (p : ℝ))
    (hRow : ‖Kᗮ.starProjection v‖ ^ 2 ≤ c2 * ‖matVec X (Kᗮ.starProjection v)‖ ^ 2) :
    ‖v‖ ^ 2 ≤ (2 * c1 / (p : ℝ)) * (l1Norm v) ^ 2 +
      (c2 * (1 + 2 * c1)) * ‖matVec X v‖ ^ 2 := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hsplit := norm_sq_starProjection_add K v
  have htri := l1Norm_projection_orthogonal_le K v
  have hnormP2 := l1Norm_le_sqrt_mul_norm (Kᗮ.starProjection v)
  have hsq_ortho : (l1Norm (Kᗮ.starProjection v)) ^ 2 ≤
      (p : ℝ) * ‖Kᗮ.starProjection v‖ ^ 2 := by
    have h0 : 0 ≤ l1Norm (Kᗮ.starProjection v) := l1Norm_nonneg _
    have hpow := pow_le_pow_left₀ h0 hnormP2 2
    simpa [mul_pow, Real.sq_sqrt hpR.le] using hpow
  have hab_sq : (l1Norm v + l1Norm (Kᗮ.starProjection v)) ^ 2 ≤
      2 * (l1Norm v) ^ 2 + 2 * (l1Norm (Kᗮ.starProjection v)) ^ 2 := by
    nlinarith [sq_nonneg (l1Norm v - l1Norm (Kᗮ.starProjection v))]
  have hKp : (l1Norm (K.starProjection v)) ^ 2 ≤
      2 * (l1Norm v) ^ 2 + 2 * (l1Norm (Kᗮ.starProjection v)) ^ 2 := by
    have h0 : 0 ≤ l1Norm (K.starProjection v) := l1Norm_nonneg _
    exact (pow_le_pow_left₀ h0 htri 2).trans hab_sq
  have hmat : matVec X v = matVec X (Kᗮ.starProjection v) := by
    have hsum : K.starProjection v + Kᗮ.starProjection v = v :=
      K.starProjection_add_starProjection_orthogonal v
    calc
      matVec X v = matVec X (K.starProjection v + Kᗮ.starProjection v) := by
        exact congrArg (fun w => matVec X w) hsum.symm
      _ = matVec X (K.starProjection v) + matVec X (Kᗮ.starProjection v) := matVec_add X _ _
      _ = 0 + matVec X (Kᗮ.starProjection v) := by
        congr 1
        exact matVec_nullspace_eq_zero X (hK (K.starProjection_apply_mem v))
      _ = matVec X (Kᗮ.starProjection v) := zero_add _
  have hterm1 : ‖K.starProjection v‖ ^ 2 ≤
      (2 * c1 / (p : ℝ)) * (l1Norm v) ^ 2 + 2 * c1 * ‖Kᗮ.starProjection v‖ ^ 2 := by
    have hm1 : c1 * (l1Norm (K.starProjection v)) ^ 2 / (p : ℝ) ≤
        c1 * (2 * (l1Norm v) ^ 2 + 2 * (l1Norm (Kᗮ.starProjection v)) ^ 2) / (p : ℝ) := by
      gcongr
    have hdivle : (l1Norm (Kᗮ.starProjection v)) ^ 2 / (p : ℝ) ≤ ‖Kᗮ.starProjection v‖ ^ 2 := by
      rw [div_le_iff₀ hpR]
      simpa [mul_comm] using hsq_ortho
    have h2c : 0 ≤ 2 * c1 := by positivity
    have hrowterm : 2 * c1 * ((l1Norm (Kᗮ.starProjection v)) ^ 2 / (p : ℝ)) ≤
        2 * c1 * ‖Kᗮ.starProjection v‖ ^ 2 := mul_le_mul_of_nonneg_left hdivle h2c
    have heq : c1 * (2 * (l1Norm v) ^ 2 + 2 * (l1Norm (Kᗮ.starProjection v)) ^ 2) / (p : ℝ) =
        (2 * c1 / (p : ℝ)) * (l1Norm v) ^ 2 +
          2 * c1 * ((l1Norm (Kᗮ.starProjection v)) ^ 2 / (p : ℝ)) := by
      field_simp [hpR.ne']
    calc
      ‖K.starProjection v‖ ^ 2 ≤ c1 * (l1Norm (K.starProjection v)) ^ 2 / (p : ℝ) := hKashin
      _ ≤ c1 * (2 * (l1Norm v) ^ 2 + 2 * (l1Norm (Kᗮ.starProjection v)) ^ 2) / (p : ℝ) := hm1
      _ = (2 * c1 / (p : ℝ)) * (l1Norm v) ^ 2 +
          2 * c1 * ((l1Norm (Kᗮ.starProjection v)) ^ 2 / (p : ℝ)) := heq
      _ ≤ (2 * c1 / (p : ℝ)) * (l1Norm v) ^ 2 + 2 * c1 * ‖Kᗮ.starProjection v‖ ^ 2 :=
        add_le_add le_rfl hrowterm
  have hterm2 : ‖Kᗮ.starProjection v‖ ^ 2 ≤ c2 * ‖matVec X v‖ ^ 2 := by
    rw [hmat]
    exact hRow
  calc
    ‖v‖ ^ 2 = ‖K.starProjection v‖ ^ 2 + ‖Kᗮ.starProjection v‖ ^ 2 := hsplit
    _ ≤ ((2 * c1 / (p : ℝ)) * (l1Norm v) ^ 2 + 2 * c1 * ‖Kᗮ.starProjection v‖ ^ 2) +
          c2 * ‖matVec X v‖ ^ 2 := add_le_add hterm1 hterm2
    _ ≤ ((2 * c1 / (p : ℝ)) * (l1Norm v) ^ 2 + 2 * c1 * (c2 * ‖matVec X v‖ ^ 2)) +
          c2 * ‖matVec X v‖ ^ 2 := by
      have hscale : 2 * c1 * ‖Kᗮ.starProjection v‖ ^ 2 ≤
          2 * c1 * (c2 * ‖matVec X v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hterm2 (by positivity)
      exact add_le_add (add_le_add le_rfl hscale) le_rfl
    _ = (2 * c1 / (p : ℝ)) * (l1Norm v) ^ 2 +
          (c2 * (1 + 2 * c1)) * ‖matVec X v‖ ^ 2 := by ring

lemma norm_matVec_le_opNorm2_mul {n p : ℕ} (X : Mat n p) (v : Vec p) :
    ‖matVec X v‖ ≤ opNorm2 X * ‖v‖ := by
  exact (Matrix.toEuclideanLin X).toContinuousLinearMap.le_opNorm v

lemma norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  calc
    ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    _ = ‖a‖ ^ 2 + 2 * ‖a‖ * ‖b‖ + ‖b‖ ^ 2 := by ring
    _ ≤ ‖a‖ ^ 2 + (‖a‖ ^ 2 + ‖b‖ ^ 2) + ‖b‖ ^ 2 := by
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    _ = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by ring

end
end LassoFDR
