import AMP

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal

namespace LassoFDR
noncomputable section

/-! ### Closure properties of convergence in probability -/

lemma TendstoInProb.of_tendsto {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} {c : ℕ → ℝ} {d : ℝ}
    (hc : Tendsto c atTop (𝓝 d)) :
    TendstoInProb μ (fun k _ => c k) d := by
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hc) ε hε
  have hev : ∀ᶠ k in atTop, |c k - d| < ε := by
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
    simpa [Real.dist_eq] using hN k hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_const_nhds (Eventually.of_forall fun k => ENNReal.toReal_nonneg) ?_
  filter_upwards [hev] with k hk
  have hempty : {ω : Ω k | ε ≤ |c k - d|} = (∅ : Set (Ω k)) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hk
  rw [hempty]
  simp

lemma TendstoInProb.const {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} (c : ℝ) :
    TendstoInProb μ (fun _ _ => c) c := by
  intro ε hε
  have hzero : (fun k => (μ k {ω : Ω k | ε ≤ |(fun _ _ => c) k ω - c|}).toReal) =
      fun _ => (0 : ℝ) := by
    funext k
    have hset : {ω : Ω k | ε ≤ |c - c|} = ∅ := by
      ext ω
      simp
      linarith
    rw [hset]
    simp
  rw [hzero]
  exact tendsto_const_nhds

lemma TendstoInProb.neg {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} {f : ∀ k, Ω k → ℝ} {c : ℝ}
    (h : TendstoInProb μ f c) :
    TendstoInProb μ (fun k ω => -f k ω) (-c) := by
  intro ε hε
  have hEq : (fun k => (μ k {ω : Ω k | ε ≤ |(-f k ω) - (-c)|}).toReal) =
      (fun k => (μ k {ω : Ω k | ε ≤ |f k ω - c|}).toReal) := by
    funext k
    have hset : {ω : Ω k | ε ≤ |(-f k ω) - (-c)|} = {ω : Ω k | ε ≤ |f k ω - c|} := by
      ext ω
      simp only [Set.mem_setOf_eq]
      have : (-f k ω) - (-c) = -(f k ω - c) := by ring
      rw [this, abs_neg]
    rw [hset]
  rw [hEq]
  exact h ε hε

lemma toReal_measure_union_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {A B : Set α} :
    (μ (A ∪ B)).toReal ≤ (μ A).toReal + (μ B).toReal := by
  have hfin : μ A + μ B ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top μ A, measure_ne_top μ B⟩
  have h := ENNReal.toReal_mono hfin (measure_union_le (μ := μ) A B)
  rwa [ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ B)] at h

lemma TendstoInProb.add {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {f g : ∀ k, Ω k → ℝ} {a b : ℝ}
    (hf : TendstoInProb μ f a) (hg : TendstoInProb μ g b) :
    TendstoInProb μ (fun k ω => f k ω + g k ω) (a + b) := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  have hf' := hf (ε / 2) hhalf
  have hg' := hg (ε / 2) hhalf
  have hlim : Tendsto (fun k => (μ k {ω : Ω k | ε / 2 ≤ |f k ω - a|}).toReal +
      (μ k {ω : Ω k | ε / 2 ≤ |g k ω - b|}).toReal) atTop (𝓝 0) := by
    simpa using hf'.add hg'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ))) hlim ?_ ?_
  · exact Eventually.of_forall fun k => ENNReal.toReal_nonneg
  · refine Eventually.of_forall fun k => ?_
    have hsub : {ω : Ω k | ε ≤ |(f k ω + g k ω) - (a + b)|} ⊆
        {ω : Ω k | ε / 2 ≤ |f k ω - a|} ∪ {ω : Ω k | ε / 2 ≤ |g k ω - b|} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hnot
      have htri : |(f k ω - a) + (g k ω - b)| ≤ |f k ω - a| + |g k ω - b| :=
        abs_add_le _ _
      have heq : (f k ω + g k ω) - (a + b) = (f k ω - a) + (g k ω - b) := by ring
      have hω' : ε ≤ |(f k ω - a) + (g k ω - b)| := by
        simpa [heq] using hω
      linarith
    calc
      (μ k {ω : Ω k | ε ≤ |(f k ω + g k ω) - (a + b)|}).toReal
          ≤ (μ k ({ω : Ω k | ε / 2 ≤ |f k ω - a|} ∪
              {ω : Ω k | ε / 2 ≤ |g k ω - b|})).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ ≤ (μ k {ω : Ω k | ε / 2 ≤ |f k ω - a|}).toReal +
            (μ k {ω : Ω k | ε / 2 ≤ |g k ω - b|}).toReal :=
            toReal_measure_union_le (μ k)

lemma TendstoInProb.sub {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {f g : ∀ k, Ω k → ℝ} {a b : ℝ}
    (hf : TendstoInProb μ f a) (hg : TendstoInProb μ g b) :
    TendstoInProb μ (fun k ω => f k ω - g k ω) (a - b) := by
  have h := hf.add (TendstoInProb.neg hg)
  simpa [sub_eq_add_neg] using h

lemma TendstoInProb.mul_const {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} {f : ∀ k, Ω k → ℝ} {a c : ℝ}
    (h : TendstoInProb μ f a) :
    TendstoInProb μ (fun k ω => f k ω * c) (a * c) := by
  by_cases hc : c = 0
  · subst c
    have hzero : (fun k ω => f k ω * 0) = fun _ _ => (0 : ℝ) := by
      funext k ω
      ring
    rw [hzero, mul_zero]
    exact TendstoInProb.const 0
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    intro ε hε
    have hδ : 0 < ε / |c| := div_pos hε hcpos
    have h' := h (ε / |c|) hδ
    have hEq : (fun k => (μ k {ω : Ω k | ε ≤ |f k ω * c - a * c|}).toReal) =
        (fun k => (μ k {ω : Ω k | ε / |c| ≤ |f k ω - a|}).toReal) := by
      funext k
      have hset : {ω : Ω k | ε ≤ |f k ω * c - a * c|} =
          {ω : Ω k | ε / |c| ≤ |f k ω - a|} := by
        ext ω
        simp only [Set.mem_setOf_eq]
        have hmul : f k ω * c - a * c = (f k ω - a) * c := by ring
        rw [hmul, abs_mul]
        constructor
        · intro hle
          rw [div_le_iff₀ hcpos]
          linarith
        · intro hle
          have := mul_le_mul_of_nonneg_right hle hcpos.le
          have hc' : ε / |c| * |c| = ε := by field_simp [hcpos.ne']
          rwa [hc'] at this
      rw [hset]
    rw [hEq]
    exact h'

lemma TendstoInProb.const_mul {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} {f : ∀ k, Ω k → ℝ} {a c : ℝ}
    (h : TendstoInProb μ f a) :
    TendstoInProb μ (fun k ω => c * f k ω) (c * a) := by
  have h' := TendstoInProb.mul_const (c := c) h
  have hEq : (fun k ω => c * f k ω) = (fun k ω => f k ω * c) := by
    funext k ω
    ring
  rw [hEq, mul_comm]
  exact h'

/-- The quotient of two sequences converging in probability, when the limit denominator is positive. -/
lemma TendstoInProb.div {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {f g : ∀ k, Ω k → ℝ} {a b : ℝ}
    (hf : TendstoInProb μ f a) (hg : TendstoInProb μ g b) (hb : 0 < b) :
    TendstoInProb μ (fun k ω => f k ω / g k ω) (a / b) := by
  intro ε hε
  let δg : ℝ := min (b / 2) (ε * b ^ 2 / (4 * (|a| + 1)))
  let δf : ℝ := ε * b / 4
  have hδg : 0 < δg := lt_min (by positivity) (by positivity)
  have hδf : 0 < δf := by positivity
  have hfe : TendstoInProb μ f a := hf
  have hge : TendstoInProb μ g b := hg
  have hlim := (hfe δf hδf).add (hge δg hδg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ))) (by simpa using hlim) ?_ ?_
  · exact Eventually.of_forall fun k => ENNReal.toReal_nonneg
  · refine Eventually.of_forall fun k => ?_
    have hsub : {ω : Ω k | ε ≤ |f k ω / g k ω - a / b|} ⊆
        {ω : Ω k | δf ≤ |f k ω - a|} ∪ {ω : Ω k | δg ≤ |g k ω - b|} := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hnot
      have hfdist : |f k ω - a| < δf := hnot.1
      have hgdist : |g k ω - b| < δg := hnot.2
      have hgpos : 0 < g k ω := by
        have hgb : |g k ω - b| < b / 2 := lt_of_lt_of_le hgdist (min_le_left _ _)
        have hgb' := abs_lt.mp hgb
        linarith [hgb'.1, hgb'.2]
      have hgge : b / 2 ≤ g k ω := by
        have hgb : |g k ω - b| < b / 2 := lt_of_lt_of_le hgdist (min_le_left _ _)
        have hgb' := abs_lt.mp hgb
        linarith [hgb'.1, hgb'.2]
      have hquot : f k ω / g k ω - a / b =
          (b * (f k ω - a) - a * (g k ω - b)) / (g k ω * b) := by
        field_simp [hgpos.ne', hb.ne']
        ring
      have hnum : |b * (f k ω - a) - a * (g k ω - b)| ≤
          b * |f k ω - a| + |a| * |g k ω - b| := by
        calc
          |b * (f k ω - a) - a * (g k ω - b)|
              ≤ |b * (f k ω - a)| + |a * (g k ω - b)| := abs_sub _ _
          _ = b * |f k ω - a| + |a| * |g k ω - b| := by
              simp [abs_mul, abs_of_pos hb]
      have hb1 : b * |f k ω - a| < ε * b ^ 2 / 4 := by
        have := mul_lt_mul_of_pos_left hfdist hb
        dsimp [δf] at this
        have hsimp : b * (ε * b / 4) = ε * b ^ 2 / 4 := by ring
        linarith
      have hδgle : δg ≤ ε * b ^ 2 / (4 * (|a| + 1)) := min_le_right _ _
      have hgdist' : |g k ω - b| < ε * b ^ 2 / (4 * (|a| + 1)) :=
        lt_of_lt_of_le hgdist hδgle
      have hterm : |a| * |g k ω - b| < ε * b ^ 2 / 4 := by
        have hpos4 : 0 < ε * b ^ 2 / 4 := by positivity
        have ha1 : 0 < |a| + 1 := by positivity
        have hratio_lt : |a| / (|a| + 1) < 1 := by
          rw [div_lt_one ha1]
          linarith [abs_nonneg a]
        have hsmall : (ε * b ^ 2 / 4) * (|a| / (|a| + 1)) < ε * b ^ 2 / 4 := by
          simpa using mul_lt_mul_of_pos_left hratio_lt hpos4
        have hEq : |a| * (ε * b ^ 2 / (4 * (|a| + 1))) =
            (ε * b ^ 2 / 4) * (|a| / (|a| + 1)) := by
          field_simp [ha1.ne']
        by_cases hza : |a| = 0
        · rw [hza]
          simpa using hpos4
        · have hapos : 0 < |a| := lt_of_le_of_ne (abs_nonneg a) (Ne.symm hza)
          have hlt1 : |a| * |g k ω - b| <
              |a| * (ε * b ^ 2 / (4 * (|a| + 1))) :=
            mul_lt_mul_of_pos_left hgdist' hapos
          rw [hEq] at hlt1
          exact lt_trans hlt1 hsmall
      have hnumlt : |b * (f k ω - a) - a * (g k ω - b)| < ε * b ^ 2 / 2 := by
        linarith
      have hden : |g k ω * b| = g k ω * b := by
        rw [abs_of_pos (mul_pos hgpos hb)]
      have hden_ge : b ^ 2 / 2 ≤ g k ω * b := by nlinarith
      have hratio : |f k ω / g k ω - a / b| < ε := by
        rw [hquot, abs_div, hden]
        refine (div_lt_iff₀ (mul_pos hgpos hb)).mpr ?_
        have hmulge : ε * (b ^ 2 / 2) ≤ ε * (g k ω * b) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hε.le
        linarith
      linarith
    calc
      (μ k {ω : Ω k | ε ≤ |f k ω / g k ω - a / b|}).toReal
          ≤ (μ k ({ω : Ω k | δf ≤ |f k ω - a|} ∪
              {ω : Ω k | δg ≤ |g k ω - b|})).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ ≤ (μ k {ω : Ω k | δf ≤ |f k ω - a|}).toReal +
            (μ k {ω : Ω k | δg ≤ |g k ω - b|}).toReal :=
            toReal_measure_union_le (μ k)

lemma TendstoInProb.comp_atTop {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} {f : ∀ k, Ω k → ℝ} {c : ℝ}
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (h : TendstoInProb μ f c) :
    TendstoInProb (fun k => μ (r k)) (fun k => f (r k)) c := by
  intro ε hε
  exact (h ε hε).comp hr

lemma TendstoProbOne.comp_atTop {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} {E : ∀ k, Set (Ω k)}
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (h : TendstoProbOne μ E) :
    TendstoProbOne (fun k => μ (r k)) (fun k => E (r k)) := by
  exact h.comp hr

lemma tendstoInProb_max {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {f g : ∀ k, Ω k → ℝ} {a b : ℝ}
    (hf : TendstoInProb μ f a) (hg : TendstoInProb μ g b) :
    TendstoInProb μ (fun k ω => Max.max (f k ω) (g k ω)) (Max.max a b) := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by linarith
  have hf' := hf (ε / 2) hhalf
  have hg' := hg (ε / 2) hhalf
  have hlim : Tendsto (fun k => (μ k {ω : Ω k | ε / 2 ≤ |f k ω - a|}).toReal +
      (μ k {ω : Ω k | ε / 2 ≤ |g k ω - b|}).toReal) atTop (𝓝 0) := by
    simpa using hf'.add hg'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ))) hlim ?_ ?_
  · exact Eventually.of_forall fun k => ENNReal.toReal_nonneg
  · refine Eventually.of_forall fun k => ?_
    have hsub : {ω : Ω k | ε ≤ |Max.max (f k ω) (g k ω) - Max.max a b|} ⊆
        {ω : Ω k | ε / 2 ≤ |f k ω - a|} ∪ {ω : Ω k | ε / 2 ≤ |g k ω - b|} := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hnot
      have hmax := abs_max_sub_max_le_max (f k ω) (g k ω) a b
      have hle : Max.max |f k ω - a| |g k ω - b| < ε / 2 := max_lt hnot.1 hnot.2
      linarith
    calc
      (μ k {ω : Ω k | ε ≤ |Max.max (f k ω) (g k ω) - Max.max a b|}).toReal
          ≤ (μ k ({ω : Ω k | ε / 2 ≤ |f k ω - a|} ∪
              {ω : Ω k | ε / 2 ≤ |g k ω - b|})).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ ≤ (μ k {ω : Ω k | ε / 2 ≤ |f k ω - a|}).toReal +
            (μ k {ω : Ω k | ε / 2 ≤ |g k ω - b|}).toReal :=
            toReal_measure_union_le (μ k)

lemma TendstoInProb.of_lt_prob_one {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {f : ∀ k, Ω k → ℝ} {c : ℝ}
    (hmeas : ∀ k, ∀ ε > 0, MeasurableSet {ω : Ω k | |f k ω - c| < ε})
    (h : ∀ ε > 0, Tendsto (fun k => (μ k {ω : Ω k | |f k ω - c| < ε}).toReal)
      atTop (𝓝 1)) :
    TendstoInProb μ f c := by
  intro ε hε
  have heq : ∀ k, {ω : Ω k | ε ≤ |f k ω - c|} =
      ({ω : Ω k | |f k ω - c| < ε})ᶜ := by
    intro k
    ext ω
    simp [not_lt]
  have hcompl : (fun k => (μ k {ω : Ω k | ε ≤ |f k ω - c|}).toReal) =
      fun k => 1 - (μ k {ω : Ω k | |f k ω - c| < ε}).toReal := by
    funext k
    rw [heq k]
    exact ENNReal.toReal_compl_eq_one_sub (μ k) (hmeas k ε hε)
  rw [hcompl]
  have h1 := h ε hε
  have hlim : Tendsto (fun k => 1 - (μ k {ω : Ω k | |f k ω - c| < ε}).toReal)
      atTop (𝓝 (1 - 1)) := tendsto_const_nhds.sub h1
  simpa using hlim

lemma TendstoInProb.of_probOne_bound {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {f : ∀ k, Ω k → ℝ} {c : ℝ}
    (hmeas : ∀ k, ∀ ε > 0, MeasurableSet {ω : Ω k | |f k ω - c| < ε})
    (h : ∀ ε > 0, TendstoProbOne μ (fun k => {ω : Ω k | |f k ω - c| < ε})) :
    TendstoInProb μ f c := by
  refine TendstoInProb.of_lt_prob_one hmeas (fun ε hε => ?_)
  exact h ε hε

/-! ### Transfer of probability statements across product measures -/

lemma prod_measure_snd_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [SFinite ν] (B : Set β) :
    (μ.prod ν) {p : α × β | p.2 ∈ B} = ν B := by
  have hset : {p : α × β | p.2 ∈ B} = Set.univ ×ˢ B := by
    ext p
    simp
  rw [hset, Measure.prod_prod]
  simp [measure_univ]

lemma prod_measure_fst_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (ν : Measure β) [IsProbabilityMeasure ν] (B : Set α) :
    (μ.prod ν) {p : α × β | p.1 ∈ B} = μ B := by
  have hset : {p : α × β | p.1 ∈ B} = B ×ˢ Set.univ := by
    ext p
    simp
  rw [hset, Measure.prod_prod]
  simp [measure_univ]

lemma TendstoInProb.lift_snd_prod {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)] {μ : ∀ k, Measure (α k)}
    [∀ k, IsProbabilityMeasure (μ k)]
    {ν : ℕ → Type*} [∀ k, MeasurableSpace (ν k)] {μ' : ∀ k, Measure (ν k)}
    [∀ k, IsProbabilityMeasure (μ' k)]
    {f : ∀ k, ν k → ℝ} {c : ℝ} (h : TendstoInProb μ' f c) :
    TendstoInProb (fun k => (μ k).prod (μ' k)) (fun k (p : α k × ν k) => f k p.2) c := by
  intro ε hε
  have hfun : (fun k => (((μ k).prod (μ' k)) {p : α k × ν k | ε ≤ |f k p.2 - c|}).toReal) =
      (fun k => (μ' k {x : ν k | ε ≤ |f k x - c|}).toReal) := by
    funext k
    have hset : {p : α k × ν k | ε ≤ |f k p.2 - c|} =
        {p : α k × ν k | p.2 ∈ {x : ν k | ε ≤ |f k x - c|}} := rfl
    rw [hset, prod_measure_snd_eq (μ k) (μ' k) {x : ν k | ε ≤ |f k x - c|}]
  rw [hfun]
  exact h ε hε

lemma TendstoInProb.lift_fst_prod {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {β : ℕ → Type*} [∀ k, MeasurableSpace (β k)] {ν : ∀ k, Measure (β k)}
    [∀ k, IsProbabilityMeasure (ν k)]
    {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)] {μ : ∀ k, Measure (α k)}
    [∀ k, IsProbabilityMeasure (μ k)]
    {f : ∀ k, α k → ℝ} {c : ℝ} (h : TendstoInProb μ f c) :
    TendstoInProb (fun k => (μ k).prod (ν k)) (fun k (p : α k × β k) => f k p.1) c := by
  intro ε hε
  have hfun : (fun k => (((μ k).prod (ν k)) {p : α k × β k | ε ≤ |f k p.1 - c|}).toReal) =
      (fun k => (μ k {x : α k | ε ≤ |f k x - c|}).toReal) := by
    funext k
    have hset : {p : α k × β k | ε ≤ |f k p.1 - c|} =
        {p : α k × β k | p.1 ∈ {x : α k | ε ≤ |f k x - c|}} := rfl
    rw [hset, prod_measure_fst_eq (μ k) (ν k) {x : α k | ε ≤ |f k x - c|}]
  rw [hfun]
  exact h ε hε

lemma TendstoProbOne.lift_snd_prod {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)] {μ : ∀ k, Measure (α k)}
    [∀ k, IsProbabilityMeasure (μ k)]
    {ν : ℕ → Type*} [∀ k, MeasurableSpace (ν k)] {μ' : ∀ k, Measure (ν k)}
    [∀ k, IsProbabilityMeasure (μ' k)]
    {E : ∀ k, Set (ν k)} (h : TendstoProbOne μ' E) :
    TendstoProbOne (fun k => (μ k).prod (μ' k)) (fun k => {p : α k × ν k | p.2 ∈ E k}) := by
  unfold TendstoProbOne at *
  have hfun : (fun k => (((μ k).prod (μ' k)) {p : α k × ν k | p.2 ∈ E k}).toReal) =
      (fun k => (μ' k (E k)).toReal) := by
    funext k
    rw [prod_measure_snd_eq (μ k) (μ' k) (E k)]
  rw [hfun]
  exact h

lemma TendstoInProb.congr_eventually {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} {f g : ∀ k, Ω k → ℝ} {c : ℝ}
    (hfg : ∀ᶠ k in atTop, ∀ ω, f k ω = g k ω)
    (h : TendstoInProb μ f c) : TendstoInProb μ g c := by
  intro ε hε
  have hlim := h ε hε
  refine hlim.congr' ?_
  filter_upwards [hfg] with k hk
  congr 2
  ext ω
  simp [hk ω]

/-! ### The empirical sparsity fraction `k / p` -/

def nonzeroIndicator (x : ℝ) : ℝ := if x = 0 then 0 else 1

lemma measurable_nonzeroIndicator : Measurable nonzeroIndicator := by
  unfold nonzeroIndicator
  exact Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const

lemma nonzeroIndicator_nonneg (x : ℝ) : 0 ≤ nonzeroIndicator x := by
  unfold nonzeroIndicator
  split_ifs <;> norm_num

lemma nonzeroIndicator_le_one (x : ℝ) : nonzeroIndicator x ≤ 1 := by
  unfold nonzeroIndicator
  split_ifs <;> norm_num

lemma integrable_nonzeroIndicator {ν : Measure ℝ} [IsFiniteMeasure ν] :
    Integrable nonzeroIndicator ν := by
  refine Integrable.of_bound measurable_nonzeroIndicator.aestronglyMeasurable 1 ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (nonzeroIndicator_nonneg x)]
  exact nonzeroIndicator_le_one x

lemma integral_nonzeroIndicator {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    ∫ x, nonzeroIndicator x ∂ν = (ν {x : ℝ | x ≠ 0}).toReal := by
  have hset : {x : ℝ | x ≠ 0} = ({0} : Set ℝ)ᶜ := by
    ext x
    simp
  have hfun : nonzeroIndicator = Set.indicator {x : ℝ | x ≠ 0} (fun _ => (1 : ℝ)) := by
    funext x
    unfold nonzeroIndicator
    rw [hset]
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx]
  rw [hfun]
  have hmeas : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton 0).compl
  rw [integral_indicator hmeas, setIntegral_const]
  simp [measureReal_def, smul_eq_mul]

lemma sum_nonzeroIndicator_eq_card {p : ℕ} (v : Vec p) :
    (∑ j : Fin p, nonzeroIndicator (v j)) = (support v).card := by
  classical
  unfold support
  rw [Finset.card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : v j = 0 <;> simp [nonzeroIndicator, hj]

lemma kOf_div_p {n p : ℕ} (ω : Sample n p) :
    (kOf ω : ℝ) / (p : ℝ) =
      (p : ℝ)⁻¹ * ∑ j : Fin p, nonzeroIndicator (betaOf ω j) := by
  by_cases hp : p = 0
  · subst hp
    simp [kOf, betaOf]
  · have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
    have hcard : kOf ω = (support (betaOf ω)).card := rfl
    rw [hcard]
    have hsum := sum_nonzeroIndicator_eq_card (betaOf ω)
    rw [← hsum]
    field_simp [hpR.ne']

lemma kOf_div_p_tendsto
    {n p : ℕ → ℕ} {σ ε : ℝ} {ν : Measure ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hν : IsPriorLaw ν ε)
    (hp : Tendsto p atTop atTop) :
    TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => (kOf ω : ℝ) / (p k : ℝ)) ε := by
  haveI : IsProbabilityMeasure ν := hν.1
  have hw := wlln_pi_nonneg (μ := ν) (f := nonzeroIndicator) measurable_nonzeroIndicator
    nonzeroIndicator_nonneg (integrable_nonzeroIndicator (ν := ν))
  have hw' : TendstoInProb (fun p : ℕ => Measure.pi (fun _ : Fin p => ν))
      (fun p (x : Fin p → ℝ) => (p : ℝ)⁻¹ * ∑ j : Fin p, nonzeroIndicator (x j))
      (ν {x : ℝ | x ≠ 0}).toReal := by
    simpa [integral_nonzeroIndicator (ν := ν)] using hw
  have hεreal : (ν {x : ℝ | x ≠ 0}).toReal = ε := by
    rw [hν.2.1, ENNReal.toReal_ofReal hε0]
  rw [hεreal] at hw'
  haveI : ∀ k, IsProbabilityMeasure (noiseMeasure (n k) σ) := fun k => by
    unfold noiseMeasure
    infer_instance
  haveI : ∀ k, IsProbabilityMeasure (designMeasure (n k) (p k)) := fun k => by
    unfold designMeasure
    infer_instance
  haveI : ∀ k, IsProbabilityMeasure (priorMeasure (p k) ν) := fun k => by
    unfold priorMeasure
    infer_instance
  haveI : ∀ k, IsProbabilityMeasure ((priorMeasure (p k) ν).prod (noiseMeasure (n k) σ)) :=
    fun k => inferInstance
  have hcomp := TendstoInProb.comp_atTop (r := p) hp hw'
  have hprior : TendstoInProb
      (fun k => priorMeasure (p k) ν)
      (fun k (x : Fin (p k) → ℝ) => (p k : ℝ)⁻¹ *
        ∑ j : Fin (p k), nonzeroIndicator (x j)) ε := by
    simpa [priorMeasure] using hcomp
  have hinner := TendstoInProb.lift_fst_prod
    (Ω := fun k => Fin (p k) → ℝ)
    (β := fun k => Fin (n k) → ℝ)
    (μ := fun k => priorMeasure (p k) ν)
    (ν := fun k => noiseMeasure (n k) σ)
    (f := fun k (x : Fin (p k) → ℝ) => (p k : ℝ)⁻¹ *
      ∑ j : Fin (p k), nonzeroIndicator (x j))
    hprior
  have hmodel := TendstoInProb.lift_snd_prod
    (Ω := fun k => Fin (n k) × Fin (p k) → ℝ)
    (ν := fun k => (Fin (p k) → ℝ) × (Fin (n k) → ℝ))
    (μ := fun k => designMeasure (n k) (p k))
    (μ' := fun k => (priorMeasure (p k) ν).prod (noiseMeasure (n k) σ))
    (f := fun k (q : (Fin (p k) → ℝ) × (Fin (n k) → ℝ)) =>
      (p k : ℝ)⁻¹ * ∑ j : Fin (p k), nonzeroIndicator (q.1 j))
    hinner
  refine hmodel.congr ?_ ?_
  · intro k ω
    simpa [betaOf] using (kOf_div_p (n := n k) (p := p k) ω).symm
  · rfl

lemma FDPof_eq_div_of_pos {n p : ℕ} (est : Sample n p → ℝ → Vec p)
    (ω : Sample n p) (lam : ℝ) (hp : 0 < p) :
    FDPof est ω lam =
      ((Vof est ω lam : ℝ) / (p : ℝ)) /
        max (((Vof est ω lam + Tof est ω lam : ℕ) : ℝ) / (p : ℝ)) (1 / (p : ℝ)) := by
  unfold FDPof
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hmax := max_div_div_right hpR.le (((Vof est ω lam + Tof est ω lam : ℕ) : ℝ)) (1 : ℝ)
  calc
    ((Vof est ω lam : ℝ) / max (((Vof est ω lam + Tof est ω lam : ℕ) : ℝ)) 1)
        = ((Vof est ω lam : ℝ) / (p : ℝ)) /
            (max (((Vof est ω lam + Tof est ω lam : ℕ) : ℝ)) 1 / (p : ℝ)) := by
              field_simp [hpR.ne']
    _ = ((Vof est ω lam : ℝ) / (p : ℝ)) /
          max (((Vof est ω lam + Tof est ω lam : ℕ) : ℝ) / (p : ℝ)) (1 / (p : ℝ)) := by
              rw [hmax]

lemma TPPof_eq_div_of_pos {n p : ℕ} (est : Sample n p → ℝ → Vec p)
    (ω : Sample n p) (lam : ℝ) (hp : 0 < p) :
    TPPof est ω lam =
      ((Tof est ω lam : ℝ) / (p : ℝ)) / max ((kOf ω : ℝ) / (p : ℝ)) (1 / (p : ℝ)) := by
  unfold TPPof
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hmax := max_div_div_right hpR.le ((kOf ω : ℕ) : ℝ) (1 : ℝ)
  calc
    ((Tof est ω lam : ℝ) / max ((kOf ω : ℕ) : ℝ) 1)
        = ((Tof est ω lam : ℝ) / (p : ℝ)) /
            (max ((kOf ω : ℕ) : ℝ) 1 / (p : ℝ)) := by
              field_simp [hpR.ne']
    _ = ((Tof est ω lam : ℝ) / (p : ℝ)) /
          max ((kOf ω : ℝ) / (p : ℝ)) (1 / (p : ℝ)) := by
              rw [hmax]

lemma fdInf_pos {ν : Measure ℝ} {ε α : ℝ} (hε1 : ε < 1) (hα : 0 < α) :
    0 < fdInf ν ε α := by
  unfold fdInf
  have h1 : 0 < 2 * (1 - ε) := by linarith
  exact mul_pos h1 (Phi_pos (-α))

lemma priorXFn_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ε α τ : ℝ} (hν : IsPriorLaw ν ε) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hα : 0 < α) :
    0 < priorXFn ν α τ :=
  lt_of_lt_of_le (fdInf_pos hε1 hα) (fdInf_le_priorXFn hν hε0 hα)

lemma fdpInfCurve_eq_div {ν : Measure ℝ} (ε α τ : ℝ) :
    fdpInfCurve ν ε α τ = fdInf ν ε α / priorXFn ν α τ := by
  unfold fdpInfCurve tdInf
  ring

lemma tppInfCurve_eq_div {ν : Measure ℝ} (ε α τ : ℝ) :
    tppInfCurve ν ε α τ = tdInf ν ε α τ / ε := rfl

/-- Lemma A.1 together with the law of large numbers for `k / p` yields the
predicted FDP and TPP at a fixed `λ > 0`. -/
theorem amp_fixed_lambda_fdp_tpp
    {n p : ℕ → ℕ} {δ ε σ lam : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) (hlam : 0 < lam)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    {α τ : ℝ} (hstate : IsAMPState ν δ σ lam α τ) :
    TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => FDPof (fam.betaHat k) ω lam) (fdpInfCurve ν ε α τ) ∧
    TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => TPPof (fam.betaHat k) ω lam) (tppInfCurve ν ε α τ) := by
  haveI : IsProbabilityMeasure ν := hν.1
  haveI : ∀ k, IsProbabilityMeasure (designMeasure (n k) (p k)) := fun k => by
    unfold designMeasure
    infer_instance
  haveI : ∀ k, IsProbabilityMeasure (priorMeasure (p k) ν) := fun k => by
    unfold priorMeasure
    infer_instance
  haveI : ∀ k, IsProbabilityMeasure (noiseMeasure (n k) σ) := fun k => by
    unfold noiseMeasure
    infer_instance
  haveI : ∀ k, IsProbabilityMeasure
      ((priorMeasure (p k) ν).prod (noiseMeasure (n k) σ)) := fun k => inferInstance
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) σ ν) := fun k => by
    unfold modelMeasure
    infer_instance
  have hlim := amp_fixed_lambda_limit hδ hε0 hε1 hσ hlam hnp hν fam hstate
  have hk := kOf_div_p_tendsto (n := n) (p := p) (σ := σ) hε0.le hε1 hν hp
  have hk' : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => (kOf ω : ℝ) / (p k : ℝ)) ε := hk
  have hpR : Tendsto (fun k => ((p k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  have hinv0 : Tendsto (fun k => ((p k : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpR
  have hone : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k _ => (1 : ℝ) / (p k : ℝ)) 0 := by
    have h1 : Tendsto (fun k => (1 : ℝ) / (p k : ℝ)) atTop (𝓝 0) := by
      simpa [one_div] using hinv0
    exact TendstoInProb.of_tendsto h1
  have hV := hlim.1
  have hT := hlim.2
  have hVT : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => (Vof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ) +
        (Tof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ))
      (fdInf ν ε α + tdInf ν ε α τ) := hV.add hT
  have hVT' : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => (((Vof (fam.betaHat k) ω lam + Tof (fam.betaHat k) ω lam : ℕ) : ℝ) /
        (p k : ℝ))) (fdInf ν ε α + tdInf ν ε α τ) := by
    refine TendstoInProb.congr ?_ rfl hVT
    intro k ω
    push_cast
    ring
  have hdenF : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => max ((((Vof (fam.betaHat k) ω lam + Tof (fam.betaHat k) ω lam : ℕ) : ℝ) /
          (p k : ℝ))) (1 / (p k : ℝ)))
      (max (fdInf ν ε α + tdInf ν ε α τ) 0) :=
    tendstoInProb_max hVT' hone
  have hfdpos : 0 < fdInf ν ε α := fdInf_pos (ν := ν) hε1 (by
    have := hstate.alpha_pos
    exact lt_of_le_of_lt (le_max_right _ _) this)
  have htdnonneg : 0 ≤ tdInf ν ε α τ :=
    tdInf_nonneg hν hε0.le (by
      have := hstate.alpha_pos
      exact lt_of_le_of_lt (le_max_right _ _) this)
  have hsumpos : 0 < fdInf ν ε α + tdInf ν ε α τ := by linarith
  have hdenF' : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => max ((((Vof (fam.betaHat k) ω lam + Tof (fam.betaHat k) ω lam : ℕ) : ℝ) /
          (p k : ℝ))) (1 / (p k : ℝ)))
      (fdInf ν ε α + tdInf ν ε α τ) := by
    simpa [max_eq_left hsumpos.le] using hdenF
  have hratio := TendstoInProb.div hV hdenF' hsumpos
  have hratio' : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => ((Vof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ)) /
        max ((((Vof (fam.betaHat k) ω lam + Tof (fam.betaHat k) ω lam : ℕ) : ℝ) /
          (p k : ℝ))) (1 / (p k : ℝ)))
      (fdpInfCurve ν ε α τ) := by
    refine TendstoInProb.congr (fun k ω => rfl) ?_ hratio
    unfold fdpInfCurve tdInf
    ring
  have hFDP : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => FDPof (fam.betaHat k) ω lam) (fdpInfCurve ν ε α τ) := by
    refine TendstoInProb.congr_eventually ?_ hratio'
    filter_upwards [hp.eventually (Ioi_mem_atTop 0)] with k hk
    intro ω
    exact (FDPof_eq_div_of_pos (fam.betaHat k) ω lam hk).symm
  have hdenT : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => max ((kOf ω : ℝ) / (p k : ℝ)) (1 / (p k : ℝ))) (max ε 0) :=
    tendstoInProb_max hk' hone
  have hdenT' : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => max ((kOf ω : ℝ) / (p k : ℝ)) (1 / (p k : ℝ))) ε := by
    simpa [max_eq_left hε0.le] using hdenT
  have hratioT := TendstoInProb.div hT hdenT' hε0
  have hratioT' : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => ((Tof (fam.betaHat k) ω lam : ℝ) / (p k : ℝ)) /
        max ((kOf ω : ℝ) / (p k : ℝ)) (1 / (p k : ℝ)))
      (tppInfCurve ν ε α τ) := by
    simpa [tppInfCurve] using hratioT
  have hTPP : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => TPPof (fam.betaHat k) ω lam) (tppInfCurve ν ε α τ) := by
    refine TendstoInProb.congr_eventually ?_ hratioT'
    filter_upwards [hp.eventually (Ioi_mem_atTop 0)] with k hk
    intro ω
    exact (TPPof_eq_div_of_pos (fam.betaHat k) ω lam hk).symm
  exact ⟨hFDP, hTPP⟩

lemma TendstoProbOne.lift_fst_prod {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {β : ℕ → Type*} [∀ k, MeasurableSpace (β k)] {ν : ∀ k, Measure (β k)}
    [∀ k, IsProbabilityMeasure (ν k)]
    {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)] {μ : ∀ k, Measure (α k)}
    [∀ k, IsProbabilityMeasure (μ k)]
    {E : ∀ k, Set (α k)} (h : TendstoProbOne μ E) :
    TendstoProbOne (fun k => (μ k).prod (ν k)) (fun k => {p : α k × β k | p.1 ∈ E k}) := by
  unfold TendstoProbOne at *
  have hfun : (fun k => (((μ k).prod (ν k)) {p : α k × β k | p.1 ∈ E k}).toReal) =
      (fun k => (μ k (E k)).toReal) := by
    funext k
    rw [prod_measure_fst_eq (μ k) (ν k) (E k)]
  rw [hfun]
  exact h

end
end LassoFDR
