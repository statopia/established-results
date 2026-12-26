import Mathlib

/-! Higher-order Yurinskii coupling, Cattaneo–Masini–Underwood (2026),
    arXiv:2611.41795v1, Theorem 2.2 and Appendix F.1. -/

noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory Finset Set Filter TopologicalSpace
open scoped ENNReal BigOperators NNReal Topology Nat
open Classical
namespace Yurinskii

abbrev Vec (d : ℕ) (p : ℝ≥0∞) := PiLp p (fun _ : Fin d => ℝ)
abbrev Multi (d : ℕ) := Fin d → ℕ

def order {d : ℕ} (α : Multi d) : ℕ := ∑ j, α j

def factorial {d : ℕ} (α : Multi d) : ℝ := ∏ j, (Nat.factorial (α j) : ℝ)

def monomial {d : ℕ} {p : ℝ≥0∞} (α : Multi d) (x : Vec d p) : ℝ :=
  ∏ j, x.ofLp j ^ α j

def indices (d l : ℕ) : Finset (Multi d) := univ.piAntidiag l

@[simp] theorem mem_indices {d l : ℕ} {α : Multi d} : α ∈ indices d l ↔ order α = l := by
  simp [indices, order]

theorem factorial_pos {d : ℕ} (α : Multi d) : 0 < factorial α := by
  exact Finset.prod_pos fun _ _ => by exact_mod_cast Nat.factorial_pos _

def euclidean {d : ℕ} {p : ℝ≥0∞} (x : Vec d p) : ℝ :=
  ‖WithLp.toLp 2 x.ofLp‖

def standardGaussian (d : ℕ) (p : ℝ≥0∞) : Measure (Vec d p) :=
  (Measure.pi fun _ : Fin d => gaussianReal 0 1).map (WithLp.toLp p)

instance (d : ℕ) (p : ℝ≥0∞) : IsProbabilityMeasure (standardGaussian d p) :=
  Measure.isProbabilityMeasure_map (PiLp.continuous_toLp p (fun _ : Fin d => ℝ)).measurable.aemeasurable

def phi (d : ℕ) (p : ℝ≥0∞) (t : ℝ) : ℝ :=
  if p = ∞ then Real.sqrt (2 * Real.log (2 * d)) + t
  else Real.sqrt p.toReal * (d : ℝ) ^ (1 / p.toReal) +
    (if p < 2 then (d : ℝ) ^ (1 / p.toReal - 1/2) else 1) * t

def beta {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (μ ν : Measure (Vec d p))
    (a : ℕ) (b : ℝ) : ℝ :=
  ((∫ x, euclidean x ^ a * ‖x‖ ^ b ∂μ) + (∫ x, euclidean x ^ a * ‖x‖ ^ b ∂ν)) /
    Real.sqrt (Nat.factorial a : ℝ)

def delta {d : ℕ} {p : ℝ≥0∞} (μ ν : Measure (Vec d p)) (α : Multi d) : ℝ :=
  (∫ x, monomial α x ∂μ) - (∫ x, monomial α x ∂ν)

def betaBar {n d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (μ ν : Fin n → Measure (Vec d p)) (a : ℕ) (b : ℝ) : ℝ :=
  (∑ i, beta (μ i) (ν i) a b) / n

def deltaBar {n d : ℕ} {p : ℝ≥0∞} (μ ν : Fin n → Measure (Vec d p))
    (α : Multi d) : ℝ := (∑ i, delta (μ i) (ν i) α) / n

def discrepancy {n d : ℕ} {p : ℝ≥0∞} (μ ν : Fin n → Measure (Vec d p))
    (k : ℕ) (s : ℝ) : ℝ :=
  n / 2 * Real.sqrt (∑ l ∈ Finset.Icc 1 k, ∑ α ∈ indices d l,
    deltaBar μ ν α ^ 2 * s ^ (2*l) / factorial α)

def homogenization {n d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (μ ν : Fin n → Measure (Vec d p)) (k m : ℕ) (r : ℕ → ℕ) (γ η s : ℝ) : ℝ :=
  ∑ i, ∑ l ∈ Finset.Icc (m+1) k, (2*s) ^ (l + r l) / (2 * η ^ γ) *
    (betaBar μ ν (r l) γ + beta (μ i) (ν i) (r l) γ) *
    Real.sqrt (∑ α ∈ indices d l, delta (μ i) (ν i) α ^ 2 / factorial α)

def sumLaw {n d : ℕ} {p : ℝ≥0∞} (μ : Fin n → Measure (Vec d p)) : Measure (Vec d p) :=
  (Measure.pi μ).map (fun x => ∑ i, x i)

instance {n d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (μ : Fin n → Measure (Vec d p)) [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (sumLaw μ) :=
  Measure.isProbabilityMeasure_map (by fun_prop : Measurable (fun x : Fin n → Vec d p => ∑ i, x i)).aemeasurable

/-- Assumption 2.1 in terms of the marginal laws of the independent summands. -/
structure Assumption {n d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (μ ν : Fin n → Measure (Vec d p)) (k m : ℕ) (γ : ℝ) (r : ℕ → ℕ) : Prop where
  n_pos : 0 < n
  d_pos : 0 < d
  gamma_pos : 0 < γ
  gamma_le : γ ≤ 1
  m_le : m ≤ k
  X_moments : ∀ i, Integrable (fun x => euclidean x ^ ((k : ℝ) + γ)) (μ i)
  Y_moments : ∀ i, Integrable (fun x => euclidean x ^ ((k : ℝ) + γ)) (ν i)
  homogeneous_X : ∀ α : Multi d, 1 ≤ order α → order α ≤ m → ∀ i j,
    (∫ x, monomial α x ∂μ i) = ∫ x, monomial α x ∂μ j
  homogeneous_Y : ∀ α : Multi d, 1 ≤ order α → order α ≤ m → ∀ i j,
    (∫ x, monomial α x ∂ν i) = ∫ x, monomial α x ∂ν j
  ranks : ∀ l ∈ Finset.Icc (m+1) k, r l ≤ m

/-- Hermite polynomials as in F.1. -/
def hermite (l : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ l * iteratedDeriv l (gaussianPDFReal 0 1) x / gaussianPDFReal 0 1 x

def hermiteMulti {d : ℕ} {p : ℝ≥0∞} (α : Multi d) (x : Vec d p) : ℝ :=
  ∏ j, hermite (α j) (x.ofLp j)

/-- Samworth and Shah (2026), Exercise 4.1, univariate probabilists' Hermite
    orthogonality for the standard normal measure. -/
axiom hermite_orthogonality_univariate (a b : ℕ) :
  Integrable (fun z => hermite a z * hermite b z) (gaussianReal 0 1) ∧
  (∫ z, hermite a z * hermite b z ∂gaussianReal 0 1) = if a = b then (a ! : ℝ) else 0

/-- Product Hermite orthogonality, derived by independence of the coordinates. -/
theorem hermite_orthogonality {d : ℕ} {p : ℝ≥0∞} (α β : Multi d) :
  Integrable (fun z => hermiteMulti α z * hermiteMulti β z) (standardGaussian d p) ∧
  (∫ z, hermiteMulti α z * hermiteMulti β z ∂standardGaussian d p) =
    if α = β then factorial α else 0 := by
  let e := MeasurableEquiv.toLp p (Fin d → ℝ)
  have hprod (z : Fin d → ℝ) : hermiteMulti α (e z) * hermiteMulti β (e z) =
      ∏ j, hermite (α j) (z j) * hermite (β j) (z j) := by
    simp [hermiteMulti, e, ← Finset.prod_mul_distrib]
  constructor
  · unfold standardGaussian
    change Integrable _ ((Measure.pi fun _ : Fin d => gaussianReal 0 1).map e)
    rw [integrable_map_equiv]
    simp_rw [Function.comp_def, hprod]
    exact Integrable.fintype_prod (fun j => (hermite_orthogonality_univariate (α j) (β j)).1)
  · unfold standardGaussian
    change (∫ z, _ ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1).map e) = _
    rw [integral_map_equiv]
    simp_rw [hprod]
    rw [integral_fintype_prod_eq_prod (fun j z => hermite (α j) z * hermite (β j) z)]
    simp_rw [(hermite_orthogonality_univariate _ _).2]
    by_cases h : α = β
    · subst β; simp [factorial]
    · rw [if_neg h]
      obtain ⟨j,hj⟩ : ∃ j, α j ≠ β j := by
        by_contra! hh; exact h (funext hh)
      exact Finset.prod_eq_zero (mem_univ j) (if_neg hj)

/-- Strassen's coupling theorem, Pollard (2002), Section 10.3, Theorem 8. -/
axiom strassen {E : Type*} [MetricSpace E] [CompleteSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ A : Set E, MeasurableSet A → μ.real A ≤ ν.real (Metric.cthickening a A) + b) :
    ∃ κ : Measure (E × E), IsProbabilityMeasure κ ∧
      κ.map Prod.fst = μ ∧ κ.map Prod.snd = ν ∧
      κ.real {z | a < dist z.1 z.2} ≤ b

/-- The Lipschitz cutoff in Lemma F.1, with the empty-set case made explicit. -/
def cutoff {E : Type*} [MetricSpace E] (A : Set E) (η : ℝ) (x : E) : ℝ :=
  if A.Nonempty then max 0 (1 - Metric.infDist x (Metric.thickening η A) / η) else 0

theorem cutoff_range {E : Type*} [MetricSpace E] (A : Set E) {η : ℝ} (hη : 0 < η) (x : E) :
    0 ≤ cutoff A η x ∧ cutoff A η x ≤ 1 := by
  unfold cutoff
  split
  · constructor
    · exact le_max_left _ _
    · exact max_le zero_le_one (by have := div_nonneg (Metric.infDist_nonneg (x := x) (s := Metric.thickening η A)) hη.le; linarith)
  · simp

theorem cutoff_one {E : Type*} [MetricSpace E] (A : Set E) {η : ℝ} (hη : 0 < η)
    {x : E} (hx : x ∈ Metric.thickening η A) : cutoff A η x = 1 := by
  have hA : A.Nonempty := by
    obtain ⟨a, ha, _⟩ := Metric.mem_thickening_iff.mp hx
    exact ⟨a, ha⟩
  simp [cutoff, hA, Metric.infDist_zero_of_mem hx]

theorem cutoff_zero {E : Type*} [MetricSpace E] (A : Set E) {η : ℝ} (hη : 0 < η)
    {x : E} (hx : x ∉ Metric.thickening (2*η) A) : cutoff A η x = 0 := by
  unfold cutoff
  split
  · rename_i hA
    have hB : (Metric.thickening η A).Nonempty := by
      obtain ⟨a, ha⟩ := hA
      exact ⟨a, Metric.mem_thickening_iff.mpr ⟨a, ha, by simpa⟩⟩
    have hd : η ≤ Metric.infDist x (Metric.thickening η A) := by
      by_contra! h
      obtain ⟨b, hb, hxb⟩ := Metric.mem_thickening_iff.mp ((Metric.mem_thickening_iff_infDist_lt hB).mpr h)
      obtain ⟨a, ha, hba⟩ := Metric.mem_thickening_iff.mp hb
      exact hx (Metric.mem_thickening_iff.mpr ⟨a, ha, by linarith [dist_triangle x b a]⟩)
    exact max_eq_left (by have := (le_div_iff₀ hη).mpr (show 1*η ≤ _ by simpa using hd); linarith)
  · rfl

theorem cutoff_lipschitz {E : Type*} [MetricSpace E] (A : Set E) {η : ℝ} (hη : 0 < η) (x y : E) :
    |cutoff A η x - cutoff A η y| ≤ dist x y / η := by
  unfold cutoff
  split
  · have hx : Metric.infDist x (Metric.thickening η A) ≤ Metric.infDist y (Metric.thickening η A) + dist x y := Metric.infDist_le_infDist_add_dist
    have hy : Metric.infDist y (Metric.thickening η A) ≤ Metric.infDist x (Metric.thickening η A) + dist x y := by
      rw [dist_comm]; exact Metric.infDist_le_infDist_add_dist
    have hxy : 1 - Metric.infDist x (Metric.thickening η A) / η ≤ 1 - Metric.infDist y (Metric.thickening η A) / η + dist x y / η := by
      linarith [(div_le_div_iff_of_pos_right hη).mpr hy, add_div (Metric.infDist x (Metric.thickening η A)) (dist x y) η]
    have hyx : 1 - Metric.infDist y (Metric.thickening η A) / η ≤ 1 - Metric.infDist x (Metric.thickening η A) / η + dist x y / η := by
      linarith [(div_le_div_iff_of_pos_right hη).mpr hx, add_div (Metric.infDist y (Metric.thickening η A)) (dist x y) η]
    have hnon := div_nonneg (dist_nonneg (x := x) (y := y)) hη.le
    apply abs_le.mpr
    constructor
    · apply (neg_le_sub_iff_le_add).mpr
      apply max_le
      · linarith [le_max_left 0 (1 - Metric.infDist x (Metric.thickening η A) / η)]
      · linarith [le_max_right 0 (1 - Metric.infDist x (Metric.thickening η A) / η)]
    · apply sub_le_iff_le_add.mpr
      apply max_le
      · linarith [le_max_left 0 (1 - Metric.infDist y (Metric.thickening η A) / η)]
      · linarith [le_max_right 0 (1 - Metric.infDist y (Metric.thickening η A) / η)]
  · simp [div_nonneg dist_nonneg hη.le]

theorem cutoff_continuous {E : Type*} [MetricSpace E] (A : Set E) (η : ℝ) :
    Continuous (cutoff A η) := by
  classical
  by_cases hA : A.Nonempty
  · have he : cutoff A η = fun x => max 0 (1 - Metric.infDist x (Metric.thickening η A) / η) := by
      funext x; simp [cutoff, hA]
    rw [he]
    exact continuous_const.max (continuous_const.sub ((Metric.continuous_infDist_pt _).div_const η))
  · have he : cutoff A η = fun _ => 0 := by funext x; simp [cutoff, hA]
    rw [he]; exact continuous_const

theorem cutoff_holder {E : Type*} [MetricSpace E] (A : Set E) {η γ : ℝ}
    (hη : 0 < η) (hγ : 0 < γ) (hγ' : γ ≤ 1) (x y : E) :
    |cutoff A η x - cutoff A η y| ≤ dist x y ^ γ / η ^ γ := by
  rw [← Real.div_rpow dist_nonneg hη.le]
  by_cases h : dist x y / η ≤ 1
  · exact (cutoff_lipschitz A hη x y).trans (Real.self_le_rpow_of_le_one (div_nonneg dist_nonneg hη.le) h hγ')
  · have h1 := cutoff_range A hη x
    have h2 := cutoff_range A hη y
    exact (abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩ : |cutoff A η x - cutoff A η y| ≤ 1).trans
      (Real.one_le_rpow (le_of_not_ge h) hγ.le)


section Smoothing
variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Gaussian smoothing of the cutoff. -/
def smooth (A : Set (Vec d p)) (η σ : ℝ) (x : Vec d p) : ℝ :=
  ∫ z, cutoff A η (x + σ • z) ∂standardGaussian d p

private theorem integrable_cutoff (A : Set (Vec d p)) {η : ℝ} (hη : 0 < η)
    (σ : ℝ) (x : Vec d p) :
    Integrable (fun z => cutoff A η (x + σ • z)) (standardGaussian d p) := by
  apply Integrable.of_bound ((cutoff_continuous A η).comp (by fun_prop)).aestronglyMeasurable 1
  exact ae_of_all _ fun z => by
    change ‖cutoff A η (x + σ • z)‖ ≤ 1
    rw [Real.norm_of_nonneg (cutoff_range A hη _).1]
    exact (cutoff_range A hη _).2

theorem smooth_range (A : Set (Vec d p)) {η : ℝ} (hη : 0 < η) (σ : ℝ) (x : Vec d p) :
    0 ≤ smooth A η σ x ∧ smooth A η σ x ≤ 1 := by
  constructor
  · exact integral_nonneg fun z => (cutoff_range A hη _).1
  · unfold smooth
    calc
      _ ≤ ∫ z, (1 : ℝ) ∂standardGaussian d p := integral_mono (integrable_cutoff A hη σ x) (integrable_const _) fun z => (cutoff_range A hη _).2
      _ = 1 := by simp

theorem smooth_lipschitz (A : Set (Vec d p)) {η : ℝ} (hη : 0 < η) (σ : ℝ) (x y : Vec d p) :
    |smooth A η σ x - smooth A η σ y| ≤ dist x y / η := by
  unfold smooth
  rw [← integral_sub (integrable_cutoff A hη σ x) (integrable_cutoff A hη σ y)]
  calc
    _ ≤ ∫ z, |cutoff A η (x + σ • z) - cutoff A η (y + σ • z)| ∂standardGaussian d p := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := standardGaussian d p)
        (fun z => cutoff A η (x + σ • z) - cutoff A η (y + σ • z))
    _ ≤ ∫ z, dist x y / η ∂standardGaussian d p := by
      apply integral_mono ((integrable_cutoff A hη σ x).sub (integrable_cutoff A hη σ y)).abs (integrable_const _)
      intro z
      simpa only [dist_add_right] using cutoff_lipschitz A hη (x + σ • z) (y + σ • z)
    _ = _ := by simp

theorem smooth_continuous (A : Set (Vec d p)) {η : ℝ} (hη : 0 < η) (σ : ℝ) :
    Continuous (smooth A η σ) := by
  have h : LipschitzWith ⟨η⁻¹, inv_nonneg.mpr hη.le⟩ (smooth A η σ) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    simpa only [Real.dist_eq, NNReal.coe_mk, div_eq_mul_inv, mul_comm] using smooth_lipschitz A hη σ x y
  exact h.continuous

/-- Using a strict good event makes the boundary inclusion valid for all Borel sets. -/
def bad (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (η σ : ℝ) : Set (Vec d p) :=
  {z | η ≤ ‖σ • z‖}

theorem measurableSet_bad (η σ : ℝ) : MeasurableSet (bad d p η σ) :=
  measurableSet_le measurable_const (by fun_prop)

theorem smoothing_indicator_bounds (A : Set (Vec d p)) {η σ : ℝ} (hη : 0 < η)
    (x : Vec d p) :
    A.indicator (fun _ => (1 : ℝ)) x - (standardGaussian d p).real (bad d p η σ) ≤ smooth A η σ x ∧
    smooth A η σ x ≤ (Metric.thickening (3*η) A).indicator (fun _ => (1 : ℝ)) x + (standardGaussian d p).real (bad d p η σ) := by
  let G := standardGaussian d p
  let B := bad d p η σ
  have hB : MeasurableSet B := measurableSet_bad η σ
  have h0 : 0 ≤ G.real B := measureReal_nonneg
  have hI (C : Set (Vec d p)) (hC : MeasurableSet C) :
      Integrable (C.indicator (fun _ => (1 : ℝ))) G := (integrable_const _).indicator hC
  constructor
  · by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have hle : (∫ z, Bᶜ.indicator (fun _ => (1 : ℝ)) z ∂G) ≤ smooth A η σ x := by
        apply integral_mono (hI _ hB.compl) (integrable_cutoff A hη σ x)
        intro z
        by_cases hz : z ∈ B
        · simp [Set.indicator_of_notMem, hz, (cutoff_range A hη _).1]
        · have hz' : ‖σ • z‖ < η := lt_of_not_ge hz
          have hmem : x + σ • z ∈ Metric.thickening η A := Metric.mem_thickening_iff.mpr ⟨x, hx, by simpa [dist_eq_norm] using hz'⟩
          simp [hz, cutoff_one A hη hmem]
      change (∫ z, Bᶜ.indicator (1 : Vec d p → ℝ) z ∂G) ≤ _ at hle
      rw [integral_indicator_one hB.compl, measureReal_compl hB] at hle
      simpa [G, B] using hle
    · rw [Set.indicator_of_notMem hx]
      linarith [(smooth_range A hη σ x).1]
  · by_cases hx : x ∈ Metric.thickening (3*η) A
    · rw [Set.indicator_of_mem hx]
      linarith [(smooth_range A hη σ x).2]
    · rw [Set.indicator_of_notMem hx, zero_add]
      calc
        smooth A η σ x ≤ ∫ z, B.indicator (fun _ => (1 : ℝ)) z ∂G := by
          apply integral_mono (integrable_cutoff A hη σ x) (hI _ hB)
          intro z
          by_cases hz : z ∈ B
          · simp [hz, (cutoff_range A hη _).2]
          · have hz' : ‖σ • z‖ < η := lt_of_not_ge hz
            have hmem : x + σ • z ∉ Metric.thickening (2*η) A := by
              intro hm
              obtain ⟨a, ha, hza⟩ := Metric.mem_thickening_iff.mp hm
              have hdist : dist x (x + σ • z) = ‖σ • z‖ := by rw [dist_comm, dist_eq_norm]; simp
              exact hx (Metric.mem_thickening_iff.mpr ⟨a, ha, by linarith [dist_triangle x (x + σ • z) a]⟩)
            simp [hz, cutoff_zero A hη hmem]
        _ = _ := integral_indicator_one hB

/-- The integral comparison at the start of F.4, prior to the tail estimate. -/
theorem borel_comparison (μ ν : Measure (Vec d p)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set (Vec d p)) (hA : MeasurableSet A) {η σ C : ℝ} (hη : 0 < η)
    (hC : (∫ x, smooth A η σ x ∂μ) - (∫ x, smooth A η σ x ∂ν) ≤ C) :
    μ.real A - ν.real (Metric.thickening (3*η) A) ≤
      2 * (standardGaussian d p).real (bad d p η σ) + C := by
  let ε := (standardGaussian d p).real (bad d p η σ)
  have hInt (ξ : Measure (Vec d p)) [IsProbabilityMeasure ξ] : Integrable (smooth A η σ) ξ := by
    apply Integrable.of_bound (smooth_continuous A hη σ).aestronglyMeasurable 1
    exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg (smooth_range A hη σ x).1]; exact (smooth_range A hη σ x).2
  have hlow := integral_mono ((integrable_const (1 : ℝ)).indicator hA |>.sub (integrable_const ε)) (hInt μ)
    (fun x => (smoothing_indicator_bounds A hη (σ := σ) x).1)
  have hup := integral_mono (hInt ν) (((integrable_const (1 : ℝ)).indicator Metric.isOpen_thickening.measurableSet).add (integrable_const ε))
    (fun x => (smoothing_indicator_bounds A hη (σ := σ) x).2)
  change (∫ x, A.indicator (1 : Vec d p → ℝ) x - ε ∂μ) ≤ _ at hlow
  change _ ≤ (∫ x, (Metric.thickening (3*η) A).indicator (1 : Vec d p → ℝ) x + ε ∂ν) at hup
  rw [integral_sub ((integrable_const _).indicator hA) (integrable_const _), integral_indicator_one hA] at hlow
  rw [integral_add ((integrable_const _).indicator Metric.isOpen_thickening.measurableSet) (integrable_const _), integral_indicator_one Metric.isOpen_thickening.measurableSet] at hup
  simp only [integral_const, probReal_univ, one_smul] at hlow hup
  dsimp [ε] at *
  linarith
end Smoothing


section Hermite
variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem pdf_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) (gaussianPDFReal 0 1) := by
  unfold gaussianPDFReal
  fun_prop

theorem hermite_continuous (l : ℕ) : Continuous (hermite l) := by
  unfold hermite
  apply Continuous.div (continuous_const.mul (pdf_smooth.continuous_iteratedDeriv l (by simp))) pdf_smooth.continuous
  intro x
  exact (gaussianPDFReal_pos 0 1 x (by norm_num)).ne'

theorem hermiteMulti_continuous (α : Multi d) : Continuous (hermiteMulti (p := p) α) := by
  unfold hermiteMulti
  apply continuous_finset_prod
  intro j hj
  exact (hermite_continuous _).comp ((continuous_apply j).comp (PiLp.continuous_ofLp p _))

@[simp] theorem hermite_zero (x : ℝ) : hermite 0 x = 1 := by
  simp [hermite, (gaussianPDFReal_pos 0 1 x (by norm_num)).ne']

@[simp] theorem hermiteMulti_zero (x : Vec d p) : hermiteMulti (0 : Multi d) x = 1 := by
  simp [hermiteMulti]

theorem hermite_memLp (α : Multi d) : MemLp (hermiteMulti (p := p) α) 2 (standardGaussian d p) := by
  apply (memLp_two_iff_integrable_sq (hermiteMulti_continuous α).aestronglyMeasurable).mpr
  simpa only [pow_two] using (hermite_orthogonality (p := p) α α).1

theorem hermite_integrable (α : Multi d) : Integrable (hermiteMulti (p := p) α) (standardGaussian d p) :=
  (hermite_memLp α).integrable (by norm_num)

theorem hermite_mean (α : Multi d) (hα : α ≠ 0) :
    ∫ z, hermiteMulti α z ∂standardGaussian d p = 0 := by
  simpa [hα] using (hermite_orthogonality (p := p) α 0).2

/-- L² norm of a finite linear combination of Hermite polynomials. -/
theorem hermite_sum_square (S : Finset (Multi d)) (c : Multi d → ℝ) :
    (∫ z, (∑ α ∈ S, c α * hermiteMulti α z) ^ 2 ∂standardGaussian d p) =
      ∑ α ∈ S, c α ^ 2 * factorial α := by
  have hi (α β : Multi d) : Integrable (fun z => c α * hermiteMulti α z * (c β * hermiteMulti β z)) (standardGaussian d p) := by
    convert ((hermite_orthogonality (p := p) α β).1.const_mul (c α * c β)) using 1
    ext z; ring
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finset_sum S (fun α hα => integrable_finset_sum S (fun β hβ => hi α β))]
  apply Finset.sum_congr rfl
  intro α hα
  rw [integral_finset_sum S (fun β _ => hi α β), Finset.sum_eq_single α]
  · calc
      _ = c α * c α * (∫ z, hermiteMulti α z * hermiteMulti α z ∂standardGaussian d p) := by
        rw [← integral_const_mul]; congr 1; ext z; ring
      _ = _ := by rw [(hermite_orthogonality (p := p) α α).2]; simp
  · intro β hβ hne
    calc
      _ = c α * c β * (∫ z, hermiteMulti α z * hermiteMulti β z ∂standardGaussian d p) := by
        rw [← integral_const_mul]; congr 1; ext z; ring
      _ = 0 := by rw [(hermite_orthogonality (p := p) α β).2]; simp [Ne.symm hne]
  · exact fun h => (h hα).elim

private theorem memLp_bounded {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : MemLp f 2 μ := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
  apply Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (C^2)
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2

/-- Conditional Cauchy–Schwarz step in (24), (28) and (29). The bounds can be applied
    for each fixed summand and interpolation location, before averaging over them. -/
theorem hermite_weighted_bound (S : Finset (Multi d)) (c : Multi d → ℝ)
    (u : Vec d p → ℝ) (hu : Measurable u) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z, |u z| ≤ C) :
    |∫ z, u z * (∑ α ∈ S, c α * hermiteMulti α z) ∂standardGaussian d p| ≤
      C * Real.sqrt (∑ α ∈ S, c α ^ 2 * factorial α) := by
  let G := standardGaussian d p
  let h : Vec d p → ℝ := fun z => ∑ α ∈ S, c α * hermiteMulti α z
  have hm : MemLp h 2 G := by
    exact memLp_finset_sum S fun α _ => (hermite_memLp α).const_mul (c α)
  have hu2 : MemLp u 2 G := memLp_bounded G hu hC
  have hh := integral_mul_norm_le_Lp_mul_Lq (μ := G) Real.HolderConjugate.two_two
    (by simpa using hu2 : MemLp u (ENNReal.ofReal 2) G) (by simpa using hm : MemLp h (ENNReal.ofReal 2) G)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs] at hh
  have hsq : (∫ z, u z ^ 2 ∂G) ≤ C ^ 2 := by
    calc
      _ ≤ ∫ _ : Vec d p, C ^ 2 ∂G := integral_mono hu2.integrable_sq (integrable_const _) fun z => by
        rw [← sq_abs (u z)]; exact pow_le_pow_left₀ (abs_nonneg _) (hC z) 2
      _ = _ := by simp [G]
  have hroot := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hC0] at hroot
  calc
    _ ≤ ∫ z, |u z| * |h z| ∂G := by
      simpa only [Real.norm_eq_abs, abs_mul] using norm_integral_le_integral_norm (μ := G) (fun z => u z * h z)
    _ ≤ Real.sqrt (∫ z, u z ^ 2 ∂G) * Real.sqrt (∫ z, h z ^ 2 ∂G) := hh
    _ ≤ C * Real.sqrt (∫ z, h z ^ 2 ∂G) := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)
    _ = _ := by rw [show (∫ z, h z ^ 2 ∂G) = _ from hermite_sum_square S c]

/-- The multinomial norm identity used for the main Taylor remainder. -/
theorem monomial_square_sum (l : ℕ) (x : Vec d p) :
    (∑ α ∈ indices d l, monomial α x ^ 2 / factorial α) =
      euclidean x ^ (2*l) / (Nat.factorial l : ℝ) := by
  have h := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin d)) (fun j => (x.ofLp j)^2) l
  have hn2 : euclidean x ^ 2 = ∑ j, (x.ofLp j)^2 := by
    simpa [euclidean, Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ) (WithLp.toLp 2 x.ofLp)
  rw [← hn2] at h
  rw [← pow_mul] at h
  rw [h, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro α hα
  have ha : order α = l := mem_indices.mp hα
  have hmult := Nat.multinomial_spec (Finset.univ : Finset (Fin d)) α
  change (∏ j, (α j)!) * Nat.multinomial univ α = (order α)! at hmult
  rw [ha] at hmult
  have hmult' : factorial α * (Nat.multinomial univ α : ℝ) = (l ! : ℝ) := by unfold factorial; exact_mod_cast hmult
  have hf := factorial_pos α
  have hn : (l ! : ℝ) ≠ 0 := by positivity
  rw [monomial, ← Finset.prod_pow]
  simp_rw [← pow_mul, mul_comm 2]
  field_simp
  linear_combination - (∏ j, x.ofLp j ^ (α j * 2)) * hmult'

end Hermite


section Density

def density {d : ℕ} (z : Fin d → ℝ) : ℝ := ∏ j, gaussianPDFReal 0 1 (z j)

theorem density_nonneg {d : ℕ} (z : Fin d → ℝ) : 0 ≤ density z :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

theorem density_continuous (d : ℕ) : Continuous (density (d := d)) := by
  unfold density
  apply continuous_finset_prod
  intro j _
  exact pdf_smooth.continuous.comp (continuous_apply j)

theorem product_gaussian_density (d : ℕ) :
    (Measure.pi fun _ : Fin d => gaussianReal 0 1) =
      (volume : Measure (Fin d → ℝ)).withDensity (fun z => ENNReal.ofReal (density z)) := by
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS)]
  change (∫⁻ z in Set.univ.pi S, ENNReal.ofReal (density z) ∂Measure.pi (fun _ : Fin d => volume)) = _
  rw [Measure.restrict_pi_pi]
  have hi : Integrable (density (d := d)) (Measure.pi fun j => volume.restrict (S j)) :=
    Integrable.fintype_prod fun j => (integrable_gaussianPDFReal 0 1).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ density_nonneg)]
  unfold density
  rw [integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg (fun j _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  apply Finset.prod_congr rfl
  intro j _
  rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1 : ℝ≥0) ≠ 0), withDensity_apply _ (hS j), gaussianPDF_def]
  exact ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).integrableOn (ae_of_all _ (gaussianPDFReal_nonneg _ _))

theorem integral_standardGaussian {d : ℕ} {p : ℝ≥0∞} (f : Vec d p → ℝ) :
    (∫ z, f z ∂standardGaussian d p) = ∫ z : Fin d → ℝ, density z * f (WithLp.toLp p z) := by
  unfold standardGaussian
  change (∫ z, f z ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1).map (MeasurableEquiv.toLp p (Fin d → ℝ))) = _
  rw [integral_map_equiv]
  rw [product_gaussian_density]
  rw [integral_withDensity_eq_integral_toReal_smul ((density_continuous d).measurable.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_nonneg _), smul_eq_mul, MeasurableEquiv.toLp_apply]

end Density


section Differentiation

/-- Differentiation of a parameter integral whose integrand has fixed compact support. -/
private theorem hasDerivAt_integral_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {F D : ℝ → E → ℝ} {K : Set E} (hK : IsCompact K)
    (hF : Continuous (Function.uncurry F)) (hD : Continuous (Function.uncurry D))
    (hFzero : ∀ t z, z ∉ K → F t z = 0) (hDzero : ∀ t z, z ∉ K → D t z = 0)
    (hd : ∀ t z, HasDerivAt (fun s => F s z) (D t z) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ z, F s z ∂μ) (∫ z, D t z ∂μ) t := by
  let I := Set.Icc (t-1) (t+1)
  let μK := μ.restrict K
  haveI : IsFiniteMeasure μK := ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hK.measure_lt_top⟩
  have hI : I ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hC : BddAbove ((fun z : ℝ × E => ‖D z.1 z.2‖) '' (I ×ˢ K)) :=
    (isCompact_Icc.prod hK).bddAbove_image hD.norm.continuousOn
  obtain ⟨C, hC⟩ := hC
  have hci : Integrable (fun z => F t z) μK := by
    have hc : Continuous (fun z => F t z) := hF.comp (continuous_const.prodMk continuous_id)
    obtain ⟨B, hB⟩ := hK.bddAbove_image hc.norm.continuousOn
    apply Integrable.of_bound hc.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with z hz
    exact hB ⟨z, hz, rfl⟩
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μK)
    (F := F) (F' := D) (bound := fun _ => C) hI
    (Eventually.of_forall fun s => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    hci ((hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (by filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with z hz; exact fun s hs => hC ⟨(s,z), ⟨hs,hz⟩,rfl⟩)
    (integrable_const C) (ae_of_all _ fun z s _ => hd s z)
  have hEq : (fun s => ∫ z, F s z ∂μK) = (fun s => ∫ z, F s z ∂μ) := by
    funext s; exact setIntegral_eq_integral_of_forall_compl_eq_zero (hFzero s)
  have hEqD : (∫ z, D t z ∂μK) = ∫ z, D t z ∂μ := setIntegral_eq_integral_of_forall_compl_eq_zero (hDzero t)
  rw [← hEq, ← hEqD]
  exact hh.2

variable {d : ℕ}

def unit (j : Fin d) : Multi d := fun i => if i = j then 1 else 0

@[simp] theorem unit_apply_self (j : Fin d) : unit j j = 1 := by simp [unit]

theorem unit_apply_ne {i j : Fin d} (h : i ≠ j) : unit j i = 0 := by simp [unit, h]

@[simp] theorem order_unit (j : Fin d) : order (unit j) = 1 := by simp [order, unit]

theorem order_add (α β : Multi d) : order (α + β) = order α + order β := by simp [order, Finset.sum_add_distrib]

def signedDerivative (r : ℕ) (z : ℝ) : ℝ := (-1 : ℝ)^r * iteratedDeriv r (gaussianPDFReal 0 1) z

def kernel (α : Multi d) (z : Fin d → ℝ) : ℝ := ∏ j, signedDerivative (α j) (z j)

theorem signedDerivative_continuous (r : ℕ) : Continuous (signedDerivative r) :=
  continuous_const.mul (pdf_smooth.continuous_iteratedDeriv r (by simp))

theorem kernel_continuous (α : Multi d) : Continuous (kernel α) := by
  apply continuous_finset_prod
  intro j _
  exact (signedDerivative_continuous _).comp (continuous_apply j)

theorem kernel_hermite (α : Multi d) (z : Fin d → ℝ) (p : ℝ≥0∞) :
    kernel α z = density z * hermiteMulti α (WithLp.toLp p z) := by
  unfold kernel density hermiteMulti
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  simp only [hermite, signedDerivative, WithLp.ofLp_toLp]
  have hn := (gaussianPDFReal_pos 0 1 (z j) (by norm_num)).ne'
  field_simp

theorem signedDerivative_hasDerivAt (r : ℕ) (z : ℝ) :
    HasDerivAt (signedDerivative r) (-signedDerivative (r+1) z) z := by
  have hd := (pdf_smooth.differentiable_iteratedDeriv r (by simp) z).hasDerivAt.const_mul ((-1 : ℝ)^r)
  rw [← iteratedDeriv_succ] at hd
  convert hd using 1
  simp [signedDerivative, pow_succ]

theorem kernel_directional (α : Multi d) (z v : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s => kernel α (z - s • v))
      (∑ j, v j * kernel (α + unit j) (z - t • v)) t := by
  have h (j : Fin d) : HasDerivAt (fun s => signedDerivative (α j) (z j - s * v j))
      (signedDerivative (α j + 1) (z j - t*v j) * v j) t := by
    have hl : HasDerivAt (fun s => z j - s * v j) (-v j) t := by
      convert (hasDerivAt_const t (z j)).sub ((hasDerivAt_id t).mul_const (v j)) using 1 <;> simp
    convert (signedDerivative_hasDerivAt (α j) (z j-t*v j)).comp t hl using 1 <;> simp [Function.comp_def]
  have hp := HasDerivAt.fun_finset_prod (u := (univ : Finset (Fin d))) (fun j _ => h j)
  convert hp using 1
  · apply Finset.sum_congr rfl
    intro j hj
    unfold kernel
    rw [← Finset.mul_prod_erase univ (fun i => signedDerivative ((α+unit j) i) ((z-t•v) i)) hj]
    have he : (∏ i ∈ univ.erase j, signedDerivative ((α+unit j) i) ((z-t•v) i)) =
      ∏ i ∈ univ.erase j, signedDerivative (α i) (z i - t*v i) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [Pi.add_apply, unit_apply_ne (Finset.mem_erase.mp hi).1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [he]
    simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The derivative functions in F.1 are actual Gaussian-Hermite convolutions. -/
def rawJet (g : (Fin d → ℝ) → ℝ) (α : Multi d) (w : Fin d → ℝ) : ℝ :=
  ∫ z, g z * kernel α (z-w)

theorem rawJet_translate (g : (Fin d → ℝ) → ℝ) (α : Multi d) (w : Fin d → ℝ) :
    rawJet g α w = ∫ z, g (w+z) * kernel α z := by
  unfold rawJet
  rw [← integral_add_right_eq_self (fun z => g z * kernel α (z-w)) w]
  simp [add_comm, add_sub_cancel_left]

theorem rawJet_directional (g : (Fin d → ℝ) → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
    (α : Multi d) (w v : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s => rawJet g α (w+s•v)) (∑ j, v j * rawJet g (α+unit j) (w+t•v)) t := by
  have hd := hasDerivAt_integral_compact (volume : Measure (Fin d → ℝ)) (K := tsupport g)
    (F := fun s z => g z * kernel α (z-w-s•v))
    (D := fun s z => g z * ∑ j, v j * kernel (α+unit j) (z-w-s•v)) hc
    (by apply hg.comp continuous_snd |>.mul; exact (kernel_continuous _).comp (by fun_prop))
    (by apply hg.comp continuous_snd |>.mul; apply continuous_finset_sum; intro j _; exact continuous_const.mul ((kernel_continuous _).comp (by fun_prop)))
    (fun s z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
    (fun s z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
    (fun s z => (kernel_directional α (z-w) v s).const_mul (g z)) t
  convert hd using 1
  · funext s; simp [rawJet, sub_sub]
  · simp only [rawJet, sub_sub, Finset.mul_sum]
    rw [integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro j _
      rw [← integral_const_mul]; congr 1; ext z; ring
    · intro j _
      apply Continuous.integrable_of_hasCompactSupport
      · exact hg.mul (continuous_const.mul ((kernel_continuous _).comp (by fun_prop)))
      · exact hc.mul_right

end Differentiation


section Taylor
variable {d : ℕ}

theorem factorial_succ_unit (α : Multi d) (j : Fin d) :
    factorial (α+unit j) = factorial α * ((α j : ℝ)+1) := by
  unfold factorial
  rw [← Finset.mul_prod_erase univ (fun i => ((α+unit j) i)! : Fin d → ℝ) (mem_univ j)]
  rw [← Finset.mul_prod_erase univ (fun i => (α i)! : Fin d → ℝ) (mem_univ j)]
  have he : (∏ i ∈ univ.erase j, ((α+unit j) i)! : ℝ) = ∏ i ∈ univ.erase j, ((α i)! : ℝ) := by
    apply Finset.prod_congr rfl
    intro i hi; simp [Pi.add_apply, unit_apply_ne (Finset.mem_erase.mp hi).1]
  rw [he]
  simp [Pi.add_apply, Nat.factorial_succ]
  ring

theorem monomial_add {p : ℝ≥0∞} (α β : Multi d) (v : Vec d p) :
    monomial (α+β) v = monomial α v * monomial β v := by
  simp [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

@[simp] theorem monomial_unit {p : ℝ≥0∞} (j : Fin d) (v : Vec d p) : monomial (unit j) v = v.ofLp j := by
  simp [monomial, unit, pow_ite, Finset.prod_ite_eq']

@[simp] theorem indices_zero (d : ℕ) : indices d 0 = {0} := by
  ext α
  simp only [mem_indices, Finset.mem_singleton, order, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h; funext j; exact h j (mem_univ _)
  · rintro rfl; simp

@[simp] theorem factorial_zero (d : ℕ) : factorial (0 : Multi d) = 1 := by simp [factorial]
@[simp] theorem monomial_zero {p : ℝ≥0∞} (v : Vec d p) : monomial (0 : Multi d) v = 1 := by simp [monomial]

theorem sum_shift_index (l : ℕ) (j : Fin d) {p : ℝ≥0∞} (v : Vec d p) (F : Multi d → ℝ) :
    (∑ α ∈ indices d l, monomial α v / factorial α * v.ofLp j * F (α+unit j)) =
    ∑ θ ∈ indices d (l+1), (θ j : ℝ) * (monomial θ v / factorial θ * F θ) := by
  have he : (∑ θ ∈ indices d (l+1) with 0 < θ j, (θ j : ℝ) * (monomial θ v / factorial θ * F θ)) =
      ∑ θ ∈ indices d (l+1), (θ j : ℝ) * (monomial θ v / factorial θ * F θ) := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro θ _
    by_cases hθ : 0 < θ j
    · simp [hθ]
    · simp [show θ j = 0 by omega]
  rw [← he]
  refine Finset.sum_bij' (fun α _ => α+unit j) (fun θ _ => θ-unit j) ?_ ?_ ?_ ?_ ?_
  · intro α hα
    simp [mem_indices, order_add, mem_indices.mp hα, Pi.add_apply]
  · intro θ hθ
    have hθ' := Finset.mem_filter.mp hθ
    have hle : unit j ≤ θ := by intro i; by_cases hi : i=j <;> simp_all [unit] <;> omega
    have heq : θ - unit j + unit j = θ := by funext i; exact Nat.sub_add_cancel (hle i)
    have h := congrArg order heq
    rw [order_add, order_unit, mem_indices.mp hθ'.1] at h
    change θ - unit j ∈ indices d l
    exact mem_indices.mpr (by omega)
  · intro α _
    funext i; simp
  · intro θ hθ
    have hθ' := (Finset.mem_filter.mp hθ).2
    funext i; by_cases hi : i=j <;> simp_all [unit, Pi.sub_apply, Pi.add_apply] <;> omega
  · intro α _
    rw [monomial_add, monomial_unit, factorial_succ_unit]
    simp only [Pi.add_apply, unit_apply_self, Nat.cast_add, Nat.cast_one]
    have ha := (factorial_pos α).ne'
    have hb : (α j : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- Reindexing a differentiated multinomial sum. -/
theorem multinomial_derivative_sum (l : ℕ) {p : ℝ≥0∞} (v : Vec d p) (F : Multi d → ℝ) :
    (∑ α ∈ indices d l, monomial α v / factorial α * (∑ j, v.ofLp j * F (α+unit j))) =
      (l+1 : ℝ) * (∑ θ ∈ indices d (l+1), monomial θ v / factorial θ * F θ) := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [sum_shift_index]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro θ hθ
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  have h := mem_indices.mp hθ
  unfold order at h
  rw [h]; push_cast; ring

/-- The normalized Taylor coefficients along a line. -/
def lineCoeff (g : (Fin d → ℝ) → ℝ) (α : Multi d) (w v : Fin d → ℝ) (l : ℕ) (t : ℝ) : ℝ :=
  ∑ ν ∈ indices d l, monomial ν (WithLp.toLp 2 v) / factorial ν * rawJet g (α+ν) (w+t•v)

theorem lineCoeff_derivative (g : (Fin d → ℝ) → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
    (α : Multi d) (w v : Fin d → ℝ) (l : ℕ) (t : ℝ) :
    HasDerivAt (lineCoeff g α w v l) ((l+1 : ℝ) * lineCoeff g α w v (l+1) t) t := by
  have hd := HasDerivAt.fun_sum (u := indices d l) (fun ν _ =>
    (rawJet_directional g hg hc (α+ν) w v t).const_mul (monomial ν (WithLp.toLp 2 v) / factorial ν))
  convert hd using 1
  unfold lineCoeff
  rw [← multinomial_derivative_sum l (WithLp.toLp 2 v) (fun θ => rawJet g (α+θ) (w+t•v))]
  simp only [add_assoc]

/-- Taylor's theorem in normalized directional coefficients, including order zero.
The location in the Lagrange remainder is used only pointwise; no measurable
selection is needed for the subsequent deterministic absolute remainder bound. -/
theorem normalized_taylor (D : ℕ → ℝ → ℝ)
    (hd : ∀ (j : ℕ) t, HasDerivAt (D j) ((j+1 : ℝ)*D (j+1) t) t) (k : ℕ) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, D 0 1 - ∑ j ∈ Finset.range (k+1), D j 0 = D k t - D k 0 := by
  cases k with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ k =>
    let P (n : ℕ) (s : ℝ) := ∑ j ∈ Finset.range (n+1), (1-s)^j * D j s
    have hp (n : ℕ) (s : ℝ) : HasDerivAt (P n) ((n+1 : ℝ)*(1-s)^n*D (n+1) s) s := by
      induction n with
      | zero => simpa [P] using hd 0 s
      | succ n ih =>
        have hpow : HasDerivAt (fun s : ℝ => (1-s)^(n+1)) (-(n+1 : ℝ)*(1-s)^n) s := by
          convert ((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).pow (n+1) using 1 <;> simp <;> ring
        have hnew := ih.add (hpow.mul (hd (n+1) s))
        convert hnew using 1
        · funext x; simp [P, Finset.sum_range_succ]
        · push_cast; ring
    let q (s : ℝ) := - (1-s)^(k+1)
    have hq (s : ℝ) : HasDerivAt q ((k+1 : ℝ)*(1-s)^k) s := by
      convert (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).pow (k+1)).neg using 1 <;> simp [q] <;> ring
    obtain ⟨s, hs, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (P k) (fun x => (k+1 : ℝ)*(1-x)^k*D (k+1) x)
      (show (0:ℝ)<1 by norm_num) (continuous_iff_continuousAt.mpr (fun x => (hp k x).continuousAt)).continuousOn
      (fun x _ => hp k x) q (fun x => (k+1 : ℝ)*(1-x)^k)
      (continuous_iff_continuousAt.mpr (fun x => (hq x).continuousAt)).continuousOn (fun x _ => hq x)
    have hqdiff : q 1 - q 0 = 1 := by simp [q]
    have hP0 : P k 0 = ∑ j ∈ Finset.range (k+1), D j 0 := by simp [P]
    have hP1 : P k 1 = D 0 1 := by
      unfold P
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b hb hne; simp [zero_pow hne]
      · simp
    rw [hqdiff, hP0, hP1, one_mul] at he
    have hpos : 0 < (k+1 : ℝ)*(1-s)^k := mul_pos (by positivity) (pow_pos (by linarith [hs.2]) _)
    have he' : D (k+1) s = D 0 1 - ∑ j ∈ Finset.range (k+1), D j 0 := by
      apply (mul_left_cancel₀ hpos.ne')
      simpa [mul_comm] using he
    refine ⟨s, ⟨hs.1.le,hs.2.le⟩, ?_⟩
    rw [Finset.sum_range_succ]; linarith

end Taylor


section Jets
variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

def jet (A : Set (Vec d p)) (η σ : ℝ) (α : Multi d) (w : Vec d p) : ℝ :=
  (∫ z, cutoff A η (w+σ•z) * hermiteMulti α z ∂standardGaussian d p) / σ ^ order α

@[simp] theorem order_zero (d : ℕ) : order (0 : Multi d) = 0 := by simp [order]

@[simp] theorem jet_zero (A : Set (Vec d p)) (η σ : ℝ) (w : Vec d p) :
    jet A η σ 0 w = smooth A η σ w := by simp [jet, smooth]

theorem cutoff_compactSupport (A : Set (Vec d p)) (hA : Bornology.IsBounded A) {η : ℝ} (hη : 0 < η) :
    HasCompactSupport (cutoff A η) := by
  apply HasCompactSupport.of_support_subset_isCompact (hA.thickening (δ := 2*η)).isCompact_closure
  intro x hx
  apply subset_closure
  by_contra h
  exact hx (cutoff_zero A hη h)

def scaledCutoff (A : Set (Vec d p)) (η σ : ℝ) (z : Fin d → ℝ) := cutoff A η (σ • WithLp.toLp p z)

theorem scaledCutoff_continuous (A : Set (Vec d p)) (η σ : ℝ) : Continuous (scaledCutoff A η σ) :=
  (cutoff_continuous A η).comp (by fun_prop)

theorem scaledCutoff_compact (A : Set (Vec d p)) (hA : Bornology.IsBounded A) {η σ : ℝ}
    (hη : 0 < η) (hσ : 0 < σ) : HasCompactSupport (scaledCutoff A η σ) := by
  have h := (cutoff_compactSupport A hA hη).comp_smul hσ.ne'
  exact h.comp_isClosedEmbedding (PiLp.homeomorph p (fun _ : Fin d => ℝ)).symm.isClosedEmbedding

theorem jet_raw (A : Set (Vec d p)) (η : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (α : Multi d) (w : Vec d p) :
    jet A η σ α w = rawJet (scaledCutoff A η σ) α (σ⁻¹ • w.ofLp) / σ^order α := by
  unfold jet
  rw [integral_standardGaussian, rawJet_translate]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    rw [kernel_hermite α z p]
    have he : σ • WithLp.toLp p (σ⁻¹ • w.ofLp + z) = w + σ • WithLp.toLp p z := by
      simp [WithLp.toLp_add, WithLp.toLp_smul, smul_add, smul_smul, hσ.ne']
    rw [scaledCutoff, he]; ring

/-- The scaled derivative formula of F.1 along an arbitrary line, on bounded sets.
The coordinate specialization gives every mixed partial of the smooth cutoff. -/
theorem jet_directional (A : Set (Vec d p)) (hA : Bornology.IsBounded A) {η σ : ℝ}
    (hη : 0 < η) (hσ : 0 < σ) (α : Multi d) (w v : Vec d p) (t : ℝ) :
    HasDerivAt (fun s => jet A η σ α (w+s•v))
      (∑ j, v.ofLp j * jet A η σ (α+unit j) (w+t•v)) t := by
  let g := scaledCutoff A η σ
  let w' := σ⁻¹ • w.ofLp
  let v' := σ⁻¹ • v.ofLp
  have h := (rawJet_directional g (scaledCutoff_continuous A η σ)
    (scaledCutoff_compact A hA hη hσ) α w' v' t).div_const (σ^order α)
  have he (s : ℝ) : σ⁻¹ • (w+s•v).ofLp = w'+s•v' := by simp [w',v',smul_add,smul_smul,mul_comm]
  convert h using 1
  · funext s; rw [jet_raw A η hσ, he]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro j _
    rw [jet_raw A η hσ, he, order_add, order_unit, pow_succ]
    dsimp [v',g]
    ring

/-- F.1's mixed partial derivatives are obtained by repeated coordinate differentiation. -/
theorem jet_coordinate_derivative (A : Set (Vec d p)) (hA : Bornology.IsBounded A) {η σ : ℝ}
    (hη : 0 < η) (hσ : 0 < σ) (α : Multi d) (w : Vec d p) (j : Fin d) :
    HasDerivAt (fun t : ℝ => jet A η σ α (w+t•(WithLp.toLp p (Pi.single j (1:ℝ)) : Vec d p)))
      (jet A η σ (α+unit j) w) 0 := by
  have h := jet_directional A hA hη hσ α w ((WithLp.toLp p (Pi.single j (1:ℝ)) : Vec d p)) 0
  simpa [Pi.single_apply, Finset.sum_ite_eq', ite_mul] using h

theorem monomial_smul {q : ℝ≥0∞} (c : ℝ) (α : Multi d) (v : Vec d q) :
    monomial α (c • v) = c ^ order α * monomial α v := by
  simp [monomial, order, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem jet_integrable (A : Set (Vec d p)) {η : ℝ} (hη : 0 < η) (σ : ℝ) (α : Multi d)
    (w : Vec d p) : Integrable (fun z => cutoff A η (w+σ•z) * hermiteMulti α z) (standardGaussian d p) := by
  apply (hermite_integrable α).bdd_mul ((cutoff_continuous A η).comp (by fun_prop)).aestronglyMeasurable
  exact ae_of_all _ fun z => by change ‖cutoff A η (w+σ•z)‖ ≤ 1; rw [Real.norm_of_nonneg (cutoff_range A hη _).1]; exact (cutoff_range A hη _).2

theorem jet_bound (A : Set (Vec d p)) {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (α : Multi d) (w : Vec d p) :
    |jet A η σ α w| ≤ Real.sqrt (factorial α) / σ ^ order α := by
  unfold jet
  rw [abs_div, abs_of_pos (pow_pos hσ _)]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hσ.le _)
  have h := hermite_weighted_bound (p := p) {α} (fun _ => 1) (fun z => cutoff A η (w+σ•z))
    ((cutoff_continuous A η).comp (by fun_prop)).measurable (C := 1) zero_le_one
    (fun z => by rw [abs_of_nonneg (cutoff_range A hη _).1]; exact (cutoff_range A hη _).2)
  simpa using h

theorem jet_continuous (A : Set (Vec d p)) {η : ℝ} (hη : 0 < η) (σ : ℝ) (α : Multi d) : Continuous (jet A η σ α) := by
  let C : ℝ := Real.sqrt (factorial α) / η / |σ^order α|
  have hC : 0 ≤ C := div_nonneg (div_nonneg (Real.sqrt_nonneg _) hη.le) (abs_nonneg _)
  have hL : LipschitzWith ⟨C,hC⟩ (jet A η σ α) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro w v
    rw [Real.dist_eq, jet, jet, ← sub_div, ← integral_sub (jet_integrable A hη σ α w) (jet_integrable A hη σ α v), abs_div]
    have h := hermite_weighted_bound (p := p) {α} (fun _ => 1) (fun z => cutoff A η (w+σ•z)-cutoff A η (v+σ•z))
      (((cutoff_continuous A η).comp (by fun_prop)).sub ((cutoff_continuous A η).comp (by fun_prop))).measurable
      (div_nonneg (dist_nonneg (x := w) (y := v)) hη.le)
      (fun z => by simpa only [dist_add_right] using cutoff_lipschitz A hη (w+σ•z) (v+σ•z))
    simp only [Finset.sum_singleton, one_mul, one_pow] at h
    simp_rw [← sub_mul]
    refine (div_le_div_of_nonneg_right h (abs_nonneg _)).trans_eq ?_
    simp [C]; ring
  exact hL.continuous

/-- Taylor's expansion of a finite linear combination of the smoothed derivatives. -/
theorem jet_taylor (A : Set (Vec d p)) (hA : Bornology.IsBounded A) {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ)
    (S : Finset (Multi d)) (c : Multi d → ℝ) (k : ℕ) (w x : Vec d p) :
    ∃ t ∈ Set.Icc (0:ℝ) 1,
      (∑ α ∈ S, c α * jet A η σ α (w+x)) -
        (∑ l ∈ Finset.range (k+1), ∑ α ∈ S, ∑ ν ∈ indices d l, c α * (monomial ν x / factorial ν) * jet A η σ (α+ν) w) =
        ∑ α ∈ S, ∑ ν ∈ indices d k, c α * (monomial ν x / factorial ν) *
          (jet A η σ (α+ν) (w+t•x) - jet A η σ (α+ν) w) := by
  let g := scaledCutoff A η σ
  let v := σ⁻¹ • x.ofLp
  let w' := σ⁻¹ • w.ofLp
  let D (l : ℕ) (t : ℝ) := ∑ α ∈ S, c α / σ^order α * lineCoeff g α w' v l t
  have hd (l : ℕ) (t : ℝ) : HasDerivAt (D l) ((l+1 : ℝ)*D (l+1) t) t := by
    have h := HasDerivAt.fun_sum (u := S) (fun α _ =>
      (lineCoeff_derivative g (scaledCutoff_continuous A η σ) (scaledCutoff_compact A hA hη hσ) α w' v l t).const_mul (c α / σ^order α))
    convert h using 1
    simp only [D, Finset.mul_sum]; apply Finset.sum_congr rfl; intro α _; ring
  have hD (l : ℕ) (t : ℝ) : D l t =
      ∑ α ∈ S, ∑ ν ∈ indices d l, c α * (monomial ν x / factorial ν) * jet A η σ (α+ν) (w+t•x) := by
    simp only [D, lineCoeff, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro ν hν
    rw [jet_raw A η hσ, order_add, pow_add]
    have hv : WithLp.toLp 2 v = σ⁻¹ • WithLp.toLp 2 x.ofLp := rfl
    rw [hv, monomial_smul, inv_pow]
    have hm : monomial ν (WithLp.toLp 2 x.ofLp) = monomial ν x := rfl
    rw [hm]
    have hw : σ⁻¹ • (w+t•x).ofLp = w'+t•v := by
      simp [w', v, smul_add, smul_smul, mul_comm]
    rw [hw]
    dsimp [g]
    field_simp
  obtain ⟨t, ht, htay⟩ := normalized_taylor D hd k
  refine ⟨t, ht, ?_⟩
  simp only [hD, indices_zero, Finset.sum_singleton, monomial_zero, factorial_zero, div_one, mul_one, add_zero,
    one_smul, zero_smul] at htay
  -- Rewrite the difference of the two order-k coefficient sums.
  simp only [mul_sub, Finset.sum_sub_distrib]
  exact htay

end Jets


section CoefficientBounds
variable {d : ℕ}

def fiber (d l r : ℕ) (θ : Multi d) : Finset (Multi d × Multi d) :=
  ((indices d l).product (indices d r)).filter (fun a => a.1+a.2 = θ)

theorem fiber_card (l r : ℕ) (θ : Multi d) : (fiber d l r θ).card ≤ 2^order θ := by
  have h := Finset.card_le_card_of_injOn (s := fiber d l r θ)
    (t := Fintype.piFinset (fun j => Finset.range (θ j+1))) Prod.fst
    (by intro a ha; apply Fintype.mem_piFinset.mpr; intro j; have he := congrFun (Finset.mem_filter.mp ha).2 j; simp only [Pi.add_apply] at he; simp; omega)
    (by intro a ha b hb hab; have he₁ := (Finset.mem_filter.mp ha).2; have he₂ := (Finset.mem_filter.mp hb).2; apply Prod.ext hab; funext j; have he₁' := congrFun he₁ j; have he₂' := congrFun he₂ j; have hab' := congrFun hab j; simp only [Pi.add_apply] at he₁' he₂'; omega)
  refine h.trans ?_
  rw [Fintype.card_piFinset]
  simp only [Finset.card_range, order, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod' (fun j _ => ?_)
  induction θ j with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem factorial_add_bound (α β : Multi d) :
    factorial (α+β) ≤ (2:ℝ)^order (α+β) * factorial α * factorial β := by
  unfold factorial order
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => by positivity)
  intro j _
  have h := Nat.choose_le_two_pow (α j+β j) (α j)
  have he := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (α j) (β j))
  rw [Nat.add_sub_cancel_left] at he
  have hh : ((α j+β j)! : ℝ) = ((α j+β j).choose (α j) : ℝ) * (α j)! * (β j)! := by exact_mod_cast he.symm
  rw [Pi.add_apply, hh]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)) (by positivity)

def coefficientConvolution (l r : ℕ) (a b : Multi d → ℝ) (θ : Multi d) : ℝ :=
  ∑ z ∈ fiber d l r θ, a z.1 * b z.2

/-- The combinatorial Cauchy–Schwarz estimate in F.2, p.41. -/
theorem coefficientConvolution_bound (l r : ℕ) (a b : Multi d → ℝ) :
    (∑ θ ∈ indices d (l+r), coefficientConvolution l r a b θ ^ 2 * factorial θ) ≤
      (2:ℝ)^(2*(l+r)) * (∑ α ∈ indices d l, a α^2 * factorial α) * (∑ ν ∈ indices d r, b ν^2 * factorial ν) := by
  have hθ (θ : Multi d) (hθ : θ ∈ indices d (l+r)) :
      coefficientConvolution l r a b θ ^ 2 * factorial θ ≤
      (2:ℝ)^(2*(l+r)) * ∑ z ∈ fiber d l r θ, (a z.1^2 * factorial z.1) * (b z.2^2 * factorial z.2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (fiber d l r θ) (fun z => a z.1 * b z.2) (fun _ => (1:ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hcard : ((fiber d l r θ).card : ℝ) ≤ (2:ℝ)^(l+r) := by
      have h := fiber_card l r θ
      rw [mem_indices.mp hθ] at h
      exact_mod_cast h
    calc
      _ ≤ ((∑ z ∈ fiber d l r θ, (a z.1 * b z.2)^2) * (fiber d l r θ).card) * factorial θ := by
        exact mul_le_mul_of_nonneg_right hcs (factorial_pos _).le
      _ ≤ ((∑ z ∈ fiber d l r θ, (a z.1 * b z.2)^2) * (2:ℝ)^(l+r)) * factorial θ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (Finset.sum_nonneg fun z _ => sq_nonneg (a z.1*b z.2))) (factorial_pos θ).le
      _ = (2:ℝ)^(l+r) * ∑ z ∈ fiber d l r θ, (a z.1*b z.2)^2 * factorial θ := by simp_rw [Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
      _ ≤ (2:ℝ)^(l+r) * ∑ z ∈ fiber d l r θ, (a z.1*b z.2)^2 * ((2:ℝ)^(l+r) * factorial z.1 * factorial z.2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro z hz
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        have he := (Finset.mem_filter.mp hz).2
        have h := factorial_add_bound z.1 z.2
        rwa [he, mem_indices.mp hθ] at h
      _ = _ := by rw [two_mul, pow_add]; simp_rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
  calc
    _ ≤ ∑ θ ∈ indices d (l+r), (2:ℝ)^(2*(l+r)) * ∑ z ∈ fiber d l r θ, (a z.1^2 * factorial z.1) * (b z.2^2 * factorial z.2) := Finset.sum_le_sum hθ
    _ = _ := by
      rw [← Finset.mul_sum, mul_assoc]
      congr 1
      unfold fiber
      rw [Finset.sum_fiberwise_of_maps_to (g := fun z : Multi d × Multi d => z.1+z.2)
        (fun z hz => by have hz' := Finset.mem_product.mp hz; rw [mem_indices, order_add, mem_indices.mp hz'.1, mem_indices.mp hz'.2])]
      change (∑ i ∈ (indices d l) ×ˢ (indices d r), _) = _
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro α _; rw [Finset.mul_sum]

end CoefficientBounds


section Remainders
variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem jet_sum_integral (A : Set (Vec d p)) {η : ℝ} (hη : 0 < η) (σ : ℝ)
    (S : Finset (Multi d)) (c : Multi d → ℝ) (w : Vec d p) :
    (∑ α ∈ S, c α * jet A η σ α w) = ∫ z, cutoff A η (w+σ•z) *
      (∑ α ∈ S, (c α / σ^order α)*hermiteMulti α z) ∂standardGaussian d p := by
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl; intro α _
    unfold jet
    calc
      _ = (c α / σ ^ order α) * (∫ z, cutoff A η (w+σ•z) * hermiteMulti α z ∂standardGaussian d p) := by ring
      _ = _ := by rw [← integral_const_mul]; apply integral_congr_ae; exact ae_of_all _ fun z => by ring
  · intro α _
    convert (jet_integrable A hη σ α w).const_mul (c α / σ^order α) using 1
    funext z; ring

/-- The centred polynomial estimate (24). -/
theorem jet_mean_bound (A : Set (Vec d p)) {η : ℝ} (hη : 0 < η) (σ : ℝ)
    (S : Finset (Multi d)) (c : Multi d → ℝ) (hS : 0 ∉ S) (w : Vec d p) :
    |∑ α ∈ S, c α * jet A η σ α w| ≤ 1/2 *
      Real.sqrt (∑ α ∈ S, (c α / σ^order α)^2 * factorial α) := by
  have h := hermite_weighted_bound S (fun α => c α / σ^order α)
    (fun z => cutoff A η (w+σ•z) - 1/2)
    (((cutoff_continuous A η).comp (by fun_prop)).sub continuous_const).measurable
    (C := 1/2) (by norm_num) (fun z => by have h := cutoff_range A hη (w+σ•z); exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩)
  have hi (α : Multi d) : Integrable (fun z => c α / σ^order α * hermiteMulti α z) (standardGaussian d p) := (hermite_integrable α).const_mul _
  have hi' : Integrable (fun z => cutoff A η (w+σ•z) * ∑ α ∈ S, c α / σ^order α * hermiteMulti α z) (standardGaussian d p) := by
    simp_rw [Finset.mul_sum]; apply integrable_finset_sum; intro α _
    convert (jet_integrable A hη σ α w).const_mul (c α / σ^order α) using 1; funext z; ring
  have hm : (∫ z, ∑ α ∈ S, c α / σ^order α * hermiteMulti α z ∂standardGaussian d p) = 0 := by
    rw [integral_finset_sum S fun α _ => hi α]
    apply Finset.sum_eq_zero; intro α hα
    rw [integral_const_mul, hermite_mean α (fun he => hS (he ▸ hα)), mul_zero]
  rw [show (∫ z, (cutoff A η (w+σ•z)-1/2) * (∑ α ∈ S, c α / σ^order α * hermiteMulti α z) ∂standardGaussian d p) =
      ∑ α ∈ S, c α * jet A η σ α w from ?_] at h
  · exact h
  · simp_rw [sub_mul]
    rw [integral_sub hi' ((integrable_finset_sum S fun α _ => hi α).const_mul _), integral_const_mul, hm, mul_zero, sub_zero, jet_sum_integral A hη σ S c w]

theorem jet_difference_bound (A : Set (Vec d p)) {η γ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (σ : ℝ) (S : Finset (Multi d)) (c : Multi d → ℝ) (w x : Vec d p) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    |∑ α ∈ S, c α * (jet A η σ α (w+t•x) - jet A η σ α w)| ≤
      (‖x‖^γ / η^γ) * Real.sqrt (∑ α ∈ S, (c α / σ^order α)^2 * factorial α) := by
  have h := hermite_weighted_bound S (fun α => c α / σ^order α)
    (fun z => cutoff A η (w+t•x+σ•z) - cutoff A η (w+σ•z))
    (((cutoff_continuous A η).comp (by fun_prop)).sub ((cutoff_continuous A η).comp (by fun_prop))).measurable
    (C := ‖x‖^γ / η^γ) (by positivity) (fun z => by
      have h := cutoff_holder A hη hγ hγ' (w+t•x+σ•z) (w+σ•z)
      rw [dist_add_right, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at h
      refine h.trans (div_le_div_of_nonneg_right (Real.rpow_le_rpow (mul_nonneg ht.1 (norm_nonneg x)) ?_ hγ.le) (by positivity))
      simpa using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x))
  have hi (v : Vec d p) : Integrable (fun z => cutoff A η (v+σ•z) * ∑ α ∈ S, c α / σ^order α * hermiteMulti α z) (standardGaussian d p) := by
    simp_rw [Finset.mul_sum]; apply integrable_finset_sum; intro α _
    convert (jet_integrable A hη σ α v).const_mul (c α / σ^order α) using 1; funext z; ring
  simp_rw [sub_mul] at h
  rw [integral_sub (hi _) (hi _), ← jet_sum_integral A hη σ S c (w+t•x), ← jet_sum_integral A hη σ S c w] at h
  simpa only [mul_sub, Finset.sum_sub_distrib] using h

theorem jet_square_scale (S : Finset (Multi d)) (c : Multi d → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (l : ℕ) (hS : ∀ α ∈ S, order α = l) :
    Real.sqrt (∑ α ∈ S, (c α / σ^order α)^2 * factorial α) =
      Real.sqrt (∑ α ∈ S, c α^2 * factorial α) / σ^l := by
  have he : (∑ α ∈ S, (c α / σ^order α)^2 * factorial α) = (∑ α ∈ S, c α^2 * factorial α) / (σ^l)^2 := by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro α hα; rw [hS α hα]; ring
  rw [he, Real.sqrt_div (Finset.sum_nonneg fun α _ => mul_nonneg (sq_nonneg _) (factorial_pos _).le), Real.sqrt_sq (pow_nonneg hσ.le _)]

theorem polynomial_taylor_bound (A : Set (Vec d p)) (hA : Bornology.IsBounded A) {η σ γ : ℝ}
    (hη : 0 < η) (hσ : 0 < σ) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (k : ℕ) (w x : Vec d p) :
    |smooth A η σ (w+x) - ∑ l ∈ Finset.range (k+1), ∑ ν ∈ indices d l, monomial ν x / factorial ν * jet A η σ ν w| ≤
      euclidean x^k * ‖x‖^γ / (Real.sqrt (k ! : ℝ) * σ^k * η^γ) := by
  obtain ⟨t, ht, he⟩ := jet_taylor A hA hη hσ {0} (fun _ => 1) k w x
  simp only [Finset.sum_singleton, one_mul, zero_add, jet_zero] at he
  rw [he]
  have h := jet_difference_bound A hη hγ hγ' σ (indices d k) (fun α => monomial α x / factorial α) w x t ht
  have hsc := jet_square_scale (indices d k) (fun α => monomial α x / factorial α) hσ k (fun α => mem_indices.mp)
  rw [hsc] at h
  have he' : (∑ α ∈ indices d k, (monomial α x / factorial α)^2 * factorial α) = ∑ α ∈ indices d k, monomial α x^2 / factorial α := by
    apply Finset.sum_congr rfl; intro α _; have hh := (factorial_pos α).ne'; field_simp
  rw [he', monomial_square_sum, Real.sqrt_div (pow_nonneg (show 0 ≤ euclidean x from norm_nonneg _) _), mul_comm 2 k, pow_mul, Real.sqrt_sq (pow_nonneg (show 0 ≤ euclidean x from norm_nonneg _) _)] at h
  convert h using 1 <;> ring

/-- Regrouping the homogenization remainder according to the total multi-index. -/
theorem jet_convolution_sum (A : Set (Vec d p)) (η σ : ℝ) (l r : ℕ) (a b : Multi d → ℝ) (w v : Vec d p) :
    (∑ α ∈ indices d l, ∑ ν ∈ indices d r, a α * b ν * (jet A η σ (α+ν) w - jet A η σ (α+ν) v)) =
      ∑ θ ∈ indices d (l+r), coefficientConvolution l r a b θ * (jet A η σ θ w - jet A η σ θ v) := by
  rw [← Finset.sum_product (f := fun z : Multi d × Multi d => a z.1*b z.2*(jet A η σ (z.1+z.2) w - jet A η σ (z.1+z.2) v))]
  symm
  simp only [coefficientConvolution, Finset.sum_mul]
  unfold fiber
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : Multi d × Multi d => z.1+z.2)
    (fun z hz => by have hz' := Finset.mem_product.mp hz; rw [mem_indices, order_add, mem_indices.mp hz'.1, mem_indices.mp hz'.2])]
  apply Finset.sum_congr rfl
  intro θ _
  apply Finset.sum_congr rfl
  intro z hz
  rw [(Finset.mem_filter.mp hz).2]

/-- Taylor estimate for the derivative polynomial in (25)–(28). -/
theorem homogenization_taylor_bound (A : Set (Vec d p)) (hA : Bornology.IsBounded A) {η σ γ : ℝ}
    (hη : 0 < η) (hσ : 0 < σ) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (l r : ℕ) (a : Multi d → ℝ) (w x : Vec d p) :
    |(∑ α ∈ indices d l, a α * jet A η σ α (w+x)) -
      (∑ j ∈ Finset.range (r+1), ∑ α ∈ indices d l, ∑ ν ∈ indices d j, a α * (monomial ν x / factorial ν) * jet A η σ (α+ν) w)| ≤
        (2/σ)^(l+r) * Real.sqrt (∑ α ∈ indices d l, a α^2 * factorial α) *
        (euclidean x^r * ‖x‖^γ / (Real.sqrt (r ! : ℝ) * η^γ)) := by
  obtain ⟨t, ht, he⟩ := jet_taylor A hA hη hσ (indices d l) a r w x
  rw [he, jet_convolution_sum A η σ l r a (fun ν => monomial ν x / factorial ν)]
  let b := fun ν => monomial ν x / factorial ν
  let c := coefficientConvolution l r a b
  have h := jet_difference_bound A hη hγ hγ' σ (indices d (l+r)) c w x t ht
  rw [jet_square_scale _ _ hσ (l+r) (fun α => mem_indices.mp)] at h
  refine h.trans ?_
  have hcs := Real.sqrt_le_sqrt (coefficientConvolution_bound l r a b)
  rw [mul_comm 2 (l+r), pow_mul, mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul (Finset.sum_nonneg fun α _ => mul_nonneg (sq_nonneg _) (factorial_pos _).le)] at hcs
  have he' : (∑ ν ∈ indices d r, b ν^2 * factorial ν) = ∑ ν ∈ indices d r, monomial ν x^2 / factorial ν := by
    apply Finset.sum_congr rfl; intro ν _; dsimp [b]; have hh := (factorial_pos ν).ne'; field_simp
  rw [he', monomial_square_sum, Real.sqrt_div (pow_nonneg (show 0 ≤ euclidean x from norm_nonneg _) _), mul_comm 2 r, pow_mul, Real.sqrt_sq (pow_nonneg (show 0 ≤ euclidean x from norm_nonneg _) _)] at hcs
  calc
    _ ≤ ‖x‖^γ / η^γ * (((2:ℝ)^(l+r) * (Real.sqrt (∑ α ∈ indices d l, a α^2*factorial α) * (euclidean x^r / Real.sqrt (r ! : ℝ)))) / σ^(l+r)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcs (by positivity)) (by positivity)
    _ = _ := by rw [div_pow]; ring

end Remainders


section Moments
variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem euclidean_nonneg (x : Vec d p) : 0 ≤ euclidean x := norm_nonneg _

theorem euclidean_continuous : Continuous (euclidean (d := d) (p := p)) :=
  continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (PiLp.continuous_ofLp p _))

theorem coord_le_euclidean (x : Vec d p) (j : Fin d) : |x.ofLp j| ≤ euclidean x := by
  exact PiLp.norm_apply_le (WithLp.toLp 2 x.ofLp) j

theorem norm_le_dimension_euclidean (x : Vec d p) : ‖x‖ ≤ d * euclidean x := by
  have hx : x = ∑ j : Fin d, WithLp.toLp p (Pi.single j (x.ofLp j)) := by
    apply WithLp.ofLp_injective
    simp only [map_sum]
    ext j
    simp [WithLp.ofLp_sum, Pi.single_apply, Finset.sum_ite_eq']
  calc
    ‖x‖ = ‖∑ j : Fin d, WithLp.toLp p (Pi.single j (x.ofLp j))‖ := congrArg norm hx
    _ ≤ ∑ j : Fin d, ‖(WithLp.toLp p (Pi.single j (x.ofLp j)) : Vec d p)‖ := norm_sum_le univ (fun j : Fin d => WithLp.toLp p (Pi.single j (x.ofLp j)))
    _ ≤ ∑ _j : Fin d, euclidean x := Finset.sum_le_sum fun j _ => by simpa only [PiLp.norm_toLp_single, Real.norm_eq_abs] using coord_le_euclidean x j
    _ = _ := by simp

theorem monomial_bound (α : Multi d) (x : Vec d p) : |monomial α x| ≤ euclidean x^order α := by
  rw [monomial, Finset.abs_prod, order, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [abs_pow]
  exact Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => pow_le_pow_left₀ (abs_nonneg _) (coord_le_euclidean x j) _

theorem monomial_continuous (α : Multi d) : Continuous (monomial (p := p) α) := by
  unfold monomial
  apply continuous_finset_prod
  intro j _
  exact ((continuous_apply j).comp (PiLp.continuous_ofLp p _)).pow _

private theorem rpow_lower_order {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hab : a ≤ b) : x^a ≤ 1+x^b := by
  by_cases hx' : x ≤ 1
  · have h : x^a ≤ 1 := by simpa using Real.rpow_le_rpow hx hx' ha
    linarith [Real.rpow_nonneg hx b]
  · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx') hab).trans (by linarith)

theorem monomial_integrable_of_moment (μ : Measure (Vec d p)) [IsProbabilityMeasure μ]
    {q : ℝ} (h : Integrable (fun x => euclidean x ^ q) μ) (α : Multi d) (ha : (order α : ℝ) ≤ q) :
    Integrable (monomial α) μ := by
  apply ((integrable_const (1 : ℝ)).add h).mono (monomial_continuous α).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_of_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (euclidean_nonneg x) q))]
    refine (monomial_bound α x).trans ?_
    rw [← Real.rpow_natCast]; exact rpow_lower_order (euclidean_nonneg x) (by positivity) ha

def momentCost (a : ℕ) (γ : ℝ) (x : Vec d p) : ℝ := euclidean x^a * ‖x‖^γ / Real.sqrt (a ! : ℝ)

theorem momentCost_nonneg (a : ℕ) (γ : ℝ) (x : Vec d p) : 0 ≤ momentCost a γ x := by unfold momentCost; exact div_nonneg (mul_nonneg (pow_nonneg (euclidean_nonneg x) _) (Real.rpow_nonneg (norm_nonneg _) _)) (Real.sqrt_nonneg _)

theorem momentCost_integrable (μ : Measure (Vec d p)) [IsProbabilityMeasure μ] {q γ : ℝ}
    (h : Integrable (fun x => euclidean x^q) μ) (hγ : 0 ≤ γ) (a : ℕ) (ha : (a : ℝ)+γ ≤ q) : Integrable (momentCost a γ) μ := by
  apply (((integrable_const (1:ℝ)).add h).const_mul ((d:ℝ)^γ / Real.sqrt (a ! : ℝ))).mono
  · apply Continuous.aestronglyMeasurable
    unfold momentCost
    exact (((euclidean_continuous.pow a).mul (continuous_norm.rpow_const (fun _ => Or.inr hγ))).div_const _)
  · exact ae_of_all _ fun x => by
      change ‖momentCost a γ x‖ ≤ ‖(d:ℝ)^γ / Real.sqrt (a ! : ℝ) * (1+euclidean x^q)‖
      rw [Real.norm_of_nonneg (momentCost_nonneg a γ x), Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)) (add_nonneg zero_le_one (Real.rpow_nonneg (euclidean_nonneg x) q)))]
      unfold momentCost
      have h1 := Real.rpow_le_rpow (norm_nonneg x) (norm_le_dimension_euclidean x) hγ
      rw [Real.mul_rpow (by positivity) (euclidean_nonneg x)] at h1
      calc
        _ ≤ euclidean x^a * ((d:ℝ)^γ * euclidean x^γ) / Real.sqrt (a ! : ℝ) := by gcongr; exact pow_nonneg (euclidean_nonneg _) _
        _ = (d:ℝ)^γ / Real.sqrt (a ! : ℝ) * euclidean x^((a:ℝ)+γ) := by rw [Real.rpow_add_of_nonneg (euclidean_nonneg x) (by positivity : 0 ≤ (a:ℝ)) hγ, Real.rpow_natCast]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_lower_order (euclidean_nonneg x) (by positivity) ha) (by positivity)

theorem beta_eq_momentCost (μ ν : Measure (Vec d p)) (a : ℕ) (γ : ℝ) :
    beta μ ν a γ = (∫ x, momentCost a γ x ∂μ) + ∫ x, momentCost a γ x ∂ν := by
  unfold beta momentCost
  simp only [div_eq_mul_inv, integral_mul_const]; ring

end Moments

section Law
variable {E : Type*} [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]

/-- A probability law, equipped with multiplication by additive convolution. -/
def Law (E : Type*) [MeasurableSpace E] := {μ : Measure E // IsProbabilityMeasure μ}

instance (L : Law E) : IsProbabilityMeasure L.val := L.property

instance : CommMonoid (Law E) where
  one := ⟨Measure.dirac 0, inferInstance⟩
  mul a b := ⟨a.val ∗ b.val, inferInstance⟩
  one_mul a := Subtype.ext (Measure.dirac_zero_conv a.val)
  mul_one a := Subtype.ext (Measure.conv_dirac_zero a.val)
  mul_assoc a b c := Subtype.ext (Measure.conv_assoc a.val b.val c.val)
  mul_comm a b := Subtype.ext (Measure.conv_comm a.val b.val)

@[simp] theorem law_one_val : (1 : Law E).val = Measure.dirac 0 := rfl
@[simp] theorem law_mul_val (a b : Law E) : (a*b).val = a.val ∗ b.val := rfl

end Law

section LawSum
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem law_prod_sum {n : ℕ} (L : Fin n → Law E) :
    (∏ i, L i).val = (Measure.pi fun i => (L i).val).map (fun x => ∑ i, x i) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero, law_one_val]
    have h : (fun x : Fin 0 → E => ∑ i, x i) = fun _ => (0:E) := by funext x; simp
    rw [h, Measure.map_const]; simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, law_mul_val, ih]
    have he := (measurePreserving_piFinSuccAbove (fun i => (L i).val) 0)
    have h := he.map_eq
    let f : E × (Fin n → E) → E := fun z => z.1 + ∑ i, z.2 i
    have hf : Measurable f := by dsimp [f]; fun_prop
    have hcomp : (fun x : Fin (n+1) → E => ∑ i, x i) = f ∘ MeasurableEquiv.piFinSuccAbove (fun _ => E) 0 := by
      funext x; simp [f, Function.comp_def, MeasurableEquiv.piFinSuccAbove_apply, Fin.sum_univ_succ, Fin.tail]
    rw [hcomp, ← Measure.map_map hf he.measurable, h]
    unfold Measure.conv
    have hprod := Measure.map_prod_map (f := id) (g := fun x : Fin n → E => ∑ i, x i) (L 0).val (Measure.pi fun i => (L i.succ).val) measurable_id (by fun_prop)
    rw [Measure.map_id] at hprod
    rw [hprod, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [f, Function.comp_def]

end LawSum


section IntegratingTaylor
variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

def BoundedContinuous (f : Vec d p → ℝ) : Prop := Continuous f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C

theorem BoundedContinuous.integrable {f : Vec d p → ℝ} (hf : BoundedContinuous f)
    (μ : Measure (Vec d p)) [IsProbabilityMeasure μ] : Integrable f μ := by
  obtain ⟨C,hC⟩ := hf.2
  exact Integrable.of_bound hf.1.aestronglyMeasurable C (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hC x)

theorem bounded_smooth (A : Set (Vec d p)) {η : ℝ} (hη : 0 < η) (σ : ℝ) : BoundedContinuous (smooth A η σ) :=
  ⟨smooth_continuous A hη σ, 1, fun x => by rw [abs_of_nonneg (smooth_range A hη σ x).1]; exact (smooth_range A hη σ x).2⟩

theorem bounded_jet (A : Set (Vec d p)) {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (α : Multi d) : BoundedContinuous (jet A η σ α) :=
  ⟨jet_continuous A hη σ α, _, jet_bound A hη hσ α⟩

theorem bounded_jet_poly (A : Set (Vec d p)) {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ)
    (S : Finset (Multi d)) (a : Multi d → ℝ) (ν : Multi d) :
    BoundedContinuous (fun w => ∑ α ∈ S, a α * jet A η σ (α+ν) w) := by
  constructor
  · exact continuous_finset_sum S fun α _ => continuous_const.mul (jet_continuous A hη σ _)
  · refine ⟨∑ α ∈ S, |a α| * (Real.sqrt (factorial (α+ν)) / σ^order (α+ν)), fun x => ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (jet_bound A hη hσ _ _) (abs_nonneg _)

def moment {d : ℕ} {p : ℝ≥0∞} (μ : Measure (Vec d p)) (α : Multi d) := ∫ x, monomial α x ∂μ

theorem moment_zero (μ : Measure (Vec d p)) [IsProbabilityMeasure μ] : moment μ 0 = 1 := by simp [moment]

def taylorPolynomialIntegral (J : Multi d → Vec d p → ℝ) (ρ μ : Measure (Vec d p)) (k : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (k+1), ∑ α ∈ indices d l, moment μ α / factorial α * ∫ w, J α w ∂ρ

/-- Integrating a deterministic Taylor remainder over independent summands. -/
theorem conv_taylor (ρ μ : Measure (Vec d p)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (F : Vec d p → ℝ) (J : Multi d → Vec d p → ℝ) (k : ℕ) {γ q C : ℝ}
    (hγ : 0 ≤ γ) (hq : (k : ℝ)+γ ≤ q) (hC : 0 ≤ C)
    (hm : Integrable (fun x => euclidean x ^ q) μ) (hF : BoundedContinuous F) (hJ : ∀ α, BoundedContinuous (J α))
    (hTaylor : ∀ w x, |F (w+x) - ∑ l ∈ Finset.range (k+1), ∑ α ∈ indices d l, monomial α x / factorial α * J α w| ≤ C * momentCost k γ x) :
    |(∫ w, F w ∂(ρ ∗ μ)) - taylorPolynomialIntegral J ρ μ k| ≤ C * ∫ x, momentCost k γ x ∂μ := by
  let P : Measure (Vec d p × Vec d p) := ρ.prod μ
  have hmono (l : ℕ) (hl : l ∈ Finset.range (k+1)) (α : Multi d) (hα : α ∈ indices d l) : Integrable (monomial α) μ := by
    apply monomial_integrable_of_moment μ hm
    rw [mem_indices.mp hα]
    have hl' := Finset.mem_range.mp hl
    have hh : (l:ℝ) ≤ k := by exact_mod_cast (show l ≤ k by omega)
    linarith
  have hi (l : ℕ) (hl : l ∈ Finset.range (k+1)) (α : Multi d) (hα : α ∈ indices d l) :
      Integrable (fun z : Vec d p × Vec d p => monomial α z.2 / factorial α * J α z.1) P := by
    convert (hJ α).integrable ρ |>.mul_prod ((hmono l hl α hα).div_const (factorial α)) using 1
    funext z; ring
  have hiPoly : Integrable (fun z : Vec d p × Vec d p => ∑ l ∈ Finset.range (k+1), ∑ α ∈ indices d l, monomial α z.2 / factorial α * J α z.1) P :=
    integrable_finset_sum _ fun l hl => integrable_finset_sum _ fun α hα => hi l hl α hα
  have hiF : Integrable (fun z : Vec d p × Vec d p => F (z.1+z.2)) P := by
    obtain ⟨B,hB⟩ := hF.2
    apply Integrable.of_bound (hF.1.comp (by fun_prop)).aestronglyMeasurable B
    exact ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hB (z.1+z.2)
  have hcost : Integrable (fun z : Vec d p × Vec d p => C * momentCost k γ z.2) P := by
    convert (integrable_const C (μ := ρ)).mul_prod (momentCost_integrable μ hm hγ k hq) using 1
  have heF : (∫ w, F w ∂(ρ ∗ μ)) = ∫ z, F (z.1+z.2) ∂P := by
    unfold Measure.conv
    rw [integral_map (by fun_prop) hF.1.aestronglyMeasurable]
  have hePoly : taylorPolynomialIntegral J ρ μ k =
      ∫ z : Vec d p × Vec d p, ∑ l ∈ Finset.range (k+1), ∑ α ∈ indices d l, monomial α z.2 / factorial α * J α z.1 ∂P := by
    unfold taylorPolynomialIntegral
    rw [integral_finset_sum _ (fun l hl => integrable_finset_sum _ (fun α hα => hi l hl α hα))]
    apply Finset.sum_congr rfl
    intro l hl
    rw [integral_finset_sum _ (hi l hl)]
    apply Finset.sum_congr rfl; intro α hα
    calc
      _ = (∫ w, J α w ∂ρ) * (∫ x, monomial α x / factorial α ∂μ) := by unfold moment; rw [integral_div]; ring
      _ = _ := by rw [← integral_prod_mul]; apply integral_congr_ae; exact ae_of_all _ fun z => by ring
  rw [heF, hePoly, ← integral_sub hiF hiPoly]
  calc
    _ ≤ ∫ z : Vec d p × Vec d p, |F (z.1+z.2) - ∑ l ∈ Finset.range (k+1), ∑ α ∈ indices d l, monomial α z.2 / factorial α * J α z.1| ∂P := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := P) (fun z => F (z.1+z.2) - ∑ l ∈ Finset.range (k+1), ∑ α ∈ indices d l, monomial α z.2 / factorial α * J α z.1)
    _ ≤ ∫ z : Vec d p × Vec d p, C * momentCost k γ z.2 ∂P := integral_mono (hiF.sub hiPoly).abs hcost fun z => hTaylor z.1 z.2
    _ = _ := by
      change (∫ z, (fun _ : Vec d p => C) z.1 * momentCost k γ z.2 ∂ρ.prod μ) = _
      exact (integral_prod_mul (μ := ρ) (ν := μ) (fun _ : Vec d p => C) (momentCost k γ)).trans (by simp)

/-- One replacement step, including the moment discrepancy polynomial. -/
theorem conv_taylor_difference (ρ μ ν : Measure (Vec d p)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : Vec d p → ℝ) (J : Multi d → Vec d p → ℝ) (k : ℕ) {γ q C : ℝ}
    (hγ : 0 ≤ γ) (hq : (k : ℝ)+γ ≤ q) (hC : 0 ≤ C)
    (hm : Integrable (fun x => euclidean x ^ q) μ) (hn : Integrable (fun x => euclidean x ^ q) ν)
    (hF : BoundedContinuous F) (hJ : ∀ α, BoundedContinuous (J α))
    (hTaylor : ∀ w x, |F (w+x) - ∑ l ∈ Finset.range (k+1), ∑ α ∈ indices d l, monomial α x / factorial α * J α w| ≤ C * momentCost k γ x) :
    |(∫ w, F w ∂(ρ ∗ μ)) - (∫ w, F w ∂(ρ ∗ ν)) -
      (∑ l ∈ Finset.Icc 1 k, ∑ α ∈ indices d l, delta μ ν α / factorial α * ∫ w, J α w ∂ρ)| ≤ C * beta μ ν k γ := by
  have hx := conv_taylor ρ μ F J k hγ hq hC hm hF hJ hTaylor
  have hy := conv_taylor ρ ν F J k hγ hq hC hn hF hJ hTaylor
  have he : taylorPolynomialIntegral J ρ μ k - taylorPolynomialIntegral J ρ ν k =
      ∑ l ∈ Finset.Icc 1 k, ∑ α ∈ indices d l, delta μ ν α / factorial α * ∫ w, J α w ∂ρ := by
    unfold taylorPolynomialIntegral
    rw [← Finset.sum_sub_distrib]
    have hr : Finset.range (k+1) = insert 0 (Finset.Icc 1 k) := by ext l; simp; omega
    rw [hr, Finset.sum_insert (by simp)]
    simp only [indices_zero, Finset.sum_singleton, moment_zero, sub_self, zero_add]
    apply Finset.sum_congr rfl; intro l _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro α _
    unfold moment delta; ring
  rw [← he]
  have h := abs_sub_le ((∫ w, F w ∂(ρ ∗ μ)) - taylorPolynomialIntegral J ρ μ k) 0 ((∫ w, F w ∂(ρ ∗ ν)) - taylorPolynomialIntegral J ρ ν k)
  simp only [sub_zero, zero_sub, abs_neg] at h
  rw [show ((∫ w, F w ∂(ρ ∗ μ)) - (∫ w, F w ∂(ρ ∗ ν)) - (taylorPolynomialIntegral J ρ μ k - taylorPolynomialIntegral J ρ ν k)) =
      ((∫ w, F w ∂(ρ ∗ μ)) - taylorPolynomialIntegral J ρ μ k) - ((∫ w, F w ∂(ρ ∗ ν)) - taylorPolynomialIntegral J ρ ν k) by ring]
  rw [beta_eq_momentCost, mul_add]
  exact h.trans (add_le_add hx hy)

end IntegratingTaylor


section PermutationInterpolation
variable {n : ℕ} {M : Type*} [CommMonoid M]

def mixed (X Y : Fin n → M) (π : Equiv.Perm (Fin n)) (r : ℕ) : M :=
  ∏ i, if (π i).val < r then X i else Y i

def leave (X Y : Fin n → M) (π : Equiv.Perm (Fin n)) (i : Fin n) : M :=
  ∏ j ∈ univ.erase i, if π j < π i then X j else Y j

def common (X Y : Fin n → M) (π : Equiv.Perm (Fin n)) (i j : Fin n) : M :=
  ∏ a ∈ (univ.erase i).erase j, if π a < π i then X a else Y a

theorem mixed_zero (X Y : Fin n → M) (π : Equiv.Perm (Fin n)) : mixed X Y π 0 = ∏ i, Y i := by simp [mixed]

theorem mixed_full (X Y : Fin n → M) (π : Equiv.Perm (Fin n)) : mixed X Y π n = ∏ i, X i := by simp [mixed, Fin.is_lt]

theorem mixed_leave_Y (X Y : Fin n → M) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    mixed X Y π (π i).val = leave X Y π i * Y i := by
  unfold mixed leave
  rw [← Finset.prod_erase_mul univ (fun j => if (π j).val < (π i).val then X j else Y j) (mem_univ i)]
  simp only [lt_self_iff_false, if_false]
  rfl

theorem mixed_leave_X (X Y : Fin n → M) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    mixed X Y π ((π i).val+1) = leave X Y π i * X i := by
  unfold mixed leave
  rw [← Finset.prod_erase_mul univ (fun j => if (π j).val < (π i).val+1 then X j else Y j) (mem_univ i)]
  simp only [Nat.lt_succ_self, if_pos]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hne : (π j).val ≠ (π i).val := fun h => (Finset.mem_erase.mp hj).1 (π.injective (Fin.ext h))
  have hiff : (π j).val < (π i).val + 1 ↔ π j < π i := by simp only [Fin.lt_def]; omega
  by_cases hh : π j < π i <;> simp [hiff, hh]

/-- The telescoping identity (20) before averaging over orders. -/
theorem permutation_telescope (X Y : Fin n → M) (F : M → ℝ) (π : Equiv.Perm (Fin n)) :
    F (∏ i, X i) - F (∏ i, Y i) = ∑ i, (F (leave X Y π i * X i) - F (leave X Y π i * Y i)) := by
  simp_rw [← mixed_leave_X, ← mixed_leave_Y]
  rw [← Equiv.sum_comp π.symm (fun i => F (mixed X Y π ((π i).val+1)) - F (mixed X Y π (π i).val))]
  simp only [Equiv.apply_symm_apply]
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => F (mixed X Y π (r+1)) - F (mixed X Y π r))]
  rw [Finset.sum_range_sub (fun r : ℕ => F (mixed X Y π r))]
  rw [mixed_zero, mixed_full]

theorem leave_common (X Y : Fin n → M) (π : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    leave X Y π i = common X Y π i j * (if π j < π i then X j else Y j) := by
  unfold leave common
  rw [Finset.prod_erase_mul _ _ (by simp [Ne.symm hij] : j ∈ univ.erase i)]

theorem common_swap (X Y : Fin n → M) (π : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    common X Y (π * Equiv.swap i j) j i = common X Y π i j := by
  unfold common
  have he : (univ.erase j : Finset (Fin n)).erase i = (univ.erase i).erase j := by ext a; simp [and_comm]
  rw [he]
  apply Finset.prod_congr rfl
  intro a ha
  have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
  have haj : a ≠ j := (Finset.mem_erase.mp ha).1
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hai haj]

theorem leave_swap (X Y : Fin n → M) (π : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    leave X Y (π * Equiv.swap i j) j = common X Y π i j * (if π j < π i then X i else Y i) := by
  rw [leave_common X Y _ hij.symm, common_swap X Y π hij]
  simp [Equiv.Perm.mul_apply]

end PermutationInterpolation

section Average
variable {I : Type*} [Fintype I] [Nonempty I]

def average (f : I → ℝ) : ℝ := (∑ i, f i) / Fintype.card I

theorem card_pos_real (I : Type*) [Fintype I] [Nonempty I] : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos

@[simp] theorem average_const (C : ℝ) : average (fun _ : I => C) = C := by
  unfold average; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [(card_pos_real I).ne']

theorem average_add (f g : I → ℝ) : average (fun i => f i + g i) = average f + average g := by simp [average, Finset.sum_add_distrib, add_div]
theorem average_sub (f g : I → ℝ) : average (fun i => f i - g i) = average f - average g := by simp [average, Finset.sum_sub_distrib, sub_div]
theorem average_mul_const (C : ℝ) (f : I → ℝ) : average (fun i => C * f i) = C * average f := by simp [average, ← Finset.mul_sum]; ring
theorem average_sum {ι : Type*} (s : Finset ι) (f : I → ι → ℝ) : average (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, average (fun i => f i j) := by
  unfold average; rw [Finset.sum_comm, Finset.sum_div]
theorem average_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : average f ≤ average g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (card_pos_real I).le

theorem average_equiv (e : I ≃ I) (f : I → ℝ) : average (fun i => f (e i)) = average f := by
  unfold average; rw [e.sum_comp]

theorem average_swap_half {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a b : ℝ) :
    average (fun π : Equiv.Perm (Fin n) => if π j < π i then a else b) = (a+b)/2 := by
  let f := fun π : Equiv.Perm (Fin n) => if π j < π i then a else b
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulRight (Equiv.swap i j)
  have he := average_equiv e f
  have hs : ∀ π, f π + f (e π) = a+b := by
    intro π
    change (if π j < π i then a else b) + (if (π * Equiv.swap i j) j < (π * Equiv.swap i j) i then a else b) = a+b
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rcases lt_or_gt_of_ne (fun he => hij (π.injective he)) with h | h
    · simp [h, not_lt_of_ge h.le] <;> ring
    · simp [h, not_lt_of_ge h.le] <;> ring
  have hh := average_add f (fun π => f (e π))
  have hf : (fun π => f π + f (e π)) = fun _ => a+b := funext hs
  rw [hf, average_const, he] at hh
  change average f = _; linarith

end Average


section LindebergSteps
variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

def expectJet (A : Set (Vec d p)) (η σ : ℝ) (α : Multi d) (ρ : Law (Vec d p)) : ℝ :=
  ∫ w, jet A η σ α w ∂ρ.val

def expectSmooth (A : Set (Vec d p)) (η σ : ℝ) (ρ : Law (Vec d p)) : ℝ := ∫ w, smooth A η σ w ∂ρ.val

def derivativePolynomial (A : Set (Vec d p)) (η σ : ℝ) (l : ℕ) (a : Multi d → ℝ) (ρ : Law (Vec d p)) : ℝ :=
  ∑ α ∈ indices d l, a α * expectJet A η σ α ρ

theorem replacement (A : Set (Vec d p)) (hA : Bornology.IsBounded A) {η σ γ : ℝ}
    (hη : 0 < η) (hσ : 0 < σ) (hγ : 0 < γ) (hγ' : γ ≤ 1) (k : ℕ)
    (ρ X Y : Law (Vec d p))
    (hX : Integrable (fun x => euclidean x^((k:ℝ)+γ)) X.val)
    (hY : Integrable (fun x => euclidean x^((k:ℝ)+γ)) Y.val) :
    expectSmooth A η σ (ρ*X) - expectSmooth A η σ (ρ*Y) ≤
      (∑ l ∈ Finset.Icc 1 k, derivativePolynomial A η σ l (fun α => delta X.val Y.val α / factorial α) ρ) +
        beta X.val Y.val k γ / (σ^k*η^γ) := by
  have h := conv_taylor_difference ρ.val X.val Y.val (smooth A η σ) (jet A η σ) k
    hγ.le le_rfl (C := (σ^k*η^γ)⁻¹) (by positivity) hX hY (bounded_smooth A hη σ) (bounded_jet A hη hσ)
    (fun w x => by convert polynomial_taylor_bound A hA hη hσ hγ hγ' k w x using 1; unfold momentCost; ring)
  have hh := le_trans (le_abs_self _) h
  unfold expectSmooth derivativePolynomial expectJet
  simp only [law_mul_val]
  rw [div_eq_mul_inv, mul_comm (beta X.val Y.val k γ)]
  linarith

/-- A replacement whose lower-order moments coincide, applied to a derivative polynomial. -/
theorem matching_replacement (A : Set (Vec d p)) (hA : Bornology.IsBounded A) {η σ γ : ℝ}
    (hη : 0 < η) (hσ : 0 < σ) (hγ : 0 < γ) (hγ' : γ ≤ 1) (l r k : ℕ) (hr : r ≤ k)
    (a : Multi d → ℝ) (ρ U V : Law (Vec d p))
    (hU : Integrable (fun x => euclidean x^((k:ℝ)+γ)) U.val)
    (hV : Integrable (fun x => euclidean x^((k:ℝ)+γ)) V.val)
    (hm : ∀ α : Multi d, 1 ≤ order α → order α ≤ r → delta U.val V.val α = 0) :
    |derivativePolynomial A η σ l a (ρ*U) - derivativePolynomial A η σ l a (ρ*V)| ≤
      ((2/σ)^(l+r) * Real.sqrt (∑ α ∈ indices d l, a α^2 * factorial α) / η^γ) * beta U.val V.val r γ := by
  let J := fun ν w => ∑ α ∈ indices d l, a α * jet A η σ (α+ν) w
  let C := (2/σ)^(l+r) * Real.sqrt (∑ α ∈ indices d l, a α^2 * factorial α) / η^γ
  have hTaylor (w x : Vec d p) : |J 0 (w+x) - ∑ j ∈ Finset.range (r+1), ∑ ν ∈ indices d j, monomial ν x / factorial ν * J ν w| ≤ C * momentCost r γ x := by
    have h := homogenization_taylor_bound A hA hη hσ hγ hγ' l r a w x
    have he : (∑ j ∈ Finset.range (r+1), ∑ ν ∈ indices d j, monomial ν x / factorial ν * J ν w) =
      ∑ j ∈ Finset.range (r+1), ∑ α ∈ indices d l, ∑ ν ∈ indices d j, a α * (monomial ν x / factorial ν) * jet A η σ (α+ν) w := by
      apply Finset.sum_congr rfl; intro j _
      simp only [J, Finset.mul_sum]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro ν _; ring
    rw [he]; simp only [J, add_zero]
    convert h using 1; unfold C momentCost; ring
  have h := conv_taylor_difference ρ.val U.val V.val (J 0) J r hγ.le
    (show (r:ℝ)+γ ≤ (k:ℝ)+γ by exact add_le_add_left (by exact_mod_cast hr) _) (show 0 ≤ C by dsimp [C]; positivity)
    hU hV (bounded_jet_poly A hη hσ _ _ _) (fun ν => bounded_jet_poly A hη hσ _ _ ν) hTaylor
  have hz : (∑ j ∈ Finset.Icc 1 r, ∑ α ∈ indices d j, delta U.val V.val α / factorial α * ∫ w, J α w ∂ρ.val) = 0 := by
    apply Finset.sum_eq_zero; intro j hj; apply Finset.sum_eq_zero; intro α hα
    rw [hm α (by rw [mem_indices.mp hα]; exact (Finset.mem_Icc.mp hj).1) (by rw [mem_indices.mp hα]; exact (Finset.mem_Icc.mp hj).2), zero_div, zero_mul]
  rw [hz, sub_zero] at h
  have he (L : Law (Vec d p)) : (∫ w, J 0 w ∂L.val) = derivativePolynomial A η σ l a L := by
    simp only [J, add_zero, derivativePolynomial, expectJet]
    rw [integral_finset_sum _ (fun α _ => ((bounded_jet A hη hσ α).integrable L.val).const_mul (a α))]
    simp_rw [integral_const_mul]
  rw [← law_mul_val, ← law_mul_val, he, he] at h
  exact h

/-- The centred estimate survives integration against any probability law. -/
theorem mean_polynomial_law (A : Set (Vec d p)) {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ)
    (S : Finset (Multi d)) (c : Multi d → ℝ) (hS : 0 ∉ S) (ρ : Law (Vec d p)) :
    (∑ α ∈ S, c α * expectJet A η σ α ρ) ≤ 1/2 * Real.sqrt (∑ α ∈ S, (c α / σ^order α)^2 * factorial α) := by
  unfold expectJet
  simp_rw [← integral_const_mul]
  rw [← integral_finset_sum _ (fun α _ => ((bounded_jet A hη hσ α).integrable ρ.val).const_mul (c α))]
  calc
    _ ≤ ∫ _ : Vec d p, 1/2 * Real.sqrt (∑ α ∈ S, (c α / σ^order α)^2 * factorial α) ∂ρ.val :=
      integral_mono (integrable_finset_sum _ fun α _ => ((bounded_jet A hη hσ α).integrable ρ.val).const_mul (c α)) (integrable_const _) fun w =>
        (le_abs_self _).trans (jet_mean_bound A hη σ S c hS w)
    _ = _ := by simp

end LindebergSteps


section Homogenization
variable {n d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

def allIndices (d m k : ℕ) : Finset (Multi d) := (Finset.Icc (m+1) k).biUnion (indices d)

theorem mem_allIndices {m k : ℕ} {α : Multi d} : α ∈ allIndices d m k ↔ m+1 ≤ order α ∧ order α ≤ k := by
  simp [allIndices, mem_indices, and_comm]

theorem sum_allIndices {m k : ℕ} (f : Multi d → ℝ) :
    ∑ α ∈ allIndices d m k, f α = ∑ l ∈ Finset.Icc (m+1) k, ∑ α ∈ indices d l, f α := by
  apply Finset.sum_biUnion
  intro a ha b hb hab
  exact Finset.disjoint_left.mpr fun α hα hβ => hab ((mem_indices.mp hα).symm.trans (mem_indices.mp hβ))

theorem beta_nonneg (μ ν : Measure (Vec d p)) (a : ℕ) (γ : ℝ) : 0 ≤ beta μ ν a γ := by
  rw [beta_eq_momentCost]; exact add_nonneg (integral_nonneg (momentCost_nonneg _ _)) (integral_nonneg (momentCost_nonneg _ _))

theorem beta_four (X Y U V : Measure (Vec d p)) (r : ℕ) (γ : ℝ) :
    beta X U r γ + beta Y V r γ = beta X Y r γ + beta U V r γ := by simp only [beta_eq_momentCost]; ring

/-- The transposition argument for the second application of Taylor's theorem. -/
theorem homogenization_pair (A : Set (Vec d p)) (hA : Bornology.IsBounded A) {η σ γ : ℝ}
    (hη : 0 < η) (hσ : 0 < σ) (hγ : 0 < γ) (hγ' : γ ≤ 1) (l r k : ℕ) (hr : r ≤ k)
    (a : Multi d → ℝ) (X Y : Fin n → Law (Vec d p)) (i j : Fin n)
    (hX : ∀ i, Integrable (fun x => euclidean x^((k:ℝ)+γ)) (X i).val)
    (hY : ∀ i, Integrable (fun x => euclidean x^((k:ℝ)+γ)) (Y i).val)
    (hmX : ∀ α : Multi d, 1 ≤ order α → order α ≤ r → delta (X j).val (X i).val α = 0)
    (hmY : ∀ α : Multi d, 1 ≤ order α → order α ≤ r → delta (Y j).val (Y i).val α = 0) :
    average (fun π => derivativePolynomial A η σ l a (leave X Y π i) - derivativePolynomial A η σ l a (leave X Y π j)) ≤
    ((2/σ)^(l+r) * Real.sqrt (∑ α ∈ indices d l, a α^2 * factorial α) / η^γ) *
      ((beta (X i).val (Y i).val r γ + beta (X j).val (Y j).val r γ)/2) := by
  let C := (2/σ)^(l+r) * Real.sqrt (∑ α ∈ indices d l, a α^2 * factorial α) / η^γ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  by_cases hij : i=j
  · subst j; simp only [sub_self, average_const]; exact mul_nonneg hC (by positivity [beta_nonneg (X i).val (Y i).val r γ])
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulRight (Equiv.swap i j)
  let F := derivativePolynomial A η σ l a
  have he := average_equiv e (fun π => F (leave X Y π j))
  change average (fun π => F (leave X Y π i) - F (leave X Y π j)) ≤ C * _
  rw [average_sub, ← he, ← average_sub]
  have hle (π : Equiv.Perm (Fin n)) : F (leave X Y π i) - F (leave X Y (e π) j) ≤
      C * (if π j < π i then beta (X j).val (X i).val r γ else beta (Y j).val (Y i).val r γ) := by
    change F (leave X Y π i) - F (leave X Y (π * Equiv.swap i j) j) ≤ _
    rw [leave_common X Y π hij, leave_swap X Y π hij]
    by_cases hp : π j < π i
    · simp only [if_pos hp]
      exact (le_abs_self _).trans (matching_replacement A hA hη hσ hγ hγ' l r k hr a (common X Y π i j) (X j) (X i) (hX j) (hX i) hmX)
    · simp only [if_neg hp]
      exact (le_abs_self _).trans (matching_replacement A hA hη hσ hγ hγ' l r k hr a (common X Y π i j) (Y j) (Y i) (hY j) (hY i) hmY)
  refine (average_mono hle).trans_eq ?_
  rw [average_mul_const, average_swap_half i j hij, beta_four]
  congr 1
  rw [add_comm]

theorem scalar_average_decomp [Nonempty (Fin n)] (c u : Fin n → ℝ) :
    (∑ i, c i*u i) = (∑ i, average c * u i) + (∑ i, ∑ j, c i*(u i-u j))/n := by
  have hn : (n:ℝ) ≠ 0 := by simpa using (card_pos_real (Fin n)).ne'
  have he : (∑ i, ∑ j, c i*(u i-u j)) = n*(∑ i, c i*u i) - (∑ i, c i)*(∑ j, u j) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
  rw [he, ← Finset.mul_sum, average, Fintype.card_fin]
  field_simp
  ring

theorem array_average_decomp [Nonempty (Fin n)] (S : Finset (Multi d)) (c u : Fin n → Multi d → ℝ) :
    (∑ i, ∑ α ∈ S, c i α * u i α) =
      (∑ i, ∑ α ∈ S, average (fun j => c j α) * u i α) +
      (∑ i, ∑ j, ∑ α ∈ S, c i α*(u i α-u j α))/n := by
  have hp : (∑ i, ∑ j, ∑ α ∈ S, c i α*(u i α-u j α)) = ∑ α ∈ S, ∑ i, ∑ j, c i α*(u i α-u j α) := by
    simp_rw [Finset.sum_comm (s := (univ : Finset (Fin n))) (t := S)]
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (Fin n))) (t := S), hp, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => scalar_average_decomp (fun i => c i α) (fun i => u i α)

theorem average_delta_eq [Nonempty (Fin n)] (μ ν : Fin n → Measure (Vec d p)) (α : Multi d) :
    average (fun i => delta (μ i) (ν i) α / factorial α) = deltaBar μ ν α / factorial α := by
  unfold average deltaBar; rw [← Finset.sum_div, Fintype.card_fin]; ring

end Homogenization


section MainInterpolation
variable {n d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Lemma F.2. The averages here are over all permutations, with the location of the
replaced summand encoded by its rank. This is the same uniform permutation interpolation
as in (20)–(29). -/
theorem higher_order_lindeberg (μ ν : Fin n → Measure (Vec d p)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {k m : ℕ} {γ : ℝ} {r : ℕ → ℕ} (assm : Assumption μ ν k m γ r)
    (A : Set (Vec d p)) (hA : Bornology.IsBounded A) {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) :
    (∫ x, smooth A η σ x ∂sumLaw μ) - (∫ x, smooth A η σ x ∂sumLaw ν) ≤
      n * betaBar μ ν k γ / (σ^k*η^γ) + discrepancy μ ν k (1/σ) + homogenization μ ν k m r γ η (1/σ) := by
  letI : Nonempty (Fin n) := ⟨⟨0,assm.n_pos⟩⟩
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast assm.n_pos.ne'
  let X : Fin n → Law (Vec d p) := fun i => ⟨μ i, inferInstance⟩
  let Y : Fin n → Law (Vec d p) := fun i => ⟨ν i, inferInstance⟩
  let F := expectSmooth A η σ
  let J := expectJet A η σ
  let c : Fin n → Multi d → ℝ := fun i α => delta (μ i) (ν i) α / factorial α
  let cb : Multi d → ℝ := fun α => average (fun i => c i α)
  let u : Fin n → Multi d → ℝ := fun i α => average (fun π => J α (leave X Y π i))
  let S := allIndices d 0 k
  let H := allIndices d m k
  let R := (∑ i, beta (μ i) (ν i) k γ / (σ^k*η^γ))
  have hπ (π : Equiv.Perm (Fin n)) : F (∏ i, X i) - F (∏ i, Y i) ≤
      (∑ i, ∑ α ∈ S, c i α * J α (leave X Y π i)) + R := by
    rw [permutation_telescope X Y F π, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simpa [S, sum_allIndices, derivativePolynomial, X, Y, F, J, c, R] using
      replacement A hA hη hσ assm.gamma_pos assm.gamma_le k (leave X Y π i) (X i) (Y i) (assm.X_moments i) (assm.Y_moments i)
  have hmain := average_mono hπ
  rw [average_const, average_add, average_const, average_sum] at hmain
  simp_rw [average_sum, average_mul_const] at hmain
  change F (∏ i, X i) - F (∏ i, Y i) ≤ (∑ i, ∑ α ∈ S, c i α * u i α) + R at hmain
  have hcb (α : Multi d) : cb α = deltaBar μ ν α / factorial α := average_delta_eq μ ν α
  have hlow (i : Fin n) (α : Multi d) (hα : α ∈ S) (hnot : α ∉ H) : c i α = cb α := by
    have ha := mem_allIndices.mp hα
    have hl : order α ≤ m := by by_contra! h; exact hnot (mem_allIndices.mpr ⟨by omega,ha.2⟩)
    have h1 : 1 ≤ order α := ha.1
    have he : ∀ j, c j α = c i α := by
      intro j; unfold c delta; rw [assm.homogeneous_X α h1 hl j i, assm.homogeneous_Y α h1 hl j i]
    unfold cb; rw [show (fun j => c j α) = fun _ => c i α from funext he, average_const]
  have hHS : H ⊆ S := by intro α hα; have hh := mem_allIndices.mp hα; exact mem_allIndices.mpr ⟨by omega,hh.2⟩
  have hdecomp : (∑ i, ∑ α ∈ S, c i α*u i α) = (∑ i, ∑ α ∈ S, cb α*u i α) +
      (∑ i, ∑ j, ∑ α ∈ H, c i α*(u i α-u j α))/n := by
    have hh := array_average_decomp H c u
    have he : (∑ i, ∑ α ∈ S, c i α*u i α) - (∑ i, ∑ α ∈ S, cb α*u i α) =
        (∑ i, ∑ α ∈ H, c i α*u i α) - (∑ i, ∑ α ∈ H, cb α*u i α) := by
      simp only [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      symm; apply Finset.sum_subset hHS; intro α hα hnot; rw [hlow i α hα hnot, sub_self]
    change (∑ i, ∑ α ∈ H, c i α*u i α) = (∑ i, ∑ α ∈ H, cb α*u i α) + _ at hh
    linarith
  have hS0 : 0 ∉ S := by simp [S, mem_allIndices]
  let D := 1/2 * Real.sqrt (∑ α ∈ S, (cb α / σ^order α)^2 * factorial α)
  have hcenter_i (i : Fin n) : ∑ α ∈ S, cb α * u i α ≤ D := by
    have hh := average_mono (fun π : Equiv.Perm (Fin n) => mean_polynomial_law A hη hσ S cb hS0 (leave X Y π i))
    change average (fun π => ∑ α ∈ S, cb α * J α (leave X Y π i)) ≤ average (fun _ => D) at hh
    rw [average_const, average_sum] at hh
    simp_rw [average_mul_const] at hh
    exact hh
  have hcenter : (∑ i, ∑ α ∈ S, cb α*u i α) ≤ discrepancy μ ν k (1/σ) := by
    have hh := Finset.sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => hcenter_i i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    refine hh.trans_eq ?_
    unfold D discrepancy
    rw [show S = allIndices d 0 k from rfl, sum_allIndices]
    rw [← mul_assoc, show (n:ℝ)*(1/2) = n/2 by ring]
    congr 2
    apply Finset.sum_congr rfl; intro l hl; apply Finset.sum_congr rfl; intro α hα
    rw [hcb, mem_indices.mp hα]
    simp only [div_pow, one_pow]
    rw [two_mul, pow_add]
    have ha := (factorial_pos α).ne'; field_simp
  let B (i : Fin n) (l : ℕ) := beta (μ i) (ν i) (r l) γ
  let C (i : Fin n) (l : ℕ) := (2/σ)^(l+r l) * Real.sqrt (∑ α ∈ indices d l, (c i α)^2 * factorial α) / η^γ
  have hpairs (i j : Fin n) : (∑ α ∈ H, c i α*(u i α-u j α)) ≤
      ∑ l ∈ Finset.Icc (m+1) k, C i l * ((B i l+B j l)/2) := by
    rw [show H = allIndices d m k from rfl, sum_allIndices]
    apply Finset.sum_le_sum; intro l hl
    have hr := assm.ranks l hl
    have hh := homogenization_pair A hA hη hσ assm.gamma_pos assm.gamma_le l (r l) k (hr.trans assm.m_le) (c i) X Y i j
      assm.X_moments assm.Y_moments
      (fun α h1 h2 => by unfold X delta; rw [assm.homogeneous_X α h1 (h2.trans hr) j i, sub_self])
      (fun α h1 h2 => by unfold Y delta; rw [assm.homogeneous_Y α h1 (h2.trans hr) j i, sub_self])
    change average (fun π => (∑ α ∈ indices d l, c i α * J α (leave X Y π i)) - (∑ α ∈ indices d l, c i α * J α (leave X Y π j))) ≤ _ at hh
    simp only [← Finset.sum_sub_distrib, ← mul_sub, average_sum, average_mul_const, average_sub] at hh
    exact hh
  have hhom : (∑ i, ∑ j, ∑ α ∈ H, c i α*(u i α-u j α))/n ≤ homogenization μ ν k m r γ η (1/σ) := by
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpairs i j) (by positivity)).trans_eq ?_
    unfold homogenization
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl; intro l hl
    have he : (∑ j : Fin n, C i l * ((B i l+B j l)/2)) / n = C i l * (B i l+betaBar μ ν (r l) γ)/2 := by
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold B betaBar; field_simp
    rw [he]
    have hroot : (∑ α ∈ indices d l, (c i α)^2 * factorial α) = ∑ α ∈ indices d l, delta (μ i) (ν i) α^2 / factorial α := by
      apply Finset.sum_congr rfl; intro α _; unfold c; have ha := (factorial_pos α).ne'; field_simp
    unfold C B
    rw [hroot]
    ring
  have hR : R = n * betaBar μ ν k γ / (σ^k*η^γ) := by
    unfold R betaBar; rw [← Finset.sum_div]; field_simp
  have hLawX : (∏ i, X i).val = sumLaw μ := law_prod_sum X
  have hLawY : (∏ i, Y i).val = sumLaw ν := law_prod_sum Y
  rw [hdecomp, hR] at hmain
  change (∫ x, smooth A η σ x ∂(∏ i, X i).val) - (∫ x, smooth A η σ x ∂(∏ i, Y i).val) ≤ _ at hmain
  rw [hLawX, hLawY] at hmain
  linarith

end MainInterpolation


section GaussianTail
variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

def meanBound (d : ℕ) (p : ℝ≥0∞) : ℝ := if p = ∞ then Real.sqrt (2*Real.log (2*d))
  else Real.sqrt p.toReal * (d:ℝ)^(1/p.toReal)

def lipFactor (d : ℕ) (p : ℝ≥0∞) : ℝ := if p < 2 then (d:ℝ)^(1/p.toReal-1/2) else 1

theorem phi_eq (d : ℕ) (p : ℝ≥0∞) (t : ℝ) : phi d p t = meanBound d p + lipFactor d p*t := by
  by_cases h : p=∞ <;> simp [phi, meanBound, lipFactor, h]

theorem lipFactor_pos (hd : 0 < d) : 0 < lipFactor d p := by
  unfold lipFactor; split <;> positivity

theorem phi_pos (hd : 0 < d) {t : ℝ} (ht : 0 < t) : 0 < phi d p t := by
  rw [phi_eq]
  unfold meanBound
  split <;> exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (lipFactor_pos hd) ht)

theorem euclidean_square (x : Vec d p) : euclidean x^2 = ∑ j, |x.ofLp j|^2 := by
  simpa [euclidean, Real.norm_eq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ) (WithLp.toLp 2 x.ofLp)

/-- The two ℓp/ℓ2 Lipschitz norm comparisons in F.3. -/
theorem norm_le_lipFactor (hd : 0 < d) (x : Vec d p) : ‖x‖ ≤ lipFactor d p * euclidean x := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  by_cases hp : p=∞
  · subst p
    have hn : ¬ (∞ : ℝ≥0∞) < 2 := by simp
    simp only [lipFactor, hn, if_false, one_mul, PiLp.norm_eq_ciSup]
    exact ciSup_le fun j => coord_le_euclidean x j
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp1
  let P := p.toReal
  have hP : 0 < P := hp0
  rw [PiLp.norm_eq_sum hp0]
  by_cases hlt : p<2
  · have hlt' : P < 2 := by exact_mod_cast (ENNReal.toReal_lt_toReal hp (by norm_num : (2:ℝ≥0∞) ≠ ∞)).mpr hlt
    have h2 : 1 ≤ 2/P := (le_div_iff₀ hP).mpr (by linarith)
    have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := (univ : Finset (Fin d)))
      (f := fun j => |x.ofLp j|^P) h2 (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have he : ∀ j : Fin d, (|x.ofLp j|^P)^(2/P) = |x.ofLp j|^2 := by
      intro j
      rw [← Real.rpow_mul (abs_nonneg _), show P*(2/P)=2 by field_simp, Real.rpow_two]
    simp_rw [he] at h
    rw [← euclidean_square x] at h
    have hs := Real.sqrt_le_sqrt h
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)] at hs
    have he1 : 2/P*(1/2) = 1/P := by ring
    rw [he1, Real.sqrt_mul (Real.rpow_nonneg (by positivity) _), Real.sqrt_sq (euclidean_nonneg x), Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ (d:ℝ))] at hs
    have he2 : (2/P-1)*(1/2) = 1/P-1/2 := by ring
    rw [he2] at hs
    simpa [lipFactor, hlt, P, Real.norm_eq_abs] using hs
  · have hp2 : 2 ≤ P := by have := ENNReal.toReal_mono hp (le_of_not_gt hlt); simpa [P] using this
    have hs : (∑ j : Fin d, |x.ofLp j|^P) ≤ euclidean x^P := by
      calc
        _ = ∑ j : Fin d, |x.ofLp j|^(P-2) * |x.ofLp j|^2 := by
          apply Finset.sum_congr rfl; intro j _
          rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) (by norm_num : 0 ≤ (2:ℝ)), sub_add_cancel]
        _ ≤ ∑ j : Fin d, euclidean x^(P-2) * |x.ofLp j|^2 := by
          apply Finset.sum_le_sum; intro j _
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (coord_le_euclidean x j) (by linarith)) (sq_nonneg _)
        _ = _ := by
          rw [← Finset.mul_sum, ← euclidean_square, ← Real.rpow_two, ← Real.rpow_add_of_nonneg (euclidean_nonneg x) (by linarith) (by norm_num : 0 ≤ (2:ℝ)), sub_add_cancel]
    have hh := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hs (by positivity : 0 ≤ 1/P)
    rw [← Real.rpow_mul (euclidean_nonneg x), show P*(1/P)=1 by field_simp, Real.rpow_one] at hh
    simpa [lipFactor, hlt, P, Real.norm_eq_abs] using hh

/-- Cattaneo, Masini and Underwood (2025), Lemma SA.4, the mean Gaussian norm bound. -/
axiom gaussian_mean_norm_bound (hd : 0 < d) :
    Integrable (fun z : Vec d p => ‖z‖) (standardGaussian d p) ∧
    (∫ z : Vec d p, ‖z‖ ∂standardGaussian d p) ≤ meanBound d p

/-- Boucheron, Lugosi and Massart (2013), Theorem 5.6 (Gaussian concentration). -/
axiom gaussian_concentration (d : ℕ) (f : Vec d 2 → ℝ) (hf : Continuous f)
    (hi : Integrable f (standardGaussian d 2)) {L t : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hlip : ∀ x y, |f x-f y| ≤ L * dist x y) :
    (standardGaussian d 2).real {z | (∫ u, f u ∂standardGaussian d 2)+L*t ≤ f z} ≤ Real.exp (-t^2/2)

theorem gaussian_map_norm (d : ℕ) (p : ℝ≥0∞) :
    (standardGaussian d 2).map (fun z => WithLp.toLp p z.ofLp) = standardGaussian d p := by
  unfold standardGaussian
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Lemma F.3, with a non-strict exceedance at positive t. -/
theorem gaussian_tail (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    (standardGaussian d p).real {z | phi d p t ≤ ‖z‖} ≤ Real.exp (-t^2/2) := by
  let f : Vec d 2 → ℝ := fun z => ‖WithLp.toLp p z.ofLp‖
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hmap : Measurable (fun z : Vec d 2 => WithLp.toLp p z.ofLp) := by fun_prop
  have hi : Integrable f (standardGaussian d 2) := by
    apply (integrable_map_measure continuous_norm.aestronglyMeasurable hmap.aemeasurable).mp
    rw [gaussian_map_norm]; exact (gaussian_mean_norm_bound (p := p) hd).1
  have hmean : (∫ z, f z ∂standardGaussian d 2) ≤ meanBound d p := by
    rw [show (∫ z, f z ∂standardGaussian d 2) = ∫ z : Vec d p, ‖z‖ ∂standardGaussian d p from by rw [← gaussian_map_norm d p, integral_map hmap.aemeasurable continuous_norm.aestronglyMeasurable]]
    exact (gaussian_mean_norm_bound (p := p) hd).2
  have hlip : ∀ x y, |f x-f y| ≤ lipFactor d p * dist x y := by
    intro x y
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← WithLp.toLp_sub, ← WithLp.ofLp_sub, dist_eq_norm]
    exact norm_le_lipFactor hd (WithLp.toLp p (x-y).ofLp)
  have hc := gaussian_concentration d f hf hi (lipFactor_pos hd) ht hlip
  rw [← gaussian_map_norm d p, measureReal_def, Measure.map_apply hmap (measurableSet_le measurable_const measurable_norm)]
  refine (measureReal_mono (μ := standardGaussian d 2) (fun z hz => ?_)).trans hc
  have hh : phi d p t ≤ f z := hz
  rw [phi_eq] at hh
  exact le_trans (add_le_add_left hmean _) hh

/-- The strict-tail formulation of F.3 for every nonnegative threshold. -/
theorem gaussian_tail_strict (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) :
    (standardGaussian d p).real {z | phi d p t < ‖z‖} ≤ Real.exp (-t^2/2) := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp; exact measureReal_le_one
  · exact (measureReal_mono (μ := standardGaussian d p) (show {z : Vec d p | phi d p t < ‖z‖} ⊆ {z : Vec d p | phi d p t ≤ ‖z‖} from fun z hz => show phi d p t ≤ ‖z‖ from le_of_lt (show phi d p t < ‖z‖ from hz))).trans (gaussian_tail hd ht')

end GaussianTail


section Theorem22
variable {n d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The right-hand side of Theorem 2.2, with the three terms of F.2 kept explicit. -/
def errorBound (μ ν : Fin n → Measure (Vec d p)) (k m : ℕ) (r : ℕ → ℕ) (γ t η : ℝ) : ℝ :=
  2*Real.exp (-t^2/2) + n * betaBar μ ν k γ * phi d p t ^ k / η^((k:ℝ)+γ) +
    discrepancy μ ν k (phi d p t / η) + homogenization μ ν k m r γ η (phi d p t / η)

theorem bad_eq_tail (hd : 0 < d) {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    bad d p η (η / phi d p t) = {z : Vec d p | phi d p t ≤ ‖z‖} := by
  have hp := phi_pos (p := p) hd ht
  ext z
  change η ≤ ‖(η / phi d p t) • z‖ ↔ phi d p t ≤ ‖z‖
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hη.le hp.le), div_mul_eq_mul_div, le_div_iff₀ hp]
  exact (mul_le_mul_iff_right₀ hη)

/-- Lemma F.4, initially for bounded Borel sets (the cutoff then has compact support). -/
theorem borel_approximation_bounded (μ ν : Fin n → Measure (Vec d p)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {k m : ℕ} {γ : ℝ} {r : ℕ → ℕ} (assm : Assumption μ ν k m γ r)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η) (A : Set (Vec d p)) (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    (sumLaw μ).real A - (sumLaw ν).real (Metric.thickening (3*η) A) ≤ errorBound μ ν k m r γ t η := by
  let σ := η / phi d p t
  have hp := phi_pos (p := p) assm.d_pos ht
  have hσ : 0 < σ := div_pos hη hp
  have h := borel_comparison (sumLaw μ) (sumLaw ν) A hA hη
    (higher_order_lindeberg μ ν assm A hAb hη hσ)
  have ht := gaussian_tail (p := p) assm.d_pos ht
  rw [show bad d p η σ = _ from bad_eq_tail assm.d_pos (p := p) ‹0 < t› hη] at h
  have hscale : 1/σ = phi d p t / η := by dsimp [σ]; field_simp
  have hterm : n*betaBar μ ν k γ / (σ^k*η^γ) = n*betaBar μ ν k γ * phi d p t^k / η^((k:ℝ)+γ) := by
    rw [Real.rpow_add_of_nonneg hη.le (by positivity) assm.gamma_pos.le, Real.rpow_natCast]
    dsimp [σ]; rw [div_pow]; field_simp
  rw [hscale, hterm] at h
  unfold errorBound
  linarith

/-- Continuity from below extends the compact-support calculation to all Borel sets. -/
theorem borel_approximation (μ ν : Fin n → Measure (Vec d p)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {k m : ℕ} {γ : ℝ} {r : ℕ → ℕ} (assm : Assumption μ ν k m γ r)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η) (A : Set (Vec d p)) (hA : MeasurableSet A) :
    (sumLaw μ).real A - (sumLaw ν).real (Metric.thickening (3*η) A) ≤ errorBound μ ν k m r γ t η := by
  let S (j : ℕ) := A ∩ Metric.closedBall (0 : Vec d p) (j:ℝ)
  have hS (j : ℕ) : MeasurableSet (S j) := hA.inter Metric.isClosed_closedBall.measurableSet
  have hb (j : ℕ) : Bornology.IsBounded (S j) := Metric.isBounded_closedBall.subset inter_subset_right
  have hm : Monotone S := by
    intro j l hjl x hx
    exact ⟨hx.1, (Metric.mem_closedBall.mp hx.2).trans (by exact_mod_cast hjl)⟩
  have he : (⋃ j, S j) = A := by
    ext x; constructor
    · intro h; obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h; exact hj.1
    · intro hx; obtain ⟨j,hj⟩ := exists_nat_ge ‖x‖; exact Set.mem_iUnion.mpr ⟨j,hx, by simpa [Metric.mem_closedBall, dist_eq_norm] using hj⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := sumLaw μ) hm
  rw [he] at hlim
  have hlim' : Tendsto (fun j => (sumLaw μ).real (S j)) atTop (𝓝 ((sumLaw μ).real A)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hlim
  have hh (j : ℕ) : (sumLaw μ).real (S j) ≤ (sumLaw ν).real (Metric.thickening (3*η) A) + errorBound μ ν k m r γ t η := by
    have h := borel_approximation_bounded μ ν assm ht hη (S j) (hS j) (hb j)
    have hmeas := measureReal_mono (μ := sumLaw ν) (Metric.thickening_subset_of_subset (3*η) (show S j ⊆ A from inter_subset_left))
    linarith
  have := le_of_tendsto hlim' (Eventually.of_forall hh)
  linarith

/-- Theorem 2.2 in terms of the laws of the independent summands. The coupling
measure is itself the probability space, with the two coordinate projections as
random vectors. -/
theorem theorem_2_2_laws (μ ν : Fin n → Measure (Vec d p)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {k m : ℕ} {γ : ℝ} {r : ℕ → ℕ} (assm : Assumption μ ν k m γ r)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    ∃ κ : Measure (Vec d p × Vec d p), IsProbabilityMeasure κ ∧
      κ.map Prod.fst = sumLaw μ ∧ κ.map Prod.snd = sumLaw ν ∧
      κ.real {z | 3*η < ‖z.1-z.2‖} ≤ errorBound μ ν k m r γ t η := by
  have hnonneg : 0 ≤ errorBound μ ν k m r γ t η := by
    simpa [Metric.thickening_empty] using borel_approximation μ ν assm ht hη ∅ MeasurableSet.empty
  obtain ⟨κ,hκ,hfst,hsnd,hclose⟩ := strassen (sumLaw μ) (sumLaw ν) (3*η) (errorBound μ ν k m r γ t η)
    (by positivity) hnonneg (fun A hA => by
      have h := borel_approximation μ ν assm ht hη A hA
      have hm := measureReal_mono (μ := sumLaw ν) (Metric.thickening_subset_cthickening (3*η) A)
      linarith)
  exact ⟨κ,hκ,hfst,hsnd, by simpa only [dist_eq_norm] using hclose⟩

/-- Law of a sum of independent measurable random vectors. -/
theorem independent_sum_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin n → Ω → Vec d p) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P) :
    P.map (fun ω => ∑ i, X i ω) = sumLaw (fun i => P.map (X i)) := by
  have hJoint := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable)).mp hi
  unfold sumLaw
  rw [← hJoint, Measure.map_map (by fun_prop) (measurable_pi_iff.mpr hX)]
  rfl

/-- The original random-vector assumptions imply their marginal-law formulation
used in the proof. Moment equality is stated using the common constants in Assumption 2.1. -/
theorem assumption_of_random_variables {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Fin n → Ω → Vec d p) (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    {k m : ℕ} {γ : ℝ} {r : ℕ → ℕ} (hn : 0 < n) (hd : 0 < d) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hm : m ≤ k)
    (hXm : ∀ i, Integrable (fun ω => euclidean (X i ω)^((k:ℝ)+γ)) P)
    (hYm : ∀ i, Integrable (fun ω => euclidean (Y i ω)^((k:ℝ)+γ)) P)
    (hXh : ∀ α : Multi d, 1 ≤ order α → order α ≤ m → ∃ v : ℝ, ∀ i, (∫ ω, monomial α (X i ω) ∂P) = v)
    (hYh : ∀ α : Multi d, 1 ≤ order α → order α ≤ m → ∃ v : ℝ, ∀ i, (∫ ω, monomial α (Y i ω) ∂P) = v)
    (hr : ∀ l ∈ Finset.Icc (m+1) k, r l ≤ m) :
    Assumption (fun i => P.map (X i)) (fun i => P.map (Y i)) k m γ r := by
  refine ⟨hn,hd,hγ,hγ',hm,?_,?_,?_,?_,hr⟩
  · intro i
    exact (integrable_map_measure (euclidean_continuous.rpow_const (fun _ => Or.inr (by positivity))).aestronglyMeasurable (hX i).aemeasurable).mpr (hXm i)
  · intro i
    exact (integrable_map_measure (euclidean_continuous.rpow_const (fun _ => Or.inr (by positivity))).aestronglyMeasurable (hY i).aemeasurable).mpr (hYm i)
  · intro α h1 h2 i j
    obtain ⟨v,hv⟩ := hXh α h1 h2
    simp only [integral_map (hX _).aemeasurable (monomial_continuous α).aestronglyMeasurable]
    exact (hv i).trans (hv j).symm
  · intro α h1 h2 i j
    obtain ⟨v,hv⟩ := hYh α h1 h2
    simp only [integral_map (hY _).aemeasurable (monomial_continuous α).aestronglyMeasurable]
    exact (hv i).trans (hv j).symm

/-- **Theorem 2.2 (Higher-order Yurinskii coupling)**, arXiv:2611.41795v1.
Assumption 2.1 is stated on the marginal laws; this is equivalent to the paper's
absolute-moment and homogeneous-moment assumptions on the random vectors. -/
theorem theorem_2_2_marginal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Fin n → Ω → Vec d p) (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hiX : iIndepFun X P) (hiY : iIndepFun Y P)
    {k m : ℕ} {γ : ℝ} {r : ℕ → ℕ}
    (assm : Assumption (fun i => P.map (X i)) (fun i => P.map (Y i)) k m γ r)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    ∃ κ : Measure (Vec d p × Vec d p), IsProbabilityMeasure κ ∧
      κ.map Prod.fst = P.map (fun ω => ∑ i, X i ω) ∧
      κ.map Prod.snd = P.map (fun ω => ∑ i, Y i ω) ∧
      κ.real {z | 3*η < ‖z.1-z.2‖} ≤ errorBound (fun i => P.map (X i)) (fun i => P.map (Y i)) k m r γ t η := by
  letI (i : Fin n) : IsProbabilityMeasure (P.map (X i)) := Measure.isProbabilityMeasure_map (hX i).aemeasurable
  letI (i : Fin n) : IsProbabilityMeasure (P.map (Y i)) := Measure.isProbabilityMeasure_map (hY i).aemeasurable
  rw [independent_sum_law P X hX hiX, independent_sum_law P Y hY hiY]
  exact theorem_2_2_laws _ _ assm ht hη

/-- **Theorem 2.2**, with the stated assumptions on the random vectors themselves. -/
theorem theorem_2_2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Fin n → Ω → Vec d p) (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hiX : iIndepFun X P) (hiY : iIndepFun Y P)
    {k m : ℕ} {γ : ℝ} {r : ℕ → ℕ} (hn : 0 < n) (hd : 0 < d) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hm : m ≤ k)
    (hXm : ∀ i, Integrable (fun ω => euclidean (X i ω)^((k:ℝ)+γ)) P)
    (hYm : ∀ i, Integrable (fun ω => euclidean (Y i ω)^((k:ℝ)+γ)) P)
    (hXh : ∀ α : Multi d, 1 ≤ order α → order α ≤ m → ∃ v : ℝ, ∀ i, (∫ ω, monomial α (X i ω) ∂P) = v)
    (hYh : ∀ α : Multi d, 1 ≤ order α → order α ≤ m → ∃ v : ℝ, ∀ i, (∫ ω, monomial α (Y i ω) ∂P) = v)
    (hr : ∀ l ∈ Finset.Icc (m+1) k, r l ≤ m) {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    ∃ κ : Measure (Vec d p × Vec d p), IsProbabilityMeasure κ ∧
      κ.map Prod.fst = P.map (fun ω => ∑ i, X i ω) ∧
      κ.map Prod.snd = P.map (fun ω => ∑ i, Y i ω) ∧
      κ.real {z | 3*η < ‖z.1-z.2‖} ≤ errorBound (fun i => P.map (X i)) (fun i => P.map (Y i)) k m r γ t η :=
  theorem_2_2_marginal P X Y hX hY hiX hiY
    (assumption_of_random_variables P X Y hX hY hn hd hγ hγ' hm hXm hYm hXh hYh hr) ht hη

end Theorem22

end Yurinskii

#print axioms Yurinskii.theorem_2_2
