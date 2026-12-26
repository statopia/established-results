import Mathlib

/-!
# Least Ambiguous Set-Valued Classifiers: Theorem 14

This file formalizes the finite-sample convergence of the plug-in
class-specific (LABEL) and total-coverage set-valued classifiers in
Sadinle, Lei, and Wasserman (2019), Theorem 14.

The paper's assumptions and definitions are encoded as follows:

* `K` is the finite number of classes, represented by `Fin K`.
* `P y` is the class-conditional law `P_y` of `X` given `Y = y`.
* `π y` are the prior class probabilities, with `π y > 0` and `∑ y, π y = 1`.
* `p y x` is the true conditional probability `p(y | x)`.
* `GHat p ω y t` is the class-conditional empirical distribution function of
  `p(y | X)` based on the observations in class `y`.
* `CovClass phat ω y t` and `CovTotal phat ω t` are the plug-in empirical
  coverages at threshold `t`.
* `cutoffClass` and `cutoffTotal` are the ideal quantile cutoffs `t_y` and `t*`.
* `tHatClass` and `tHatTotal` are the plug-in cutoffs, defined as in the paper
  by the supremum of thresholds satisfying the empirical coverage constraint.

The only external result used is the standard empirical-process concentration
of the class-conditional empirical CDFs and empirical class frequencies
(Dvoretzky--Kiefer--Wolfowitz/Massart plus a union bound, and binomial bounds
for nonempty classes). It is recorded as an explicit axiom with citation below.
-/

open MeasureTheory ProbabilityTheory BigOperators Filter
open scoped Topology

namespace SetValuedClassifiers

noncomputable section

variable {X : Type*} [MeasurableSpace X] {K : ℕ}

/-- The joint law of `(X,Y)` induced by the class-conditional laws `P y` and
priors `π y`, written `∑_y π_y (P_y ⊗ δ_y)`. -/
def jointMeasure (P : Fin K → Measure X) (π : Fin K → ℝ) : Measure (X × Fin K) :=
  ∑ y, ENNReal.ofReal (π y) • (P y).prod (Measure.dirac y)

lemma jointMeasure_univ (P : Fin K → Measure X) (π : Fin K → ℝ)
    [∀ y, IsProbabilityMeasure (P y)]
    (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1) :
    (jointMeasure P π) Set.univ = 1 := by
  rw [jointMeasure, Measure.coe_finset_sum, Finset.sum_apply]
  have hprod (y : Fin K) : ((P y).prod (Measure.dirac y)) Set.univ = 1 := by
    rw [show (Set.univ : Set (X × Fin K)) = Set.univ ×ˢ Set.univ by ext; simp,
      Measure.prod_prod, measure_univ, measure_univ, mul_one]
  simp only [Measure.smul_apply, smul_eq_mul, hprod, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hπ0 y), hπ1]
  simp

lemma jointMeasure_toReal_le_of_cover
    (P : Fin K → Measure X) (π : Fin K → ℝ)
    [∀ y, IsProbabilityMeasure (P y)] (hπ0 : ∀ y, 0 ≤ π y)
    (S : Set (X × Fin K)) (I : Fin K → Set X) (hImeas : ∀ y, MeasurableSet (I y))
    (hcover : ∀ y x, (x, y) ∈ S → x ∈ I y) :
    (jointMeasure P π S).toReal ≤ ∑ y, π y * ((P y) (I y)).toReal := by
  classical
  have hprod (y : Fin K) : ((P y).prod (Measure.dirac y)) S ≤ P y (I y) := by
    rw [Measure.prod_dirac]
    let f : X → X × Fin K := fun x => (x, y)
    let J : Set (X × Fin K) := {z | z.2 ≠ y ∨ z.1 ∈ I y}
    have hne : MeasurableSet {z : X × Fin K | z.2 ≠ y} := by
      have hcomp : MeasurableSet
          ((Prod.snd : X × Fin K → Fin K) ⁻¹' ({y} : Set (Fin K)))ᶜ :=
        (measurable_snd (measurableSet_singleton y)).compl
      convert hcomp using 1
    have hJmeas : MeasurableSet J := by
      change MeasurableSet
        ({z : X × Fin K | z.2 ≠ y} ∪ {z : X × Fin K | z.1 ∈ I y})
      exact hne.union (measurable_fst (hImeas y))
    have hSsub : S ⊆ J := by
      rintro ⟨x, z'⟩ hz
      by_cases hzy : z' = y
      · right
        have hz' : (x, y) ∈ S := by simpa [hzy] using hz
        exact hcover y x hz'
      · exact Or.inl hzy
    calc
      (Measure.map f (P y)) S ≤ (Measure.map f (P y)) J := measure_mono hSsub
      _ = (P y) (f ⁻¹' J) := Measure.map_apply measurable_prodMk_right hJmeas
      _ = (P y) (I y) := by
            congr 1
            ext x
            simp [f, J]
  have hsum_le : jointMeasure P π S ≤
      ∑ y, ENNReal.ofReal (π y) * (P y (I y)) := by
    rw [jointMeasure, Measure.coe_finset_sum, Finset.sum_apply]
    apply Finset.sum_le_sum
    intro y _
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_right (hprod y) (ENNReal.ofReal (π y))
  have hfin : (∑ y, ENNReal.ofReal (π y) * (P y (I y))) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (by
      intro y _
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (P y) (I y)))
  have hto := ENNReal.toReal_mono hfin hsum_le
  rw [ENNReal.toReal_sum (fun y _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (P y) (I y)))] at hto
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hπ0 _)] using hto

instance jointMeasure.instIsProbabilityMeasure (P : Fin K → Measure X) (π : Fin K → ℝ)
    [∀ y, IsProbabilityMeasure (P y)]
    (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1) :
    IsProbabilityMeasure (jointMeasure P π) :=
  ⟨jointMeasure_univ P π hπ0 hπ1⟩

abbrev SampleSpace (X : Type*) [MeasurableSpace X] (K n : ℕ) :=
  Fin n → X × Fin K

/-- The product law of an i.i.d. sample of size `n` from the joint law. -/
def sampleMeasure (P : Fin K → Measure X) (π : Fin K → ℝ) (n : ℕ) :
    Measure (SampleSpace X K n) :=
  Measure.pi (fun _ : Fin n => jointMeasure P π)

instance sampleMeasure.instIsProbabilityMeasure (P : Fin K → Measure X) (π : Fin K → ℝ) (n : ℕ)
    [∀ y, IsProbabilityMeasure (P y)]
    (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1) :
    IsProbabilityMeasure (sampleMeasure P π n) := by
  haveI : IsProbabilityMeasure (jointMeasure P π) :=
    jointMeasure.instIsProbabilityMeasure P π hπ0 hπ1
  exact Measure.pi.instIsProbabilityMeasure _

/-- The true class-conditional distribution function `G_y(t) = P_y{p(y|X) ≤ t}`. -/
def cdfClass (P : Fin K → Measure X) (p : Fin K → X → ℝ) (y : Fin K) (t : ℝ) : ℝ :=
  (P y {x | p y x ≤ t}).toReal

/-- The mixture distribution `G(t) = ∑_y π_y G_y(t)` of `p(Y|X)` under the joint law. -/
def cdfTotal (π : Fin K → ℝ) (P : Fin K → Measure X) (p : Fin K → X → ℝ) (t : ℝ) : ℝ :=
  ∑ y, π y * cdfClass P p y t

/-- Number of sample points in class `y`. -/
def classCount {n : ℕ} (ω : SampleSpace X K n) (y : Fin K) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => (ω i).2 = y)).card

/-- Empirical class frequency `π̂_y`. -/
def piHat {n : ℕ} (ω : SampleSpace X K n) (y : Fin K) : ℝ :=
  (classCount ω y : ℝ) / (n : ℝ)

/-- Class-conditional empirical CDF of `p(y|X)` in class `y`. -/
def GHat {n : ℕ} (p : Fin K → X → ℝ) (ω : SampleSpace X K n) (y : Fin K) (t : ℝ) : ℝ :=
  if h : classCount ω y = 0 then 0
  else
    ((Finset.univ.filter (fun i : Fin n => (ω i).2 = y ∧ p y (ω i).1 ≤ t)).card : ℝ) /
      (classCount ω y : ℝ)

/-- Empirical class-specific coverage at threshold `t`. -/
def CovClass {n : ℕ} (phat : SampleSpace X K n → Fin K → X → ℝ)
    (ω : SampleSpace X K n) (y : Fin K) (t : ℝ) : ℝ :=
  if h : classCount ω y = 0 then 0
  else
    ((Finset.univ.filter (fun i : Fin n => (ω i).2 = y ∧ t ≤ phat ω y (ω i).1)).card : ℝ) /
      (classCount ω y : ℝ)

/-- Empirical total coverage at threshold `t`. -/
def CovTotal {n : ℕ} (phat : SampleSpace X K n → Fin K → X → ℝ)
    (ω : SampleSpace X K n) (t : ℝ) : ℝ :=
  ((Finset.univ.filter (fun i : Fin n => t ≤ phat ω (ω i).2 (ω i).1)).card : ℝ) /
    (n : ℝ)

/-- Ideal class-specific cutoff `t_y = G_y^{-1}(α_y)`. -/
def cutoffClass (P : Fin K → Measure X) (p : Fin K → X → ℝ) (α : Fin K → ℝ) (y : Fin K) : ℝ :=
  sInf {t : ℝ | α y ≤ cdfClass P p y t}

/-- Ideal total-coverage cutoff `t* = G^{-1}(α)`. -/
def cutoffTotal (π : Fin K → ℝ) (P : Fin K → Measure X) (p : Fin K → X → ℝ) (α : ℝ) : ℝ :=
  sInf {t : ℝ | α ≤ cdfTotal π P p t}

/-- Plug-in class-specific cutoff `t̂_y`. -/
def tHatClass {n : ℕ} (phat : SampleSpace X K n → Fin K → X → ℝ)
    (ω : SampleSpace X K n) (y : Fin K) (αy : ℝ) : ℝ :=
  sSup {t : ℝ | 1 - αy ≤ CovClass phat ω y t}

/-- Plug-in total-coverage cutoff `t̂`. -/
def tHatTotal {n : ℕ} (phat : SampleSpace X K n → Fin K → X → ℝ)
    (ω : SampleSpace X K n) (α : ℝ) : ℝ :=
  sSup {t : ℝ | 1 - α ≤ CovTotal phat ω t}

/-- Oracle class-specific level set `C_y^* = {x : p(y|x) ≥ t_y}`. -/
def oracleClass (P : Fin K → Measure X) (p : Fin K → X → ℝ) (α : Fin K → ℝ) (y : Fin K) : Set X :=
  {x | cutoffClass P p α y ≤ p y x}

/-- Oracle total-coverage classifier as a subset of `X × Fin K`. -/
def oracleTotal (π : Fin K → ℝ) (P : Fin K → Measure X) (p : Fin K → X → ℝ) (α : ℝ)
    : Set (X × Fin K) :=
  {z | cutoffTotal π P p α ≤ p z.2 z.1}

/-- Plug-in class-specific level set `Ĉ_y = {x : p̂(y|x) ≥ t̂_y}`. -/
def pluginClass {n : ℕ} (phat : SampleSpace X K n → Fin K → X → ℝ)
    (ω : SampleSpace X K n) (y : Fin K) (αy : ℝ) : Set X :=
  {x | tHatClass phat ω y αy ≤ phat ω y x}

/-- Plug-in total-coverage classifier as a subset of `X × Fin K`. -/
def pluginTotal {n : ℕ} (phat : SampleSpace X K n → Fin K → X → ℝ)
    (ω : SampleSpace X K n) (α : ℝ) : Set (X × Fin K) :=
  {z | tHatTotal phat ω α ≤ phat ω z.2 z.1}

/-- The uniform sup-norm estimation event from (4). -/
def supNormEvent (n : ℕ) (p : Fin K → X → ℝ)
    (phat : SampleSpace X K n → Fin K → X → ℝ) (ε : ℝ) : Set (SampleSpace X K n) :=
  {ω | ∀ y x, |phat ω y x - p y x| ≤ ε}

/-- The empirical-process event in the proof of Theorem 14: all classes are
represented, the class-conditional empirical CDFs are uniformly close, and the
empirical class frequencies are close. -/
def empiricalEvent (n : ℕ) (P : Fin K → Measure X) (π : Fin K → ℝ)
    (p : Fin K → X → ℝ) (c : ℝ) : Set (SampleSpace X K n) :=
  {ω | (∀ y, 0 < classCount ω y) ∧
    (∀ y t, |GHat p ω y t - cdfClass P p y t| ≤ c * Real.sqrt (Real.log n / n)) ∧
    (∀ y, |piHat ω y - π y| ≤ c * Real.sqrt (Real.log n / n))}

/-- The good event `E` used in the proof of Theorem 14. -/
def goodEvent (n : ℕ) (P : Fin K → Measure X) (π : Fin K → ℝ)
    (p : Fin K → X → ℝ) (phat : SampleSpace X K n → Fin K → X → ℝ)
    (ε c : ℝ) : Set (SampleSpace X K n) :=
  supNormEvent n p phat ε ∩ empiricalEvent n P π p c

/-! ## External empirical-process concentration

The following axiom records the standard empirical-process fact used in the
proof of Theorem 14: for i.i.d. data, the class-conditional empirical CDFs and
empirical class frequencies satisfy the stated uniform deviation bounds, and
all classes are represented, with failure probability at most `n⁻¹` for all
sufficiently large `n`.  It follows from the Dvoretzky--Kiefer--Wolfowitz
(Massart) inequality applied conditional on the class counts, a union bound
over the `K` classes, and binomial bounds for nonempty classes.

This is an external result cited by the paper as "standard empirical process
theory" and is not proved from first principles here. -/
axiom empirical_process_concentration
    (P : Fin K → Measure X) (π : Fin K → ℝ) (p : Fin K → X → ℝ)
    [∀ y, IsProbabilityMeasure (P y)]
    (hπ0 : ∀ y, 0 < π y) (hπ1 : ∑ y, π y = 1)
    (hp_meas : ∀ y, Measurable (p y)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n ≥ N, sampleMeasure P π n (empiricalEvent n P π p c)ᶜ ≤
        ENNReal.ofReal ((n : ℝ)⁻¹)

lemma one_sub_le_toReal_of_compl_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) {b : ℝ} (hb : 0 ≤ b)
    (hcompl : μ sᶜ ≤ ENNReal.ofReal b) :
    1 - b ≤ (μ s).toReal := by
  have h := measure_univ_le_add_compl (μ := μ) s
  have h1 : (1 : ENNReal) ≤ μ s + μ sᶜ := by simpa using h
  have hfin : μ s + μ sᶜ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top μ s, measure_ne_top μ sᶜ⟩
  have h2 : (1 : ℝ) ≤ (μ s + μ sᶜ).toReal := by
    have := ENNReal.toReal_mono (a := (1 : ENNReal)) (b := μ s + μ sᶜ) hfin h1
    simpa using this
  rw [ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ sᶜ)] at h2
  have h3 : (μ sᶜ).toReal ≤ b := by
    have := ENNReal.toReal_mono (a := μ sᶜ) (b := ENNReal.ofReal b) (by simp) hcompl
    simpa [ENNReal.toReal_ofReal hb] using this
  linarith

lemma goodEvent_probability
    (P : Fin K → Measure X) (π : Fin K → ℝ) (p : Fin K → X → ℝ)
    [∀ y, IsProbabilityMeasure (P y)]
    (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1)
    {n : ℕ} (hn : 0 < n) {phat : SampleSpace X K n → Fin K → X → ℝ}
    {ε δ : ℝ} (hδ0 : 0 ≤ δ)
    (h4 : ∀ y : Fin K,
      sampleMeasure P π n {ω | ∃ x, ε < |phat ω y x - p y x|} ≤ ENNReal.ofReal δ)
    {c : ℝ} (hemp : sampleMeasure P π n (empiricalEvent n P π p c)ᶜ ≤
      ENNReal.ofReal ((n : ℝ)⁻¹)) :
    1 - (K : ℝ) * δ - (n : ℝ)⁻¹ ≤
      (sampleMeasure P π n (goodEvent n P π p phat ε c)).toReal := by
  haveI : IsProbabilityMeasure (sampleMeasure P π n) :=
    sampleMeasure.instIsProbabilityMeasure P π n hπ0 hπ1
  let μ := sampleMeasure P π n
  let badY : Fin K → Set (SampleSpace X K n) :=
    fun y => {ω | ∃ x, ε < |phat ω y x - p y x|}
  have hAcompl : (supNormEvent n p phat ε)ᶜ = ⋃ y : Fin K, badY y := by
    ext ω
    simp [supNormEvent, badY, not_le]
  have hA : μ (supNormEvent n p phat ε)ᶜ ≤ ENNReal.ofReal ((K : ℝ) * δ) := by
    rw [hAcompl]
    calc
      μ (⋃ y : Fin K, badY y) ≤ ∑ y : Fin K, μ (badY y) :=
        measure_iUnion_fintype_le μ badY
      _ ≤ ∑ _y : Fin K, ENNReal.ofReal δ := Finset.sum_le_sum (fun y _ => h4 y)
      _ = ENNReal.ofReal ((K : ℝ) * δ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            rw [← ENNReal.ofReal_nsmul]
            congr 1
            simp [nsmul_eq_mul]
  have hcompl : μ (goodEvent n P π p phat ε c)ᶜ ≤
      ENNReal.ofReal ((K : ℝ) * δ + (n : ℝ)⁻¹) := by
    have hsub : (goodEvent n P π p phat ε c)ᶜ ⊆
        (supNormEvent n p phat ε)ᶜ ∪ (empiricalEvent n P π p c)ᶜ := by
      intro ω hω
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have hA : ω ∈ supNormEvent n p phat ε := by
        by_contra hA
        exact hnot.1 (by simpa using hA)
      have hB : ω ∈ empiricalEvent n P π p c := by
        by_contra hB
        exact hnot.2 (by simpa using hB)
      exact hω ⟨hA, hB⟩
    calc
      μ (goodEvent n P π p phat ε c)ᶜ ≤
          μ ((supNormEvent n p phat ε)ᶜ ∪ (empiricalEvent n P π p c)ᶜ) :=
        measure_mono hsub
      _ ≤ μ (supNormEvent n p phat ε)ᶜ + μ (empiricalEvent n P π p c)ᶜ :=
        measure_union_le _ _
      _ ≤ ENNReal.ofReal ((K : ℝ) * δ) + ENNReal.ofReal ((n : ℝ)⁻¹) :=
        add_le_add hA hemp
      _ = ENNReal.ofReal ((K : ℝ) * δ + (n : ℝ)⁻¹) := by
        rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg K) hδ0)
          (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have hb : 0 ≤ (K : ℝ) * δ + (n : ℝ)⁻¹ :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg K) hδ0) (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hres := one_sub_le_toReal_of_compl_le μ (goodEvent n P π p phat ε c) hb hcompl
  linarith

/-! ## Combinatorial lemmas for empirical counts and coverages -/

lemma classCount_pos_iff_mem {n : ℕ} (ω : SampleSpace X K n) (y : Fin K) :
    0 < classCount ω y ↔ ∃ i : Fin n, (ω i).2 = y := by
  rw [classCount, Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

lemma sum_classCount {n : ℕ} (ω : SampleSpace X K n) :
    ∑ y : Fin K, classCount ω y = n := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin n)))
    (f := fun i : Fin n => (ω i).2) (t := (Finset.univ : Finset (Fin K)))
    (by intro i _; simp)
  simpa [classCount] using h.symm

lemma sum_piHat {n : ℕ} (ω : SampleSpace X K n) (hn : 0 < n) :
    ∑ y : Fin K, piHat ω y = 1 := by
  simp only [piHat, ← Finset.sum_div]
  have hsum : (∑ y : Fin K, (classCount ω y : ℝ)) = (n : ℝ) := by
    rw [← Nat.cast_sum, sum_classCount]
  rw [hsum]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

lemma piHat_nonneg {n : ℕ} (ω : SampleSpace X K n) (y : Fin K) :
    0 ≤ piHat ω y := by
  simp only [piHat]
  positivity

lemma piHat_le_one {n : ℕ} (ω : SampleSpace X K n) (y : Fin K) (hn : 0 < n) :
    piHat ω y ≤ 1 := by
  simp only [piHat]
  rw [div_le_one (Nat.cast_pos.mpr hn)]
  have hcard : (Finset.univ.filter (fun i : Fin n => (ω i).2 = y)).card ≤ n := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n))
      (fun i : Fin n => (ω i).2 = y)
  exact_mod_cast hcard

lemma GHat_nonneg {n : ℕ} (p : Fin K → X → ℝ) (ω : SampleSpace X K n) (y : Fin K) (t : ℝ) :
    0 ≤ GHat p ω y t := by
  unfold GHat
  split_ifs
  · exact le_rfl
  · positivity

lemma GHat_le_one {n : ℕ} (p : Fin K → X → ℝ) (ω : SampleSpace X K n) (y : Fin K) (t : ℝ)
    (hy : 0 < classCount ω y) : GHat p ω y t ≤ 1 := by
  unfold GHat
  rw [dif_neg hy.ne']
  rw [div_le_one (Nat.cast_pos.mpr hy)]
  have hcard := Finset.card_filter_le
    (Finset.univ.filter (fun i : Fin n => (ω i).2 = y))
    (fun i : Fin n => p y (ω i).1 ≤ t)
  rw [Finset.filter_filter] at hcard
  simpa [classCount] using hcard

lemma CovClass_nonneg {n : ℕ} (phat : SampleSpace X K n → Fin K → X → ℝ)
    (ω : SampleSpace X K n) (y : Fin K) (t : ℝ) : 0 ≤ CovClass phat ω y t := by
  unfold CovClass
  split_ifs
  · exact le_rfl
  · positivity

lemma CovClass_le_one {n : ℕ} (phat : SampleSpace X K n → Fin K → X → ℝ)
    (ω : SampleSpace X K n) (y : Fin K) (t : ℝ) (hy : 0 < classCount ω y) :
    CovClass phat ω y t ≤ 1 := by
  unfold CovClass
  rw [dif_neg hy.ne']
  rw [div_le_one (Nat.cast_pos.mpr hy)]
  have hcard := Finset.card_filter_le
    (Finset.univ.filter (fun i : Fin n => (ω i).2 = y))
    (fun i : Fin n => t ≤ phat ω y (ω i).1)
  rw [Finset.filter_filter] at hcard
  simpa [classCount] using hcard

lemma CovTotal_nonneg {n : ℕ} (phat : SampleSpace X K n → Fin K → X → ℝ)
    (ω : SampleSpace X K n) (t : ℝ) : 0 ≤ CovTotal phat ω t := by
  unfold CovTotal
  positivity

lemma CovTotal_le_one {n : ℕ} (phat : SampleSpace X K n → Fin K → X → ℝ)
    (ω : SampleSpace X K n) (t : ℝ) (hn : 0 < n) : CovTotal phat ω t ≤ 1 := by
  unfold CovTotal
  rw [div_le_one (Nat.cast_pos.mpr hn)]
  have hcard : (Finset.univ.filter (fun i : Fin n =>
      t ≤ phat ω (ω i).2 (ω i).1)).card ≤ n := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n))
      (fun i : Fin n => t ≤ phat ω (ω i).2 (ω i).1)
  exact_mod_cast hcard

/-! ## Coverage comparison inequalities from the uniform sup-norm bound -/

lemma covClass_lower_of_sup_bound {n : ℕ} {p : Fin K → X → ℝ}
    {phat : SampleSpace X K n → Fin K → X → ℝ} {ω : SampleSpace X K n} {y : Fin K}
    {ε t : ℝ} (hy : 0 < classCount ω y)
    (hε : ∀ x, |phat ω y x - p y x| ≤ ε) :
    1 - GHat p ω y (t + ε) ≤ CovClass phat ω y t := by
  classical
  unfold GHat CovClass
  rw [dif_neg hy.ne', dif_neg hy.ne']
  set s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (ω i).2 = y) with hs
  have hcard : s.card = classCount ω y := rfl
  rw [← hcard]
  have hB : (Finset.univ.filter (fun i : Fin n =>
      (ω i).2 = y ∧ t ≤ phat ω y (ω i).1)) =
      s.filter (fun i : Fin n => t ≤ phat ω y (ω i).1) := by
    rw [hs]
    ext i
    simp
  have hA : (Finset.univ.filter (fun i : Fin n =>
      (ω i).2 = y ∧ p y (ω i).1 ≤ t + ε)) =
      s.filter (fun i : Fin n => p y (ω i).1 ≤ t + ε) := by
    rw [hs]
    ext i
    simp
  rw [hA, hB]
  have hpos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hy
  have hAle : (s.filter (fun i : Fin n => p y (ω i).1 ≤ t + ε)).card ≤ s.card :=
    Finset.card_filter_le _ _
  have h1 : (1 : ℝ) -
      ((s.filter (fun i : Fin n => p y (ω i).1 ≤ t + ε)).card : ℝ) / (s.card : ℝ) =
      ((s.card - (s.filter (fun i : Fin n => p y (ω i).1 ≤ t + ε)).card : ℕ) : ℝ) /
        (s.card : ℝ) := by
    rw [Nat.cast_sub hAle]
    field_simp
  rw [h1, div_le_div_iff_of_pos_right hpos]
  have hpartition := Finset.card_filter_add_card_filter_not (s := s)
    (p := fun i : Fin n => p y (ω i).1 ≤ t + ε)
  have hsubset : s.filter (fun i : Fin n => ¬ p y (ω i).1 ≤ t + ε) ⊆
      s.filter (fun i : Fin n => t ≤ phat ω y (ω i).1) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨hiS, hnot⟩ := hi
    have hpi : p y (ω i).1 > t + ε := not_le.mp hnot
    have hdiff := hε (ω i).1
    rw [abs_le] at hdiff
    have : phat ω y (ω i).1 ≥ p y (ω i).1 - ε := by linarith [hdiff.2]
    rw [Finset.mem_filter]
    exact ⟨hiS, by linarith⟩
  have hcardle : (s.filter (fun i : Fin n => ¬ p y (ω i).1 ≤ t + ε)).card ≤
      (s.filter (fun i : Fin n => t ≤ phat ω y (ω i).1)).card :=
    Finset.card_le_card hsubset
  have hnat : s.card - (s.filter (fun i : Fin n => p y (ω i).1 ≤ t + ε)).card ≤
      (s.filter (fun i : Fin n => t ≤ phat ω y (ω i).1)).card := by omega
  exact_mod_cast hnat

lemma covClass_upper_of_sup_bound {n : ℕ} {p : Fin K → X → ℝ}
    {phat : SampleSpace X K n → Fin K → X → ℝ} {ω : SampleSpace X K n} {y : Fin K}
    {ε t v : ℝ} (hy : 0 < classCount ω y)
    (hε : ∀ x, |phat ω y x - p y x| ≤ ε) (hv : v < t - ε) :
    CovClass phat ω y t ≤ 1 - GHat p ω y v := by
  classical
  unfold GHat CovClass
  rw [dif_neg hy.ne', dif_neg hy.ne']
  set s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (ω i).2 = y) with hs
  have hcard : s.card = classCount ω y := rfl
  rw [← hcard]
  have hB : (Finset.univ.filter (fun i : Fin n =>
      (ω i).2 = y ∧ t ≤ phat ω y (ω i).1)) =
      s.filter (fun i : Fin n => t ≤ phat ω y (ω i).1) := by
    rw [hs]
    ext i
    simp
  have hA : (Finset.univ.filter (fun i : Fin n =>
      (ω i).2 = y ∧ p y (ω i).1 ≤ v)) =
      s.filter (fun i : Fin n => p y (ω i).1 ≤ v) := by
    rw [hs]
    ext i
    simp
  rw [hA, hB]
  have hpos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hy
  have hAle : (s.filter (fun i : Fin n => p y (ω i).1 ≤ v)).card ≤ s.card :=
    Finset.card_filter_le _ _
  have h1 : (1 : ℝ) - ((s.filter (fun i : Fin n => p y (ω i).1 ≤ v)).card : ℝ) /
      (s.card : ℝ) =
      ((s.card - (s.filter (fun i : Fin n => p y (ω i).1 ≤ v)).card : ℕ) : ℝ) /
        (s.card : ℝ) := by
    rw [Nat.cast_sub hAle]
    field_simp
  rw [h1, div_le_div_iff_of_pos_right hpos]
  have hdisj : Disjoint (s.filter (fun i : Fin n => t ≤ phat ω y (ω i).1))
      (s.filter (fun i : Fin n => p y (ω i).1 ≤ v)) := by
    rw [Finset.disjoint_left]
    intro i hiB hiA
    rw [Finset.mem_filter] at hiB hiA
    have hB : t ≤ phat ω y (ω i).1 := hiB.2
    have hA : p y (ω i).1 ≤ v := hiA.2
    have hdiff := hε (ω i).1
    rw [abs_le] at hdiff
    have : phat ω y (ω i).1 ≤ p y (ω i).1 + ε := by linarith [hdiff.2]
    linarith
  have hsum := Finset.card_union_of_disjoint hdisj
  have hsub : (s.filter (fun i : Fin n => t ≤ phat ω y (ω i).1)) ∪
      (s.filter (fun i : Fin n => p y (ω i).1 ≤ v)) ⊆ s := by
    intro i hi
    rw [Finset.mem_union] at hi
    rcases hi with hi | hi <;> exact (Finset.mem_filter.mp hi).1
  have hle : ((s.filter (fun i : Fin n => t ≤ phat ω y (ω i).1)) ∪
      (s.filter (fun i : Fin n => p y (ω i).1 ≤ v))).card ≤ s.card :=
    Finset.card_le_card hsub
  have hnat : (s.filter (fun i : Fin n => t ≤ phat ω y (ω i).1)).card ≤
      s.card - (s.filter (fun i : Fin n => p y (ω i).1 ≤ v)).card := by omega
  exact_mod_cast hnat

/-! ## Basic properties of the class-conditional and total CDFs -/

lemma cdfClass_nonneg (P : Fin K → Measure X) (p : Fin K → X → ℝ) (y : Fin K) (t : ℝ) :
    0 ≤ cdfClass P p y t := ENNReal.toReal_nonneg

lemma cdfClass_le_one (P : Fin K → Measure X) [∀ y, IsProbabilityMeasure (P y)]
    (p : Fin K → X → ℝ) (y : Fin K) (t : ℝ) :
    cdfClass P p y t ≤ 1 := by
  unfold cdfClass
  have h := measure_mono (Set.subset_univ {x | p y x ≤ t}) (μ := P y)
  have h' : (P y {x | p y x ≤ t}).toReal ≤ (P y Set.univ).toReal :=
    ENNReal.toReal_mono (by simp) h
  simpa using h'

lemma cdfClass_mono (P : Fin K → Measure X) [∀ y, IsProbabilityMeasure (P y)]
    (p : Fin K → X → ℝ) (y : Fin K) :
    Monotone (cdfClass P p y) := by
  intro s t hst
  unfold cdfClass
  apply ENNReal.toReal_mono (by simp)
  apply measure_mono
  intro x hx
  exact le_trans hx hst

lemma cdfClass_eq_zero_of_nonpos (P : Fin K → Measure X) (p : Fin K → X → ℝ) (y : Fin K)
    (hp0 : ∀ x, 0 ≤ p y x) {t : ℝ} (ht : t < 0) : cdfClass P p y t = 0 := by
  unfold cdfClass
  have hempty : {x | p y x ≤ t} = ∅ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    linarith [hp0 x]
  rw [hempty, measure_empty, ENNReal.toReal_zero]

lemma cdfClass_eq_one_of_ge_one (P : Fin K → Measure X) (p : Fin K → X → ℝ) (y : Fin K)
    [IsProbabilityMeasure (P y)] (hp1 : ∀ x, p y x ≤ 1) {t : ℝ} (ht : 1 ≤ t) :
    cdfClass P p y t = 1 := by
  unfold cdfClass
  have huniv : {x | p y x ≤ t} = Set.univ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    linarith [hp1 x]
  rw [huniv, measure_univ, ENNReal.toReal_one]

lemma cdfTotal_nonneg (π : Fin K → ℝ) (P : Fin K → Measure X) (p : Fin K → X → ℝ) (t : ℝ)
    (hπ0 : ∀ y, 0 ≤ π y) : 0 ≤ cdfTotal π P p t := by
  unfold cdfTotal
  exact Finset.sum_nonneg (fun y _ => mul_nonneg (hπ0 y) (cdfClass_nonneg P p y t))

lemma cdfTotal_le_one (π : Fin K → ℝ) (P : Fin K → Measure X) (p : Fin K → X → ℝ) (t : ℝ)
    [∀ y, IsProbabilityMeasure (P y)]
    (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1) : cdfTotal π P p t ≤ 1 := by
  unfold cdfTotal
  calc
    ∑ y, π y * cdfClass P p y t ≤ ∑ y, π y * 1 := by
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left (cdfClass_le_one P p y t) (hπ0 y)
    _ = 1 := by simpa using hπ1

lemma cdfTotal_mono (π : Fin K → ℝ) (P : Fin K → Measure X) [∀ y, IsProbabilityMeasure (P y)]
    (p : Fin K → X → ℝ)
    (hπ0 : ∀ y, 0 ≤ π y) : Monotone (cdfTotal π P p) := by
  intro s t hst
  unfold cdfTotal
  apply Finset.sum_le_sum
  intro y _
  exact mul_le_mul_of_nonneg_left (cdfClass_mono P p y hst) (hπ0 y)

lemma cdfTotal_eq_zero_of_nonpos (π : Fin K → ℝ) (P : Fin K → Measure X) (p : Fin K → X → ℝ)
    (hp0 : ∀ y x, 0 ≤ p y x) {t : ℝ} (ht : t < 0) : cdfTotal π P p t = 0 := by
  unfold cdfTotal
  simp [cdfClass_eq_zero_of_nonpos P p _ (hp0 _) ht]

lemma cdfTotal_eq_one_of_ge_one (π : Fin K → ℝ) (P : Fin K → Measure X) (p : Fin K → X → ℝ)
    [∀ y, IsProbabilityMeasure (P y)]
    (hπ1 : ∑ y, π y = 1) (hp1 : ∀ y x, p y x ≤ 1) {t : ℝ} (ht : 1 ≤ t) :
    cdfTotal π P p t = 1 := by
  unfold cdfTotal
  simp [cdfClass_eq_one_of_ge_one P p _ (hp1 _) ht, hπ1]

/-! ## Interval measures and threshold perturbation bounds -/

lemma measure_interval_toReal {μ : Measure X} [IsProbabilityMeasure μ]
    (f : X → ℝ) (hf : Measurable f) {a b : ℝ} (hab : a ≤ b) :
    (μ {x | a < f x ∧ f x ≤ b}).toReal =
      (μ {x | f x ≤ b}).toReal - (μ {x | f x ≤ a}).toReal := by
  let A : Set X := {x | f x ≤ b}
  let B : Set X := {x | f x ≤ a}
  have hBA : B ⊆ A := by
    intro x hx
    exact le_trans hx hab
  have hBmeas : MeasurableSet B := measurableSet_le hf measurable_const
  have hset : {x | a < f x ∧ f x ≤ b} = A \ B := by
    ext x
    simp [A, B, and_comm]
  rw [hset, measure_diff hBA hBmeas.nullMeasurableSet (measure_ne_top μ B)]
  apply ENNReal.toReal_sub_of_le
  · exact measure_mono hBA
  · exact measure_ne_top μ A

lemma cdfClass_interval_toReal (P : Fin K → Measure X) [∀ y, IsProbabilityMeasure (P y)]
    (p : Fin K → X → ℝ) (hp_meas : ∀ y, Measurable (p y)) (y : Fin K)
    {a b : ℝ} (hab : a ≤ b) :
    (P y {x | a < p y x ∧ p y x ≤ b}).toReal =
      cdfClass P p y b - cdfClass P p y a :=
  measure_interval_toReal (μ := P y) (p y) (hp_meas y) hab

lemma probability_toReal_le_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) :
    (μ s).toReal ≤ 1 := by
  have h : (μ s).toReal ≤ (μ Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (Set.subset_univ s))
  simpa using h

lemma rpow_add_le {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 0 ≤ γ) :
    (a + b) ^ γ ≤ (2 : ℝ) ^ γ * (a ^ γ + b ^ γ) := by
  have hmax : a + b ≤ 2 * max a b := by
    have ha' : a ≤ max a b := le_max_left _ _
    have hb' : b ≤ max a b := le_max_right _ _
    linarith
  calc
    (a + b) ^ γ ≤ (2 * max a b) ^ γ := Real.rpow_le_rpow (add_nonneg ha hb) hmax hγ
    _ = (2 : ℝ) ^ γ * (max a b) ^ γ := Real.mul_rpow (by norm_num) (le_max_of_le_left ha)
    _ ≤ (2 : ℝ) ^ γ * (a ^ γ + b ^ γ) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) γ)
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]
        linarith [Real.rpow_nonneg ha γ]
      · rw [max_eq_left hba]
        linarith [Real.rpow_nonneg hb γ]

lemma threshold_symmDiff_subset_interval {p phat : X → ℝ} {t th D ε : ℝ}
    (hε0 : 0 ≤ ε) (hD0 : 0 ≤ D)
    (hε : ∀ x, |phat x - p x| ≤ ε) (hth : |th - t| ≤ D) :
    symmDiff {x | th ≤ phat x} {x | t ≤ p x} ⊆
      {x | t - 2 * (D + ε) < p x ∧ p x ≤ t + (D + ε)} := by
  intro x hx
  rw [Set.mem_symmDiff] at hx
  have hth' := abs_le.mp hth
  have hth_left : t - D ≤ th := by linarith [hth'.1]
  have hth_right : th ≤ t + D := by linarith [hth'.2]
  have hxε := abs_le.mp (hε x)
  have hD0eq : D + ε = 0 ∨ 0 < D + ε := by
    rcases lt_or_eq_of_le (add_nonneg hD0 hε0) with hpos | hzero
    · exact Or.inr hpos
    · exact Or.inl hzero.symm
  rw [Set.mem_setOf_eq]
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hp_lt : p x < t := lt_of_not_ge h2
    have hphat_lower : t - D ≤ phat x := le_trans hth_left h1
    have hp_lower : phat x - ε ≤ p x := by linarith [hxε.2]
    have hp_lower' : t - (D + ε) ≤ p x := by linarith
    have hpos : 0 < D + ε := by
      rcases hD0eq with hzero | hpos
      · rw [hzero] at hp_lower'
        linarith
      · exact hpos
    constructor <;> linarith
  · have hp_ge : t ≤ p x := h1
    have hphat_lt : phat x < th := lt_of_not_ge h2
    have hphat_upper : phat x < t + D := lt_of_lt_of_le hphat_lt hth_right
    have hp_upper : p x < t + (D + ε) := by linarith [hxε.1]
    have hpos : 0 < D + ε := by
      rcases hD0eq with hzero | hpos
      · rw [hzero] at hp_upper
        linarith
      · exact hpos
    constructor <;> linarith

/-! ## Inclusion lemmas for GHat and CovClass -/

lemma GHat_eq_zero_of_classCount_zero {n : ℕ} (p : Fin K → X → ℝ)
    (ω : SampleSpace X K n) (y : Fin K) (t : ℝ) (hy : classCount ω y = 0) :
    GHat p ω y t = 0 := by
  rw [GHat, dif_pos hy]

lemma CovClass_eq_zero_of_classCount_zero {n : ℕ}
    (phat : SampleSpace X K n → Fin K → X → ℝ)
    (ω : SampleSpace X K n) (y : Fin K) (t : ℝ) (hy : classCount ω y = 0) :
    CovClass phat ω y t = 0 := by
  rw [CovClass, dif_pos hy]

/-! ## Continuity and quantile cutoff lemmas -/

/-- Local density assumption (5)/(6): polynomial upper and lower bounds for the
CDF near a threshold. -/
def localDensityAt (G : ℝ → ℝ) (t c1 c2 γ s0 : ℝ) : Prop :=
  ∀ s : ℝ, |s| ≤ s0 →
    c1 * |s| ^ γ ≤ |G (t + s) - G t| ∧ |G (t + s) - G t| ≤ c2 * |s| ^ γ

lemma interval_measure_le_of_localDensity
    (P : Fin K → Measure X) [∀ y, IsProbabilityMeasure (P y)]
    (p : Fin K → X → ℝ) (hp_meas : ∀ y, Measurable (p y)) (y : Fin K)
    {t c1 c2 γ s0 R : ℝ}
    (hR0 : 0 ≤ R) (hγ : 0 < γ)
    (hdens : localDensityAt (cdfClass P p y) t c1 c2 γ s0)
    (h2Rle : 2 * R ≤ s0) :
    (P y {x | t - 2 * R < p y x ∧ p y x ≤ t + R}).toReal ≤
      c2 * (1 + (2 : ℝ) ^ γ) * R ^ γ := by
  let G : ℝ → ℝ := cdfClass P p y
  have hmono : Monotone G := cdfClass_mono P p y
  have hinterval : (P y {x | t - 2 * R < p y x ∧ p y x ≤ t + R}).toReal =
      G (t + R) - G (t - 2 * R) := by
    simpa [G] using cdfClass_interval_toReal P p hp_meas y (by linarith : t - 2 * R ≤ t + R)
  rw [hinterval]
  have hRle : R ≤ s0 := by linarith
  have hG1_abs : |G (t + R) - G t| = G (t + R) - G t := by
    rw [abs_of_nonneg]
    exact sub_nonneg.mpr (hmono (by linarith))
  have hG1 : G (t + R) - G t ≤ c2 * R ^ γ := by
    have hu := (hdens R (by rw [abs_of_nonneg hR0]; exact hRle)).2
    rw [hG1_abs, abs_of_nonneg hR0] at hu
    exact hu
  have hG2_abs : |G (t + -(2 * R)) - G t| = G t - G (t + -(2 * R)) := by
    rw [abs_of_nonpos]
    · ring
    · have : G (t + -(2 * R)) ≤ G t := hmono (by linarith)
      linarith
  have hG2 : G t - G (t - 2 * R) ≤ c2 * (2 * R) ^ γ := by
    have hu := (hdens (-(2 * R)) (by
      rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ 2 * R)]
      exact h2Rle)).2
    rw [hG2_abs, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 2 * R)] at hu
    simpa [show t + -(2 * R) = t - 2 * R by ring] using hu
  have h2Rpow : (2 * R) ^ γ = (2 : ℝ) ^ γ * R ^ γ :=
    Real.mul_rpow (by norm_num) hR0
  calc
    G (t + R) - G (t - 2 * R)
        = (G (t + R) - G t) + (G t - G (t - 2 * R)) := by ring
    _ ≤ c2 * R ^ γ + c2 * (2 * R) ^ γ := add_le_add hG1 hG2
    _ = c2 * (1 + (2 : ℝ) ^ γ) * R ^ γ := by rw [h2Rpow]; ring

lemma cdfClass_symmDiff_measure_le
    (P : Fin K → Measure X) [∀ y, IsProbabilityMeasure (P y)]
    (p : Fin K → X → ℝ) (hp_meas : ∀ y, Measurable (p y))
    {phat : X → ℝ} {y : Fin K} {t th c1 c2 γ s0 D ε : ℝ}
    (hε0 : 0 ≤ ε) (hD0 : 0 ≤ D) (hγ : 0 < γ)
    (hε : ∀ x, |phat x - p y x| ≤ ε) (hth : |th - t| ≤ D)
    (hdens : localDensityAt (cdfClass P p y) t c1 c2 γ s0)
    (hsmall : 2 * (D + ε) ≤ s0) :
    (P y (symmDiff {x | th ≤ phat x} {x | t ≤ p y x})).toReal ≤
      c2 * (1 + (2 : ℝ) ^ γ) * (D + ε) ^ γ := by
  let R : ℝ := D + ε
  have hR0 : 0 ≤ R := add_nonneg hD0 hε0
  have hsub : symmDiff {x | th ≤ phat x} {x | t ≤ p y x} ⊆
      {x | t - 2 * R < p y x ∧ p y x ≤ t + R} := by
    simpa [R] using threshold_symmDiff_subset_interval hε0 hD0 hε hth
  rcases lt_or_eq_of_le hR0 with hRpos | hRzero
  · have hRle : R ≤ s0 := by linarith
    have h2Rle : 2 * R ≤ s0 := by linarith
    let G : ℝ → ℝ := cdfClass P p y
    have hmono : Monotone G := cdfClass_mono P p y
    have hmeas : (P y (symmDiff {x | th ≤ phat x} {x | t ≤ p y x})).toReal ≤
        (P y {x | t - 2 * R < p y x ∧ p y x ≤ t + R}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hinterval : (P y {x | t - 2 * R < p y x ∧ p y x ≤ t + R}).toReal =
        G (t + R) - G (t - 2 * R) := by
      simpa [G] using cdfClass_interval_toReal P p hp_meas y (by linarith : t - 2 * R ≤ t + R)
    rw [hinterval] at hmeas
    have hG1_abs : |G (t + R) - G t| = G (t + R) - G t := by
      rw [abs_of_nonneg]
      exact sub_nonneg.mpr (hmono (by linarith))
    have hG1 : G (t + R) - G t ≤ c2 * R ^ γ := by
      have hu := (hdens R (by rw [abs_of_nonneg hR0]; exact hRle)).2
      rw [hG1_abs, abs_of_nonneg hR0] at hu
      exact hu
    have hG2_abs : |G (t + -(2 * R)) - G t| = G t - G (t + -(2 * R)) := by
      rw [abs_of_nonpos]
      · ring
      · have : G (t + -(2 * R)) ≤ G t := hmono (by linarith)
        linarith
    have hG2 : G t - G (t - 2 * R) ≤ c2 * (2 * R) ^ γ := by
      have hu := (hdens (-(2 * R)) (by
        rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ 2 * R)]
        exact h2Rle)).2
      rw [hG2_abs, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 2 * R)] at hu
      simpa [show t + -(2 * R) = t - 2 * R by ring] using hu
    have h2Rpow : (2 * R) ^ γ = (2 : ℝ) ^ γ * R ^ γ :=
      Real.mul_rpow (by norm_num) hR0
    calc
      (P y (symmDiff {x | th ≤ phat x} {x | t ≤ p y x})).toReal
          ≤ G (t + R) - G (t - 2 * R) := hmeas
      _ = (G (t + R) - G t) + (G t - G (t - 2 * R)) := by ring
      _ ≤ c2 * R ^ γ + c2 * (2 * R) ^ γ := add_le_add hG1 hG2
      _ = c2 * (1 + (2 : ℝ) ^ γ) * R ^ γ := by rw [h2Rpow]; ring
  · have hsempty : symmDiff {x | th ≤ phat x} {x | t ≤ p y x} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hx' := hsub hx
      simp only [Set.mem_setOf_eq] at hx'
      rw [← hRzero] at hx'
      linarith
    rw [hsempty, measure_empty, ENNReal.toReal_zero]
    change 0 ≤ c2 * (1 + (2 : ℝ) ^ γ) * R ^ γ
    rw [← hRzero, Real.zero_rpow hγ.ne']
    simp

lemma continuousAt_of_local_abs_bound {f : ℝ → ℝ} {t c γ s0 : ℝ}
    (hγ : 0 < γ) (hc : 0 < c) (hs0 : 0 < s0)
    (h : ∀ s : ℝ, |s| ≤ s0 → |f (t + s) - f t| ≤ c * |s| ^ γ) :
    ContinuousAt f t := by
  have hupper : Tendsto (fun s : ℝ => c * |s| ^ γ) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun s : ℝ => |s| ^ γ) :=
      (Real.continuous_rpow_const hγ.le).comp continuous_abs
    have hcont2 : Continuous (fun s : ℝ => c * |s| ^ γ) := continuous_const.mul hcont
    simpa [Real.zero_rpow hγ.ne'] using hcont2.tendsto 0
  rw [ContinuousAt, Metric.tendsto_nhds_nhds]
  intro ε hε
  rcases (Metric.tendsto_nhds_nhds.mp hupper) ε hε with ⟨δ1, hδ1pos, hδ1⟩
  refine ⟨min s0 δ1, lt_min hs0 hδ1pos, ?_⟩
  intro x hx
  have hxs0 : |x - t| ≤ s0 := by
    have hlt : dist x t < s0 := lt_of_lt_of_le hx (min_le_left _ _)
    simpa [Real.dist_eq] using le_of_lt hlt
  have hxlt : dist (x - t) (0 : ℝ) < δ1 := by
    have hlt : dist x t < δ1 := lt_of_lt_of_le hx (min_le_right _ _)
    simpa [Real.dist_eq, sub_zero] using hlt
  have hcbound := h (x - t) hxs0
  have hxeq : t + (x - t) = x := by ring
  rw [hxeq] at hcbound
  have hup_abs : |c * |x - t| ^ γ| < ε := by
    simpa [Real.dist_eq, sub_zero] using hδ1 hxlt
  have hup_nonneg : 0 ≤ c * |x - t| ^ γ :=
    mul_nonneg hc.le (Real.rpow_nonneg (abs_nonneg _) _)
  have hup : c * |x - t| ^ γ < ε := by
    rwa [abs_of_nonneg hup_nonneg] at hup_abs
  have hmain : |f x - f t| < ε := lt_of_le_of_lt hcbound hup
  simpa [Real.dist_eq] using hmain

lemma quantile_eq_of_continuousAt
    {G : ℝ → ℝ} {α t : ℝ}
    (hmono : Monotone G)
    (hcont : ContinuousAt G t)
    (ht : t = sInf {s : ℝ | α ≤ G s})
    (hne : {s : ℝ | α ≤ G s}.Nonempty)
    (hbdd : BddBelow {s : ℝ | α ≤ G s}) :
    G t = α := by
  apply le_antisymm
  · have hshift : Tendsto (fun ε : ℝ => t - ε) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
      have hc : Continuous (fun ε : ℝ => t - ε) := continuous_const.sub continuous_id
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hright : Tendsto (fun ε : ℝ => G (t - ε)) (𝓝[>] (0 : ℝ)) (𝓝 (G t)) :=
      hcont.tendsto.comp hshift
    have hevent : ∀ᶠ ε in 𝓝[>] (0 : ℝ), G (t - ε) ≤ α := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hpos : 0 < ε := hε
      have hnotmem : t - ε ∉ {s : ℝ | α ≤ G s} := by
        intro hmem
        have hle : sInf {s : ℝ | α ≤ G s} ≤ t - ε := csInf_le hbdd hmem
        linarith
      exact le_of_lt (not_le.mp hnotmem)
    exact le_of_tendsto hright hevent
  · have hshift : Tendsto (fun ε : ℝ => t + ε) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
      have hc : Continuous (fun ε : ℝ => t + ε) := continuous_const.add continuous_id
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hleft : Tendsto (fun ε : ℝ => G (t + ε)) (𝓝[>] (0 : ℝ)) (𝓝 (G t)) :=
      hcont.tendsto.comp hshift
    have hevent : ∀ᶠ ε in 𝓝[>] (0 : ℝ), α ≤ G (t + ε) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hpos : 0 < ε := hε
      have hlt : sInf {s : ℝ | α ≤ G s} < t + ε := by
        linarith
      rcases exists_lt_of_csInf_lt hne hlt with ⟨s, hs, hst⟩
      exact le_trans hs (hmono (le_of_lt hst))
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hleft hevent

lemma cutoffClass_eq
    (P : Fin K → Measure X) [∀ y, IsProbabilityMeasure (P y)]
    (p : Fin K → X → ℝ) (α : Fin K → ℝ) (y : Fin K)
    (hp0 : ∀ x, 0 ≤ p y x) (hp1 : ∀ x, p y x ≤ 1)
    (hα0 : 0 < α y) (hα1 : α y < 1)
    {c1 c2 γ s0 : ℝ} (hγ : 0 < γ) (hc2 : 0 < c2) (hs0 : 0 < s0)
    (hdens : localDensityAt (cdfClass P p y) (cutoffClass P p α y) c1 c2 γ s0) :
    cdfClass P p y (cutoffClass P p α y) = α y := by
  let S : Set ℝ := {s : ℝ | α y ≤ cdfClass P p y s}
  have hne : S.Nonempty := by
    refine ⟨1, ?_⟩
    change α y ≤ cdfClass P p y 1
    have h1 := cdfClass_eq_one_of_ge_one P p y hp1 (le_rfl : (1 : ℝ) ≤ 1)
    rw [h1]
    exact le_of_lt hα1
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    intro s hs
    by_contra hneg
    have hsneg : s < 0 := not_le.mp hneg
    have hzero := cdfClass_eq_zero_of_nonpos P p y hp0 hsneg
    have : cdfClass P p y s < α y := by rw [hzero]; exact hα0
    exact not_le.mpr this hs
  have hcont : ContinuousAt (cdfClass P p y) (cutoffClass P p α y) :=
    continuousAt_of_local_abs_bound hγ hc2 hs0 (fun s hs => (hdens s hs).2)
  exact quantile_eq_of_continuousAt (cdfClass_mono P p y) hcont rfl hne hbdd

lemma cutoffTotal_eq
    (π : Fin K → ℝ) (P : Fin K → Measure X) [∀ y, IsProbabilityMeasure (P y)]
    (p : Fin K → X → ℝ) (α : ℝ)
    (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1)
    (hp0 : ∀ y x, 0 ≤ p y x) (hp1 : ∀ y x, p y x ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1)
    {c1 c2 γ s0 : ℝ} (hγ : 0 < γ) (hc2 : 0 < c2) (hs0 : 0 < s0)
    (hdens : ∀ y, localDensityAt (cdfClass P p y) (cutoffTotal π P p α) c1 c2 γ s0) :
    cdfTotal π P p (cutoffTotal π P p α) = α := by
  let S : Set ℝ := {s : ℝ | α ≤ cdfTotal π P p s}
  have hne : S.Nonempty := by
    refine ⟨1, ?_⟩
    change α ≤ cdfTotal π P p 1
    have h1 := cdfTotal_eq_one_of_ge_one π P p hπ1 hp1 (le_rfl : (1 : ℝ) ≤ 1)
    rw [h1]
    exact le_of_lt hα1
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    intro s hs
    by_contra hneg
    have hsneg : s < 0 := not_le.mp hneg
    have hzero := cdfTotal_eq_zero_of_nonpos π P p hp0 hsneg
    have : cdfTotal π P p s < α := by rw [hzero]; exact hα0
    exact not_le.mpr this hs
  have hupper : ∀ s : ℝ, |s| ≤ s0 →
      |cdfTotal π P p (cutoffTotal π P p α + s) - cdfTotal π P p (cutoffTotal π P p α)| ≤
        c2 * |s| ^ γ := by
    intro s hs
    unfold cdfTotal
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ y : Fin K, (π y * cdfClass P p y (cutoffTotal π P p α + s) -
          π y * cdfClass P p y (cutoffTotal π P p α))|
          = |∑ y : Fin K, π y * (cdfClass P p y (cutoffTotal π P p α + s) -
              cdfClass P p y (cutoffTotal π P p α))| := by
                congr 1
                apply Finset.sum_congr rfl
                intro y _
                ring
      _ ≤ ∑ y : Fin K, |π y * (cdfClass P p y (cutoffTotal π P p α + s) -
              cdfClass P p y (cutoffTotal π P p α))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : Fin K, π y * (c2 * |s| ^ γ) := by
            apply Finset.sum_le_sum
            intro y _
            rw [abs_mul, abs_of_nonneg (hπ0 y)]
            exact mul_le_mul_of_nonneg_left ((hdens y s hs).2) (hπ0 y)
      _ = c2 * |s| ^ γ := by
            rw [← Finset.sum_mul, hπ1, one_mul]
  have hcont : ContinuousAt (cdfTotal π P p) (cutoffTotal π P p α) :=
    continuousAt_of_local_abs_bound hγ hc2 hs0 hupper
  exact quantile_eq_of_continuousAt (cdfTotal_mono π P p hπ0) hcont rfl hne hbdd

lemma covTotal_eq_sum_covClass {n : ℕ}
    (phat : SampleSpace X K n → Fin K → X → ℝ)
    (ω : SampleSpace X K n) (t : ℝ) (hn : 0 < n) :
    CovTotal phat ω t = ∑ y : Fin K, piHat ω y * CovClass phat ω y t := by
  classical
  unfold CovTotal piHat CovClass
  let good : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n => t ≤ phat ω (ω i).2 (ω i).1)
  change (good.card : ℝ) / (n : ℝ) = _
  have hfilter_eq (y : Fin K) :
      (Finset.univ.filter (fun i : Fin n =>
        (ω i).2 = y ∧ t ≤ phat ω y (ω i).1)) =
      (Finset.univ.filter (fun i : Fin n =>
        (ω i).2 = y ∧ t ≤ phat ω (ω i).2 (ω i).1)) := by
    ext i
    by_cases h : (ω i).2 = y <;> simp [h]
  have hterm (y : Fin K) :
      (classCount ω y : ℝ) / (n : ℝ) *
        (if h : classCount ω y = 0 then 0 else
          ((Finset.univ.filter (fun i : Fin n =>
            (ω i).2 = y ∧ t ≤ phat ω y (ω i).1)).card : ℝ) /
              (classCount ω y : ℝ)) =
      ((Finset.univ.filter (fun i : Fin n =>
        (ω i).2 = y ∧ t ≤ phat ω (ω i).2 (ω i).1)).card : ℝ) / (n : ℝ) := by
    rw [← hfilter_eq y]
    by_cases hy : classCount ω y = 0
    · have hm_le : (Finset.univ.filter (fun i : Fin n =>
          (ω i).2 = y ∧ t ≤ phat ω y (ω i).1)).card ≤ classCount ω y := by
        apply Finset.card_le_card
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hi.2.1⟩
      have hm0 : (Finset.univ.filter (fun i : Fin n =>
          (ω i).2 = y ∧ t ≤ phat ω y (ω i).1)).card = 0 := by omega
      simp [hy, hm0]
    · have hny : (classCount ω y : ℝ) ≠ 0 := by exact_mod_cast hy
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [dif_neg hy]
      field_simp [hny, hn']
  rw [Finset.sum_congr rfl (fun y _ => hterm y)]
  rw [← Finset.sum_div]
  congr 1
  have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := good)
    (t := (Finset.univ : Finset (Fin K))) (g := fun i : Fin n => (ω i).2)
  have hfilter (y : Fin K) :
      (Finset.univ.filter (fun i : Fin n =>
        (ω i).2 = y ∧ t ≤ phat ω (ω i).2 (ω i).1)) =
      good.filter (fun i : Fin n => (ω i).2 = y) := by
    ext i
    simp [good, and_comm]
  have hsum : (∑ y : Fin K,
      (Finset.univ.filter (fun i : Fin n =>
        (ω i).2 = y ∧ t ≤ phat ω (ω i).2 (ω i).1)).card) = good.card := by
    calc
      (∑ y : Fin K, (Finset.univ.filter (fun i : Fin n =>
          (ω i).2 = y ∧ t ≤ phat ω (ω i).2 (ω i).1)).card)
          = ∑ y : Fin K, (good.filter (fun i : Fin n => (ω i).2 = y)).card := by
            apply Finset.sum_congr rfl
            intro y _
            rw [hfilter y]
      _ = (good.filter (fun i : Fin n => (ω i).2 ∈ (Finset.univ : Finset (Fin K)))).card := hfib
      _ = good.card := by simp
  rw [← Nat.cast_sum, hsum]

/-! ## Monotonicity of empirical coverages -/

lemma CovClass_antitone {n : ℕ} (phat : SampleSpace X K n → Fin K → X → ℝ)
    (ω : SampleSpace X K n) (y : Fin K) :
    Antitone (fun t : ℝ => CovClass phat ω y t) := by
  intro s t hst
  simp only [CovClass]
  by_cases hy : classCount ω y = 0
  · simp [hy]
  · rw [dif_neg hy, dif_neg hy]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hcard : (Finset.univ.filter (fun i : Fin n =>
        (ω i).2 = y ∧ t ≤ phat ω y (ω i).1)).card ≤
        (Finset.univ.filter (fun i : Fin n =>
          (ω i).2 = y ∧ s ≤ phat ω y (ω i).1)).card := by
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi.1, le_trans hst hi.2⟩
    exact_mod_cast hcard

lemma CovTotal_antitone {n : ℕ} (phat : SampleSpace X K n → Fin K → X → ℝ)
    (ω : SampleSpace X K n) :
    Antitone (fun t : ℝ => CovTotal phat ω t) := by
  intro s t hst
  simp only [CovTotal]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hcard : (Finset.univ.filter (fun i : Fin n =>
      t ≤ phat ω (ω i).2 (ω i).1)).card ≤
      (Finset.univ.filter (fun i : Fin n =>
        s ≤ phat ω (ω i).2 (ω i).1)).card := by
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact le_trans hst hi
  exact_mod_cast hcard

/-! ## Cutoff shift constants and their algebra -/

def eta (n : ℕ) : ℝ := Real.sqrt (Real.log n / n)

lemma eta_nonneg (n : ℕ) : 0 ≤ eta n := Real.sqrt_nonneg _

lemma eta_pos {n : ℕ} (hn : 1 < n) : 0 < eta n := by
  unfold eta
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn1
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  exact Real.sqrt_pos.mpr (div_pos hlog hnpos)

def deltaOf (M c c1 γ η : ℝ) : ℝ := (M * c * η / c1) ^ (1 / γ)

lemma deltaOf_nonneg {M c c1 γ η : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hc1 : 0 < c1) (hη : 0 ≤ η) : 0 ≤ deltaOf M c c1 γ η := by
  unfold deltaOf
  apply Real.rpow_nonneg
  positivity

lemma deltaOf_const {M c c1 γ η : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hc1 : 0 < c1) (hη : 0 ≤ η) :
    c1 * (deltaOf M c c1 γ η) ^ γ = M * c * η := by
  unfold deltaOf
  rw [one_div, Real.rpow_inv_rpow (by positivity) hγ.ne']
  have hc1ne : c1 ≠ 0 := hc1.ne'
  field_simp [hc1ne]

lemma deltaOf_pow_eq {M c c1 γ η : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M)
    (hc : 0 < c) (hc1 : 0 < c1) (hη : 0 ≤ η) :
    (deltaOf M c c1 γ η) ^ γ = (M * c / c1) * η := by
  have h := deltaOf_const hγ hM hc.le hc1 hη
  calc
    (deltaOf M c c1 γ η) ^ γ = (c1 * (deltaOf M c c1 γ η) ^ γ) / c1 := by
      field_simp [hc1.ne']
    _ = (M * c * η) / c1 := by rw [h]
    _ = (M * c / c1) * η := by field_simp [hc1.ne']

lemma deltaOf_K_add_one_pow_le {K : ℕ} {c c1 γ η : ℝ}
    (hKpos : 0 < K) (hγ : 0 < γ) (hc : 0 < c) (hc1 : 0 < c1) (hη : 0 ≤ η) :
    (deltaOf ((K : ℝ) + 1) c c1 γ η) ^ γ ≤
      (2 * c / c1) * ((K : ℝ) * η) := by
  have hM0 : 0 ≤ (K : ℝ) + 1 := by positivity
  rw [deltaOf_pow_eq hγ hM0 hc hc1 hη]
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKpos
  have hKle : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by linarith
  have hcoef : 0 ≤ c * η / c1 := div_nonneg (mul_nonneg hc.le hη) hc1.le
  calc
    ((K : ℝ) + 1) * c / c1 * η = ((K : ℝ) + 1) * (c * η / c1) := by
      field_simp [hc1.ne']
    _ ≤ (2 * (K : ℝ)) * (c * η / c1) := mul_le_mul_of_nonneg_right hKle hcoef
    _ = (2 * c / c1) * ((K : ℝ) * η) := by
      field_simp [hc1.ne']

lemma eta_tendsto_zero : Tendsto eta atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
    simpa using h
  have hnat : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    hlog.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))
      atTop (𝓝 (Real.sqrt 0)) := Tendsto.sqrt hnat
  simpa only [eta, Real.sqrt_zero] using hsqrt

lemma exists_deltaOf_lt {M c c1 γ s0 : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hc1 : 0 < c1)
    (hγ : 0 < γ) (hs0 : 0 < s0) :
    ∃ N : ℕ, ∀ n ≥ N, deltaOf M c c1 γ (eta n) < s0 := by
  have hs0pow : 0 < s0 ^ γ := Real.rpow_pos_of_pos hs0 γ
  have hev : ∀ᶠ n : ℕ in atTop, (M * c / c1) * eta n < s0 ^ γ := by
    have hlim : Tendsto (fun n : ℕ => (M * c / c1) * eta n) atTop (𝓝 0) := by
      simpa using eta_tendsto_zero.const_mul (M * c / c1)
    exact hlim.eventually (gt_mem_nhds hs0pow)
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  have hA0 : 0 ≤ (M * c / c1) * eta n := by
    have hMcc : 0 ≤ M * c / c1 := div_nonneg (mul_nonneg hM hc.le) hc1.le
    exact mul_nonneg hMcc (eta_nonneg n)
  have hlt := hN n hn
  have hpowlt : ((M * c / c1) * eta n) ^ (1 / γ) < (s0 ^ γ) ^ (1 / γ) :=
    Real.rpow_lt_rpow hA0 hlt (one_div_pos.mpr hγ)
  have hright : (s0 ^ γ) ^ (1 / γ) = s0 := by
    rw [← Real.rpow_mul hs0.le, mul_one_div_cancel hγ.ne', Real.rpow_one]
  have hleft : ((M * c / c1) * eta n) ^ (1 / γ) =
      deltaOf M c c1 γ (eta n) := by
    unfold deltaOf
    congr 1
    field_simp [hc1.ne']
  rwa [hleft, hright] at hpowlt

lemma two_mul_add_rpow_le {a b γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 0 ≤ γ) :
    (2 * a + b) ^ γ ≤ (2 : ℝ) ^ γ * ((2 : ℝ) ^ γ * a ^ γ + b ^ γ) := by
  have h2a : 0 ≤ 2 * a := mul_nonneg (by norm_num) ha
  calc
    (2 * a + b) ^ γ ≤ (2 : ℝ) ^ γ * ((2 * a) ^ γ + b ^ γ) :=
      rpow_add_le h2a hb hγ
    _ = (2 : ℝ) ^ γ * ((2 : ℝ) ^ γ * a ^ γ + b ^ γ) := by
      rw [Real.mul_rpow (by norm_num) ha]

lemma linear_combo_le_max {A B a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    A * a + B * b ≤ max A B * (a + b) := by
  rcases le_total A B with hAB | hBA
  · rw [max_eq_right hAB]
    nlinarith
  · rw [max_eq_left hBA]
    nlinarith

lemma one_le_mul_rpow_of_ge {s0 ε γ : ℝ} (hs0 : 0 < s0) (hγ : 0 < γ)
    (hε : s0 / 8 ≤ ε) :
    1 ≤ (8 / s0) ^ γ * ε ^ γ := by
  have hc0 : 0 ≤ 8 / s0 := by positivity
  have hε0 : 0 ≤ ε := by linarith
  have hmul : (8 / s0) * (s0 / 8) = 1 := by field_simp [hs0.ne']
  have hprod : 1 ≤ (8 / s0) * ε := by
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left hε hc0
  calc
    (1 : ℝ) = (1 : ℝ) ^ γ := by rw [Real.one_rpow]
    _ ≤ ((8 / s0) * ε) ^ γ := Real.rpow_le_rpow (by norm_num) hprod hγ.le
    _ = (8 / s0) ^ γ * ε ^ γ := Real.mul_rpow hc0 hε0

def rateConstant (c c1 c2 γ : ℝ) : ℝ :=
  c2 * (1 + (2 : ℝ) ^ γ) * ((2 : ℝ) ^ γ * max ((2 : ℝ) ^ γ) (2 * c / c1))

lemma class_local_bound_le_rateConstant
    {c c1 c2 γ ε η δ : ℝ}
    (hc : 0 < c) (hc1 : 0 < c1) (hc2 : 0 ≤ c2) (hγ : 0 < γ)
    (hε0 : 0 ≤ ε) (hη0 : 0 ≤ η) (hδ0 : 0 ≤ δ)
    (hδpow : δ ^ γ = (2 * c / c1) * η) :
    c2 * (1 + (2 : ℝ) ^ γ) * (2 * ε + δ) ^ γ ≤
      rateConstant c c1 c2 γ * (ε ^ γ + η) := by
  let A : ℝ := (2 : ℝ) ^ γ
  let B : ℝ := 2 * c / c1
  have hA0 : 0 ≤ A := Real.rpow_nonneg (by norm_num) γ
  have hεγ0 : 0 ≤ ε ^ γ := Real.rpow_nonneg hε0 γ
  have hcomb1 : (2 * ε + δ) ^ γ ≤ A * (A * ε ^ γ + B * η) := by
    calc
      (2 * ε + δ) ^ γ ≤ A * (A * ε ^ γ + δ ^ γ) := by
        simpa [A] using two_mul_add_rpow_le hε0 hδ0 hγ.le
      _ = A * (A * ε ^ γ + B * η) := by rw [hδpow]
  have hcomb2 : A * ε ^ γ + B * η ≤ max A B * (ε ^ γ + η) :=
    linear_combo_le_max (A := A) (B := B) (a := ε ^ γ) (b := η) hεγ0 hη0
  have hc2nonneg : 0 ≤ c2 := hc2
  have h1A0 : 0 ≤ 1 + A := by linarith
  calc
    c2 * (1 + (2 : ℝ) ^ γ) * (2 * ε + δ) ^ γ
        ≤ c2 * (1 + A) * (A * (A * ε ^ γ + B * η)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc2nonneg h1A0)
          simpa [A, B] using hcomb1
    _ = c2 * (1 + A) * A * (A * ε ^ γ + B * η) := by ring
    _ ≤ c2 * (1 + A) * A * (max A B * (ε ^ γ + η)) := by
          exact mul_le_mul_of_nonneg_left hcomb2
            (mul_nonneg (mul_nonneg hc2nonneg h1A0) hA0)
    _ = rateConstant c c1 c2 γ * (ε ^ γ + η) := by
          simp only [rateConstant, A, B]
          ring

lemma total_local_bound_le_rateConstant
    {c c1 c2 γ K ε η δ : ℝ}
    (hc : 0 < c) (hc1 : 0 < c1) (hc2 : 0 ≤ c2) (hγ : 0 < γ)
    (hε0 : 0 ≤ ε) (hη0 : 0 ≤ η) (hδ0 : 0 ≤ δ) (hK0 : 0 ≤ K)
    (hδpow : δ ^ γ ≤ (2 * c / c1) * (K * η)) :
    c2 * (1 + (2 : ℝ) ^ γ) * (2 * ε + δ) ^ γ ≤
      rateConstant c c1 c2 γ * (ε ^ γ + K * η) := by
  let A : ℝ := (2 : ℝ) ^ γ
  let B : ℝ := 2 * c / c1
  have hA0 : 0 ≤ A := Real.rpow_nonneg (by norm_num) γ
  have hεγ0 : 0 ≤ ε ^ γ := Real.rpow_nonneg hε0 γ
  have hKη0 : 0 ≤ K * η := mul_nonneg hK0 hη0
  have hcomb1 : (2 * ε + δ) ^ γ ≤ A * (A * ε ^ γ + B * (K * η)) := by
    calc
      (2 * ε + δ) ^ γ ≤ A * (A * ε ^ γ + δ ^ γ) := by
        simpa [A] using two_mul_add_rpow_le hε0 hδ0 hγ.le
      _ ≤ A * (A * ε ^ γ + B * (K * η)) := by
        apply mul_le_mul_of_nonneg_left _ hA0
        linarith
  have hcomb2 : A * ε ^ γ + B * (K * η) ≤ max A B * (ε ^ γ + K * η) :=
    linear_combo_le_max (A := A) (B := B) (a := ε ^ γ) (b := K * η) hεγ0 hKη0
  have h1A0 : 0 ≤ 1 + A := by linarith
  calc
    c2 * (1 + (2 : ℝ) ^ γ) * (2 * ε + δ) ^ γ
        ≤ c2 * (1 + A) * (A * (A * ε ^ γ + B * (K * η))) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc2 h1A0)
          simpa [A, B] using hcomb1
    _ = c2 * (1 + A) * A * (A * ε ^ γ + B * (K * η)) := by ring
    _ ≤ c2 * (1 + A) * A * (max A B * (ε ^ γ + K * η)) := by
          exact mul_le_mul_of_nonneg_left hcomb2
            (mul_nonneg (mul_nonneg hc2 h1A0) hA0)
    _ = rateConstant c c1 c2 γ * (ε ^ γ + K * η) := by
          simp only [rateConstant, A, B]
          ring

/-! ## Boundedness and nonemptiness of the empirical coverage threshold sets -/

lemma classThresholdSet_bddAbove {n : ℕ} (phat : SampleSpace X K n → Fin K → X → ℝ)
    (ω : SampleSpace X K n) (y : Fin K) {α : ℝ} (hα1 : α < 1)
    (hy : 0 < classCount ω y) :
    BddAbove {t : ℝ | 1 - α ≤ CovClass phat ω y t} := by
  have hcard : classCount ω y ≤ n := by
    simpa [classCount] using Finset.card_filter_le
      (Finset.univ : Finset (Fin n)) (fun i : Fin n => (ω i).2 = y)
  have hn0 : 0 < n := lt_of_lt_of_le hy hcard
  letI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n => phat ω y (ω i).1)
  refine ⟨M, ?_⟩
  intro t ht
  by_contra hgt
  have htM : M < t := not_le.mp hgt
  have hCov0 : CovClass phat ω y t = 0 := by
    simp only [CovClass]
    rw [dif_neg hy.ne']
    have hfilter : (Finset.univ.filter (fun i : Fin n =>
        (ω i).2 = y ∧ t ≤ phat ω y (ω i).1)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hle : phat ω y (ω i).1 ≤ M :=
        Finset.le_sup' (fun j : Fin n => phat ω y (ω j).1) (Finset.mem_univ i)
      linarith [hi.2]
    rw [hfilter]
    simp
  have hle0 : 1 - α ≤ 0 := by simpa [hCov0] using ht
  linarith

lemma totalThresholdSet_bddAbove {n : ℕ} (phat : SampleSpace X K n → Fin K → X → ℝ)
    (ω : SampleSpace X K n) {α : ℝ} (hα1 : α < 1) (hn : 0 < n) :
    BddAbove {t : ℝ | 1 - α ≤ CovTotal phat ω t} := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin n => phat ω (ω i).2 (ω i).1)
  refine ⟨M, ?_⟩
  intro t ht
  by_contra hgt
  have htM : M < t := not_le.mp hgt
  have hCov0 : CovTotal phat ω t = 0 := by
    simp only [CovTotal]
    have hfilter : (Finset.univ.filter (fun i : Fin n =>
        t ≤ phat ω (ω i).2 (ω i).1)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hle : phat ω (ω i).2 (ω i).1 ≤ M :=
        Finset.le_sup' (fun j : Fin n => phat ω (ω j).2 (ω j).1) (Finset.mem_univ i)
      linarith
    rw [hfilter]
    simp
  have hle0 : 1 - α ≤ 0 := by simpa [hCov0] using ht
  linarith

lemma classThresholdSet_nonempty {n : ℕ} (phat : SampleSpace X K n → Fin K → X → ℝ)
    (ω : SampleSpace X K n) (y : Fin K) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hy : 0 < classCount ω y) :
    {t : ℝ | 1 - α ≤ CovClass phat ω y t}.Nonempty := by
  have hcard : classCount ω y ≤ n := by
    simpa [classCount] using Finset.card_filter_le
      (Finset.univ : Finset (Fin n)) (fun i : Fin n => (ω i).2 = y)
  have hn0 : 0 < n := lt_of_lt_of_le hy hcard
  letI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n => phat ω y (ω i).1)
  refine ⟨m - 1, ?_⟩
  have hCov1 : CovClass phat ω y (m - 1) = 1 := by
    simp only [CovClass]
    rw [dif_neg hy.ne']
    have hfilter : (Finset.univ.filter (fun i : Fin n =>
        (ω i).2 = y ∧ m - 1 ≤ phat ω y (ω i).1)) =
        Finset.univ.filter (fun i : Fin n => (ω i).2 = y) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact h.1
      · intro h
        refine ⟨h, ?_⟩
        have hle : m ≤ phat ω y (ω i).1 :=
          Finset.inf'_le (fun j : Fin n => phat ω y (ω j).1) (Finset.mem_univ i)
        linarith
    rw [hfilter]
    change ((classCount ω y : ℕ) : ℝ) / (classCount ω y : ℝ) = 1
    exact div_self (by exact_mod_cast hy.ne')
  change 1 - α ≤ CovClass phat ω y (m - 1)
  rw [hCov1]
  exact sub_le_self 1 hα0

lemma tHatClass_ge_of_empirical
    (P : Fin K → Measure X) [∀ y, IsProbabilityMeasure (P y)]
    (p : Fin K → X → ℝ) (α : Fin K → ℝ) (y : Fin K)
    {n : ℕ} {phat : SampleSpace X K n → Fin K → X → ℝ} {ω : SampleSpace X K n}
    {c ε c1 c2 γ s0 η : ℝ}
    (hα0 : 0 < α y) (hα1 : α y < 1)
    (hc : 0 < c) (hc1 : 0 < c1) (hγ : 0 < γ) (hη0 : 0 ≤ η)
    (hy : 0 < classCount ω y)
    (hcut : cdfClass P p y (cutoffClass P p α y) = α y)
    (hdens : localDensityAt (cdfClass P p y) (cutoffClass P p α y) c1 c2 γ s0)
    (hδs : deltaOf 2 c c1 γ η ≤ s0)
    (hε : ∀ x, |phat ω y x - p y x| ≤ ε)
    (hG : ∀ t, |GHat p ω y t - cdfClass P p y t| ≤ c * η) :
    cutoffClass P p α y - (ε + deltaOf 2 c c1 γ η) ≤
      tHatClass phat ω y (α y) := by
  let t : ℝ := cutoffClass P p α y
  let δ : ℝ := deltaOf 2 c c1 γ η
  have hδ0 : 0 ≤ δ := deltaOf_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc.le hc1 hη0
  have hbdd : BddAbove {s : ℝ | 1 - α y ≤ CovClass phat ω y s} :=
    classThresholdSet_bddAbove phat ω y hα1 hy
  apply le_csSup hbdd
  change 1 - α y ≤ CovClass phat ω y (t - (ε + δ))
  have hδpow : c1 * δ ^ γ = 2 * c * η :=
    deltaOf_const hγ (by norm_num : (0 : ℝ) ≤ 2) hc.le hc1 hη0
  have hloc := (hdens (-δ) (by
    rw [abs_neg, abs_of_nonneg hδ0]
    exact hδs)).1
  have hGabs : |cdfClass P p y (t + (-δ)) - cdfClass P p y t| =
      cdfClass P p y t - cdfClass P p y (t + (-δ)) := by
    rw [abs_of_nonpos]
    · ring
    · have hle : cdfClass P p y (t + (-δ)) ≤ cdfClass P p y t :=
        cdfClass_mono P p y (by linarith)
      linarith
  rw [abs_neg, abs_of_nonneg hδ0, hGabs, hcut] at hloc
  have hGle : cdfClass P p y (t - δ) ≤ α y - 2 * c * η := by
    have hloc' : 2 * c * η ≤ α y - cdfClass P p y (t + (-δ)) := by
      simpa [hδpow] using hloc
    have heq : t + (-δ) = t - δ := by ring
    rw [heq] at hloc'
    linarith
  have hGHle : GHat p ω y (t - δ) ≤ α y := by
    have hGH := (abs_le.mp (hG (t - δ))).2
    have hcη : 0 ≤ c * η := mul_nonneg hc.le hη0
    linarith
  have hcov := covClass_lower_of_sup_bound
    (p := p) (phat := phat) (ω := ω) (y := y) (ε := ε) (t := t - (ε + δ)) hy hε
  have hshift : t - (ε + δ) + ε = t - δ := by ring
  rw [hshift] at hcov
  linarith

lemma tHatClass_le_of_empirical
    (P : Fin K → Measure X) [∀ y, IsProbabilityMeasure (P y)]
    (p : Fin K → X → ℝ) (α : Fin K → ℝ) (y : Fin K)
    {n : ℕ} {phat : SampleSpace X K n → Fin K → X → ℝ} {ω : SampleSpace X K n}
    {c ε c1 c2 γ s0 η : ℝ}
    (hα0 : 0 < α y) (hα1 : α y < 1)
    (hc : 0 < c) (hc1 : 0 < c1) (hγ : 0 < γ) (hη0 : 0 ≤ η)
    (hy : 0 < classCount ω y)
    (hcut : cdfClass P p y (cutoffClass P p α y) = α y)
    (hdens : localDensityAt (cdfClass P p y) (cutoffClass P p α y) c1 c2 γ s0)
    (hδs : deltaOf 2 c c1 γ η < s0)
    (hε : ∀ x, |phat ω y x - p y x| ≤ ε)
    (hG : ∀ t, |GHat p ω y t - cdfClass P p y t| ≤ c * η) :
    tHatClass phat ω y (α y) ≤
      cutoffClass P p α y + (ε + deltaOf 2 c c1 γ η) := by
  let t : ℝ := cutoffClass P p α y
  let δ : ℝ := deltaOf 2 c c1 γ η
  have hδ0 : 0 ≤ δ := deltaOf_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc.le hc1 hη0
  have hne : {s : ℝ | 1 - α y ≤ CovClass phat ω y s}.Nonempty :=
    classThresholdSet_nonempty phat ω y hα0.le hα1 hy
  apply csSup_le hne
  intro s hs
  by_contra hgt
  have hsU : t + (ε + δ) < s := by linarith
  let v : ℝ := (s - ε + (t + δ)) / 2
  have hv_gt : t + δ < v := by dsimp [v]; linarith
  have hv_lt : v < s - ε := by dsimp [v]; linarith
  let q : ℝ := min ((δ + s0) / 2) (v - t)
  have hqδ : δ < q := by
    apply lt_min
    · linarith
    · linarith
  have hq_s0 : q ≤ s0 := by
    have := min_le_left ((δ + s0) / 2) (v - t)
    linarith
  have hq_v : t + q ≤ v := by
    have := min_le_right ((δ + s0) / 2) (v - t)
    linarith
  have hq0 : 0 ≤ q := le_of_lt (lt_of_le_of_lt hδ0 hqδ)
  have hloc := (hdens q (by rw [abs_of_nonneg hq0]; exact hq_s0)).1
  have hGabs : |cdfClass P p y (t + q) - cdfClass P p y t| =
      cdfClass P p y (t + q) - cdfClass P p y t := by
    rw [abs_of_nonneg]
    exact sub_nonneg.mpr (cdfClass_mono P p y (by linarith))
  rw [abs_of_nonneg hq0, hGabs] at hloc
  have hδpow : c1 * δ ^ γ = 2 * c * η :=
    deltaOf_const hγ (by norm_num : (0 : ℝ) ≤ 2) hc.le hc1 hη0
  have hqpow_gt : δ ^ γ < q ^ γ := Real.rpow_lt_rpow hδ0 hqδ hγ
  have hc1q : c1 * δ ^ γ < c1 * q ^ γ := mul_lt_mul_of_pos_left hqpow_gt hc1
  have hmono := cdfClass_mono P p y hq_v
  have hGv_gt' : cdfClass P p y t + 2 * c * η < cdfClass P p y v := by
    calc
      cdfClass P p y t + 2 * c * η = cdfClass P p y t + c1 * δ ^ γ := by rw [hδpow]
      _ < cdfClass P p y t + c1 * q ^ γ := by linarith
      _ ≤ cdfClass P p y (t + q) := by linarith [hloc]
      _ ≤ cdfClass P p y v := hmono
  have hGv_gt : cdfClass P p y t + c * η < cdfClass P p y v := by
    have hcη : 0 ≤ c * η := mul_nonneg hc.le hη0
    linarith
  have hGH_gt : α y + c * η < GHat p ω y v := by
    rw [show t = cutoffClass P p α y from rfl, hcut] at hGv_gt'
    have hGH := (abs_le.mp (hG v)).1
    linarith
  have hcov := covClass_upper_of_sup_bound
    (p := p) (phat := phat) (ω := ω) (y := y) (ε := ε) (t := s) (v := v) hy hε hv_lt
  have hcovlt : CovClass phat ω y s < 1 - α y := by
    have hcη : 0 ≤ c * η := mul_nonneg hc.le hη0
    linarith
  exact not_le.mpr hcovlt hs

lemma totalThresholdSet_nonempty {n : ℕ} (phat : SampleSpace X K n → Fin K → X → ℝ)
    (ω : SampleSpace X K n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hn : 0 < n) :
    {t : ℝ | 1 - α ≤ CovTotal phat ω t}.Nonempty := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun i : Fin n => phat ω (ω i).2 (ω i).1)
  refine ⟨m - 1, ?_⟩
  have hCov1 : CovTotal phat ω (m - 1) = 1 := by
    simp only [CovTotal]
    have hfilter : (Finset.univ.filter (fun i : Fin n =>
        m - 1 ≤ phat ω (ω i).2 (ω i).1)) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hle : m ≤ phat ω (ω i).2 (ω i).1 :=
        Finset.inf'_le (fun j : Fin n => phat ω (ω j).2 (ω j).1) (Finset.mem_univ i)
      linarith
    rw [hfilter]
    simp [Nat.cast_ne_zero.mpr hn.ne']
  change 1 - α ≤ CovTotal phat ω (m - 1)
  rw [hCov1]
  exact sub_le_self 1 hα0

lemma sum_piHat_mul_sub_one_eq {n : ℕ} (ω : SampleSpace X K n) (hn : 0 < n)
    (G : Fin K → ℝ) :
    ∑ y, piHat ω y * (1 - G y) = 1 - ∑ y, piHat ω y * G y := by
  calc
    ∑ y, piHat ω y * (1 - G y) = ∑ y, (piHat ω y - piHat ω y * G y) := by
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = (∑ y, piHat ω y) - ∑ y, piHat ω y * G y :=
      Finset.sum_sub_distrib (fun y => piHat ω y) (fun y => piHat ω y * G y)
    _ = 1 - ∑ y, piHat ω y * G y := by rw [sum_piHat ω hn]

lemma sum_piHat_mul_cdfClass_abs_le
    (P : Fin K → Measure X) [∀ y, IsProbabilityMeasure (P y)]
    (p : Fin K → X → ℝ) (π : Fin K → ℝ)
    {n : ℕ} (ω : SampleSpace X K n) (t : ℝ) {c η : ℝ}
    (hcη : 0 ≤ c * η) (hpi : ∀ y, |piHat ω y - π y| ≤ c * η) :
    |∑ y, piHat ω y * cdfClass P p y t - ∑ y, π y * cdfClass P p y t| ≤
      (K : ℝ) * c * η := by
  have hdiff : ∑ y, piHat ω y * cdfClass P p y t - ∑ y, π y * cdfClass P p y t =
      ∑ y, (piHat ω y - π y) * cdfClass P p y t := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hdiff]
  calc
    |∑ y, (piHat ω y - π y) * cdfClass P p y t|
        ≤ ∑ y, |(piHat ω y - π y) * cdfClass P p y t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : Fin K, c * η := by
          apply Finset.sum_le_sum
          intro y _
          rw [abs_mul, abs_of_nonneg (cdfClass_nonneg P p y t)]
          calc
            |piHat ω y - π y| * cdfClass P p y t ≤ (c * η) * 1 :=
              mul_le_mul (hpi y) (cdfClass_le_one P p y t)
                (cdfClass_nonneg P p y t) hcη
            _ = c * η := by ring
    _ = (K : ℝ) * c * η := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp [nsmul_eq_mul]
          ring

lemma tHatTotal_ge_of_empirical
    (P : Fin K → Measure X) [∀ y, IsProbabilityMeasure (P y)]
    (π : Fin K → ℝ) (p : Fin K → X → ℝ) (α : ℝ)
    {n : ℕ} {phat : SampleSpace X K n → Fin K → X → ℝ} {ω : SampleSpace X K n}
    {c ε c1 c2 γ s0 η : ℝ}
    (hπ1 : ∑ y, π y = 1) (hα1 : α < 1) (hn : 0 < n)
    (hEpos : ∀ y, 0 < classCount ω y)
    (hc : 0 < c) (hc1 : 0 < c1) (hγ : 0 < γ) (hη0 : 0 ≤ η)
    (hcut : cdfTotal π P p (cutoffTotal π P p α) = α)
    (hdens : ∀ y, localDensityAt (cdfClass P p y) (cutoffTotal π P p α) c1 c2 γ s0)
    (hδs : deltaOf ((K : ℝ) + 1) c c1 γ η ≤ s0)
    (hε : ∀ y x, |phat ω y x - p y x| ≤ ε)
    (hG : ∀ y t, |GHat p ω y t - cdfClass P p y t| ≤ c * η)
    (hpi : ∀ y, |piHat ω y - π y| ≤ c * η) :
    cutoffTotal π P p α - (ε + deltaOf ((K : ℝ) + 1) c c1 γ η) ≤
      tHatTotal phat ω α := by
  let t : ℝ := cutoffTotal π P p α
  let δ : ℝ := deltaOf ((K : ℝ) + 1) c c1 γ η
  have hM0 : 0 ≤ (K : ℝ) + 1 := by positivity
  have hδ0 : 0 ≤ δ := deltaOf_nonneg hM0 hc.le hc1 hη0
  have hcη : 0 ≤ c * η := mul_nonneg hc.le hη0
  have hbdd : BddAbove {s : ℝ | 1 - α ≤ CovTotal phat ω s} :=
    totalThresholdSet_bddAbove phat ω hα1 hn
  apply le_csSup hbdd
  change 1 - α ≤ CovTotal phat ω (t - (ε + δ))
  have hδpow : c1 * δ ^ γ = ((K : ℝ) + 1) * c * η :=
    deltaOf_const hγ hM0 hc.le hc1 hη0
  have hterm : ∀ y : Fin K,
      1 - cdfClass P p y t + (K : ℝ) * c * η ≤
        CovClass phat ω y (t - (ε + δ)) := by
    intro y
    have hloc := (hdens y (-δ) (by
      rw [abs_neg, abs_of_nonneg hδ0]
      exact hδs)).1
    have hGabs : |cdfClass P p y (t + (-δ)) - cdfClass P p y t| =
        cdfClass P p y t - cdfClass P p y (t + (-δ)) := by
      rw [abs_of_nonpos]
      · ring
      · have hle : cdfClass P p y (t + (-δ)) ≤ cdfClass P p y t :=
          cdfClass_mono P p y (by linarith)
        linarith
    rw [abs_neg, abs_of_nonneg hδ0, hGabs] at hloc
    have hGshift : cdfClass P p y (t - δ) ≤
        cdfClass P p y t - ((K : ℝ) + 1) * c * η := by
      have hloc' : ((K : ℝ) + 1) * c * η ≤
          cdfClass P p y t - cdfClass P p y (t + (-δ)) := by
        simpa [hδpow] using hloc
      have heq : t + (-δ) = t - δ := by ring
      rw [heq] at hloc'
      linarith
    have hGHshift : GHat p ω y (t - δ) ≤ cdfClass P p y t - (K : ℝ) * c * η := by
      have hGH := (abs_le.mp (hG y (t - δ))).2
      linarith
    have hcov := covClass_lower_of_sup_bound
      (p := p) (phat := phat) (ω := ω) (y := y) (ε := ε) (t := t - (ε + δ))
      (hEpos y) (hε y)
    have hshift : t - (ε + δ) + ε = t - δ := by ring
    rw [hshift] at hcov
    linarith
  have hsum_pi : ∑ y, piHat ω y = 1 := sum_piHat ω hn
  let G : Fin K → ℝ := fun y => cdfClass P p y t
  have hweighted : ∑ y, piHat ω y * (1 - G y) = 1 - ∑ y, piHat ω y * G y :=
    sum_piHat_mul_sub_one_eq ω hn G
  have hdiff := sum_piHat_mul_cdfClass_abs_le P p π ω t hcη hpi
  have hπG : ∑ y, π y * G y = α := by
    simpa [G, t, cdfTotal] using hcut
  have hGsum_le : ∑ y, piHat ω y * G y ≤ α + (K : ℝ) * c * η := by
    have := (abs_le.mp hdiff).2
    linarith
  have hsum_eq : ∑ y, piHat ω y * (1 - G y + (K : ℝ) * c * η) =
      1 - ∑ y, piHat ω y * G y + (K : ℝ) * c * η := by
    calc
      ∑ y, piHat ω y * (1 - G y + (K : ℝ) * c * η)
          = ∑ y, (piHat ω y * (1 - G y) + piHat ω y * ((K : ℝ) * c * η)) := by
            apply Finset.sum_congr rfl
            intro y _
            ring
      _ = (∑ y, piHat ω y * (1 - G y)) + (∑ y, piHat ω y) * ((K : ℝ) * c * η) := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = (1 - ∑ y, piHat ω y * G y) + 1 * ((K : ℝ) * c * η) := by
            rw [hweighted, hsum_pi]
      _ = 1 - ∑ y, piHat ω y * G y + (K : ℝ) * c * η := by ring
  have hsumCov : CovTotal phat ω (t - (ε + δ)) =
      ∑ y, piHat ω y * CovClass phat ω y (t - (ε + δ)) :=
    covTotal_eq_sum_covClass phat ω (t - (ε + δ)) hn
  rw [hsumCov]
  calc
    1 - α ≤ ∑ y, piHat ω y * (1 - G y + (K : ℝ) * c * η) := by
      rw [hsum_eq]
      linarith
    _ ≤ ∑ y, piHat ω y * CovClass phat ω y (t - (ε + δ)) := by
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left (hterm y) (piHat_nonneg ω y)

lemma tHatTotal_le_of_empirical
    (P : Fin K → Measure X) [∀ y, IsProbabilityMeasure (P y)]
    (π : Fin K → ℝ) (p : Fin K → X → ℝ) (α : ℝ)
    {n : ℕ} {phat : SampleSpace X K n → Fin K → X → ℝ} {ω : SampleSpace X K n}
    {c ε c1 c2 γ s0 η : ℝ}
    (hπ1 : ∑ y, π y = 1) (hα0 : 0 < α) (hα1 : α < 1) (hn : 0 < n) (hKpos : 0 < K)
    (hEpos : ∀ y, 0 < classCount ω y)
    (hc : 0 < c) (hc1 : 0 < c1) (hγ : 0 < γ) (hη0 : 0 ≤ η)
    (hcut : cdfTotal π P p (cutoffTotal π P p α) = α)
    (hdens : ∀ y, localDensityAt (cdfClass P p y) (cutoffTotal π P p α) c1 c2 γ s0)
    (hδs : deltaOf ((K : ℝ) + 1) c c1 γ η < s0)
    (hε : ∀ y x, |phat ω y x - p y x| ≤ ε)
    (hG : ∀ y t, |GHat p ω y t - cdfClass P p y t| ≤ c * η)
    (hpi : ∀ y, |piHat ω y - π y| ≤ c * η) :
    tHatTotal phat ω α ≤
      cutoffTotal π P p α + (ε + deltaOf ((K : ℝ) + 1) c c1 γ η) := by
  let t : ℝ := cutoffTotal π P p α
  let δ : ℝ := deltaOf ((K : ℝ) + 1) c c1 γ η
  have hM0 : 0 ≤ (K : ℝ) + 1 := by positivity
  have hδ0 : 0 ≤ δ := deltaOf_nonneg hM0 hc.le hc1 hη0
  have hcη : 0 ≤ c * η := mul_nonneg hc.le hη0
  have hne : {s : ℝ | 1 - α ≤ CovTotal phat ω s}.Nonempty :=
    totalThresholdSet_nonempty phat ω hα0.le hα1 hn
  apply csSup_le hne
  intro s hs
  by_contra hgt
  have hsU : t + (ε + δ) < s := by linarith
  let v : ℝ := (s - ε + (t + δ)) / 2
  have hv_gt : t + δ < v := by dsimp [v]; linarith
  have hv_lt : v < s - ε := by dsimp [v]; linarith
  let q : ℝ := min ((δ + s0) / 2) (v - t)
  have hqδ : δ < q := by
    apply lt_min
    · linarith
    · linarith
  have hq_s0 : q ≤ s0 := by
    have := min_le_left ((δ + s0) / 2) (v - t)
    linarith
  have hq_v : t + q ≤ v := by
    have := min_le_right ((δ + s0) / 2) (v - t)
    linarith
  have hq0 : 0 ≤ q := le_of_lt (lt_of_le_of_lt hδ0 hqδ)
  have hδpow : c1 * δ ^ γ = ((K : ℝ) + 1) * c * η :=
    deltaOf_const hγ hM0 hc.le hc1 hη0
  have hqpow_gt : δ ^ γ < q ^ γ := Real.rpow_lt_rpow hδ0 hqδ hγ
  have hc1q : c1 * δ ^ γ < c1 * q ^ γ := mul_lt_mul_of_pos_left hqpow_gt hc1
  have hterm_lt : ∀ y : Fin K,
      CovClass phat ω y s < 1 - cdfClass P p y t - (K : ℝ) * c * η := by
    intro y
    have hloc := (hdens y q (by rw [abs_of_nonneg hq0]; exact hq_s0)).1
    have hGabs : |cdfClass P p y (t + q) - cdfClass P p y t| =
        cdfClass P p y (t + q) - cdfClass P p y t := by
      rw [abs_of_nonneg]
      exact sub_nonneg.mpr (cdfClass_mono P p y (by linarith))
    rw [abs_of_nonneg hq0, hGabs] at hloc
    have hmono := cdfClass_mono P p y hq_v
    have hGv_gt : cdfClass P p y t + ((K : ℝ) + 1) * c * η < cdfClass P p y v := by
      calc
        cdfClass P p y t + ((K : ℝ) + 1) * c * η
            = cdfClass P p y t + c1 * δ ^ γ := by rw [hδpow]
        _ < cdfClass P p y t + c1 * q ^ γ := by linarith
        _ ≤ cdfClass P p y (t + q) := by linarith [hloc]
        _ ≤ cdfClass P p y v := hmono
    have hGH_gt : cdfClass P p y t + (K : ℝ) * c * η < GHat p ω y v := by
      have hGH := (abs_le.mp (hG y v)).1
      linarith
    have hcov := covClass_upper_of_sup_bound
      (p := p) (phat := phat) (ω := ω) (y := y) (ε := ε) (t := s) (v := v)
      (hEpos y) (hε y) hv_lt
    linarith
  have hpi_pos : ∀ y : Fin K, 0 < piHat ω y := by
    intro y
    rw [piHat]
    exact div_pos (by exact_mod_cast hEpos y) (by exact_mod_cast hn)
  have hsum_lt : ∑ y, piHat ω y * CovClass phat ω y s <
      ∑ y, piHat ω y * (1 - cdfClass P p y t - (K : ℝ) * c * η) := by
    letI : Nonempty (Fin K) := ⟨⟨0, hKpos⟩⟩
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro y _
    exact mul_lt_mul_of_pos_left (hterm_lt y) (hpi_pos y)
  have hsum_pi : ∑ y, piHat ω y = 1 := sum_piHat ω hn
  let G : Fin K → ℝ := fun y => cdfClass P p y t
  have hweighted : ∑ y, piHat ω y * (1 - G y) = 1 - ∑ y, piHat ω y * G y :=
    sum_piHat_mul_sub_one_eq ω hn G
  have hrhs_eq : ∑ y, piHat ω y * (1 - G y - (K : ℝ) * c * η) =
      1 - ∑ y, piHat ω y * G y - (K : ℝ) * c * η := by
    calc
      ∑ y, piHat ω y * (1 - G y - (K : ℝ) * c * η)
          = ∑ y, (piHat ω y * (1 - G y) - piHat ω y * ((K : ℝ) * c * η)) := by
            apply Finset.sum_congr rfl
            intro y _
            ring
      _ = (∑ y, piHat ω y * (1 - G y)) - (∑ y, piHat ω y) * ((K : ℝ) * c * η) := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul]
      _ = (1 - ∑ y, piHat ω y * G y) - 1 * ((K : ℝ) * c * η) := by
            rw [hweighted, hsum_pi]
      _ = 1 - ∑ y, piHat ω y * G y - (K : ℝ) * c * η := by ring
  have hdiff := sum_piHat_mul_cdfClass_abs_le P p π ω t hcη hpi
  have hπG : ∑ y, π y * G y = α := by
    simpa [G, t, cdfTotal] using hcut
  have hGsum_ge : α - (K : ℝ) * c * η ≤ ∑ y, piHat ω y * G y := by
    have := (abs_le.mp hdiff).1
    linarith
  have hCovTotal_eq : CovTotal phat ω s =
      ∑ y, piHat ω y * CovClass phat ω y s :=
    covTotal_eq_sum_covClass phat ω s hn
  have hcovlt : CovTotal phat ω s < 1 - α := by
    rw [hCovTotal_eq]
    calc
      ∑ y, piHat ω y * CovClass phat ω y s
          < ∑ y, piHat ω y * (1 - G y - (K : ℝ) * c * η) := by
            simpa [G] using hsum_lt
      _ = 1 - ∑ y, piHat ω y * G y - (K : ℝ) * c * η := hrhs_eq
      _ ≤ 1 - (α - (K : ℝ) * c * η) - (K : ℝ) * c * η := by linarith
      _ = 1 - α := by ring
  exact not_le.mpr hcovlt hs

lemma pluginClass_symmDiff_le_local
    (P : Fin K → Measure X) [∀ y, IsProbabilityMeasure (P y)]
    (p : Fin K → X → ℝ) (hp_meas : ∀ y, Measurable (p y))
    (π : Fin K → ℝ) (α : Fin K → ℝ) (y : Fin K)
    {n : ℕ} {phat : SampleSpace X K n → Fin K → X → ℝ} {ω : SampleSpace X K n}
    {c ε c1 c2 γ s0 : ℝ}
    (hc : 0 < c) (hc1 : 0 < c1) (hγ : 0 < γ) (hε0 : 0 ≤ ε)
    (hα0 : 0 < α y) (hα1 : α y < 1)
    (hδs : deltaOf 2 c c1 γ (eta n) < s0)
    (hsmall : 4 * ε + 2 * deltaOf 2 c c1 γ (eta n) ≤ s0)
    (hcut : cdfClass P p y (cutoffClass P p α y) = α y)
    (hdens : localDensityAt (cdfClass P p y) (cutoffClass P p α y) c1 c2 γ s0)
    (hE : ω ∈ empiricalEvent n P π p c)
    (hε : ∀ x, |phat ω y x - p y x| ≤ ε) :
    (P y (symmDiff (pluginClass phat ω y (α y)) (oracleClass P p α y))).toReal ≤
      c2 * (1 + (2 : ℝ) ^ γ) *
        (2 * ε + deltaOf 2 c c1 γ (eta n)) ^ γ := by
  let t : ℝ := cutoffClass P p α y
  let δ : ℝ := deltaOf 2 c c1 γ (eta n)
  have hη0 : 0 ≤ eta n := eta_nonneg n
  have hδ0 : 0 ≤ δ := deltaOf_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc.le hc1 hη0
  have hge := tHatClass_ge_of_empirical P p α y hα0 hα1 hc hc1 hγ hη0
    (hE.1 y) hcut hdens hδs.le hε (hE.2.1 y)
  have hle := tHatClass_le_of_empirical P p α y hα0 hα1 hc hc1 hγ hη0
    (hE.1 y) hcut hdens hδs hε (hE.2.1 y)
  have hth : |tHatClass phat ω y (α y) - t| ≤ ε + δ := by
    rw [abs_le]
    constructor <;> linarith
  have hD0 : 0 ≤ ε + δ := add_nonneg hε0 hδ0
  have hres := cdfClass_symmDiff_measure_le P p hp_meas
    (phat := fun x => phat ω y x) (y := y) (t := t)
    (th := tHatClass phat ω y (α y)) (c1 := c1) (c2 := c2) (γ := γ) (s0 := s0)
    (D := ε + δ) (ε := ε) hε0 hD0 hγ hε hth hdens (by linarith)
  have hR : (ε + δ) + ε = 2 * ε + δ := by ring
  simpa [pluginClass, oracleClass, t, δ, hR] using hres

lemma pluginTotal_symmDiff_le_local
    (P : Fin K → Measure X) [∀ y, IsProbabilityMeasure (P y)]
    (π : Fin K → ℝ) (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1)
    (p : Fin K → X → ℝ) (hp_meas : ∀ y, Measurable (p y)) (α : ℝ)
    {n : ℕ} {phat : SampleSpace X K n → Fin K → X → ℝ} {ω : SampleSpace X K n}
    {c ε c1 c2 γ s0 : ℝ}
    (hc : 0 < c) (hc1 : 0 < c1) (hγ : 0 < γ) (hε0 : 0 ≤ ε)
    (hα0 : 0 < α) (hα1 : α < 1) (hn : 0 < n) (hKpos : 0 < K)
    (hδs : deltaOf ((K : ℝ) + 1) c c1 γ (eta n) < s0)
    (hsmall : 4 * ε + 2 * deltaOf ((K : ℝ) + 1) c c1 γ (eta n) ≤ s0)
    (hcut : cdfTotal π P p (cutoffTotal π P p α) = α)
    (hdens : ∀ y, localDensityAt (cdfClass P p y) (cutoffTotal π P p α) c1 c2 γ s0)
    (hE : ω ∈ empiricalEvent n P π p c)
    (hε : ∀ y x, |phat ω y x - p y x| ≤ ε) :
    (jointMeasure P π
      (symmDiff (pluginTotal phat ω α) (oracleTotal π P p α))).toReal ≤
      c2 * (1 + (2 : ℝ) ^ γ) *
        (2 * ε + deltaOf ((K : ℝ) + 1) c c1 γ (eta n)) ^ γ := by
  let t : ℝ := cutoffTotal π P p α
  let δ : ℝ := deltaOf ((K : ℝ) + 1) c c1 γ (eta n)
  have hη0 : 0 ≤ eta n := eta_nonneg n
  have hM0 : 0 ≤ (K : ℝ) + 1 := by positivity
  have hδ0 : 0 ≤ δ := deltaOf_nonneg hM0 hc.le hc1 hη0
  have hge := tHatTotal_ge_of_empirical P π p α hπ1 hα1 hn (hE.1)
    hc hc1 hγ hη0 hcut hdens hδs.le hε (hE.2.1) (hE.2.2)
  have hle := tHatTotal_le_of_empirical P π p α hπ1 hα0 hα1 hn hKpos (hE.1)
    hc hc1 hγ hη0 hcut hdens hδs hε (hE.2.1) (hE.2.2)
  have hth : |tHatTotal phat ω α - t| ≤ ε + δ := by
    rw [abs_le]
    constructor <;> linarith
  have hD0 : 0 ≤ ε + δ := add_nonneg hε0 hδ0
  let I : Fin K → Set X := fun y =>
    {x | t - 2 * (ε + δ + ε) < p y x ∧ p y x ≤ t + (ε + δ + ε)}
  have hImeas : ∀ y, MeasurableSet (I y) := by
    intro y
    exact (measurableSet_lt measurable_const (hp_meas y)).inter
      (measurableSet_le (hp_meas y) measurable_const)
  have hcover : ∀ y x, (x, y) ∈
      symmDiff (pluginTotal phat ω α) (oracleTotal π P p α) → x ∈ I y := by
    intro y x hx
    have hx' : x ∈ symmDiff {x | tHatTotal phat ω α ≤ phat ω y x} {x | t ≤ p y x} := by
      simpa [pluginTotal, oracleTotal, t] using hx
    exact threshold_symmDiff_subset_interval hε0 hD0 (hε y) hth hx'
  have hjoint := jointMeasure_toReal_le_of_cover P π hπ0
    (symmDiff (pluginTotal phat ω α) (oracleTotal π P p α)) I hImeas hcover
  have hlocal : ∀ y, (P y (I y)).toReal ≤
      c2 * (1 + (2 : ℝ) ^ γ) * (ε + δ + ε) ^ γ := by
    intro y
    have h2Rle : 2 * (ε + δ + ε) ≤ s0 := by linarith
    exact interval_measure_le_of_localDensity P p hp_meas y
      (by linarith : 0 ≤ ε + δ + ε) hγ (hdens y) h2Rle
  calc
    (jointMeasure P π
      (symmDiff (pluginTotal phat ω α) (oracleTotal π P p α))).toReal
        ≤ ∑ y, π y * ((P y) (I y)).toReal := hjoint
    _ ≤ ∑ y, π y * (c2 * (1 + (2 : ℝ) ^ γ) * (ε + δ + ε) ^ γ) := by
          apply Finset.sum_le_sum
          intro y _
          exact mul_le_mul_of_nonneg_left (hlocal y) (hπ0 y)
    _ = c2 * (1 + (2 : ℝ) ^ γ) * (ε + δ + ε) ^ γ := by
          rw [← Finset.sum_mul, hπ1, one_mul]
    _ = c2 * (1 + (2 : ℝ) ^ γ) *
          (2 * ε + deltaOf ((K : ℝ) + 1) c c1 γ (eta n)) ^ γ := by
          congr 2
          dsimp [δ]
          ring

theorem theorem14_classSpecific
    (P : Fin K → Measure X) [∀ y, IsProbabilityMeasure (P y)]
    (π : Fin K → ℝ) (hπ0 : ∀ y, 0 < π y) (hπ1 : ∑ y, π y = 1)
    (p : Fin K → X → ℝ) (hp_meas : ∀ y, Measurable (p y))
    (hp0 : ∀ y x, 0 ≤ p y x) (hp1 : ∀ y x, p y x ≤ 1)
    (α : Fin K → ℝ) (hα0 : ∀ y, 0 < α y) (hα1 : ∀ y, α y < 1)
    (phat : ∀ n, SampleSpace X K n → Fin K → X → ℝ)
    (ε δ : ℕ → ℝ) (hε0 : ∀ n, 0 ≤ ε n) (hδ0 : ∀ n, 0 ≤ δ n)
    (h4 : ∀ n y, sampleMeasure P π n
      {ω | ∃ x, ε n < |phat n ω y x - p y x|} ≤ ENNReal.ofReal (δ n))
    {c1 c2 γ s0 : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2) (hγ : 0 < γ) (hs0 : 0 < s0)
    (h5 : ∀ y, localDensityAt (cdfClass P p y) (cutoffClass P p α y) c1 c2 γ s0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n ≥ N,
        1 - (K : ℝ) * δ n - (n : ℝ)⁻¹ ≤
          (sampleMeasure P π n
            {ω | ∀ y : Fin K,
              (P y (symmDiff (pluginClass (phat n) ω y (α y))
                (oracleClass P p α y))).toReal ≤ C * ((ε n) ^ γ + eta n)}).toReal := by
  have hπ0' : ∀ y, 0 ≤ π y := fun y => (hπ0 y).le
  rcases empirical_process_concentration P π p hπ0 hπ1 hp_meas with
    ⟨c, hcpos, N0, hN02, hemp⟩
  have hM0 : (0 : ℝ) ≤ 2 := by norm_num
  rcases exists_deltaOf_lt (M := 2) hM0 hcpos hc1 hγ (by linarith : 0 < s0 / 4) with
    ⟨N1, hN1⟩
  let C : ℝ := max (rateConstant c c1 c2 γ) ((8 / s0) ^ γ)
  have hrc : 0 ≤ rateConstant c c1 c2 γ := by
    unfold rateConstant
    have hA : 0 < (2 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) γ
    have hM : 0 < max ((2 : ℝ) ^ γ) (2 * c / c1) :=
      lt_of_lt_of_le hA (le_max_left _ _)
    exact mul_nonneg (mul_nonneg hc2.le (by linarith)) (mul_nonneg hA.le (le_of_lt hM))
  have hCnonneg : 0 ≤ C := le_trans hrc (le_max_left _ _)
  refine ⟨C, hCnonneg, max N0 N1, le_trans hN02 (le_max_left _ _), ?_⟩
  intro n hn
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N1 ≤ n := le_trans (le_max_right _ _) hn
  have hn2 : 2 ≤ n := le_trans hN02 hn0
  have hnpos : 0 < n := by omega
  have hempn := hemp n hn0
  have hδsmall : deltaOf 2 c c1 γ (eta n) < s0 / 4 := hN1 n hn1
  have hη0 : 0 ≤ eta n := eta_nonneg n
  let target : Set (SampleSpace X K n) :=
    {ω | ∀ y : Fin K,
      (P y (symmDiff (pluginClass (phat n) ω y (α y))
        (oracleClass P p α y))).toReal ≤ C * ((ε n) ^ γ + eta n)}
  have hsub : goodEvent n P π p (phat n) (ε n) c ⊆ target := by
    intro ω hω
    change ∀ y : Fin K,
      (P y (symmDiff (pluginClass (phat n) ω y (α y))
        (oracleClass P p α y))).toReal ≤ C * ((ε n) ^ γ + eta n)
    intro y
    let dy : ℝ := deltaOf 2 c c1 γ (eta n)
    have hdy0 : 0 ≤ dy := deltaOf_nonneg (by norm_num : (0 : ℝ) ≤ 2) hcpos.le hc1 hη0
    have hdy_lt_s0 : dy < s0 := by linarith
    have hε0n : 0 ≤ ε n := hε0 n
    have hεsup : ∀ x, |phat n ω y x - p y x| ≤ ε n := fun x => hω.1 y x
    have hcut := cutoffClass_eq P p α y (hp0 y) (hp1 y) (hα0 y) (hα1 y)
      hγ hc2 hs0 (h5 y)
    by_cases hsmall : 4 * ε n + 2 * dy ≤ s0
    · have hloc := pluginClass_symmDiff_le_local P p hp_meas π α y
        hcpos hc1 hγ hε0n (hα0 y) (hα1 y) hdy_lt_s0 hsmall hcut (h5 y) hω.2 hεsup
      have hδpow : dy ^ γ = (2 * c / c1) * eta n :=
        deltaOf_pow_eq hγ (by norm_num : (0 : ℝ) ≤ 2) hcpos hc1 hη0
      have hrate := class_local_bound_le_rateConstant hcpos hc1 hc2.le hγ
        hε0n hη0 hdy0 hδpow
      have hCge : rateConstant c c1 c2 γ ≤ C := le_max_left _ _
      have hsum_nonneg : 0 ≤ (ε n) ^ γ + eta n :=
        add_nonneg (Real.rpow_nonneg hε0n γ) hη0
      calc
        (P y (symmDiff (pluginClass (phat n) ω y (α y))
          (oracleClass P p α y))).toReal
            ≤ c2 * (1 + (2 : ℝ) ^ γ) * (2 * ε n + dy) ^ γ := by
              simpa [dy] using hloc
        _ ≤ rateConstant c c1 c2 γ * ((ε n) ^ γ + eta n) := hrate
        _ ≤ C * ((ε n) ^ γ + eta n) := mul_le_mul_of_nonneg_right hCge hsum_nonneg
    · have hgt : s0 < 4 * ε n + 2 * dy := not_le.mp hsmall
      have h2dy : 2 * dy < s0 / 2 := by linarith
      have hεlarge : s0 / 8 ≤ ε n := by linarith
      have hprob1 : (P y (symmDiff (pluginClass (phat n) ω y (α y))
          (oracleClass P p α y))).toReal ≤ 1 :=
        probability_toReal_le_one (P y) _
      have hfallback : 1 ≤ (8 / s0) ^ γ * (ε n) ^ γ :=
        one_le_mul_rpow_of_ge hs0 hγ hεlarge
      have hfb_le_C : (8 / s0) ^ γ ≤ C := le_max_right _ _
      have hεpow_nonneg : 0 ≤ (ε n) ^ γ := Real.rpow_nonneg hε0n γ
      have h1 : 1 ≤ C * (ε n) ^ γ := by
        calc
          1 ≤ (8 / s0) ^ γ * (ε n) ^ γ := hfallback
          _ ≤ C * (ε n) ^ γ := mul_le_mul_of_nonneg_right hfb_le_C hεpow_nonneg
      have h2 : C * (ε n) ^ γ ≤ C * ((ε n) ^ γ + eta n) :=
        mul_le_mul_of_nonneg_left (by linarith) hCnonneg
      exact le_trans hprob1 (le_trans h1 h2)
  haveI : IsProbabilityMeasure (sampleMeasure P π n) :=
    sampleMeasure.instIsProbabilityMeasure P π n hπ0' hπ1
  have hrealmono : (sampleMeasure P π n
      (goodEvent n P π p (phat n) (ε n) c)).toReal ≤ (sampleMeasure P π n target).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hprob := goodEvent_probability P π p hπ0' hπ1 hnpos (hδ0 n) (h4 n) hempn
  calc
    1 - (K : ℝ) * δ n - (n : ℝ)⁻¹
        ≤ (sampleMeasure P π n (goodEvent n P π p (phat n) (ε n) c)).toReal := hprob
    _ ≤ (sampleMeasure P π n target).toReal := hrealmono

theorem theorem14_total
    (P : Fin K → Measure X) [∀ y, IsProbabilityMeasure (P y)]
    (π : Fin K → ℝ) (hπ0 : ∀ y, 0 < π y) (hπ1 : ∑ y, π y = 1)
    (p : Fin K → X → ℝ) (hp_meas : ∀ y, Measurable (p y))
    (hp0 : ∀ y x, 0 ≤ p y x) (hp1 : ∀ y x, p y x ≤ 1)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (phat : ∀ n, SampleSpace X K n → Fin K → X → ℝ)
    (ε δ : ℕ → ℝ) (hε0 : ∀ n, 0 ≤ ε n) (hδ0 : ∀ n, 0 ≤ δ n)
    (h4 : ∀ n y, sampleMeasure P π n
      {ω | ∃ x, ε n < |phat n ω y x - p y x|} ≤ ENNReal.ofReal (δ n))
    {c1 c2 γ s0 : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2) (hγ : 0 < γ) (hs0 : 0 < s0)
    (h6 : ∀ y, localDensityAt (cdfClass P p y) (cutoffTotal π P p α) c1 c2 γ s0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n ≥ N,
        1 - (K : ℝ) * δ n - (n : ℝ)⁻¹ ≤
          (sampleMeasure P π n
            {ω | (jointMeasure P π
              (symmDiff (pluginTotal (phat n) ω α) (oracleTotal π P p α))).toReal ≤
                C * ((ε n) ^ γ + (K : ℝ) * eta n)}).toReal := by
  have hKpos : 0 < K := by
    by_contra hk
    have hk0 : K = 0 := Nat.eq_zero_of_not_pos hk
    subst hk0
    simp at hπ1
  have hπ0' : ∀ y, 0 ≤ π y := fun y => (hπ0 y).le
  haveI : IsProbabilityMeasure (jointMeasure P π) :=
    jointMeasure.instIsProbabilityMeasure P π hπ0' hπ1
  rcases empirical_process_concentration P π p hπ0 hπ1 hp_meas with
    ⟨c, hcpos, N0, hN02, hemp⟩
  have hM0 : 0 ≤ (K : ℝ) + 1 := by positivity
  rcases exists_deltaOf_lt (M := (K : ℝ) + 1) hM0 hcpos hc1 hγ
      (by linarith : 0 < s0 / 4) with ⟨N1, hN1⟩
  let C : ℝ := max (rateConstant c c1 c2 γ) ((8 / s0) ^ γ)
  have hrc : 0 ≤ rateConstant c c1 c2 γ := by
    unfold rateConstant
    have hA : 0 < (2 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) γ
    have hM : 0 < max ((2 : ℝ) ^ γ) (2 * c / c1) :=
      lt_of_lt_of_le hA (le_max_left _ _)
    exact mul_nonneg (mul_nonneg hc2.le (by linarith)) (mul_nonneg hA.le (le_of_lt hM))
  have hCnonneg : 0 ≤ C := le_trans hrc (le_max_left _ _)
  refine ⟨C, hCnonneg, max N0 N1, le_trans hN02 (le_max_left _ _), ?_⟩
  intro n hn
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N1 ≤ n := le_trans (le_max_right _ _) hn
  have hn2 : 2 ≤ n := le_trans hN02 hn0
  have hnpos : 0 < n := by omega
  have hempn := hemp n hn0
  have hδsmall : deltaOf ((K : ℝ) + 1) c c1 γ (eta n) < s0 / 4 := hN1 n hn1
  have hη0 : 0 ≤ eta n := eta_nonneg n
  have hK0 : 0 ≤ (K : ℝ) := by positivity
  let target : Set (SampleSpace X K n) :=
    {ω | (jointMeasure P π
      (symmDiff (pluginTotal (phat n) ω α) (oracleTotal π P p α))).toReal ≤
        C * ((ε n) ^ γ + (K : ℝ) * eta n)}
  have hsub : goodEvent n P π p (phat n) (ε n) c ⊆ target := by
    intro ω hω
    change (jointMeasure P π
      (symmDiff (pluginTotal (phat n) ω α) (oracleTotal π P p α))).toReal ≤
        C * ((ε n) ^ γ + (K : ℝ) * eta n)
    let dy : ℝ := deltaOf ((K : ℝ) + 1) c c1 γ (eta n)
    have hdy0 : 0 ≤ dy := deltaOf_nonneg hM0 hcpos.le hc1 hη0
    have hdy_lt_s0 : dy < s0 := by linarith
    have hε0n : 0 ≤ ε n := hε0 n
    have hcut := cutoffTotal_eq π P p α hπ0' hπ1 hp0 hp1 hα0 hα1 hγ hc2 hs0 h6
    by_cases hsmall : 4 * ε n + 2 * dy ≤ s0
    · have hloc := pluginTotal_symmDiff_le_local P π hπ0' hπ1 p hp_meas α
        hcpos hc1 hγ hε0n hα0 hα1 hnpos hKpos hdy_lt_s0 hsmall hcut h6 hω.2 hω.1
      have hδpow : dy ^ γ ≤ (2 * c / c1) * ((K : ℝ) * eta n) :=
        deltaOf_K_add_one_pow_le hKpos hγ hcpos hc1 hη0
      have hrate := total_local_bound_le_rateConstant hcpos hc1 hc2.le hγ
        hε0n hη0 hdy0 hK0 hδpow
      have hCge : rateConstant c c1 c2 γ ≤ C := le_max_left _ _
      have hsum_nonneg : 0 ≤ (ε n) ^ γ + (K : ℝ) * eta n :=
        add_nonneg (Real.rpow_nonneg hε0n γ) (mul_nonneg hK0 hη0)
      calc
        (jointMeasure P π
          (symmDiff (pluginTotal (phat n) ω α) (oracleTotal π P p α))).toReal
            ≤ c2 * (1 + (2 : ℝ) ^ γ) * (2 * ε n + dy) ^ γ := by
              simpa [dy] using hloc
        _ ≤ rateConstant c c1 c2 γ * ((ε n) ^ γ + (K : ℝ) * eta n) := hrate
        _ ≤ C * ((ε n) ^ γ + (K : ℝ) * eta n) :=
              mul_le_mul_of_nonneg_right hCge hsum_nonneg
    · have hgt : s0 < 4 * ε n + 2 * dy := not_le.mp hsmall
      have h2dy : 2 * dy < s0 / 2 := by linarith
      have hεlarge : s0 / 8 ≤ ε n := by linarith
      have hprob1 : (jointMeasure P π
          (symmDiff (pluginTotal (phat n) ω α) (oracleTotal π P p α))).toReal ≤ 1 :=
        probability_toReal_le_one (jointMeasure P π) _
      have hfallback : 1 ≤ (8 / s0) ^ γ * (ε n) ^ γ :=
        one_le_mul_rpow_of_ge hs0 hγ hεlarge
      have hfb_le_C : (8 / s0) ^ γ ≤ C := le_max_right _ _
      have hεpow_nonneg : 0 ≤ (ε n) ^ γ := Real.rpow_nonneg hε0n γ
      have h1 : 1 ≤ C * (ε n) ^ γ := by
        calc
          1 ≤ (8 / s0) ^ γ * (ε n) ^ γ := hfallback
          _ ≤ C * (ε n) ^ γ := mul_le_mul_of_nonneg_right hfb_le_C hεpow_nonneg
      have h2 : C * (ε n) ^ γ ≤ C * ((ε n) ^ γ + (K : ℝ) * eta n) :=
        mul_le_mul_of_nonneg_left
          (by linarith [mul_nonneg hK0 hη0]) hCnonneg
      exact le_trans hprob1 (le_trans h1 h2)
  haveI : IsProbabilityMeasure (sampleMeasure P π n) :=
    sampleMeasure.instIsProbabilityMeasure P π n hπ0' hπ1
  have hrealmono : (sampleMeasure P π n
      (goodEvent n P π p (phat n) (ε n) c)).toReal ≤ (sampleMeasure P π n target).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hprob := goodEvent_probability P π p hπ0' hπ1 hnpos (hδ0 n) (h4 n) hempn
  calc
    1 - (K : ℝ) * δ n - (n : ℝ)⁻¹
        ≤ (sampleMeasure P π n (goodEvent n P π p (phat n) (ε n) c)).toReal := hprob
    _ ≤ (sampleMeasure P π n target).toReal := hrealmono


end 

end SetValuedClassifiers
