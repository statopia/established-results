import Mathlib

open scoped MeasureTheory ENNReal NNReal
open MeasureTheory

noncomputable section

namespace RobustNonparamMinimax

variable {Ω : Type*} [MeasurableSpace Ω]

lemma exp_neg_le_four_div_sq {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ≤ 4 / y ^ 2 := by
  have hhalf := Real.add_one_le_exp (y / 2)
  have hhalf_nonneg : 0 ≤ y / 2 + 1 := by positivity
  have hsq : (y / 2 + 1) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 := by
    exact pow_le_pow_left₀ hhalf_nonneg hhalf 2
  have hexp : (Real.exp (y / 2)) ^ 2 = Real.exp y := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp] at hsq
  have hy2 : y ^ 2 ≤ 4 * Real.exp y := by nlinarith
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos y) (sq_pos_of_pos hy)]
  nlinarith [Real.exp_pos y]

lemma dyadic_step_bound (η x : ℝ) (J : ℕ) (hη : 0 < η) (hx0 : η ≤ x)
    (hxJ : x ≤ η * (2 : ℝ) ^ J) :
    x ^ 2 ≤ η ^ 2 + ∑ j ∈ Finset.range J,
      ((η * (2 : ℝ) ^ (j + 1)) ^ 2 - (η * (2 : ℝ) ^ j) ^ 2) *
        (if η * (2 : ℝ) ^ j < x then (1 : ℝ) else 0) := by
  induction J generalizing x with
  | zero =>
      have hxeq : x = η := le_antisymm (by simpa using hxJ) hx0
      simp [hxeq]
  | succ J ih =>
      let tJ : ℝ := η * (2 : ℝ) ^ J
      have htJpos : 0 < tJ := by dsimp [tJ]; positivity
      have hxJ' : x ≤ η * (2 : ℝ) ^ (J + 1) := by simpa [pow_succ] using hxJ
      rw [Finset.sum_range_succ]
      by_cases hle : x ≤ tJ
      · have hrec := ih x hx0 hle
        have hterm_nonneg : 0 ≤
            ((η * (2 : ℝ) ^ (J + 1)) ^ 2 - (η * (2 : ℝ) ^ J) ^ 2) *
              (if η * (2 : ℝ) ^ J < x then (1 : ℝ) else 0) := by
          have hsquare : (tJ) ^ 2 ≤ (η * (2 : ℝ) ^ (J + 1)) ^ 2 := by
            have hnext : η * (2 : ℝ) ^ (J + 1) = 2 * tJ := by
              dsimp [tJ]
              rw [pow_succ]
              ring
            rw [hnext]
            nlinarith [sq_pos_of_pos htJpos]
          have hcoeff : 0 ≤ ((η * (2 : ℝ) ^ (J + 1)) ^ 2 - (η * (2 : ℝ) ^ J) ^ 2) :=
            sub_nonneg.mpr (by simpa [tJ] using hsquare)
          have hind : 0 ≤ (if η * (2 : ℝ) ^ J < x then (1 : ℝ) else 0) := by
            by_cases hc : η * (2 : ℝ) ^ J < x <;> simp [hc]
          have hmul := mul_nonneg hcoeff hind
          simpa [tJ] using hmul
        linarith
      · have htJltx : tJ < x := lt_of_not_ge hle
        have hall : ∀ j ∈ Finset.range J,
            (if η * (2 : ℝ) ^ j < x then (1 : ℝ) else 0) = 1 := by
          intro j hj
          rw [Finset.mem_range] at hj
          have hpowlt : (2 : ℝ) ^ j < (2 : ℝ) ^ J :=
            pow_lt_pow_right₀ (by norm_num) hj
          have htj : η * (2 : ℝ) ^ j < tJ := by
            exact mul_lt_mul_of_pos_left hpowlt hη
          have hlt : η * (2 : ℝ) ^ j < x := htj.trans htJltx
          simp [hlt]
        have hsum_old : (∑ j ∈ Finset.range J,
            ((η * (2 : ℝ) ^ (j + 1)) ^ 2 - (η * (2 : ℝ) ^ j) ^ 2) *
              (if η * (2 : ℝ) ^ j < x then (1 : ℝ) else 0)) = tJ ^ 2 - η ^ 2 := by
          have hsum_eq : (∑ j ∈ Finset.range J,
              ((η * (2 : ℝ) ^ (j + 1)) ^ 2 - (η * (2 : ℝ) ^ j) ^ 2) *
                (if η * (2 : ℝ) ^ j < x then (1 : ℝ) else 0)) =
              ∑ j ∈ Finset.range J,
                ((η * (2 : ℝ) ^ (j + 1)) ^ 2 - (η * (2 : ℝ) ^ j) ^ 2) := by
            exact Finset.sum_congr rfl (fun j hj => by rw [hall j hj, mul_one])
          rw [hsum_eq]
          have htel := Finset.sum_range_sub (fun j => (η * (2 : ℝ) ^ j) ^ 2) J
          simpa [tJ] using htel
        have hnewcond : η * (2 : ℝ) ^ J < x := by simpa [tJ] using htJltx
        rw [hsum_old]
        rw [if_pos hnewcond]
        have hx_sq : x ^ 2 ≤ (η * (2 : ℝ) ^ (J + 1)) ^ 2 := by
          have hxnn : 0 ≤ x := hη.le.trans hx0
          have hxJ'' : x ≤ η * (2 : ℝ) ^ (J + 1) := hxJ'
          exact sq_le_sq' (by linarith [mul_nonneg hη.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (J + 1))]) hxJ''
        nlinarith [hx_sq]

lemma geom_quarter_sum_le (N : ℕ) :
    (∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ j) ≤ 4 / 3 := by
  have hexact : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ j) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ N) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  rw [hexact N]
  have hpow_nonneg : 0 ≤ (1 / 4 : ℝ) ^ N := by positivity
  nlinarith

lemma dyadic_tail_sum_bound (η : ℝ) (n N : ℕ) (hη : 0 < η) (hn : 0 < n)
    (hlog : Real.log 2 < (n : ℝ) * η ^ 2) :
    (∑ j ∈ Finset.range N,
      ((η * (2 : ℝ) ^ (j + 1)) ^ 2 - (η * (2 : ℝ) ^ j) ^ 2) *
        (8 * Real.exp (-((n : ℝ) * (η * (2 : ℝ) ^ j) ^ 2 / 8)))) ≤
      (128 / (Real.log 2 / 8) ^ 2) * η ^ 2 := by
  let u0 : ℝ := Real.log 2 / 8
  have hu0pos : 0 < u0 := by dsimp [u0]; positivity
  have hu_ge : u0 ≤ (n : ℝ) * η ^ 2 / 8 := by
    dsimp [u0]
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith
  have hterm : ∀ j ∈ Finset.range N,
      ((η * (2 : ℝ) ^ (j + 1)) ^ 2 - (η * (2 : ℝ) ^ j) ^ 2) *
        (8 * Real.exp (-((n : ℝ) * (η * (2 : ℝ) ^ j) ^ 2 / 8))) ≤
      24 * η ^ 2 * (4 / (u0 ^ 2 * (4 : ℝ) ^ j)) := by
    intro j hj
    let q : ℝ := (4 : ℝ) ^ j
    have hqpos : 0 < q := by dsimp [q]; positivity
    have hpow4 : ((2 : ℝ) ^ j) ^ 2 = q := by
      dsimp [q]
      calc
        ((2 : ℝ) ^ j) ^ 2 = (2 : ℝ) ^ (j * 2) := by rw [pow_mul]
        _ = (2 : ℝ) ^ (2 * j) := by congr 1; ring
        _ = ((2 : ℝ) ^ 2) ^ j := by rw [pow_mul]
        _ = (4 : ℝ) ^ j := by norm_num
    have hdelta : (η * (2 : ℝ) ^ (j + 1)) ^ 2 - (η * (2 : ℝ) ^ j) ^ 2 =
        3 * η ^ 2 * q := by
      have hpow2 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
      rw [hpow2, mul_pow, mul_pow, mul_pow, hpow4]
      norm_num
      ring
    have harg : (n : ℝ) * (η * (2 : ℝ) ^ j) ^ 2 / 8 = (u0 + (((n : ℝ) * η ^ 2 / 8) - u0)) * q := by
      rw [mul_pow, hpow4]
      dsimp [u0]
      ring
    have hdecay : Real.exp (-((n : ℝ) * (η * (2 : ℝ) ^ j) ^ 2 / 8)) ≤
        Real.exp (-(u0 * q)) := by
      apply Real.exp_le_exp.mpr
      rw [show (n : ℝ) * (η * (2 : ℝ) ^ j) ^ 2 / 8 = ((n : ℝ) * η ^ 2 / 8) * q by
        rw [mul_pow, hpow4]; ring]
      have hqnonneg : 0 ≤ q := hqpos.le
      nlinarith
    have hqexp : q * Real.exp (-(u0 * q)) ≤ 4 / (u0 ^ 2 * q) := by
      have hy : 0 < u0 * q := mul_pos hu0pos hqpos
      have h := exp_neg_le_four_div_sq hy
      have hqmul := mul_le_mul_of_nonneg_left h hqpos.le
      have heq : q * (4 / (u0 * q) ^ 2) = 4 / (u0 ^ 2 * q) := by
        field_simp [hu0pos.ne', hqpos.ne']
      simpa [heq] using hqmul
    have hqexp2 : q * Real.exp (-(u0 * q)) ≤ 4 / (u0 ^ 2 * q) := hqexp
    have hdelta_exp : 3 * η ^ 2 * q *
        Real.exp (-((n : ℝ) * (η * (2 : ℝ) ^ j) ^ 2 / 8)) ≤
        3 * η ^ 2 * (4 / (u0 ^ 2 * q)) := by
      have h1 : Real.exp (-((n : ℝ) * (η * (2 : ℝ) ^ j) ^ 2 / 8)) ≤
          Real.exp (-(u0 * q)) := hdecay
      have h2 : (3 * η ^ 2 * q) *
          Real.exp (-((n : ℝ) * (η * (2 : ℝ) ^ j) ^ 2 / 8)) ≤
          (3 * η ^ 2 * q) * Real.exp (-(u0 * q)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (3 * η ^ 2 * q) * Real.exp (-(u0 * q)) ≤
          3 * η ^ 2 * (4 / (u0 ^ 2 * q)) := by
        calc
          (3 * η ^ 2 * q) * Real.exp (-(u0 * q)) =
              (3 * η ^ 2) * (q * Real.exp (-(u0 * q))) := by ring
          _ ≤ (3 * η ^ 2) * (4 / (u0 ^ 2 * q)) :=
            mul_le_mul_of_nonneg_left hqexp (by positivity)
          _ = 3 * η ^ 2 * (4 / (u0 ^ 2 * q)) := by ring
      exact h2.trans h3
    calc
      ((η * (2 : ℝ) ^ (j + 1)) ^ 2 - (η * (2 : ℝ) ^ j) ^ 2) *
          (8 * Real.exp (-((n : ℝ) * (η * (2 : ℝ) ^ j) ^ 2 / 8)))
          = 24 * η ^ 2 * (q * Real.exp (-((n : ℝ) * (η * (2 : ℝ) ^ j) ^ 2 / 8))) := by
              rw [hdelta]
              ring
      _ ≤ 24 * η ^ 2 * (Real.exp (-(u0 * q)) * q) := by
              have h1 := mul_le_mul_of_nonneg_left hdecay (by positivity : 0 ≤ 24 * η ^ 2 * q)
              simpa [mul_comm, mul_left_comm, mul_assoc] using h1
      _ ≤ 24 * η ^ 2 * (4 / (u0 ^ 2 * q)) := by
              exact mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hqexp) (by positivity)
      _ = 24 * η ^ 2 * (4 / (u0 ^ 2 * (4 : ℝ) ^ j)) := by rfl
  calc
    (∑ j ∈ Finset.range N,
      ((η * (2 : ℝ) ^ (j + 1)) ^ 2 - (η * (2 : ℝ) ^ j) ^ 2) *
        (8 * Real.exp (-((n : ℝ) * (η * (2 : ℝ) ^ j) ^ 2 / 8))))
        ≤ ∑ j ∈ Finset.range N, 24 * η ^ 2 * (4 / (u0 ^ 2 * (4 : ℝ) ^ j)) :=
          Finset.sum_le_sum hterm
    _ = 96 * η ^ 2 / u0 ^ 2 * (∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          have hqpos : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
          have hqinv : (1 / 4 : ℝ) ^ j = 1 / (4 : ℝ) ^ j := by
            rw [one_div, inv_pow, one_div]
          rw [hqinv]
          field_simp [hu0pos.ne', hqpos.ne']
          try ring
    _ ≤ 96 * η ^ 2 / u0 ^ 2 * (4 / 3) := by
          have hconst : 0 ≤ 96 * η ^ 2 / u0 ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left (geom_quarter_sum_le N) hconst
    _ = (128 / u0 ^ 2) * η ^ 2 := by
          field_simp [hu0pos.ne']
          ring

lemma lintegral_sq_le_of_dyadic_tail {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {η M : ℝ} {n : ℕ}
    (hZnonneg : ∀ ω, 0 ≤ Z ω) (hZle : ∀ ω, Z ω ≤ M)
    (hηpos : 0 < η) (hMge : η ≤ M) (hn : 0 < n)
    (htail : ∀ t, η ≤ t →
      μ {ω | t < Z ω} ≤ ENNReal.ofReal (8 * Real.exp (-((n : ℝ) * t ^ 2 / 8))))
    (hlog : Real.log 2 < (n : ℝ) * η ^ 2) :
    (∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂μ) ≤
      ENNReal.ofReal ((1 + 128 / (Real.log 2 / 8) ^ 2) * η ^ 2) := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (M / η)
  have hMN : M ≤ η * (2 : ℝ) ^ N := by
    have hMdiv : M / η < (N : ℝ) := hN
    have hNlt : (N : ℝ) < (2 : ℝ) ^ N := by
      exact_mod_cast (Nat.lt_two_pow_self (n := N))
    have hMlt : M / η < (2 : ℝ) ^ N := lt_trans hMdiv hNlt
    have hMle := ((div_lt_iff₀ hηpos).mp hMlt).le
    simpa [mul_comm] using hMle
  let t : ℕ → ℝ := fun j => η * (2 : ℝ) ^ j
  let A : ℕ → Set Ω := fun j => {ω | t j < Z ω}
  let B : ℕ → Set Ω := fun j => toMeasurable μ (A j)
  have hBmeas : ∀ j, MeasurableSet (B j) := fun j => measurableSet_toMeasurable μ (A j)
  have hAsub : ∀ j, A j ⊆ B j := fun j => subset_toMeasurable μ (A j)
  have hBμ : ∀ j, μ (B j) = μ (A j) := fun j => measure_toMeasurable (A j)
  let Δ : ℕ → ℝ := fun j => (t (j + 1)) ^ 2 - (t j) ^ 2
  have hΔeq : ∀ j, Δ j = 3 * η ^ 2 * (4 : ℝ) ^ j := by
    intro j
    dsimp [Δ, t]
    have hpoweq : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
      calc
        ((2 : ℝ) ^ j) ^ 2 = (2 : ℝ) ^ (j * 2) := by rw [pow_mul]
        _ = (2 : ℝ) ^ (2 * j) := by congr 1; ring
        _ = ((2 : ℝ) ^ 2) ^ j := by rw [pow_mul]
        _ = (4 : ℝ) ^ j := by norm_num
    have hpow2 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
    rw [hpow2, mul_pow, mul_pow, mul_pow, hpoweq]
    ring
  have hΔnonneg : ∀ j, 0 ≤ Δ j := by
    intro j
    rw [hΔeq j]
    positivity
  have hpoint : ∀ ω,
      ENNReal.ofReal (Z ω ^ 2) ≤
        ENNReal.ofReal (η ^ 2) +
          ∑ j ∈ Finset.range N, (B j).indicator (fun _ => ENNReal.ofReal (Δ j)) ω := by
    intro ω
    by_cases hx0 : η ≤ Z ω
    · have hxJ : Z ω ≤ η * (2 : ℝ) ^ N := (hZle ω).trans hMN
      have hstep := dyadic_step_bound η (Z ω) N hηpos hx0 hxJ
      have hind : ∀ j ∈ Finset.range N,
          (if t j < Z ω then (1 : ℝ) else 0) ≤ (B j).indicator (fun _ => (1 : ℝ)) ω := by
        intro j _
        by_cases hlt : t j < Z ω
        · have hmem : ω ∈ A j := hlt
          have hmemB : ω ∈ B j := hAsub j hmem
          rw [if_pos hlt, Set.indicator_of_mem hmemB]
        · rw [if_neg hlt]
          by_cases hB : ω ∈ B j <;> simp [hB]
      have hsumle : (∑ j ∈ Finset.range N,
          Δ j * (if t j < Z ω then (1 : ℝ) else 0)) ≤
          ∑ j ∈ Finset.range N, Δ j * (B j).indicator (fun _ => (1 : ℝ)) ω := by
        exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hind j hj) (hΔnonneg j)
      have hreal : Z ω ^ 2 ≤ η ^ 2 +
          ∑ j ∈ Finset.range N, Δ j * (B j).indicator (fun _ => (1 : ℝ)) ω := by
        linarith
      have hnonneg_terms : ∀ j ∈ Finset.range N,
          0 ≤ Δ j * (B j).indicator (fun _ => (1 : ℝ)) ω := by
        intro j _
        by_cases hB : ω ∈ B j
        · rw [Set.indicator_of_mem hB]
          simpa using hΔnonneg j
        · rw [Set.indicator_of_notMem hB]
          simp
      calc
        ENNReal.ofReal (Z ω ^ 2)
            ≤ ENNReal.ofReal (η ^ 2 +
                ∑ j ∈ Finset.range N, Δ j * (B j).indicator (fun _ => (1 : ℝ)) ω) :=
              ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (η ^ 2) + ENNReal.ofReal
              (∑ j ∈ Finset.range N, Δ j * (B j).indicator (fun _ => (1 : ℝ)) ω) := by
              rw [ENNReal.ofReal_add (sq_nonneg η) (Finset.sum_nonneg hnonneg_terms)]
        _ = ENNReal.ofReal (η ^ 2) +
              ∑ j ∈ Finset.range N,
                (B j).indicator (fun _ => ENNReal.ofReal (Δ j)) ω := by
              congr 1
              rw [ENNReal.ofReal_sum_of_nonneg hnonneg_terms]
              apply Finset.sum_congr rfl
              intro j hj
              by_cases hB : ω ∈ B j
              · rw [Set.indicator_of_mem hB, Set.indicator_of_mem hB]
                ring
              · rw [Set.indicator_of_notMem hB, Set.indicator_of_notMem hB]
                simp
    · have hlt : Z ω < η := lt_of_not_ge hx0
      have hsq : Z ω ^ 2 ≤ η ^ 2 := by
        have hznn := hZnonneg ω
        exact sq_le_sq' (by linarith) hlt.le
      have hnonneg_terms : 0 ≤ ∑ j ∈ Finset.range N,
          Δ j * (B j).indicator (fun _ => (1 : ℝ)) ω := by
        apply Finset.sum_nonneg
        intro j hj
        by_cases hB : ω ∈ B j
        · rw [Set.indicator_of_mem hB]
          simpa using hΔnonneg j
        · rw [Set.indicator_of_notMem hB]
          simp
      calc
        ENNReal.ofReal (Z ω ^ 2)
            ≤ ENNReal.ofReal (η ^ 2) := ENNReal.ofReal_le_ofReal hsq
        _ ≤ ENNReal.ofReal (η ^ 2) +
              ∑ j ∈ Finset.range N, (B j).indicator (fun _ => ENNReal.ofReal (Δ j)) ω := by
              exact le_add_right le_rfl
  have hRHSmeas : Measurable (fun ω => ENNReal.ofReal (η ^ 2) +
      ∑ j ∈ Finset.range N, (B j).indicator (fun _ => ENNReal.ofReal (Δ j)) ω) := by
    refine measurable_const.add ?_
    exact Finset.measurable_sum (Finset.range N) (fun j hj => measurable_const.indicator (hBmeas j))
  have hmono : (∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂μ) ≤
      ∫⁻ ω, (ENNReal.ofReal (η ^ 2) +
        ∑ j ∈ Finset.range N, (B j).indicator (fun _ => ENNReal.ofReal (Δ j)) ω) ∂μ :=
    lintegral_mono hpoint
  have hlin : (∫⁻ ω, (ENNReal.ofReal (η ^ 2) +
        ∑ j ∈ Finset.range N, (B j).indicator (fun _ => ENNReal.ofReal (Δ j)) ω) ∂μ) =
      ENNReal.ofReal (η ^ 2) +
        ∑ j ∈ Finset.range N, ENNReal.ofReal (Δ j) * μ (B j) := by
    rw [lintegral_add_left measurable_const]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [lintegral_finset_sum]
    · congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [lintegral_indicator_const (hBmeas j)]
    · intro j hj
      exact measurable_const.indicator (hBmeas j)
  have htail_j : ∀ j ∈ Finset.range N,
      μ (B j) ≤ ENNReal.ofReal
        (8 * Real.exp (-((n : ℝ) * (η * (2 : ℝ) ^ j) ^ 2 / 8))) := by
    intro j hj
    rw [hBμ j]
    apply htail (t j)
    dsimp [t]
    have hpowge : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    simpa using mul_le_mul_of_nonneg_left hpowge hηpos.le
  have hsum_ENN : (∑ j ∈ Finset.range N, ENNReal.ofReal (Δ j) * μ (B j)) ≤
      ENNReal.ofReal (∑ j ∈ Finset.range N,
        Δ j * (8 * Real.exp (-((n : ℝ) * (η * (2 : ℝ) ^ j) ^ 2 / 8)))) := by
    calc
      (∑ j ∈ Finset.range N, ENNReal.ofReal (Δ j) * μ (B j))
          ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal (Δ j) *
              ENNReal.ofReal (8 * Real.exp (-((n : ℝ) * (η * (2 : ℝ) ^ j) ^ 2 / 8))) := by
            exact Finset.sum_le_sum fun j hj =>
              mul_le_mul_of_nonneg_left (htail_j j hj) (by positivity)
      _ = ∑ j ∈ Finset.range N, ENNReal.ofReal
            (Δ j * (8 * Real.exp (-((n : ℝ) * (η * (2 : ℝ) ^ j) ^ 2 / 8)))) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [ENNReal.ofReal_mul (hΔnonneg j)]
      _ = ENNReal.ofReal (∑ j ∈ Finset.range N,
            Δ j * (8 * Real.exp (-((n : ℝ) * (η * (2 : ℝ) ^ j) ^ 2 / 8)))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _
            exact mul_nonneg (hΔnonneg j) (by positivity)
  have hsum_real := dyadic_tail_sum_bound η n N hηpos hn hlog
  have hsum_real' : (∑ j ∈ Finset.range N,
      Δ j * (8 * Real.exp (-((n : ℝ) * (η * (2 : ℝ) ^ j) ^ 2 / 8)))) ≤
      (128 / (Real.log 2 / 8) ^ 2) * η ^ 2 := by
    simpa [Δ, t] using hsum_real
  have hcoef_nonneg : 0 ≤ 128 / (Real.log 2 / 8) ^ 2 := by positivity
  calc
    (∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂μ)
        ≤ ∫⁻ ω, ENNReal.ofReal (η ^ 2) +
            ∑ j ∈ Finset.range N, (B j).indicator (fun _ => ENNReal.ofReal (Δ j)) ω ∂μ :=
              hmono
    _ = ENNReal.ofReal (η ^ 2) +
            ∑ j ∈ Finset.range N, ENNReal.ofReal (Δ j) * μ (B j) := hlin
    _ ≤ ENNReal.ofReal (η ^ 2) + ENNReal.ofReal
          (∑ j ∈ Finset.range N,
            Δ j * (8 * Real.exp (-((n : ℝ) * (η * (2 : ℝ) ^ j) ^ 2 / 8)))) := by
            gcongr
    _ ≤ ENNReal.ofReal (η ^ 2) + ENNReal.ofReal
          ((128 / (Real.log 2 / 8) ^ 2) * η ^ 2) := by
            exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hsum_real')
    _ = ENNReal.ofReal ((1 + 128 / (Real.log 2 / 8) ^ 2) * η ^ 2) := by
            rw [← ENNReal.ofReal_add (sq_nonneg η) (by positivity)]
            congr 1
            ring

end RobustNonparamMinimax
