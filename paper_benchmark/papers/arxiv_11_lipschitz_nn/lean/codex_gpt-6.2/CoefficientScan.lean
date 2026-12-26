import TentScan

open scoped BigOperators NNReal

namespace LipschitzApproximation

def maskedUpdate (D H : ℝ) (p : ℝ × ℝ) : ℝ :=
  max H (p.1 - p.2 * D)

theorem maskedUpdate_preserves {D H q c : ℝ} (hD : 1 ≤ D) (hH : 0 ≤ H)
    (hq : q ≤ c) (hc : 0 ≤ c) :
    maskedUpdate D H (q, c) = H := by
  apply max_eq_left
  have h := mul_le_mul_of_nonneg_left hD hc
  linarith

theorem maskedUpdate_mem {D H q c B : ℝ} (hD : 0 ≤ D) (hH : H ∈ Set.Icc 0 B)
    (hq : q ≤ c) (hc : c ∈ Set.Icc 0 B) :
    maskedUpdate D H (q, c) ∈ Set.Icc 0 B := by
  exact ⟨hH.1.trans (le_max_left _ _), max_le hH.2
    ((sub_le_self _ (mul_nonneg hc.1 hD)).trans (hq.trans hc.2))⟩

def maskedInsertions (D : ℝ) (qs : List (ℝ × ℝ)) (H : ℝ) : ℝ :=
  qs.foldl (maskedUpdate D) H

theorem maskedInsertions_preserve {D H : ℝ} (hD : 1 ≤ D) (hH : 0 ≤ H)
    (qs : List (ℝ × ℝ)) (hq : ∀ p ∈ qs, p.1 ≤ p.2 ∧ 0 ≤ p.2) :
    maskedInsertions D qs H = H := by
  induction qs with
  | nil => rfl
  | cons p qs ih =>
    obtain ⟨he, hp⟩ := hq p List.mem_cons_self
    rw [maskedInsertions, List.foldl_cons,
      show maskedUpdate D H p = H from maskedUpdate_preserves hD hH he hp]
    exact ih (fun q hq' => hq q (List.mem_cons_of_mem p hq'))

theorem maskedInsertions_mem {D H B : ℝ} (hD : 0 ≤ D)
    (qs : List (ℝ × ℝ)) (hH : H ∈ Set.Icc 0 B)
    (hq : ∀ p ∈ qs, p.1 ≤ p.2 ∧ p.2 ∈ Set.Icc 0 B) :
    maskedInsertions D qs H ∈ Set.Icc 0 B := by
  induction qs generalizing H with
  | nil => exact hH
  | cons p qs ih =>
    obtain ⟨h₁, h₂⟩ := hq p List.mem_cons_self
    exact ih (maskedUpdate_mem hD hH h₁ h₂) (fun q hq' => hq q (List.mem_cons_of_mem p hq'))

def coefficientUpdate (B D H : ℝ) (qs : List (ℝ × ℝ)) : ℝ :=
  maskedInsertions D qs (min H (B * D))

theorem coefficientUpdate_preserve {B D H : ℝ} (hD : 1 ≤ D) (hH : H ∈ Set.Icc 0 B)
    (qs : List (ℝ × ℝ)) (hq : ∀ p ∈ qs, p.1 ≤ p.2 ∧ 0 ≤ p.2) :
    coefficientUpdate B D H qs = H := by
  have hB : 0 ≤ B := hH.1.trans hH.2
  have h : H ≤ B * D := hH.2.trans (by simpa using mul_le_mul_of_nonneg_left hD hB)
  rw [coefficientUpdate, min_eq_left h]
  exact maskedInsertions_preserve hD hH.1 qs hq

theorem coefficientUpdate_current {B H : ℝ} (hH : 0 ≤ H) (qs : List (ℝ × ℝ)) :
    coefficientUpdate B 0 H qs = maskedInsertions 0 qs 0 := by
  simp [coefficientUpdate, min_eq_right hH]

theorem coefficientUpdate_mem {B D H : ℝ} (hD : 0 ≤ D) (hH : H ∈ Set.Icc 0 B)
    (qs : List (ℝ × ℝ)) (hq : ∀ p ∈ qs, p.1 ≤ p.2 ∧ p.2 ∈ Set.Icc 0 B) :
    coefficientUpdate B D H qs ∈ Set.Icc 0 B := by
  apply maskedInsertions_mem hD qs _ hq
  exact ⟨le_min hH.1 (mul_nonneg (hH.1.trans hH.2) hD), (min_le_left _ _).trans hH.2⟩

noncomputable def scanBarrier {d : ℕ} (h : Vec d) (a : Fin d → ℕ) (x : Vec d) : ℝ :=
  ∑ i, relu ((a i : ℝ) * h i - x i) / h i

def inOuterCell {d : ℕ} (h : Vec d) (a : Fin d → ℕ) (x : Vec d) : Prop :=
  ∀ i, x i ∈ Set.Icc ((a i : ℝ) * h i) (((a i : ℝ) + 1) * h i)

def parity {d : ℕ} (a : Fin d → ℕ) : Fin d → Fin 2 :=
  fun i => ⟨a i % 2, Nat.mod_lt _ (by decide)⟩

theorem scanBarrier_nonneg {d : ℕ} {h : Vec d} (hh : ∀ i, 0 < h i)
    (a : Fin d → ℕ) (x : Vec d) : 0 ≤ scanBarrier h a x :=
  Finset.sum_nonneg fun i _ => div_nonneg (le_max_right _ _) (hh i).le

theorem scanBarrier_eq_zero {d : ℕ} {h x : Vec d} {a : Fin d → ℕ}
    (hx : inOuterCell h a x) : scanBarrier h a x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  unfold relu
  rw [max_eq_right (sub_nonpos.mpr (hx i).1), zero_div]

theorem scanBarrier_past {d : ℕ} {h x : Vec d} {a b : Fin d → ℕ}
    (hh : ∀ i, 0 < h i) (hx : inOuterCell h a x)
    (hp : parity a = parity b) (hab : ∃ i, a i < b i) :
    1 ≤ scanBarrier h b x := by
  obtain ⟨i, hi⟩ := hab
  have hm : a i % 2 = b i % 2 := congrArg (fun p : Fin d → Fin 2 => (p i).val) hp
  have hsep : a i + 2 ≤ b i := by omega
  have hsep' : ((a i : ℝ) + 2) ≤ b i := by exact_mod_cast hsep
  have hgap : h i ≤ (b i : ℝ) * h i - x i := by
    have he := mul_le_mul_of_nonneg_right hsep' (hh i).le
    linarith [(hx i).2]
  apply le_trans ?_ (Finset.single_le_sum
    (f := fun j => relu ((b j : ℝ) * h j - x j) / h j)
    (fun j _ => div_nonneg (le_max_right _ _) (hh j).le) (Finset.mem_univ i))
  apply (le_div_iff₀ (hh i)).mpr
  rw [one_mul]
  exact hgap.trans (le_max_left _ _)

noncomputable def coefficientScan {d : ℕ} (h : Vec d) (B : ℝ)
    (data : (Fin d → ℕ) → List (ℝ × ℝ)) (x : Vec d) :
    List (Fin d → ℕ) → (Fin d → Fin 2) → ℝ
  | [], _ => 0
  | a :: as, r =>
    if r = parity a then
      coefficientUpdate B (scanBarrier h a x) (coefficientScan h B data x as r) (data a)
    else coefficientScan h B data x as r

theorem coefficientScan_bounds {d : ℕ} (h : Vec d) (hh : ∀ i, 0 < h i) {B : ℝ}
    (hB : 0 ≤ B) (data : (Fin d → ℕ) → List (ℝ × ℝ))
    (hdata : ∀ a, ∀ p ∈ data a, p.1 ≤ p.2 ∧ p.2 ∈ Set.Icc 0 B)
    (x : Vec d) (as : List (Fin d → ℕ)) (r : Fin d → Fin 2) :
    coefficientScan h B data x as r ∈ Set.Icc 0 B := by
  induction as with
  | nil => exact ⟨le_rfl, hB⟩
  | cons a as ih =>
    by_cases he : r = parity a
    · simp only [coefficientScan, if_pos he]
      exact coefficientUpdate_mem (scanBarrier_nonneg hh a x) ih (data a) (hdata a)
    · simpa only [coefficientScan, if_neg he] using ih

theorem coefficientScan_exact {d : ℕ} (h : Vec d) (hh : ∀ i, 0 < h i) {B : ℝ}
    (hB : 0 ≤ B) (data : (Fin d → ℕ) → List (ℝ × ℝ))
    (hdata : ∀ a, ∀ p ∈ data a, p.1 ≤ p.2 ∧ p.2 ∈ Set.Icc 0 B)
    (x : Vec d) (as : List (Fin d → ℕ))
    (horder : as.Pairwise (fun b a => ∃ i, a i < b i))
    (a : Fin d → ℕ) (ha : a ∈ as) (hx : inOuterCell h a x) :
    coefficientScan h B data x as (parity a) = maskedInsertions 0 (data a) 0 := by
  induction as with
  | nil => simp at ha
  | cons b bs ih =>
    obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp horder
    rcases List.mem_cons.mp ha with rfl | ha'
    · simp only [coefficientScan, scanBarrier_eq_zero hx]
      exact coefficientUpdate_current
        (coefficientScan_bounds h hh hB data hdata x bs _).1 (data a)
    · have hbnd := coefficientScan_bounds h hh hB data hdata x bs (parity a)
      by_cases hp : parity a = parity b
      · simp only [coefficientScan, if_pos hp]
        rw [coefficientUpdate_preserve (scanBarrier_past hh hx hp (hb a ha')) hbnd
          (data b) (fun p hp' => ⟨(hdata b p hp').1, (hdata b p hp').2.1⟩)]
        exact ih hbs ha'
      · simpa only [coefficientScan, if_neg hp] using ih hbs ha'

end LipschitzApproximation
