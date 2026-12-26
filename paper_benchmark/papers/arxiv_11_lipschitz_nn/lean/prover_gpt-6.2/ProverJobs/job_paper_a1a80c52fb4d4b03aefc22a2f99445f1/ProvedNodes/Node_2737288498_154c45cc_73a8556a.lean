import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open HolderApprox

set_option autoImplicit false in
theorem dyadic_scalar_hat_refinement_154c45cc : ∀ (n : ℕ) (hn : 0 < n) (t : Set.Icc (0 : ℝ) 1)
    (g : Set.Icc (0 : ℝ) 1 → ℝ),
    let v (m : ℕ) (b : Fin (m + 1)) : Set.Icc (0 : ℝ) 1 :=
      gridVertex (d := 1) (K := m) (fun _ => b) 0
    let P (m : ℕ) : ℝ :=
      ∑ b : Fin (m + 1), max 0 (1 - |(m : ℝ) * (t : ℝ) - (b.val : ℝ)|) * g (v m b)
    let node (a : Fin n) (j : Fin 3) : Set.Icc (0 : ℝ) 1 :=
      ⟨((a.val : ℝ) + (j.val : ℝ) / 2) / (n : ℝ), by
        have hnReal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have ha : (a.val : ℝ) + 1 ≤ (n : ℝ) := by
          exact_mod_cast a.isLt
        have hj : (j.val : ℝ) ≤ 2 := by
          exact_mod_cast (show j.val ≤ 2 from Nat.le_of_lt_succ j.isLt)
        constructor
        · positivity
        · exact (div_le_one₀ hnReal).2 (by linarith)⟩
    let w (j : Fin 3) : ℝ := if j = 1 then 1 else -1 / 2
    let h : ℝ := 1 / (n : ℝ)
    let T (a : Fin n) : ℝ :=
      (2 / h) * max 0 (h / 2 - |(t : ℝ) - ((a.val : ℝ) + 1 / 2) * h|)
    P (2 * n) = P n + ∑ a : Fin n, ∑ j : Fin 3, (T a * w j) * g (node a j) := by
  /- @proof-region region.target-node.session.9e810bb7b96d8ace begin -/
  classical
  intro n hn t g v P node w h T
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let x : ℝ := (n : ℝ) * (t : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg hnR.le t.property.1
  have hxn : x ≤ (n : ℝ) := by
    dsimp [x]
    nlinarith [mul_nonneg hnR.le (sub_nonneg.mpr t.property.2)]
  obtain ⟨a, hax, hxa⟩ : ∃ a : Fin n, (a.val : ℝ) ≤ x ∧ x ≤ (a.val : ℝ) + 1 := by
    by_cases hlt : x < (n : ℝ)
    · have hfl := Nat.floor_le hx0
      have hfr : (⌊x⌋₊ : ℝ) < (n : ℝ) := lt_of_le_of_lt hfl hlt
      have hfn : ⌊x⌋₊ < n := by exact_mod_cast hfr
      exact ⟨⟨⌊x⌋₊, hfn⟩, hfl, (Nat.lt_floor_add_one x).le⟩
    · have he : x = (n : ℝ) := le_antisymm hxn (le_of_not_gt hlt)
      refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩
      · change ((n - 1 : ℕ) : ℝ) ≤ x
        rw [Nat.cast_sub (show 1 ≤ n by omega), he]
        norm_num
      · change x ≤ ((n - 1 : ℕ) : ℝ) + 1
        rw [Nat.cast_sub (show 1 ≤ n by omega), he]
        norm_num
  have hP (m l : ℕ) (hl : l < m)
      (hlo : (l : ℝ) ≤ (m : ℝ) * (t : ℝ))
      (hhi : (m : ℝ) * (t : ℝ) ≤ (l : ℝ) + 1) :
      P m = (1 - ((m : ℝ) * (t : ℝ) - (l : ℝ))) * g (v m ⟨l, by omega⟩) +
        ((m : ℝ) * (t : ℝ) - (l : ℝ)) * g (v m ⟨l + 1, by omega⟩) := by
    let L : Fin (m + 1) := ⟨l, by omega⟩
    let R : Fin (m + 1) := ⟨l + 1, by omega⟩
    let f (b : Fin (m + 1)) : ℝ := max 0 (1 - |(m : ℝ) * (t : ℝ) - (b.val : ℝ)|) * g (v m b)
    have hLR : L ≠ R := by
      intro he
      have hv : l = l + 1 := congrArg Fin.val he
      omega
    have hs : P m = f L + f R := by
      change ∑ b : Fin (m + 1), f b = _
      rw [← Finset.sum_pair hLR]
      symm
      apply Finset.sum_subset (s₂ := Finset.univ) (by simp)
      intro b _ hb
      have hbL : b.val ≠ l := fun e => hb (by
        apply Finset.mem_insert.mpr
        exact Or.inl (Fin.ext e))
      have hbR : b.val ≠ l + 1 := fun e => hb (by
        apply Finset.mem_insert.mpr
        exact Or.inr (Finset.mem_singleton.mpr (Fin.ext e)))
      have hz : 1 - |(m : ℝ) * (t : ℝ) - (b.val : ℝ)| ≤ 0 := by
        by_cases hc : b.val < l
        · have hcR : (b.val : ℝ) + 1 ≤ (l : ℝ) := by
            exact_mod_cast (show b.val + 1 ≤ l by omega)
          rw [abs_of_nonneg (by linarith : 0 ≤ (m : ℝ) * (t : ℝ) - (b.val : ℝ))]
          linarith
        · have hcR : (l : ℝ) + 1 + 1 ≤ (b.val : ℝ) := by
            exact_mod_cast (show l + 1 + 1 ≤ b.val by omega)
          rw [abs_of_nonpos (by linarith : (m : ℝ) * (t : ℝ) - (b.val : ℝ) ≤ 0)]
          linarith
      simp [f, max_eq_left hz]
    rw [hs]
    dsimp [f, L, R]
    rw [Nat.cast_add, Nat.cast_one,
      abs_of_nonneg (sub_nonneg.mpr hlo), abs_of_nonpos (sub_nonpos.mpr hhi),
      max_eq_right (by linarith : 0 ≤ 1 - ((m : ℝ) * (t : ℝ) - (l : ℝ))),
      show 1 - -((m : ℝ) * (t : ℝ) - ((l : ℝ) + 1)) = (m : ℝ) * (t : ℝ) - (l : ℝ) by ring,
      max_eq_right (sub_nonneg.mpr hlo)]
  have hT (b : Fin n) : T b = max 0 (1 - 2 * |x - (b.val : ℝ) - 1 / 2|) := by
    have hh : 0 < h := by dsimp [h]; positivity
    have ht : (t : ℝ) - ((b.val : ℝ) + 1 / 2) * h = (x - (b.val : ℝ) - 1 / 2) * h := by
      dsimp [x, h]
      field_simp [hnR.ne'] <;> ring
    change (2 / h) * max 0 (h / 2 - |(t : ℝ) - ((b.val : ℝ) + 1 / 2) * h|) = _
    rw [ht, abs_mul, abs_of_nonneg hh.le, mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2 / h), mul_zero]
    congr 1
    field_simp [hh.ne'] <;> ring
  have hsum : (∑ b : Fin n, ∑ j : Fin 3, (T b * w j) * g (node b j)) =
      ∑ j : Fin 3, (T a * w j) * g (node a j) := by
    apply Finset.sum_eq_single a
    · intro b _ hb
      have hne : b.val ≠ a.val := fun e => hb (Fin.ext e)
      have hz : T b = 0 := by
        rw [hT]
        apply max_eq_left
        by_cases hc : b.val < a.val
        · have hcR : (b.val : ℝ) + 1 ≤ (a.val : ℝ) := by
            exact_mod_cast (show b.val + 1 ≤ a.val by omega)
          rw [abs_of_nonneg (by linarith : 0 ≤ x - (b.val : ℝ) - 1 / 2)]
          linarith
        · have hcR : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by
            exact_mod_cast (show a.val + 1 ≤ b.val by omega)
          rw [abs_of_nonpos (by linarith : x - (b.val : ℝ) - 1 / 2 ≤ 0)]
          linarith
      simp [hz]
    · simp
  have hc0 (b : Fin (n + 1)) (hb : b.val = a.val) : v n b = node a 0 := by
    apply Subtype.ext
    change (b.val : ℝ) / (n : ℝ) = ((a.val : ℝ) + ((0 : Fin 3).val : ℝ) / 2) / (n : ℝ)
    rw [hb]
    have hz : (0 : Fin 3).val = 0 := rfl
    rw [hz]
    push_cast
    ring
  have hc2 (b : Fin (n + 1)) (hb : b.val = a.val + 1) : v n b = node a 2 := by
    apply Subtype.ext
    change (b.val : ℝ) / (n : ℝ) = ((a.val : ℝ) + (2 : ℝ) / 2) / (n : ℝ)
    rw [hb, Nat.cast_add, Nat.cast_one]
    ring
  have hf (b : Fin (2 * n + 1)) (j : Fin 3) (hb : b.val = 2 * a.val + j.val) : v (2 * n) b = node a j := by
    apply Subtype.ext
    change (b.val : ℝ) / ((2 * n : ℕ) : ℝ) = ((a.val : ℝ) + (j.val : ℝ) / 2) / (n : ℝ)
    rw [hb, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hnR.ne'] <;> ring
  have hcoarse : P n = (1 - (x - (a.val : ℝ))) * g (node a 0) +
      (x - (a.val : ℝ)) * g (node a 2) := by
    rw [hP n a.val a.isLt hax hxa, hc0 _ rfl, hc2 _ rfl]
  have htwice : ((2 * n : ℕ) : ℝ) * (t : ℝ) = 2 * x := by
    push_cast
    dsimp [x]
    ring
  have hleft : ((2 * a.val : ℕ) : ℝ) = 2 * (a.val : ℝ) := by push_cast; rfl
  have hright : ((2 * a.val + 1 : ℕ) : ℝ) = 2 * (a.val : ℝ) + 1 := by push_cast; rfl
  have hw0 : w 0 = -1 / 2 := by simp [w]
  have hw1 : w 1 = 1 := by simp [w]
  have hw2 : w 2 = -1 / 2 := by simp [w]
  rw [hcoarse, hsum, Fin.sum_univ_three, hw0, hw1, hw2, hT]
  by_cases hu : x - (a.val : ℝ) ≤ 1 / 2
  · have hl : 2 * a.val < 2 * n := by have := a.isLt; omega
    rw [hP _ _ hl (by rw [htwice, hleft]; linarith) (by rw [htwice, hleft]; linarith),
      hf _ 0 (by change 2 * a.val = 2 * a.val + 0; omega), hf _ 1 rfl,
      htwice, hleft, abs_of_nonpos (by linarith : x - (a.val : ℝ) - 1 / 2 ≤ 0),
      max_eq_right (by linarith : 0 ≤ 1 - 2 * -(x - (a.val : ℝ) - 1 / 2))]
    ring
  · have hl : 2 * a.val + 1 < 2 * n := by have := a.isLt; omega
    have hu' : 1 / 2 ≤ x - (a.val : ℝ) := le_of_not_ge hu
    rw [hP _ _ hl (by rw [htwice, hright]; linarith) (by rw [htwice, hright]; linarith),
      hf _ 1 rfl, hf _ 2 (by change 2 * a.val + 1 + 1 = 2 * a.val + 2; omega),
      htwice, hright, abs_of_nonneg (by linarith : 0 ≤ x - (a.val : ℝ) - 1 / 2),
      max_eq_right (by linarith : 0 ≤ 1 - 2 * (x - (a.val : ℝ) - 1 / 2))]
    ring
  /- @proof-region region.target-node.session.9e810bb7b96d8ace end -/

end

end Statlib.Imported
