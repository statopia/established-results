import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_1455910016_242a906e_2d08ea81
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_2402145858_4ea8a5f6_0e6a4adb
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_2585676536_91b1ecb8_f2ed983a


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
theorem one_dimensional_taylor_scan_4bab367a : ∀ (s : ℝ) (hs : (3 : ℝ) / 2 < s)
    (J M : ℕ) (hJ : 1 ≤ J) (hM : 1 ≤ M)
    (f : UnitCube 1 → ℝ) (hf : f ∈ HolderClass 1 s 1)
    (mulNet : ReLUNet 2 (M + 8))
    (hMulWidth : ∀ k : Fin (M + 8 + 2), mulNet.p k.val ≤ 20)
    (hMulSSNP : mulNet.ssnp ≤ 6 * Real.sqrt (2 * Real.exp 1))
    (hMulRange : ∀ z : UnitCube 2,
      mulNet.eval (fun j => (z j : ℝ)) ∈ Set.Icc (0 : ℝ) 1)
    (hMulError : ∀ z : UnitCube 2,
      |mulNet.eval (fun j => (z j : ℝ)) - (∏ j : Fin 2, (z j : ℝ))| ≤
        Real.rpow 2 (-(2 * (M : ℝ)))),
    let K : ℕ := 2 ^ J
    let hK : 0 < K := pow_pos (by decide : 0 < (2 : ℕ)) J
    let h : ℝ := (K : ℝ)⁻¹
    ∃ (L : ℕ) (Phi : ReLUNet 1 L),
      0 < L ∧ L ≤ 2 * K + M + 12 ∧
      (∀ k : Fin (L + 2), Phi.p k.val ≤ 40) ∧
      Phi.ssnp ≤ 24 * Real.exp ((7 : ℝ) / 4) ∧
      ∀ x : UnitCube 1,
        |Phi.eval (fun j => (x j : ℝ)) - taylorCorrection hK 1 f x| ≤
          h * Real.rpow 2 (-(2 * (M : ℝ))) := by
  /- @proof-region region.target-node.session.8d66d25fb57ae883 begin -/
  intro s hs J M hJ hM f hf mulNet hMulWidth hMulSSNP hMulRange hMulError K hK h
  have hKtwo : 2 ≤ K := by
    change 2 ≤ 2 ^ J
    calc
      2 = 2 ^ (1 : ℕ) := by norm_num
      _ ≤ 2 ^ J := by gcongr <;> omega
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hh : 0 < h := inv_pos.mpr hKr
  have hKh : (K : ℝ) * h = 1 := mul_inv_cancel₀ hKr.ne'
  have hhalf : h ≤ 1 / 2 := by
    have ht : (2 : ℝ) ≤ K := by exact_mod_cast hKtwo
    have := mul_le_mul_of_nonneg_right ht hh.le
    linarith
  let vertex (j : Fin (K + 1)) : UnitCube 1 := gridVertex hK (fun _ => j)
  let dval (j : Fin (K + 1)) := multiPartial (fun _ : Fin 1 => 1) f (vertex j)
  let delta (k : Fin K) := dval k.castSucc - dval k.succ
  let V (k : Fin K) (t : ℝ) := TaylorDyadic.tent h k.val t
  let Y (g : Fin 2) (t : ℝ) := ∑ j ∈ (Finset.range (K + 1)).filter (fun j => j % 2 = g.val),
    max (Real.sqrt h * (h - |t - (j : ℝ) * h|)) 0
  let P (t : ℝ) := ∑ k : Fin K, max (delta k) 0 * V k t
  let N (t : ℝ) := ∑ k : Fin K, max (-delta k) 0 * V k t
  let R (t : ℝ) := max (Y 0 t) (Y 1 t) / (h * Real.sqrt h)
  have hv (j : Fin (K + 1)) : (vertex j 0 : ℝ) = (j.val : ℝ) * h := by
    change (j.val : ℝ) / (K : ℝ) = _
    exact div_eq_mul_inv _ _
  have hgap (k : Fin K) : (vertex k.succ 0 : ℝ) - (vertex k.castSucc 0 : ℝ) = h := by
    rw [hv, hv]
    change ((k.val + 1 : ℕ) : ℝ) * h - (k.val : ℝ) * h = h
    push_cast
    ring
  have hdelta : ∀ k : Fin K, |delta k| ≤ Real.sqrt h := by
    intro k
    by_cases hs2 : s ≤ 2
    · have hceil : Nat.ceil s = 2 := by
        have hu : Nat.ceil s ≤ 2 := Nat.ceil_le.mpr (by simpa using hs2)
        have hl : 1 < Nat.ceil s := Nat.lt_ceil.mpr (by push_cast; linarith)
        omega
      have hl := hf.2 (fun _ : Fin 1 => 1) (by simp [hceil])
      have hne : vertex k.castSucc ≠ vertex k.succ := by
        intro he
        have hg := hgap k
        rw [he, sub_self] at hg
        linarith
      have hd := hl _ _ hne
      have hdist : cubeDist (vertex k.castSucc) (vertex k.succ) = h := by
        unfold cubeDist
        rw [Fin.sum_univ_one, Real.sqrt_sq_eq_abs, abs_of_nonpos (by linarith [hgap k])]
        linarith [hgap k]
      change |delta k| / Real.rpow (cubeDist _ _) (s - ((Nat.ceil s - 1 : ℕ) : ℝ)) ≤ 1 at hd
      rw [hdist, hceil] at hd
      norm_num at hd
      have hb := (div_le_iff₀ (Real.rpow_pos_of_pos hh (s - 1))).mp hd
      rw [Real.sqrt_eq_rpow]
      exact (by simpa using hb : |delta k| ≤ h ^ (s - 1)).trans
        (Real.rpow_le_rpow_of_exponent_ge hh (by linarith) (by linarith))
    · have hceil : 2 < Nat.ceil s := Nat.lt_ceil.mpr (by push_cast; linarith)
      have h2 : (∑ j : Fin 1, (2 : ℕ)) ≤ Nat.ceil s - 1 := by simp; omega
      have hb := hf.1 (fun _ : Fin 1 => 2) h2
      have hp1 : partialIndices (fun _ : Fin 1 => 1) = [0] := by decide
      have hp2 : partialIndices (fun _ : Fin 1 => 2) = [0, 0] := by decide
      rw [hp2] at hb
      let D := coordPartial (0 : Fin 1) f
      let G := coordSlice D 0 (vertex k.castSucc)
      have heq (x y : UnitCube 1) : Set.EqOn (coordSlice D 0 x) (coordSlice D 0 y) (Set.Icc 0 1) := by
        intro t ht
        have hu : Function.update x 0 ⟨t, ht⟩ = Function.update y 0 ⟨t, ht⟩ := by
          funext j
          rw [Fin.eq_zero j, Function.update_self, Function.update_self]
        simp only [coordSlice, dif_pos ht, hu]
      have hDiff : DifferentiableOn ℝ G (Set.Icc 0 1) := by
        intro t ht
        let x : UnitCube 1 := fun _ => ⟨t, ht⟩
        have hx := hb.1.2 x
        change DifferentiableWithinAt ℝ (coordSlice D 0 x) _ t at hx
        exact hx.congr (heq (vertex k.castSucc) x) (heq (vertex k.castSucc) x ht)
      have hDeriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖derivWithin G (Set.Icc 0 1) t‖ ≤ 1 := by
        intro t ht
        let x : UnitCube 1 := fun _ => ⟨t, ht⟩
        rw [derivWithin_congr (heq (vertex k.castSucc) x) (heq (vertex k.castSucc) x ht)]
        have hx := hb.2 x
        unfold multiPartial at hx
        rw [hp2] at hx
        simpa [Real.norm_eq_abs, iteratedPartial, coordPartial, D, x] using hx
      have hG (x : UnitCube 1) : G (x 0 : ℝ) = D x := by
        change coordSlice D 0 _ _ = _
        rw [heq (vertex k.castSucc) x (x 0).property]
        have hu : Function.update x 0 (x 0) = x := by
          funext j
          rw [Fin.eq_zero j, Function.update_self]
        simpa only [coordSlice, dif_pos (x 0).property, hu]
      have hbound := Convex.norm_image_sub_le_of_norm_derivWithin_le hDiff hDeriv
        (convex_Icc (𝕜 := ℝ) 0 1) (vertex k.succ 0).property (vertex k.castSucc 0).property
      rw [hG, hG, Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_sub_comm (↑(vertex k.castSucc 0) : ℝ), hgap, abs_of_pos hh] at hbound
      have hle : |delta k| ≤ h := by simpa [delta, dval, multiPartial, hp1, iteratedPartial, D] using hbound
      rw [Real.sqrt_eq_rpow]
      refine hle.trans ?_
      calc
        h = h ^ (1 : ℝ) := by simp
        _ ≤ h ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_ge hh (by linarith) (by norm_num)
  obtain ⟨S, hSw, hSn, hSe⟩ := one_dimensional_four_tent_scanner_4ea8a5f6 K hKtwo delta hdelta
  have hS (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      S.eval (fun _ => t) = ![Y 0 t, Y 1 t, P t, N t] := hSe t ht
  have hcell (t : ℝ) (ht : t ∈ Set.Icc 0 1) : ∃ k : Fin K,
      (k.val : ℝ) * h ≤ t ∧ t ≤ ((k.val : ℝ) + 1) * h := by
    let n := ⌊(K : ℝ) * t⌋₊
    have hl : (n : ℝ) ≤ (K : ℝ) * t := Nat.floor_le (mul_nonneg hKr.le ht.1)
    have hu : (K : ℝ) * t < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    by_cases hk : n < K
    · have hm : ((K : ℝ) * t) * h = t := by calc
        _ = ((K : ℝ) * h) * t := by ring
        _ = t := by rw [hKh, one_mul]
      refine ⟨⟨n, hk⟩, ?_, ?_⟩
      · simpa only [hm] using mul_le_mul_of_nonneg_right hl hh.le
      · exact le_of_lt (by simpa only [hm] using mul_lt_mul_of_pos_right hu hh)
    · refine ⟨⟨K - 1, by omega⟩, ?_⟩
      have hn : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show K ≤ n by omega)
      have ht1 : t = 1 := by nlinarith [ht.2]
      change ((K - 1 : ℕ) : ℝ) * h ≤ t ∧ t ≤ (((K - 1 : ℕ) : ℝ) + 1) * h
      have hsub : (((K - 1 : ℕ) : ℝ) + 1) = K := by
        exact_mod_cast (show K - 1 + 1 = K by omega)
      rw [ht1, hsub]
      exact ⟨(mul_le_mul_of_nonneg_right (by linarith [hsub]) hh.le).trans_eq hKh, hKh.ge⟩
  let B (j : ℕ) (t : ℝ) := max (h - |t - (j : ℝ) * h|) 0
  have hgeom (t : ℝ) (k : Fin K) (hl : (k.val : ℝ) * h ≤ t)
      (hu : t ≤ ((k.val : ℝ) + 1) * h) :
      let z := t - (k.val : ℝ) * h
      let w := ((k.val : ℝ) + 1) * h - t
      (∀ j : ℕ, j ≠ k.val → j ≠ k.val + 1 → B j t = 0) ∧
      B k.val t = w ∧ B (k.val + 1) t = z ∧
      Y 0 t ≥ 0 ∧ Y 1 t ≥ 0 ∧ max (Y 0 t) (Y 1 t) = Real.sqrt h * max w z ∧
      P t = max (delta k) 0 * min z w ∧ N t = max (-delta k) 0 * min z w := by
    dsimp only
    let z := t - (k.val : ℝ) * h
    let w := ((k.val : ℝ) + 1) * h - t
    have hz : 0 ≤ z := sub_nonneg.mpr hl
    have hw : 0 ≤ w := sub_nonneg.mpr hu
    have hzw : z + w = h := by dsimp [z,w]; ring
    have hzero (j : ℕ) (hj : j ≠ k.val) (hj' : j ≠ k.val + 1) : B j t = 0 := by
      unfold B
      apply max_eq_right
      suffices h ≤ |t - (j : ℝ) * h| by linarith
      by_cases hjk : j < k.val
      · have hjr : (j : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hjk
        exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right hjr hh.le]) (le_abs_self _)
      · have hjr : (k.val : ℝ) + 2 ≤ j := by exact_mod_cast (show k.val + 2 ≤ j by omega)
        exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right hjr hh.le]) (neg_le_abs _)
    have hleft : B k.val t = w := by
      unfold B
      rw [abs_of_nonneg hz]
      change max (h - z) 0 = w
      rw [show h - z = w by linarith, max_eq_left hw]
    have hright : B (k.val + 1) t = z := by
      unfold B
      push_cast
      rw [abs_of_nonpos (sub_nonpos.mpr hu)]
      rw [show -(t - ((k.val : ℝ) + 1) * h) = w by dsimp [w]; ring,
        show h - w = z by linarith, max_eq_left hz]
    have hY (g : Fin 2) : Y g t = Real.sqrt h * (if k.val % 2 = g.val then w else z) := by
      have hcast (j : ℕ) : max (Real.sqrt h * (h - |t - (j : ℝ) * h|)) 0 = Real.sqrt h * B j t := by
        unfold B
        by_cases hb : 0 ≤ h - |t - (j : ℝ) * h|
        · rw [max_eq_left hb, max_eq_left (mul_nonneg (Real.sqrt_nonneg _) hb)]
        · rw [max_eq_right (le_of_not_ge hb), mul_zero,
            max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (le_of_not_ge hb))]
      unfold Y
      by_cases hg : k.val % 2 = g.val
      · rw [if_pos hg, Finset.sum_eq_single k.val, hcast, hleft]
        · intro j hj hjk
          have hjp := (Finset.mem_filter.mp hj).2
          rw [hcast, hzero j hjk (by omega), mul_zero]
        · intro hk
          exact (hk (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := k.isLt; omega), hg⟩)).elim
      · have hg' : (k.val + 1) % 2 = g.val := by have := g.isLt; omega
        rw [if_neg hg, Finset.sum_eq_single (k.val + 1), hcast, hright]
        · intro j hj hjk
          have hjp := (Finset.mem_filter.mp hj).2
          rw [hcast, hzero j (by omega) hjk, mul_zero]
        · intro hk
          exact (hk (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := k.isLt; omega), hg'⟩)).elim
    have hYpos (g : Fin 2) : 0 ≤ Y g t := by
      rw [hY]
      exact mul_nonneg (Real.sqrt_nonneg _) (by split <;> assumption)
    have hYmax : max (Y 0 t) (Y 1 t) = Real.sqrt h * max w z := by
      rw [hY, hY]
      have h0 : (0 : Fin 2).val = 0 := rfl
      have h1 : (1 : Fin 2).val = 1 := rfl
      rw [h0, h1]
      by_cases hk : k.val % 2 = 0
      · rw [if_pos hk, if_neg (by omega : k.val % 2 ≠ 1)]
        rcases le_total w z with hc | hc
        · rw [max_eq_right hc, max_eq_right (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _))]
        · rw [max_eq_left hc, max_eq_left (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _))]
      · rw [if_neg hk, if_pos (by omega : k.val % 2 = 1), max_comm (Real.sqrt h * z)]
        rcases le_total w z with hc | hc
        · rw [max_eq_right hc, max_eq_right (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _))]
        · rw [max_eq_left hc, max_eq_left (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _))]
    have hV : V k t = min z w := by
      change max (h / 2 - |t - ((k.val : ℝ) + 1 / 2) * h|) 0 = min z w
      by_cases hc : z ≤ w
      · rw [min_eq_left hc, abs_of_nonpos (by dsimp [z,w] at hc; linarith),
            show h / 2 - -(t - ((k.val : ℝ) + 1 / 2) * h) = z by dsimp [z]; ring,
            max_eq_left hz]
      · rw [min_eq_right (le_of_not_ge hc), abs_of_nonneg (by dsimp [z,w] at hc; linarith),
            show h / 2 - (t - ((k.val : ℝ) + 1 / 2) * h) = w by dsimp [w]; ring,
            max_eq_left hw]
    have hVzero (i : Fin K) (hi : i ≠ k) : V i t = 0 := by
      change max (h / 2 - |t - ((i.val : ℝ) + 1 / 2) * h|) 0 = 0
      apply max_eq_right
      suffices h / 2 ≤ |t - ((i.val : ℝ) + 1 / 2) * h| by linarith
      have hi' : i.val ≠ k.val := by intro he; exact hi (Fin.ext he)
      by_cases hik : i.val < k.val
      · have hr : (i.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hik
        exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right hr hh.le]) (le_abs_self _)
      · have hr : (k.val : ℝ) + 1 ≤ (i.val : ℝ) := by
          exact_mod_cast (show k.val + 1 ≤ i.val by omega)
        exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right hr hh.le]) (neg_le_abs _)
    have hsum (a : Fin K → ℝ) : ∑ i : Fin K, a i * V i t = a k * min z w := by
      rw [Finset.sum_eq_single k, hV]
      · intro i _ hi
        rw [hVzero i hi, mul_zero]
      · simp
    exact ⟨hzero, hleft, hright, hYpos 0, hYpos 1, hYmax, hsum _, hsum _⟩
  let A := h * Real.sqrt h / 2
  have hsqrt : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hA : 0 < A := by dsimp [A]; positivity
  have h2A : 2 * A ≤ h := by
    have hs2 := Real.sq_sqrt hh.le
    have hs1 : Real.sqrt h ≤ 1 := by nlinarith
    dsimp [A]
    nlinarith [mul_le_mul_of_nonneg_left hs1 hh.le]
  have hdata (x : UnitCube 1) :
      let t := (x 0 : ℝ)
      taylorCorrection hK 1 f x = (P t - N t) * R t ∧
      Y 0 t ≥ 0 ∧ Y 1 t ≥ 0 ∧
      P t ∈ Set.Icc 0 A ∧ N t ∈ Set.Icc 0 A ∧ R t ∈ Set.Icc 0 1 := by
    let t := (x 0 : ℝ)
    obtain ⟨k, hl, hu⟩ := hcell t (x 0).property
    let z := t - (k.val : ℝ) * h
    let w := ((k.val : ℝ) + 1) * h - t
    have hz : 0 ≤ z := sub_nonneg.mpr hl
    have hw : 0 ≤ w := sub_nonneg.mpr hu
    have hzw : z + w = h := by dsimp [z,w]; ring
    obtain ⟨hzero, hleft, hright, hY0, hY1, hYm, hP, hN⟩ := hgeom t k hl hu
    have hR : R t = max w z / h := by
      unfold R
      rw [hYm]
      change Real.sqrt h * max w z / (h * Real.sqrt h) = _
      field_simp [hsqrt.ne', hh.ne']
    have hmin : min z w ≤ h / 2 := by rcases le_total z w with hc | hc <;> simp [min_eq_left, min_eq_right, hc] <;> linarith
    have hBnd (b : ℝ) (hb : b ≤ Real.sqrt h) : max b 0 * min z w ∈ Set.Icc (0 : ℝ) A := by
      refine ⟨mul_nonneg (le_max_right _ _) (le_min hz hw), ?_⟩
      have hm : max b 0 ≤ Real.sqrt h := max_le hb hsqrt.le
      calc
        max b 0 * min z w ≤ Real.sqrt h * (h / 2) :=
          mul_le_mul hm hmin (le_min hz hw) hsqrt.le
        _ = A := by dsimp [A]; ring
    refine ⟨?_, hY0, hY1, ?_, ?_, ?_⟩
    · let one : Fin 1 → Fin 2 := fun _ => 1
      have hsingle : (Finset.univ : Finset (Fin 1 → Fin 2)).filter
          (fun a => (∑ j : Fin 1, (a j).val) = 1) = {one} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_one, Finset.mem_singleton]
        constructor
        · intro ha
          funext j
          rw [Fin.eq_zero j]
          exact Fin.ext ha
        · rintro rfl
          rfl
      have htaylor : taylorCorrection hK 1 f x =
          ∑ j : Fin (K + 1), ((K : ℝ) * B j.val t) * dval j * (t - (j.val : ℝ) * h) := by
        rw [taylorCorrection, hsingle, Finset.sum_singleton]
        unfold taylorMultiTerm
        apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (K + 1)))
        intro tau
        have htau : tau = (fun _ => tau 0) := by funext j; rw [Fin.eq_zero j]
        have he : Equiv.funUnique (Fin 1) (Fin (K + 1)) tau = tau 0 := rfl
        rw [he]
        conv_lhs => rw [htau]
        have hone (i : Fin 1) : (one i).val = 1 := rfl
        simp only [hone, Fin.prod_univ_one, pow_one]
        norm_num [Nat.factorial]
        change gridWeight (fun _ => tau 0) x * dval (tau 0) * (t - (vertex (tau 0) 0 : ℝ)) = _
        rw [hv]
        suffices hwt : gridWeight (fun _ => tau 0) x = (K : ℝ) * B (tau 0).val t by rw [hwt]
        unfold gridWeight
        rw [Fin.prod_univ_one]
        change max (1 - |(K : ℝ) * t - ((tau 0).val : ℝ)|) 0 = _
        unfold B
        rw [mul_max_of_nonneg _ _ hKr.le, mul_zero]
        have hm : (K : ℝ) * (t - ((tau 0).val : ℝ) * h) = (K : ℝ) * t - ((tau 0).val : ℝ) := by
          calc
            _ = (K : ℝ) * t - ((K : ℝ) * h) * ((tau 0).val : ℝ) := by ring
            _ = _ := by rw [hKh, one_mul]
        rw [mul_sub, hKh, ← abs_of_pos hKr, ← abs_mul, hm, abs_of_pos hKr]
      let term (j : Fin (K + 1)) := ((K : ℝ) * B j.val t) * dval j * (t - (j.val : ℝ) * h)
      have hne : k.castSucc ≠ k.succ := by
        intro he
        have hb := congrArg Fin.val he
        simp only [Fin.val_castSucc, Fin.val_succ] at hb
        omega
      have hsum : (∑ j, term j) = term k.castSucc + term k.succ := by
        rw [← Finset.sum_subset (s₁ := {k.castSucc, k.succ}) (Finset.subset_univ _)]
        · exact Finset.sum_pair hne
        · intro j _ hj
          have hjl : j.val ≠ k.val := by
            intro he
            exact hj (by have hje : j = k.castSucc := Fin.ext he; simp [hje])
          have hjr : j.val ≠ k.val + 1 := by
            intro he
            exact hj (by have hje : j = k.succ := Fin.ext he; simp [hje])
          simp [term, hzero _ hjl hjr]
      rw [htaylor]
      change (∑ j, term j) = _
      rw [hsum, hP, hN, hR]
      change (K : ℝ) * B k.val t * dval k.castSucc * z +
          (K : ℝ) * B (k.val + 1) t * dval k.succ *
            (t - ((k.val + 1 : ℕ) : ℝ) * h) = _
      push_cast
      have hnw : t - ((k.val : ℝ) + 1) * h = -w := by dsimp [w]; ring
      rw [hleft, hright, hnw]
      have hsign : max (delta k) 0 - max (-delta k) 0 = delta k := by
        rcases le_total 0 (delta k) with hc | hc
        · rw [max_eq_left hc, max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right hc, max_eq_left (by linarith), zero_sub, neg_neg]
      have hmm : min z w * max w z = z * w := by
        rcases le_total z w with hc | hc
        · rw [min_eq_left hc, max_eq_left hc]
        · rw [min_eq_right hc, max_eq_right hc, mul_comm]
      rw [← sub_mul, hsign]
      calc
        _ = (K : ℝ) * delta k * (z * w) := by dsimp [delta]; ring
        _ = delta k * min z w * (max w z / h) := by
          rw [div_eq_mul_inv]
          have hi : h⁻¹ = (K : ℝ) := by change ((K : ℝ)⁻¹)⁻¹ = _; simp
          rw [hi, mul_assoc (delta k) (min z w), ← mul_assoc (min z w), hmm]
          ring
    · rw [hP]
      exact hBnd _ ((le_abs_self _).trans (hdelta k))
    · rw [hN]
      exact hBnd _ ((neg_le_abs _).trans (hdelta k))
    · rw [hR]
      exact ⟨div_nonneg (le_max_of_le_left hw) hh.le, (div_le_one hh).2 (max_le (by linarith) (by linarith))⟩
  have layerNonneg {d e l : ℕ} (Q : VectorReLUNet d e l) (k : Fin (l + 1)) : 0 ≤ Q.layerSSNP k := by
    apply Real.sSup_nonneg
    rintro _ ⟨I, J', _, _, rfl⟩
    unfold VectorReLUNet.submatrixNorm
    split <;> positivity
  have netNonneg {d e l : ℕ} (Q : VectorReLUNet d e l) : 0 ≤ Q.ssnp :=
    Finset.prod_nonneg (fun k _ => layerNonneg Q k)
  have affineNet (d e : ℕ) (hd : 0 < d) (he : 0 < e) (W : Matrix (Fin e) (Fin d) ℝ)
      (c : ℝ) (hc : 0 ≤ c)
      (hn : ∀ x : Fin d → ℝ, ∑ i : Fin e, (∑ j : Fin d, W i j * x j)^2 ≤ c^2 * ∑ j, (x j)^2) :
      ∃ Q : VectorReLUNet d e 0, Q.width ≤ max d e ∧ Q.ssnp ≤ c ∧
        ∀ (x : Fin d → ℝ) (i : Fin e), Q.eval x i = ∑ j : Fin d, W i j * x j := by
    let Q : VectorReLUNet d e 0 := {
      p := fun k => if k = 0 then d else e
      inputWidth := rfl
      outputWidth := rfl
      positiveWidth := by intro k; split <;> assumption
      weight := fun k => Fin.cases (motive := fun a =>
        Matrix (Fin (if a.val + 1 = 0 then d else e)) (Fin (if a.val = 0 then d else e)) ℝ)
        W (fun j => Fin.elim0 j) k
      bias := fun _ _ => 0 }
    have hw0 : Q.weight 0 = W := by rfl
    refine ⟨Q, ?_, ?_, ?_⟩
    · apply Finset.sup_le
      intro k _
      change (if k.val = 0 then d else e) ≤ max d e
      split
      · exact le_max_left _ _
      · exact le_max_right _ _
    · rw [VectorReLUNet.ssnp, Fin.prod_univ_one]
      unfold VectorReLUNet.layerSSNP
      apply csSup_le
      · refine ⟨Q.submatrixNorm 0 Finset.univ Finset.univ, Finset.univ, Finset.univ, ?_, ?_, rfl⟩ <;>
          simp [VectorReLUNet.admissible]
      · rintro _ ⟨I, J', hI, hJ', rfl⟩
        simp [VectorReLUNet.admissible] at hI hJ'
        subst I
        subst J'
        unfold VectorReLUNet.submatrixNorm
        split
        · exact hc
        · rw [hw0]
          apply ContinuousLinearMap.opNorm_le_bound _ hc
          intro v
          let ie : Fin e ≃ {i : Fin e // i ∈ (Finset.univ : Finset (Fin e))} :=
            ⟨fun i => ⟨i, Finset.mem_univ i⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
          let je : Fin d ≃ {j : Fin d // j ∈ (Finset.univ : Finset (Fin d))} :=
            ⟨fun j => ⟨j, Finset.mem_univ j⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
          let x (j : Fin d) := v.ofLp (je j)
          have hv2 : ‖v‖ ^ 2 = ∑ j : Fin d, (x j)^2 := by
            rw [EuclideanSpace.norm_sq_eq]
            apply Fintype.sum_equiv je.symm
            intro j
            simp [Real.norm_eq_abs, sq_abs, x]
          have ht2 : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
              (W.submatrix (fun i : {i : Fin e // i ∈ (Finset.univ : Finset (Fin e))} => i.val)
                (fun j : {j : Fin d // j ∈ (Finset.univ : Finset (Fin d))} => j.val))) v‖ ^ 2 =
              ∑ i : Fin e, (∑ j : Fin d, W i j * x j)^2 := by
            rw [EuclideanSpace.norm_sq_eq]
            apply Fintype.sum_equiv ie.symm
            intro i
            change ‖(Matrix.toEuclideanLin _) v |>.ofLp i‖^2 = _
            rw [Matrix.toEuclideanLin_apply]
            simp only [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
            congr 1
            apply Fintype.sum_equiv je.symm
            intro j
            change W i.val j.val * v.ofLp j = W (ie.symm i) (je.symm j) * x (je.symm j)
            simp [x, ie, je]
          have hsq := hn x
          rw [← ht2, ← hv2, ← mul_pow] at hsq
          have aux (a b : ℝ) (hb : 0 ≤ b) (hsq' : a ^ 2 ≤ b ^ 2) : a ≤ b := by
            by_contra! hh'
            have hp : 0 < a + b := by linarith
            nlinarith [mul_pos (sub_pos.mpr hh') hp]
          exact aux _ _ (mul_nonneg hc (norm_nonneg v)) hsq
    · intro x i
      change (∑ j : Fin d, Q.weight 0 i j * x j) + 0 = _
      rw [hw0, add_zero]
  let U : VectorReLUNet 2 1 (M + 8) := {
    p := mulNet.p
    inputWidth := mulNet.inputWidth
    outputWidth := mulNet.outputWidth
    positiveWidth := mulNet.positiveWidth
    weight := mulNet.weight
    bias := mulNet.bias }
  have Uhidden (x : Fin 2 → ℝ) (k : ℕ) (hk : k ≤ M + 8) :
      U.hiddenEval x k hk = mulNet.hiddenEval x k hk := by
    induction k with
    | zero => rfl
    | succ k ih =>
      funext i
      simp only [VectorReLUNet.hiddenEval, ReLUNet.hiddenEval, ih (by omega)]
      rfl
  have Ueval (x : Fin 2 → ℝ) : U.eval x 0 = mulNet.eval x := by
    unfold VectorReLUNet.eval ReLUNet.eval
    rw [Uhidden]
    rfl
  have Unorm : U.ssnp = mulNet.ssnp := by
    unfold VectorReLUNet.ssnp ReLUNet.ssnp
    apply Finset.prod_congr rfl
    intro k _
    unfold VectorReLUNet.layerSSNP ReLUNet.layerSSNP
    congr 1
    ext a
    have had (n : ℕ) (I : Finset (Fin (mulNet.p n))) :
        U.admissible n I ↔ mulNet.admissible n I := by
      cases n with
      | zero => rfl
      | succ n =>
        simp only [VectorReLUNet.admissible, ReLUNet.admissible]
        split <;> rfl
    simp only [Set.mem_setOf_eq, had]
    rfl
  have Uwidth : U.width ≤ 20 := by
    apply Finset.sup_le
    intro k _
    exact hMulWidth k
  let ones : Fin 2 → ℕ := fun _ => 1
  let twos : Fin 2 → ℕ := fun _ => 2
  have htDim : (∑ j, twos j) = 4 := by simp [twos, Fin.sum_univ_two]
  have hoDim : (∑ j, ones j) = 2 := by simp [ones, Fin.sum_univ_two]
  obtain ⟨D, hDe, hDw, hDn⟩ := split_network_calculus_91b1ecb8.2.1 1 (M + 8) twos ones (fun _ => U)
  have hDnorm : D.ssnp ≤ 6 * Real.sqrt (2 * Real.exp 1) := by
    calc
      D.ssnp ≤ U.ssnp := by
        apply Finset.prod_le_prod (fun k _ => layerNonneg D k)
        intro k _
        exact (hDn k).trans ((Finset.sup'_le_iff _ _).2 (fun _ _ => le_rfl))
      _ ≤ _ := Unorm.trans_le hMulSSNP
  have hDwidth : D.width ≤ 40 := by
    exact hDw.trans (by rw [Fin.sum_univ_two]; omega)
  let reindex {d e d' e' l : ℕ} (hd : d = d') (he : e = e') (T : VectorReLUNet d e l) :
      VectorReLUNet d' e' l := hd ▸ he ▸ T
  let D' : VectorReLUNet 4 2 (M + 8) := reindex htDim hoDim D
  have hD' (x : Fin 4 → ℝ) (j : Fin 2) :
      D'.eval x (Fin.cast hoDim (finSigmaFinEquiv (n := ones) ⟨j, 0⟩)) =
        mulNet.eval (fun a : Fin 2 => x (Fin.cast htDim (finSigmaFinEquiv (n := twos) ⟨j, a⟩))) := by
    rw [← Ueval]
    have transport {d e d' e' l : ℕ} (hd : d = d') (he : e = e') (T : VectorReLUNet d e l)
        (x' : Fin d' → ℝ) (i : Fin e) :
        (reindex hd he T).eval x' (Fin.cast he i) =
          T.eval (fun a => x' (Fin.cast hd a)) i := by subst d'; subst e'; rfl
    exact (transport htDim hoDim D x (finSigmaFinEquiv (n := ones) ⟨j, 0⟩)).trans (hDe _ j 0)
  have hD'w : D'.width ≤ 40 := by
    have transport {d e d' e' l : ℕ} (hd : d = d') (he : e = e') (T : VectorReLUNet d e l) :
        (reindex hd he T).width = T.width := by subst d'; subst e'; rfl
    exact (transport htDim hoDim D).trans_le hDwidth
  have hD'n : D'.ssnp ≤ 6 * Real.sqrt (2 * Real.exp 1) := by
    have transport {d e d' e' l : ℕ} (hd : d = d') (he : e = e') (T : VectorReLUNet d e l) :
        (reindex hd he T).ssnp = T.ssnp := by subst d'; subst e'; rfl
    exact (transport htDim hoDim D).trans_le hDnorm
  have idxO (j : Fin 2) : Fin.cast hoDim (finSigmaFinEquiv (n := ones) ⟨j, 0⟩) = j := by
    fin_cases j <;> apply Fin.ext <;> change (finSigmaFinEquiv (n := ones) _).val = _ <;>
      rw [finSigmaFinEquiv_apply] <;> decide
  have idxI0 : ∀ a : Fin 2, Fin.cast htDim (finSigmaFinEquiv (n := twos) ⟨0, a⟩) = a.castLE (by decide) := by
    intro a
    fin_cases a <;> apply Fin.ext <;> change (finSigmaFinEquiv (n := twos) _).val = _ <;>
      rw [finSigmaFinEquiv_apply] <;> decide
  have idxI1 (a : Fin 2) : Fin.cast htDim (finSigmaFinEquiv (n := twos) ⟨1, a⟩) = ⟨2 + a.val, by have := a.isLt; omega⟩ := by
    apply Fin.ext
    change (finSigmaFinEquiv (n := twos) ⟨1, a⟩).val = 2 + a.val
    rw [finSigmaFinEquiv_apply]
    rfl
  obtain ⟨G, hGw, hGn, hGe⟩ := split_tent_gates_242a906e.1 2 1 (Or.inl rfl)
  have hGnorm : G.ssnp ≤ 1 := by
    unfold VectorReLUNet.ssnp
    rw [Fin.prod_univ_succ, Fin.prod_univ_one]
    exact mul_le_one₀ (hGn 0) (layerNonneg G _) (hGn 1)
  have hg (x : UnitCube 1) : let t := (x 0 : ℝ)
      G.eval (S.eval (fun j => (x j : ℝ))) = ![max (Y 0 t) (Y 1 t), P t, N t] := by
    let t := (x 0 : ℝ)
    have hx : (fun j => (x j : ℝ)) = fun _ => t := by funext j; rw [Fin.eq_zero j]
    rw [hx, hS t (x 0).property]
    obtain ⟨_, _, _, hp, hn, _⟩ := hdata x
    have hv' (j : Fin 2) : 0 ≤ (![P t, N t] : Fin 2 → ℝ) j := by
      fin_cases j
      · exact hp.1
      · exact hn.1
    have he := hGe (Y 0 t) (Y 1 t) ![P t, N t] hv'
    have hm (u v : ℝ) : (u + v + 1 * |u - v|) / 2 = max u v := by
      rcases le_total u v with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h]; ring
    rw [hm] at he
    exact he
  let c := A⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr hA.le
  let W : Matrix (Fin 4) (Fin 3) ℝ := ![![0,c,0], ![c/2,0,0], ![0,0,c], ![c/2,0,0]]
  have wEval (x : Fin 3 → ℝ) : (fun i : Fin 4 => ∑ j : Fin 3, W i j * x j) =
      ![c * x 1, c / 2 * x 0, c * x 2, c / 2 * x 0] := by
    funext i
    fin_cases i <;> simp [W, Fin.sum_univ_three, Matrix.cons_val_succ]
  obtain ⟨F, hFw, hFn, hFe⟩ := affineNet 3 4 (by decide) (by decide) W c hc (by
    intro x
    change (∑ i : Fin 4, ((fun i : Fin 4 => ∑ j : Fin 3, W i j * x j) i)^2) ≤ _
    rw [wEval, Fin.sum_univ_four, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    change (c * x 1)^2 + (c / 2 * x 0)^2 + (c * x 2)^2 + (c / 2 * x 0)^2 ≤ _
    nlinarith [sq_nonneg (c * x 0)])
  have hfEval (x : UnitCube 1) : let t := (x 0 : ℝ)
      F.eval (G.eval (S.eval (fun j => (x j : ℝ)))) = ![P t / A, R t, N t / A, R t] := by
    let t := (x 0 : ℝ)
    rw [hg x]
    have hw : F.eval ![max (Y 0 t) (Y 1 t), P t, N t] =
      (fun i => ∑ j : Fin 3, W i j * (![max (Y 0 t) (Y 1 t), P t, N t] : Fin 3 → ℝ) j) := funext (hFe _)
    rw [hw, wEval]
    have hr : c / 2 * max (Y 0 t) (Y 1 t) = R t := by
      unfold R c
      have ha : h * Real.sqrt h = 2 * A := by dsimp [A]; ring
      rw [ha]
      field_simp [hA.ne']
    change ![c * P t, c / 2 * max (Y 0 t) (Y 1 t), c * N t, c / 2 * max (Y 0 t) (Y 1 t)] = _
    rw [hr]
    have hd (u : ℝ) : c * u = u / A := by unfold c; rw [div_eq_mul_inv, mul_comm]
    rw [hd (P t), hd (N t)]
  let W' : Matrix (Fin 1) (Fin 2) ℝ := ![![A, -A]]
  have wEval' (x : Fin 2 → ℝ) (i : Fin 1) : ∑ j : Fin 2, W' i j * x j = A * (x 0 - x 1) := by
    rw [Fin.eq_zero i, Fin.sum_univ_two]
    change A * x 0 + -A * x 1 = _
    ring
  obtain ⟨E, hEw, hEn, hEe⟩ := affineNet 2 1 (by decide) (by decide) W' (Real.sqrt 2 * A) (by positivity) (by
    intro x
    rw [Fin.sum_univ_one, wEval', Fin.sum_univ_two, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg (A * (x 0 + x 1))])
  let L := (((2 * (K + 1) + 1) + 0) + (M + 8)) + 0
  obtain ⟨SG, hSGe, hSGw, hSGn⟩ := split_network_calculus_91b1ecb8.1 1 4 3 _ _ S G
  obtain ⟨SGF, hSGFe, hSGFw, hSGFn⟩ := split_network_calculus_91b1ecb8.1 1 3 4 _ _ SG F
  obtain ⟨T, hTe, hTw, hTn⟩ := split_network_calculus_91b1ecb8.1 1 4 2 _ _ SGF D'
  obtain ⟨Q, hQe, hQw, hQn⟩ := split_network_calculus_91b1ecb8.1 1 2 1 _ _ T E
  let Phi : ReLUNet 1 L := {
    p := Q.p
    inputWidth := Q.inputWidth
    outputWidth := Q.outputWidth
    positiveWidth := Q.positiveWidth
    weight := Q.weight
    bias := Q.bias }
  have phidden (x : Fin 1 → ℝ) (k : ℕ) (hk : k ≤ L) :
      Phi.hiddenEval x k hk = Q.hiddenEval x k hk := by
    induction k with
    | zero => rfl
    | succ k ih =>
      funext i
      simp only [VectorReLUNet.hiddenEval, ReLUNet.hiddenEval, ih (by omega)]
      rfl
  have peval (x : Fin 1 → ℝ) : Phi.eval x = Q.eval x 0 := by
    unfold ReLUNet.eval VectorReLUNet.eval
    rw [phidden]
    rfl
  have psnorm : Phi.ssnp = Q.ssnp := by
    unfold VectorReLUNet.ssnp ReLUNet.ssnp
    apply Finset.prod_congr rfl
    intro k _
    unfold VectorReLUNet.layerSSNP ReLUNet.layerSSNP
    congr 1
    ext a
    have had (n : ℕ) (I : Finset (Fin (Q.p n))) :
        Phi.admissible n I ↔ Q.admissible n I := by
      cases n with
      | zero => rfl
      | succ n =>
        simp only [VectorReLUNet.admissible, ReLUNet.admissible]
        split <;> rfl
    simp only [Set.mem_setOf_eq, had]
    rfl
  refine ⟨L, Phi, by dsimp [L]; omega, by dsimp [L]; omega, ?_, ?_, ?_⟩
  · intro k
    have hw : Q.width ≤ 40 := by
      apply hQw.trans
      apply max_le
      · apply hTw.trans
        apply max_le _ hD'w
        apply hSGFw.trans
        apply max_le _ (hFw.trans (by decide))
        exact hSGw.trans (max_le (hSw.trans (by decide)) (hGw.trans (by decide)))
      · exact hEw.trans (by decide)
    exact (Finset.le_sup (f := fun k : Fin (L + 2) => Q.p k.val) (Finset.mem_univ k)).trans hw
  · rw [psnorm]
    have hSGn' : SG.ssnp ≤ 2 * Real.exp (3 / 4) :=
      hSGn.trans (mul_le_of_le_one_left (netNonneg S) hGnorm |>.trans hSn)
    have hSGFn' : SGF.ssnp ≤ c * (2 * Real.exp (3 / 4)) :=
      hSGFn.trans (mul_le_mul hFn hSGn' (netNonneg SG) hc)
    have hTn' : T.ssnp ≤ (6 * Real.sqrt (2 * Real.exp 1)) * (c * (2 * Real.exp (3 / 4))) :=
      hTn.trans (mul_le_mul hD'n hSGFn' (netNonneg SGF) (by positivity))
    calc
      Q.ssnp ≤ (Real.sqrt 2 * A) * ((6 * Real.sqrt (2 * Real.exp 1)) * (c * (2 * Real.exp (3 / 4)))) :=
        hQn.trans (mul_le_mul hEn hTn' (netNonneg T) (by positivity))
      _ = 24 * Real.exp ((5 : ℝ) / 4) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow (Real.exp 1), Real.exp_one_rpow,
          show (5 : ℝ) / 4 = 1 / 2 + 3 / 4 by norm_num, Real.exp_add]
        have ha : A * c = 1 := mul_inv_cancel₀ hA.ne'
        have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        calc
          _ = 12 * (A * c) * (Real.sqrt 2 * Real.sqrt 2) * (Real.exp (1/2) * Real.exp (3/4)) := by ring
          _ = _ := by rw [ha, hs2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (by norm_num)
  · intro x
    let t := (x 0 : ℝ)
    obtain ⟨htay, _, _, hp, hn, hr⟩ := hdata x
    rw [peval, hQe, Function.comp_apply, hEe, wEval', hTe, Function.comp_apply,
      hSGFe, Function.comp_apply, hSGe, Function.comp_apply, hfEval x, htay]
    have hd0 : D'.eval ![P t / A, R t, N t / A, R t] 0 = mulNet.eval ![P t / A, R t] := by
      have hh' := hD' (![P t / A, R t, N t / A, R t]) 0
      rw [idxO] at hh'
      have heq : (fun a : Fin 2 => (![P t / A, R t, N t / A, R t] : Fin 4 → ℝ)
          (Fin.cast htDim (finSigmaFinEquiv (n := twos) ⟨0, a⟩))) = ![P t / A, R t] := by
        funext a
        rw [idxI0 a]
        fin_cases a <;> rfl
      exact hh'.trans (congrArg mulNet.eval heq)
    have hd1 : D'.eval ![P t / A, R t, N t / A, R t] 1 = mulNet.eval ![N t / A, R t] := by
      have hh' := hD' (![P t / A, R t, N t / A, R t]) 1
      rw [idxO] at hh'
      have heq : (fun a : Fin 2 => (![P t / A, R t, N t / A, R t] : Fin 4 → ℝ)
          (Fin.cast htDim (finSigmaFinEquiv (n := twos) ⟨1, a⟩))) = ![N t / A, R t] := by
        funext a
        rw [idxI1 a]
        fin_cases a <;> rfl
      exact hh'.trans (congrArg mulNet.eval heq)
    rw [hd0, hd1]
    have err (u : ℝ) (hu : u ∈ Set.Icc 0 A) :
        |mulNet.eval ![u / A, R t] - (u / A) * R t| ≤ Real.rpow 2 (-(2 * (M : ℝ))) := by
      let z : UnitCube 2 := ![⟨u / A, div_nonneg hu.1 hA.le, (div_le_one hA).2 hu.2⟩, ⟨R t, hr⟩]
      have heq : (fun j => (z j : ℝ)) = ![u / A, R t] := by funext j; fin_cases j <;> rfl
      have he := hMulError z
      change |mulNet.eval (fun j => (z j : ℝ)) - (∏ j : Fin 2, (fun i => (z i : ℝ)) j)| ≤ _ at he
      rw [heq, Fin.prod_univ_two] at he
      exact he
    have hh' : (P t - N t) * R t = A * ((P t / A) * R t - (N t / A) * R t) := by
      field_simp [hA.ne']
      <;> ring
    rw [hh', ← mul_sub, abs_mul, abs_of_pos hA]
    have hrw (p n p' n' : ℝ) : p - n - (p' - n') = (p - p') - (n - n') := by ring
    rw [hrw]
    let eps := Real.rpow 2 (-(2 * (M : ℝ)))
    calc
      _ ≤ A * (eps + eps) := mul_le_mul_of_nonneg_left
        ((abs_sub_le _ 0 _).trans (by simpa only [sub_zero, zero_sub, abs_neg] using add_le_add (err _ hp) (err _ hn))) hA.le
      _ = (2 * A) * eps := by ring
      _ ≤ h * eps := mul_le_mul_of_nonneg_right h2A (Real.rpow_nonneg (by norm_num) _)
  /- @proof-region region.target-node.session.8d66d25fb57ae883 end -/

end

end Statlib.Imported
