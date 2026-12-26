import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base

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
theorem dyadic_active_scalar_transform_e50a22ad : ∀ (J : ℕ) (u : Set.Icc (0 : ℝ) 1) (a : ℕ) (ha : 1 ≤ a)
    (F : Set.Icc (0 : ℝ) 1 → ℝ),
    let K : ℕ := 2 ^ J
    let h : ℝ := TaylorDyadic.mesh J
    let P : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one
    let H0 : ℝ := TaylorDyadic.nodalHat J 0 u.val
    let H1 : ℝ := TaylorDyadic.nodalHat J 1 u.val
    let B (e : Fin 2) : ℝ :=
      max H0 H1 * (H1 ^ (a - 1) + (-1 : ℝ) ^ (a + e.val) * H0 ^ (a - 1)) / 2
    let E : Finset (Fin 2) := Finset.univ.filter (fun e : Fin 2 => a = 1 → e = 1)
    (∑ v : Fin (K + 1),
      max (1 - |u.val - (v.val : ℝ) * h| / h) 0 *
        (u.val - (v.val : ℝ) * h) ^ a * F (P ((v.val : ℝ) * h))) =
      ∑ e ∈ E, ∑ k : Fin K, ∑ nu : Fin 2,
        h ^ (a - 1) * B e * TaylorDyadic.tent h k.val u.val *
          (-1 : ℝ) ^ ((a + e.val) * k.val) * (-1 : ℝ) ^ (e.val * nu.val) *
          F (P (((k.val : ℝ) + (nu.val : ℝ)) * h)) := by
  /- @proof-region region.target-node.session.11b926cfe14b99f8 begin -/
  classical
  intro J u a ha F K h P H0 H1 B E
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hh : 0 < h := by dsimp [h, TaylorDyadic.mesh]; positivity
  have hKh : (K : ℝ) * h = 1 := by
    dsimp [K, h, TaylorDyadic.mesh]
    push_cast
    field_simp
  have hu0 : 0 ≤ (u : ℝ) := u.property.1
  have hu1 : (u : ℝ) ≤ 1 := u.property.2
  let x : ℝ := (u : ℝ) / h
  have hx0 : 0 ≤ x := div_nonneg hu0 hh.le
  have hxK : x ≤ (K : ℝ) := (div_le_iff₀ hh).2 (hKh.symm ▸ hu1)
  let k : ℕ := min ⌊x⌋₊ (K - 1)
  have hk : k < K := by
    have := min_le_right ⌊x⌋₊ (K - 1)
    dsimp [k]
    omega
  have hkx : (k : ℝ) ≤ x := by
    have hm : k ≤ ⌊x⌋₊ := min_le_left _ _
    exact le_trans (by exact_mod_cast hm) (Nat.floor_le hx0)
  have hxk : x ≤ (k : ℝ) + 1 := by
    by_cases hc : ⌊x⌋₊ ≤ K - 1
    · rw [show k = ⌊x⌋₊ from min_eq_left hc]
      exact (Nat.lt_floor_add_one x).le
    · rw [show k = K - 1 from min_eq_right (by omega)]
      have he : K - 1 + 1 = K := by omega
      exact hxK.trans (by exact_mod_cast he.ge)
  let t : ℝ := x - (k : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr hkx
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hu : (u : ℝ) = ((k : ℝ) + t) * h := by
    have hx : x * h = (u : ℝ) := (div_mul_cancel₀ _ hh.ne')
    dsimp [t]
    linarith only [hx, show ((k : ℝ) + (x - (k : ℝ))) * h = x * h by ring]
  let w (v : ℕ) : ℝ := max (1 - |(u : ℝ) - (v : ℝ) * h| / h) 0
  have hw (v : ℕ) : w v = max (1 - |(k : ℝ) + t - (v : ℝ)|) 0 := by
    dsimp [w]
    rw [show (u : ℝ) - (v : ℝ) * h = ((k : ℝ) + t - (v : ℝ)) * h by rw [hu]; ring,
      abs_mul, abs_of_pos hh, mul_div_cancel_right₀ _ hh.ne']
  have hwk : w k = 1 - t := by
    rw [hw, show (k : ℝ) + t - (k : ℝ) = t by ring, abs_of_nonneg ht0,
      max_eq_left (by linarith)]
  have hwk' : w (k + 1) = t := by
    rw [hw, show (k : ℝ) + t - ((k + 1 : ℕ) : ℝ) = t - 1 by push_cast; ring,
      abs_of_nonpos (by linarith), show 1 - -(t - 1) = t by ring, max_eq_left ht0]
  have hwz (v : ℕ) (hv : v ≠ k) (hv' : v ≠ k + 1) : w v = 0 := by
    rw [hw]
    apply max_eq_right
    rcases lt_or_gt_of_ne hv with hvlt | hvgt
    · have hn : (v : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hvlt
      have hab := le_abs_self ((k : ℝ) + t - (v : ℝ))
      linarith
    · have hn : (k : ℝ) + 2 ≤ (v : ℝ) := by exact_mod_cast (show k + 2 ≤ v by omega)
      have hab := neg_le_abs ((k : ℝ) + t - (v : ℝ))
      linarith
  have htent (b : ℕ) : TaylorDyadic.tent h b (u : ℝ) =
      max ((1 / 2 - |(k : ℝ) + t - ((b : ℝ) + 1 / 2)|) * h) 0 := by
    unfold TaylorDyadic.tent
    rw [show (u : ℝ) - ((b : ℝ) + 1 / 2) * h =
      ((k : ℝ) + t - ((b : ℝ) + 1 / 2)) * h by rw [hu]; ring,
      abs_mul, abs_of_pos hh]
    congr 1
    ring
  have htentz (b : ℕ) (hb : b ≠ k) : TaylorDyadic.tent h b (u : ℝ) = 0 := by
    rw [htent]
    apply max_eq_right (mul_nonpos_of_nonpos_of_nonneg ?_ hh.le)
    rcases lt_or_gt_of_ne hb with hbl | hbg
    · have hn : (b : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hbl
      have hab := le_abs_self ((k : ℝ) + t - ((b : ℝ) + 1 / 2))
      linarith
    · have hn : (k : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hbg
      have hab := neg_le_abs ((k : ℝ) + t - ((b : ℝ) + 1 / 2))
      linarith
  have hmod : H0 = (if k % 2 = 0 then 1 - t else t) ∧
      H1 = (if k % 2 = 0 then t else 1 - t) := by
    have hhat (b : Fin 2) : TaylorDyadic.nodalHat J b (u : ℝ) =
        (if k % 2 = b.val then 1 - t else 0) +
        (if (k + 1) % 2 = b.val then t else 0) := by
      change (∑ v ∈ (Finset.range (K + 1)).filter (fun j => j % 2 = b.val), w v) = _
      rw [Finset.sum_filter]
      have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (K + 1) := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset (f := fun v => if v % 2 = b.val then w v else 0) hsub]
      · rw [Finset.sum_pair (show k ≠ k + 1 by omega), hwk, hwk']
      · intro v _ hv
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [hwz v hv.1 hv.2]
    change TaylorDyadic.nodalHat J 0 (u : ℝ) = _ ∧ TaylorDyadic.nodalHat J 1 (u : ℝ) = _
    rw [hhat, hhat]
    by_cases he : k % 2 = 0
    · have ho : (k + 1) % 2 = 1 := by omega
      simp [he, ho]
    · have ho : (k + 1) % 2 = 0 := by omega
      have he' : k % 2 = 1 := by omega
      simp [he', ho]
  have hR : max H0 H1 * TaylorDyadic.tent h k (u : ℝ) = h * (t * (1 - t)) := by
    rw [hmod.1, hmod.2, htent]
    rw [show (k : ℝ) + t - ((k : ℝ) + 1 / 2) = t - 1 / 2 by ring]
    have hm : max (if k % 2 = 0 then 1 - t else t) (if k % 2 = 0 then t else 1 - t) =
        max (1 - t) t := by split <;> simp_all only [if_pos, if_neg, max_comm]
    rw [hm]
    by_cases ht : t ≤ 1 / 2
    · rw [max_eq_left (by linarith : t ≤ 1 - t), abs_of_nonpos (by linarith : t - 1 / 2 ≤ 0),
        show (1 : ℝ) / 2 - -(t - 1 / 2) = t by ring, max_eq_left (mul_nonneg ht0 hh.le)]
      ring
    · rw [max_eq_right (by linarith : 1 - t ≤ t), abs_of_nonneg (by linarith : 0 ≤ t - 1 / 2),
        show (1 : ℝ) / 2 - (t - 1 / 2) = 1 - t by ring,
        max_eq_left (mul_nonneg (by linarith) hh.le)]
      ring
  have hsign (e : Fin 2) :
      (-1 : ℝ) ^ ((a + e.val) * k) * (H1 ^ (a - 1) + (-1 : ℝ) ^ (a + e.val) * H0 ^ (a - 1)) =
        t ^ (a - 1) + (-1 : ℝ) ^ (a + e.val) * (1 - t) ^ (a - 1) := by
    let s : ℝ := (-1 : ℝ) ^ (a + e.val)
    have hs : s ^ 2 = 1 := by
      dsimp [s]
      rw [← pow_mul, Nat.mul_comm (a + e.val) 2, pow_mul, neg_one_sq, one_pow]
    have hsk : s ^ k = s ^ (k % 2) := by
      calc
        s ^ k = s ^ (k % 2 + 2 * (k / 2)) := congrArg (fun n : ℕ => s ^ n) (Nat.mod_add_div k 2).symm
        _ = s ^ (k % 2) := by rw [pow_add, pow_mul, hs, one_pow, mul_one]
    rw [pow_mul]
    change s ^ k * (H1 ^ (a - 1) + s * H0 ^ (a - 1)) = _
    rw [hsk, hmod.1, hmod.2]
    by_cases he : k % 2 = 0
    · simp [he, s]
    · have ho : k % 2 = 1 := by omega
      simp only [he, ho, pow_one, if_false, Nat.reduceEqDiff]
      change s * ((1 - t) ^ (a - 1) + s * t ^ (a - 1)) = t ^ (a - 1) + s * (1 - t) ^ (a - 1)
      calc
        _ = s * (1 - t) ^ (a - 1) + s ^ 2 * t ^ (a - 1) := by ring
        _ = _ := by rw [hs, one_mul, add_comm]
  let b : Fin K := ⟨k, hk⟩
  let v0 : Fin (K + 1) := ⟨k, by omega⟩
  let v1 : Fin (K + 1) := ⟨k + 1, by omega⟩
  let f (z : ℝ) := F (P (z * h))
  let L (v : Fin (K + 1)) := w v.val * ((u : ℝ) - (v.val : ℝ) * h) ^ a * f v.val
  let G (e : Fin 2) (j : Fin K) (ν : Fin 2) :=
    h ^ (a - 1) * B e * TaylorDyadic.tent h j.val (u : ℝ) *
      (-1 : ℝ) ^ ((a + e.val) * j.val) * (-1 : ℝ) ^ (e.val * ν.val) *
      f ((j.val : ℝ) + (ν.val : ℝ))
  change (∑ v, L v) = ∑ e ∈ E, ∑ j, ∑ ν, G e j ν
  have hL : (∑ v, L v) = (1 - t) * (t * h) ^ a * f k +
      t * ((t - 1) * h) ^ a * f ((k : ℝ) + 1) := by
    rw [← Finset.sum_subset (f := L) (Finset.subset_univ ({v0, v1} : Finset (Fin (K + 1))))]
    · have hv : v0 ≠ v1 := by
        intro he
        have he' : k = k + 1 := congrArg Fin.val he
        omega
      rw [Finset.sum_pair hv]
      change w k * ((u : ℝ) - (k : ℝ) * h) ^ a * f k +
        w (k + 1) * ((u : ℝ) - ((k + 1 : ℕ) : ℝ) * h) ^ a * f ((k + 1 : ℕ) : ℝ) = _
      rw [hwk, hwk', hu]
      push_cast
      rw [show ((k : ℝ) + t) * h - (k : ℝ) * h = t * h by ring,
        show ((k : ℝ) + t) * h - ((k : ℝ) + 1) * h = (t - 1) * h by ring]
    · intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      dsimp [L]
      rw [hwz v.val (fun he => hv.1 (Fin.ext he)) (fun he => hv.2 (Fin.ext he)), zero_mul, zero_mul]
  have hG (e : Fin 2) : (∑ j, ∑ ν, G e j ν) = ∑ ν, G e b ν := by
    apply Finset.sum_eq_single b
    · intro j _ hj
      have hj' : j.val ≠ k := fun he => hj (Fin.ext he)
      simp [G, htentz j.val hj']
    · simp
  have hE : (∑ e ∈ E, ∑ ν, G e b ν) = ∑ e, ∑ ν, G e b ν := by
    change (∑ e ∈ Finset.univ.filter (fun e : Fin 2 => a = 1 → e = 1), ∑ ν, G e b ν) = _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs with he
    · rfl
    · have ha1 : a = 1 := by by_contra hn; exact he (fun he' => (hn he').elim)
      have he0 : e = 0 := by
        apply Fin.ext
        have hv := e.isLt
        have hn : e.val ≠ 1 := fun hv' => he (fun _ => Fin.ext hv')
        change e.val = 0
        omega
      subst e
      have hB : B 0 = 0 := by simp [B, ha1]
      simp [G, hB]
  have hnorm (e ν : Fin 2) : G e b ν =
      (h ^ (a - 1) * (h * (t * (1 - t)))) *
        (t ^ (a - 1) + (-1 : ℝ) ^ (a + e.val) * (1 - t) ^ (a - 1)) / 2 *
        (-1 : ℝ) ^ (e.val * ν.val) * f ((k : ℝ) + (ν.val : ℝ)) := by
    change h ^ (a - 1) * (max H0 H1 *
      (H1 ^ (a - 1) + (-1 : ℝ) ^ (a + e.val) * H0 ^ (a - 1)) / 2) *
      TaylorDyadic.tent h k (u : ℝ) * (-1 : ℝ) ^ ((a + e.val) * k) *
      (-1 : ℝ) ^ (e.val * ν.val) * f ((k : ℝ) + (ν.val : ℝ)) = _
    calc
      _ = (h ^ (a - 1) * (max H0 H1 * TaylorDyadic.tent h k (u : ℝ))) *
          ((-1 : ℝ) ^ ((a + e.val) * k) *
            (H1 ^ (a - 1) + (-1 : ℝ) ^ (a + e.val) * H0 ^ (a - 1))) / 2 *
          (-1 : ℝ) ^ (e.val * ν.val) * f ((k : ℝ) + (ν.val : ℝ)) := by ring
      _ = _ := by rw [hR, hsign]
  rw [hL, Finset.sum_congr rfl (fun e _ => hG e), hE]
  rw [Fin.sum_univ_two, Fin.sum_univ_two (G 0 b), Fin.sum_univ_two (G 1 b)]
  simp only [hnorm, Fin.val_zero, Fin.val_one, Nat.add_zero, Nat.zero_mul, Nat.mul_zero,
    Nat.one_mul, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, add_zero]
  have hp : a - 1 + 1 = a := by omega
  have hpow (z : ℝ) : z ^ a = z ^ (a - 1) * z := by
    calc
      z ^ a = z ^ (a - 1 + 1) := congrArg (fun n : ℕ => z ^ n) hp.symm
      _ = _ := by rw [pow_succ]
  rw [show t - 1 = (-1 : ℝ) * (1 - t) by ring]
  simp only [mul_pow, hpow t, hpow h, hpow (1 - t), pow_succ (-1 : ℝ) a]
  ring
  /- @proof-region region.target-node.session.11b926cfe14b99f8 end -/

end

end Statlib.Imported
