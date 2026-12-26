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
theorem dyadic_active_kernel_dda94d77 : ∀ (J a : ℕ) (hJ : 0 < J) (ha : 0 < a)
    (u : Set.Icc (0 : ℝ) 1) (F : Set.Icc (0 : ℝ) 1 → ℝ),
    let K : ℕ := 2 ^ J
    let h : ℝ := TaylorDyadic.mesh J
    let p : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one
    let H : Fin 2 → ℝ := fun e => TaylorDyadic.nodalHat J e (u : ℝ)
    let E : Finset (Fin 2) := Finset.univ.filter (fun e : Fin 2 => a = 1 → e = 1)
    (∑ n : Fin (K + 1),
      max (1 - |(K : ℝ) * (u : ℝ) - (n.val : ℝ)|) 0 *
        ((u : ℝ) - (n.val : ℝ) * h) ^ a * F (p ((n.val : ℝ) * h))) =
      ∑ e ∈ E, ∑ k : Fin K, ∑ v : Fin 2,
        h ^ (a - 1) *
          (max (H 0) (H 1) * (H 1 ^ (a - 1) + (-1 : ℝ) ^ (a + e.val) * H 0 ^ (a - 1)) / 2) *
          TaylorDyadic.tent h k.val (u : ℝ) *
          (-1 : ℝ) ^ ((a + e.val) * k.val) * (-1 : ℝ) ^ (e.val * v.val) *
          F (p (((k.val : ℝ) + (v.val : ℝ)) * h)) := by
  /- @proof-region region.target-node.session.97e72b3d05551654 begin -/
  classical
  intro J a hJ ha u F K h p H E
  have hK : 0 < K := by dsimp [K]; positivity
  have hh : 0 < h := by dsimp [h, TaylorDyadic.mesh]; positivity
  have hKh : (K : ℝ) * h = 1 := by
    dsimp [K, h, TaylorDyadic.mesh]
    push_cast
    have hn : (2 : ℝ) ^ J ≠ 0 := by positivity
    field_simp
  let x : ℝ := (K : ℝ) * (u : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg (by positivity) u.property.1
  have hxK : x ≤ (K : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left u.property.2 (show 0 ≤ (K : ℝ) by positivity)
  let b : ℕ := min ⌊x⌋₊ (K - 1)
  have hb : b < K := by
    have hb' : b ≤ K - 1 := min_le_right _ _
    omega
  have hbx : (b : ℝ) ≤ x := by
    exact le_trans (by exact_mod_cast (show b ≤ ⌊x⌋₊ from min_le_left _ _)) (Nat.floor_le hx0)
  have hxb : x ≤ (b : ℝ) + 1 := by
    dsimp [b]
    by_cases hc : ⌊x⌋₊ ≤ K - 1
    · rw [min_eq_left hc]
      exact (Nat.lt_floor_add_one x).le
    · rw [min_eq_right (by omega)]
      have he : K - 1 + 1 = K := by omega
      exact hxK.trans (by exact_mod_cast he.ge)
  let t : ℝ := x - (b : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr hbx
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hxh : x * h = (u : ℝ) := by
    calc
      x * h = ((K : ℝ) * h) * (u : ℝ) := by dsimp [x]; ring
      _ = (u : ℝ) := by rw [hKh, one_mul]
  have hdisp (n : ℕ) : (u : ℝ) - (n : ℝ) * h = (x - (n : ℝ)) * h := by
    rw [← hxh]
    ring
  let w : ℕ → ℝ := fun n => max (1 - |x - (n : ℝ)|) 0
  have hwL : w b = 1 - t := by
    change max (1 - |t|) 0 = 1 - t
    rw [abs_of_nonneg ht0, max_eq_left (by linarith)]
  have hwR : w (b + 1) = t := by
    dsimp [w]
    push_cast
    have he : x - ((b : ℝ) + 1) = t - 1 := by dsimp [t]; ring
    rw [he, abs_of_nonpos (by linarith : t - 1 ≤ 0)]
    have he' : 1 - -(t - 1) = t := by ring
    rw [he', max_eq_left ht0]
  have hwZ (n : ℕ) (hn : n ≠ b) (hn' : n ≠ b + 1) : w n = 0 := by
    apply max_eq_right
    by_cases hc : n < b
    · have hd : (n : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show n + 1 ≤ b by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hd : (b : ℝ) + 1 + 1 ≤ (n : ℝ) := by exact_mod_cast (show b + 1 + 1 ≤ n by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hT (n : ℕ) : TaylorDyadic.tent h n (u : ℝ) = h * max (1 / 2 - |x - ((n : ℝ) + 1 / 2)|) 0 := by
    unfold TaylorDyadic.tent
    rw [← hxh, ← sub_mul, abs_mul, abs_of_pos hh, mul_max_of_nonneg _ _ hh.le, mul_zero]
    congr 1
    ring
  have hTZ (n : ℕ) (hn : n ≠ b) : TaylorDyadic.tent h n (u : ℝ) = 0 := by
    rw [hT, max_eq_right, mul_zero]
    by_cases hc : n < b
    · have hd : (n : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show n + 1 ≤ b by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hd : (b : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show b + 1 ≤ n by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hTb : TaylorDyadic.tent h b (u : ℝ) = h * min t (1 - t) := by
    rw [hT]
    have he : x - ((b : ℝ) + 1 / 2) = t - 1 / 2 := by dsimp [t]; ring
    rw [he]
    by_cases hc : t ≤ 1 / 2
    · rw [abs_of_nonpos (by linarith : t - 1 / 2 ≤ 0), min_eq_left (by linarith)]
      have he' : 1 / 2 - -(t - 1 / 2) = t := by ring
      rw [he', max_eq_left ht0]
    · rw [abs_of_nonneg (by linarith : 0 ≤ t - 1 / 2), min_eq_right (by linarith)]
      have he' : 1 / 2 - (t - 1 / 2) = 1 - t := by ring
      rw [he', max_eq_left (by linarith)]
  have hbne : b ≠ b + 1 := by omega
  have hsum (g : ℕ → ℝ) (hg : ∀ n, n ≠ b → n ≠ b + 1 → g n = 0) :
      ∑ n ∈ Finset.range (K + 1), g n = g b + g (b + 1) := by
    rw [← Finset.sum_pair hbne]
    symm
    apply Finset.sum_subset
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    · intro n _ hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact hg n hn.1 hn.2
  have hH (e : Fin 2) : H e = (if b % 2 = e.val then 1 - t else 0) +
      (if (b + 1) % 2 = e.val then t else 0) := by
    have hw (n : ℕ) : max (1 - |(u : ℝ) - (n : ℝ) * h| / h) 0 = w n := by
      rw [hdisp, abs_mul, abs_of_pos hh, mul_div_cancel_right₀ _ hh.ne']
    change (∑ n ∈ (Finset.range (K + 1)).filter (fun n => n % 2 = e.val),
      max (1 - |(u : ℝ) - (n : ℝ) * h| / h) 0) = _
    simp only [hw, Finset.sum_filter]
    rw [hsum (fun n => if n % 2 = e.val then w n else 0), hwL, hwR]
    intro n hn hn'
    rw [hwZ n hn hn', ite_self]
  have hHeven (he : b % 2 = 0) : H 0 = 1 - t ∧ H 1 = t := by
    have he' : (b + 1) % 2 = 1 := by omega
    constructor <;> rw [hH] <;> norm_num [he, he']
  have hHodd (he : b % 2 = 1) : H 0 = t ∧ H 1 = 1 - t := by
    have he' : (b + 1) % 2 = 0 := by omega
    constructor <;> rw [hH] <;> norm_num [he, he']
  have hMax : max (H 0) (H 1) = max t (1 - t) := by
    by_cases he : b % 2 = 0
    · obtain ⟨h0, h1⟩ := hHeven he
      rw [h0, h1, max_comm]
    · obtain ⟨h0, h1⟩ := hHodd (by omega)
      rw [h0, h1]
  have hfac : h ^ (a - 1) * max (H 0) (H 1) * TaylorDyadic.tent h b (u : ℝ) =
      h ^ a * t * (1 - t) := by
    have hp : h ^ (a - 1) * h = h ^ a := by
      rw [← pow_succ, show a - 1 + 1 = a by omega]
    rw [hMax, hTb]
    calc
      _ = (h ^ (a - 1) * h) * (max t (1 - t) * min t (1 - t)) := by ring
      _ = _ := by
        rw [hp]
        by_cases ht : t ≤ 1 - t
        · rw [max_eq_right ht, min_eq_left ht]; ring
        · have ht' : 1 - t ≤ t := by linarith
          rw [max_eq_left ht', min_eq_right ht']
          ring
  let L : ℕ → ℝ := fun n => w n * ((u : ℝ) - (n : ℝ) * h) ^ a * F (p ((n : ℝ) * h))
  change (∑ n : Fin (K + 1), L n.val) = _
  have hLZ (n : ℕ) (hn : n ≠ b) (hn' : n ≠ b + 1) : L n = 0 := by
    simp only [L, hwZ n hn hn', zero_mul]
  rw [Fin.sum_univ_eq_sum_range, hsum L hLZ]
  let R (e : Fin 2) (k : ℕ) (v : Fin 2) : ℝ :=
    h ^ (a - 1) *
      (max (H 0) (H 1) * (H 1 ^ (a - 1) + (-1 : ℝ) ^ (a + e.val) * H 0 ^ (a - 1)) / 2) *
      TaylorDyadic.tent h k (u : ℝ) * (-1 : ℝ) ^ ((a + e.val) * k) *
      (-1 : ℝ) ^ (e.val * v.val) * F (p (((k : ℝ) + (v.val : ℝ)) * h))
  change L b + L (b + 1) = ∑ e ∈ E, ∑ k : Fin K, ∑ v : Fin 2, R e k.val v
  have hR (e : Fin 2) : (∑ k : Fin K, ∑ v : Fin 2, R e k.val v) = ∑ v : Fin 2, R e b v := by
    let kb : Fin K := ⟨b, hb⟩
    refine Finset.sum_eq_single kb (fun k _ hk => ?_) (fun hk => (hk (Finset.mem_univ _)).elim)
    have hn : k.val ≠ b := fun he => hk (Fin.ext he)
    simp only [R, hTZ _ hn, mul_zero, zero_mul, Finset.sum_const_zero]
  simp only [hR]
  have hE : (∑ e ∈ E, ∑ v : Fin 2, R e b v) = ∑ e : Fin 2, ∑ v : Fin 2, R e b v := by
    apply Finset.sum_subset (fun _ _ => Finset.mem_univ _)
    intro e _ he
    have hh' : ¬ (a = 1 → e = 1) := fun hp => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    have ha' : a = 1 := by by_contra hc; exact hh' (fun heq => (hc heq).elim)
    have he' : e ≠ 1 := fun heq => hh' (fun _ => heq)
    have h0 : e = 0 := by
      have hlt := e.isLt
      have hv : e.val ≠ 1 := fun heq => he' (Fin.ext heq)
      apply Fin.ext
      change e.val = 0
      omega
    subst e
    simp [R, ha']
  rw [hE, Finset.sum_comm]
  let C (e v : Fin 2) : ℝ :=
    ((H 1 ^ (a - 1) + (-1 : ℝ) ^ (a + e.val) * H 0 ^ (a - 1)) / 2) *
      (-1 : ℝ) ^ ((a + e.val) * b) * (-1 : ℝ) ^ (e.val * v.val)
  let D : ℝ := h ^ a * t * (1 - t)
  let S (v : Fin 2) : ℝ := F (p (((b : ℝ) + (v.val : ℝ)) * h))
  have hRc (e v : Fin 2) : R e b v = D * C e v * S v := by
    calc
      _ = (h ^ (a - 1) * max (H 0) (H 1) * TaylorDyadic.tent h b (u : ℝ)) * C e v * S v := by
        dsimp only [R, C, S]
        ring
      _ = _ := by rw [hfac]
  have hCv (v : Fin 2) : (∑ e : Fin 2, R e b v) = D * (C 0 v + C 1 v) * S v := by
    rw [Fin.sum_univ_two, hRc, hRc]
    ring
  simp only [hCv]
  let s : ℝ := (-1 : ℝ) ^ a
  have hs : (-1 : ℝ) ^ a = s := rfl
  have hs2 : s ^ 2 = 1 := by
    dsimp only [s]
    rw [← pow_mul, show a * 2 = 2 * a by omega, pow_mul]
    norm_num
  have hpb : (-1 : ℝ) ^ b = (-1 : ℝ) ^ (b % 2) := by
    calc
      _ = (-1 : ℝ) ^ (b % 2 + 2 * (b / 2)) :=
        congrArg (fun m : ℕ => (-1 : ℝ) ^ m) (Nat.mod_add_div b 2).symm
      _ = _ := by rw [pow_add, pow_mul]; norm_num
  have hcell (m : ℕ) : (-1 : ℝ) ^ (m * b) = ((-1 : ℝ) ^ (b % 2)) ^ m := by
    rw [Nat.mul_comm m b, pow_mul, hpb]
  have hCs : C 0 0 + C 1 0 = t ^ (a - 1) ∧
      C 0 1 + C 1 1 = s * (1 - t) ^ (a - 1) := by
    by_cases he : b % 2 = 0
    · obtain ⟨h0, h1⟩ := hHeven he
      constructor <;>
        simp only [C, Fin.val_zero, Fin.val_one, hcell, he, h0, h1, add_zero,
          mul_zero, mul_one, one_mul, pow_zero, one_pow, pow_succ, hs] <;>
        ring
    · have he' : b % 2 = 1 := by omega
      obtain ⟨h0, h1⟩ := hHodd he'
      constructor
      · simp only [C, Fin.val_zero, Fin.val_one, hcell, he', h0, h1, add_zero,
          mul_zero, mul_one, one_mul, pow_zero, pow_succ, hs]
        linear_combination (t ^ (a - 1)) * hs2
      · simp only [C, Fin.val_zero, Fin.val_one, hcell, he', h0, h1, add_zero,
          mul_one, one_mul, pow_zero, pow_succ, hs]
        ring
  rw [Fin.sum_univ_two, hCs.1, hCs.2]
  have hpow (z : ℝ) : z ^ (a - 1) * z = z ^ a := by
    rw [← pow_succ, show a - 1 + 1 = a by omega]
  have hLb : L b = D * t ^ (a - 1) * S 0 := by
    dsimp only [L, D, S]
    rw [hwL, hdisp, mul_pow, Fin.val_zero]
    change (1 - t) * (t ^ a * h ^ a) * F (p ((b : ℝ) * h)) = _
    push_cast
    rw [add_zero, ← hpow t]
    ring
  have hLb' : L (b + 1) = D * (s * (1 - t) ^ (a - 1)) * S 1 := by
    dsimp only [L, D, S]
    rw [hwR, hdisp, Fin.val_one]
    push_cast
    have he : (x - ((b : ℝ) + 1)) * h = (-1 : ℝ) * ((1 - t) * h) := by
      dsimp only [t]
      ring
    rw [he, mul_pow, mul_pow, hs, ← hpow (1 - t)]
    ring
  rw [hLb, hLb']
  /- @proof-region region.target-node.session.97e72b3d05551654 end -/

end

end Statlib.Imported
