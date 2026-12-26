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
theorem dyadic_inactive_interpolation_5f53e246 : ∀ (J : ℕ)
    (u : Set.Icc (0 : ℝ) 1) (F : Set.Icc (0 : ℝ) 1 → ℝ),
    let p : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one
    let c : Fin 3 → ℝ := fun v => if v = 1 then 1 else -1 / 2
    (∑ n : Fin (2 ^ J + 1),
      max (1 - |(2 : ℝ) ^ J * (u : ℝ) - (n.val : ℝ)|) 0 *
        F (p ((n.val : ℝ) * TaylorDyadic.mesh J))) =
      (∑ e : Fin 2, TaylorDyadic.endpoint e (u : ℝ) * F (p (e.val : ℝ))) +
      (∑ ell : Fin J, ∑ b : Fin (2 ^ ell.val), ∑ v : Fin 3,
        let H := TaylorDyadic.mesh ell.val
        ((2 / H) * TaylorDyadic.tent H b.val (u : ℝ) * c v) *
          F (p (((b.val : ℝ) + (v.val : ℝ) / 2) * H))) := by
  /- @proof-region region.target-node.session.a63bd5616c1d1b5b begin -/
  classical
  intro J u F
  let G : ℝ → ℝ := fun y => F (Set.projIcc 0 1 zero_le_one y)
  let c : Fin 3 → ℝ := fun v => if v = 1 then 1 else -1 / 2
  let W : ℝ → ℝ := fun z => max (1 - |z|) 0
  let I : ℕ → ℝ := fun l => ∑ n : Fin (2 ^ l + 1),
    W ((2 : ℝ) ^ l * (u : ℝ) - (n.val : ℝ)) * G ((n.val : ℝ) * TaylorDyadic.mesh l)
  let D : ℕ → ℝ := fun l => ∑ b : Fin (2 ^ l), ∑ v : Fin 3,
    ((2 / TaylorDyadic.mesh l) * TaylorDyadic.tent (TaylorDyadic.mesh l) b.val (u : ℝ) * c v) *
      G (((b.val : ℝ) + (v.val : ℝ) / 2) * TaylorDyadic.mesh l)
  let E : ℝ := ∑ e : Fin 2, TaylorDyadic.endpoint e (u : ℝ) * G (e.val : ℝ)
  change I J = E + ∑ l : Fin J, D l.val
  have hu0 : 0 ≤ (u : ℝ) := u.property.1
  have hu1 : (u : ℝ) ≤ 1 := u.property.2
  have wz (z : ℝ) (h : 1 ≤ |z|) : W z = 0 := by
    dsimp [W]
    rw [max_eq_right (by linarith : 1 - |z| ≤ 0)]
  have wp (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) : W z = 1 - z := by
    dsimp [W]
    rw [abs_of_nonneg h0, max_eq_left (by linarith : 0 ≤ 1 - z)]
  have wn (z : ℝ) (h0 : -1 ≤ z) (h1 : z ≤ 0) : W z = 1 + z := by
    dsimp [W]
    rw [abs_of_nonpos h1, max_eq_left (by linarith : 0 ≤ 1 - -z)]
    ring
  have restrict_sum (N k r : ℕ) (hk : k + r ≤ N) (x : ℝ) (S : ℝ → ℝ)
      (hlo : (k : ℝ) ≤ x) (hhi : x ≤ (k : ℝ) + (r : ℝ) - 1) :
      (∑ n : Fin N, W (x - (n.val : ℝ)) * S (n.val : ℝ)) =
        ∑ v : Fin r, W (x - ((k : ℝ) + (v.val : ℝ))) * S ((k : ℝ) + (v.val : ℝ)) := by
    let f (v : Fin r) : Fin N := ⟨k + v.val, by have := v.isLt; omega⟩
    let A : Fin N → ℝ := fun n => W (x - (n.val : ℝ)) * S (n.val : ℝ)
    have hinj : Set.InjOn f ↑(Finset.univ : Finset (Fin r)) := by
      intro a _ b _ hab
      apply Fin.ext
      have he := congrArg Fin.val hab
      change k + a.val = k + b.val at he
      omega
    have hs : ∑ n ∈ Finset.univ.image f, A n = ∑ n, A n := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro n _ hnot
      have hout : n.val < k ∨ k + r ≤ n.val := by
        by_contra h
        have hl : k ≤ n.val := by omega
        have hr : n.val - k < r := by omega
        apply hnot
        exact Finset.mem_image.mpr ⟨⟨n.val - k, hr⟩, Finset.mem_univ _, Fin.ext (by
          change k + (n.val - k) = n.val
          omega)⟩
      have hdist : 1 ≤ |x - (n.val : ℝ)| := by
        rcases hout with h | h
        · have hc : (n.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
          linarith [le_abs_self (x - (n.val : ℝ))]
        · have hc : (k : ℝ) + (r : ℝ) ≤ (n.val : ℝ) := by exact_mod_cast h
          linarith [neg_le_abs (x - (n.val : ℝ))]
      dsimp [A]
      rw [wz _ hdist, zero_mul]
    change (∑ n, A n) = _
    rw [← hs, Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro v _
    simp only [A, f, Nat.cast_add]
  have base : I 0 = E := by
    change (∑ n : Fin 2, W ((2 : ℝ) ^ 0 * (u : ℝ) - (n.val : ℝ)) *
      G ((n.val : ℝ) * TaylorDyadic.mesh 0)) =
      ∑ e : Fin 2, TaylorDyadic.endpoint e (u : ℝ) * G (e.val : ℝ)
    simp only [Fin.sum_univ_two]
    norm_num [TaylorDyadic.mesh, TaylorDyadic.endpoint]
    rw [wp _ hu0 hu1, wn _ (by linarith : -1 ≤ (u : ℝ) - 1) (by linarith : (u : ℝ) - 1 ≤ 0)]
    ring
  have step (l : ℕ) : I (l + 1) = I l + D l := by
    let M : ℕ := 2 ^ l
    let Q : ℝ := (2 : ℝ) ^ l
    let H : ℝ := TaylorDyadic.mesh l
    let x : ℝ := Q * (u : ℝ)
    have hM : 0 < M := by dsimp [M]; positivity
    have hQ : 0 < Q := by dsimp [Q]; positivity
    have hMQ : (M : ℝ) = Q := by simp [M, Q]
    have hH : 0 < H := by dsimp [H, TaylorDyadic.mesh]; positivity
    have hHinv : H = Q⁻¹ := rfl
    have hx0 : 0 ≤ x := mul_nonneg hQ.le hu0
    have hxM : x ≤ (M : ℝ) := by
      rw [hMQ]
      dsimp [x]
      nlinarith [mul_nonneg hQ.le (sub_nonneg.mpr hu1)]
    let b : ℕ := min ⌊x⌋₊ (M - 1)
    have hb : b < M := by dsimp [b]; omega
    have hbx : (b : ℝ) ≤ x := by
      have hf : b ≤ ⌊x⌋₊ := by dsimp [b]; omega
      exact le_trans (by exact_mod_cast hf) (Nat.floor_le hx0)
    have hxb : x ≤ (b : ℝ) + 1 := by
      by_cases h : ⌊x⌋₊ ≤ M - 1
      · have he : b = ⌊x⌋₊ := by dsimp [b]; omega
        rw [he]
        exact (Nat.lt_floor_add_one x).le
      · have he : b + 1 = M := by dsimp [b]; omega
        have hc : (b : ℝ) + 1 = (M : ℝ) := by exact_mod_cast he
        linarith
    let t : ℝ := x - (b : ℝ)
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have ht1 : t ≤ 1 := by dsimp [t]; linarith
    have hxt : x = (b : ℝ) + t := by dsimp [t]; ring
    have hux : (u : ℝ) = x * H := by
      dsimp [x]
      rw [hHinv]
      field_simp [ne_of_gt hQ]
    have hH' : TaylorDyadic.mesh (l + 1) = H / 2 := by
      unfold TaylorDyadic.mesh
      rw [pow_succ, hHinv]
      change (Q * 2)⁻¹ = Q⁻¹ / 2
      field_simp [ne_of_gt hQ]
    have htent (a : ℕ) : (2 / H) * TaylorDyadic.tent H a (u : ℝ) = W (2 * (x - (a : ℝ)) - 1) := by
      rw [TaylorDyadic.tent, hux]
      have hd : x * H - ((a : ℝ) + 1 / 2) * H = H * (x - ((a : ℝ) + 1 / 2)) := by ring
      rw [hd, abs_mul, abs_of_pos hH, mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2 / H), mul_zero]
      have ha : (2 / H) * (H / 2 - H * |x - ((a : ℝ) + 1 / 2)|) =
          1 - 2 * |x - ((a : ℝ) + 1 / 2)| := by
        field_simp [ne_of_gt hH] <;> ring
      rw [ha]
      have hd' : 2 * (x - (a : ℝ)) - 1 = 2 * (x - ((a : ℝ) + 1 / 2)) := by ring
      simp only [W, hd', abs_mul]
      norm_num
    have hc : I l = (1 - t) * G ((b : ℝ) * H) + t * G (((b : ℝ) + 1) * H) := by
      change (∑ n : Fin (M + 1), W (x - (n.val : ℝ)) * G ((n.val : ℝ) * H)) = _
      rw [restrict_sum (M + 1) b 2 (by omega) x (fun y => G (y * H)) hbx (by norm_num; linarith)]
      rw [Fin.sum_univ_two]
      norm_num
      rw [show x - (b : ℝ) = t from rfl, show x - ((b : ℝ) + 1) = t - 1 by dsimp [t]; ring,
        wp _ ht0 ht1, wn _ (by linarith : -1 ≤ t - 1) (by linarith : t - 1 ≤ 0)]
      ring
    have hfine : I (l + 1) = W (2 * t) * G ((b : ℝ) * H) +
        W (2 * t - 1) * G (((b : ℝ) + 1 / 2) * H) +
        W (2 * t - 2) * G (((b : ℝ) + 1) * H) := by
      have hx' : (2 : ℝ) ^ (l + 1) * (u : ℝ) = 2 * x := by rw [pow_succ]; dsimp [x, Q]; ring
      simp only [I, hH', hx']
      change (∑ n : Fin (M * 2 + 1), W (2 * x - (n.val : ℝ)) *
        G ((n.val : ℝ) * (H / 2))) = _
      rw [restrict_sum (M * 2 + 1) (2 * b) 3 (by omega) (2 * x) (fun y => G (y * (H / 2)))
        (by push_cast; norm_num; linarith) (by push_cast; norm_num; linarith)]
      rw [Fin.sum_univ_three]
      push_cast
      norm_num
      have w0 : 2 * x - 2 * (b : ℝ) = 2 * t := by linarith only [hxt]
      have w1 : 2 * x - (2 * (b : ℝ) + 1) = 2 * t - 1 := by linarith only [hxt]
      have w2 : 2 * x - (2 * (b : ℝ) + 2) = 2 * t - 2 := by linarith only [hxt]
      have s0 : (2 * (b : ℝ)) * (H / 2) = (b : ℝ) * H := by ring
      have s1 : (2 * (b : ℝ) + 1) * (H / 2) = ((b : ℝ) + 1 / 2) * H := by ring
      have s2 : (2 * (b : ℝ) + 2) * (H / 2) = ((b : ℝ) + 1) * H := by ring
      rw [w0, w1, w2, s0, s1, s2]
    have hdetail : D l = W (2 * t - 1) * (-1 / 2) * G ((b : ℝ) * H) +
        W (2 * t - 1) * G (((b : ℝ) + 1 / 2) * H) +
        W (2 * t - 1) * (-1 / 2) * G (((b : ℝ) + 1) * H) := by
      change (∑ a : Fin M, ∑ v : Fin 3, ((2 / H) * TaylorDyadic.tent H a.val (u : ℝ) * c v) *
        G (((a.val : ℝ) + (v.val : ℝ) / 2) * H)) = _
      simp only [htent]
      let bb : Fin M := ⟨b, hb⟩
      rw [Finset.sum_eq_single bb]
      · rw [Fin.sum_univ_three]
        have hbb : bb.val = b := rfl
        rw [hbb, show x - (b : ℝ) = t from rfl]
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        norm_num [c, h21]
      · intro a _ ha
        have han : a.val ≠ b := fun he => ha (Fin.ext he)
        have hz : W (2 * (x - (a.val : ℝ)) - 1) = 0 := by
          apply wz
          by_cases hh : a.val < b
          · have hca : (a.val : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hh
            linarith [le_abs_self (2 * (x - (a.val : ℝ)) - 1)]
          · have hn : b + 1 ≤ a.val := by omega
            have hca : (b : ℝ) + 1 ≤ (a.val : ℝ) := by exact_mod_cast hn
            linarith [neg_le_abs (2 * (x - (a.val : ℝ)) - 1)]
        simp [hz]
      · simp
    rw [hc, hfine, hdetail]
    by_cases ht : t ≤ 1 / 2
    · rw [wp _ (by linarith : 0 ≤ 2 * t) (by linarith : 2 * t ≤ 1),
        wn _ (by linarith : -1 ≤ 2 * t - 1) (by linarith : 2 * t - 1 ≤ 0),
        wz _ (by linarith [neg_le_abs (2 * t - 2)] : 1 ≤ |2 * t - 2|)]
      ring
    · rw [wz _ (by linarith [le_abs_self (2 * t)] : 1 ≤ |2 * t|),
        wp _ (by linarith : 0 ≤ 2 * t - 1) (by linarith : 2 * t - 1 ≤ 1),
        wn _ (by linarith : -1 ≤ 2 * t - 2) (by linarith : 2 * t - 2 ≤ 0)]
      ring
  induction J with
  | zero => simpa using base
  | succ J ih =>
    rw [step, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring
  /- @proof-region region.target-node.session.a63bd5616c1d1b5b end -/

end

end Statlib.Imported
