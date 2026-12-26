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
theorem dyadic_scalar_hat_refinement_c26002c2 : ∀ (J : ℕ) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (a : Set.Icc (0 : ℝ) 1 → ℝ),
    let K : ℕ := 2 ^ J
    let h := TaylorDyadic.mesh
    let P : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one
    let hat : ℕ → ℝ := fun v => max (1 - abs (u - (v : ℝ) * h J) / h J) 0
    let endpointIndex : Fin 2 → ℕ := fun eps => eps.val * K
    let detailIndex : (ell : Fin J) → Fin (2 ^ ell.val) → Fin 3 → ℕ :=
      fun ell b nu => (2 * b.val + nu.val) * 2 ^ (J - (ell.val + 1))
    let detail : ℝ :=
      ∑ ell : Fin J, ∑ b : Fin (2 ^ ell.val),
        (2 / h ell.val) * TaylorDyadic.tent (h ell.val) b.val u *
          (∑ nu : Fin 3, (if nu = 1 then (1 : ℝ) else -1 / 2) *
            a (P (((b.val : ℝ) + (nu.val : ℝ) / 2) * h ell.val)))
    (∑ v : Fin (K + 1), hat v.val * a (P ((v.val : ℝ) * h J))) =
      (∑ eps : Fin 2, TaylorDyadic.endpoint eps u * a (P (eps.val : ℝ))) + detail ∧
    (∀ v : Fin (K + 1), hat v.val = max (1 - abs ((2 : ℝ) ^ J * u - (v.val : ℝ))) 0) ∧
    (∀ eps : Fin 2, endpointIndex eps ≤ K ∧
      (endpointIndex eps : ℝ) * h J = (eps.val : ℝ)) ∧
    (∀ (ell : Fin J) (b : Fin (2 ^ ell.val)) (nu : Fin 3),
      detailIndex ell b nu ≤ K ∧
        (detailIndex ell b nu : ℝ) * h J =
          ((b.val : ℝ) + (nu.val : ℝ) / 2) * h ell.val) ∧
    (J = 0 → detail = 0) := by
  /- @proof-region region.target-node.session.e119e464a9b12423 begin -/
  intro J u hu a K h P hat endpointIndex detailIndex detail
  have hp (n : ℕ) : 0 < (2 : ℝ) ^ n := by positivity
  have hs (n : ℕ) : 0 < h n := inv_pos.mpr (hp n)
  have hmul (n : ℕ) : (2 : ℝ) ^ n * h n = 1 := by
    change (2 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ = 1
    field_simp
  have hnorm (n v : ℕ) :
      max (1 - abs (u - (v : ℝ) * h n) / h n) 0 =
        max (1 - abs ((2 : ℝ) ^ n * u - (v : ℝ))) 0 := by
    have he : ((2 : ℝ) ^ n * u - (v : ℝ)) * h n = u - (v : ℝ) * h n := by
      rw [sub_mul, mul_comm ((2 : ℝ) ^ n) u, mul_assoc, hmul, mul_one]
    rw [← he, abs_mul, abs_of_pos (hs n), mul_div_cancel_right₀ _ (ne_of_gt (hs n))]
  refine ⟨?_, fun v => hnorm J v.val, ?_, ?_, ?_⟩
  · let W (z : ℝ) (v : ℕ) : ℝ := max (1 - |z - (v : ℝ)|) 0
    have hzero (z : ℝ) (v : ℕ) (hz : z ≤ (v : ℝ) - 1 ∨ (v : ℝ) + 1 ≤ z) :
        W z v = 0 := by
      rcases hz with hz | hz
      · simp only [W, abs_of_nonpos (show z - (v : ℝ) ≤ 0 by linarith)]
        exact max_eq_right (by linarith)
      · simp only [W, abs_of_nonneg (show 0 ≤ z - (v : ℝ) by linarith)]
        exact max_eq_right (by linarith)
    have hcell (N b : ℕ) (hb : b < N) (z : ℝ) (hl : (b : ℝ) ≤ z)
        (hr : z ≤ (b : ℝ) + 1) (f : ℕ → ℝ) :
        (∑ v : Fin (N + 1), W z v.val * f v.val) =
          ((b : ℝ) + 1 - z) * f b + (z - (b : ℝ)) * f (b + 1) := by
      let L : Fin (N + 1) := ⟨b, by omega⟩
      let R : Fin (N + 1) := ⟨b + 1, by omega⟩
      let F : Fin (N + 1) → ℝ := fun v => W z v.val * f v.val
      change ∑ v, F v = _
      have hRL : R ≠ L := by
        intro he
        have he' := congrArg Fin.val he
        change b + 1 = b at he'
        omega
      rw [← Finset.sum_erase_add Finset.univ F (Finset.mem_univ L)]
      have hR : R ∈ Finset.univ.erase L := Finset.mem_erase.mpr ⟨hRL, Finset.mem_univ R⟩
      rw [Finset.sum_eq_single R (fun v hv hne => ?_) (fun h => (h hR).elim)]
      · have hwl : W z b = (b : ℝ) + 1 - z := by
          dsimp only [W]
          rw [abs_of_nonneg (sub_nonneg.mpr hl), max_eq_left (by linarith)]
          ring
        have hwr : W z (b + 1) = z - (b : ℝ) := by
          dsimp only [W]
          rw [Nat.cast_add, Nat.cast_one, abs_of_nonpos (sub_nonpos.mpr hr),
            max_eq_left (by linarith)]
          ring
        change W z (b + 1) * f (b + 1) + W z b * f b = _
        rw [hwl, hwr, add_comm]
      · have hvL : v.val ≠ b := fun he => (Finset.mem_erase.mp hv).1 (Fin.ext he)
        have hvR : v.val ≠ b + 1 := fun he => hne (Fin.ext he)
        change W z v.val * f v.val = 0
        rw [hzero, zero_mul]
        rcases (show v.val + 1 ≤ b ∨ b + 2 ≤ v.val by omega) with hh | hh
        · right
          have hh' : (v.val : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hh
          linarith
        · left
          have hh' : (b : ℝ) + 2 ≤ (v.val : ℝ) := by exact_mod_cast hh
          linarith
    have hloc (N : ℕ) (hN : 0 < N) (z : ℝ) (hz₀ : 0 ≤ z) (hzN : z ≤ N) :
        ∃ b : Fin N, (b.val : ℝ) ≤ z ∧ z ≤ (b.val : ℝ) + 1 := by
      by_cases he : z = (N : ℝ)
      · have hE : N - 1 + 1 = N := by omega
        have hE' : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hE
        refine ⟨⟨N - 1, by omega⟩, ?_, ?_⟩
        · change ((N - 1 : ℕ) : ℝ) ≤ z
          linarith
        · change z ≤ ((N - 1 : ℕ) : ℝ) + 1
          rw [hE']
          exact hzN
      · exact ⟨⟨⌊z⌋₊, (Nat.floor_lt hz₀).mpr (lt_of_le_of_ne hzN he)⟩,
          Nat.floor_le hz₀, (Nat.lt_floor_add_one z).le⟩
    let z (n : ℕ) : ℝ := (2 : ℝ) ^ n * u
    let A (x : ℝ) : ℝ := a (P x)
    let f (n k : ℕ) : ℝ := A ((k : ℝ) * h n)
    let I (n : ℕ) : ℝ := ∑ v : Fin (2 ^ n + 1), W (z n) v.val * f n v.val
    let D (n : ℕ) : ℝ := ∑ b : Fin (2 ^ n),
      (2 / h n) * TaylorDyadic.tent (h n) b.val u *
        ∑ nu : Fin 3, (if nu = 1 then (1 : ℝ) else -1 / 2) *
          A (((b.val : ℝ) + (nu.val : ℝ) / 2) * h n)
    have hz (n : ℕ) : z (n + 1) = 2 * z n := by
      dsimp only [z]
      rw [pow_succ]
      ring
    have hm (n : ℕ) : h (n + 1) = h n / 2 := by
      change ((2 : ℝ) ^ (n + 1))⁻¹ = ((2 : ℝ) ^ n)⁻¹ / 2
      rw [pow_succ]
      field_simp
    have hsample (n b r : ℕ) :
        ((b : ℝ) + (r : ℝ) / 2) * h n = ((2 * b + r : ℕ) : ℝ) * h (n + 1) := by
      rw [hm]
      push_cast
      ring
    have htent (n b : ℕ) :
        (2 / h n) * TaylorDyadic.tent (h n) b u = W (z (n + 1)) (2 * b + 1) := by
      have hc : (2 / h n : ℝ) = (h (n + 1))⁻¹ := by
        rw [hm]
        field_simp [ne_of_gt (hs n)]
      have hd := hsample n b 1
      rw [Nat.cast_one] at hd
      have hh : h n / 2 = h (n + 1) := (hm n).symm
      rw [TaylorDyadic.tent, hd, hh, hc, mul_max_of_nonneg _ _ (inv_pos.mpr (hs (n + 1))).le,
        mul_zero, mul_sub, mul_comm (h (n + 1))⁻¹ (h (n + 1)),
        mul_inv_cancel₀ (ne_of_gt (hs (n + 1)))]
      change max (1 - (h (n + 1))⁻¹ * _) 0 = _
      rw [mul_comm (h (n + 1))⁻¹, ← div_eq_mul_inv]
      exact hnorm (n + 1) (2 * b + 1)
    have hD (n : ℕ) : D n = ∑ b : Fin (2 ^ n),
        W (z (n + 1)) (2 * b.val + 1) *
          (f (n + 1) (2 * b.val + 1) - (f n b.val + f n (b.val + 1)) / 2) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [htent]
      congr 1
      rw [Fin.sum_univ_three]
      norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      rw [if_neg h21]
      have hmid := hsample n b.val 1
      rw [Nat.cast_one] at hmid
      rw [hmid]
      push_cast [f]
      <;> ring
    have hstep (n : ℕ) : I (n + 1) = I n + D n := by
      have hlo : 0 ≤ z n := mul_nonneg (hp n).le hu.1
      have hhi : z n ≤ ((2 ^ n : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact (mul_le_mul_of_nonneg_left hu.2 (hp n).le).trans_eq (mul_one _)
      obtain ⟨b, hl, hr⟩ := hloc (2 ^ n) (by positivity) (z n) hlo hhi
      have hIb : I n = ((b.val : ℝ) + 1 - z n) * f n b.val +
          (z n - (b.val : ℝ)) * f n (b.val + 1) :=
        hcell _ _ b.isLt _ hl hr (f n)
      have hDb : D n = W (z (n + 1)) (2 * b.val + 1) *
          (f (n + 1) (2 * b.val + 1) - (f n b.val + f n (b.val + 1)) / 2) := by
        rw [hD, Finset.sum_eq_single b]
        · intro c _ hcb
          have hcb' : c.val ≠ b.val := fun he => hcb (Fin.ext he)
          have hW : W (z (n + 1)) (2 * c.val + 1) = 0 := by
            apply hzero
            rw [hz]
            push_cast
            rcases (show c.val + 1 ≤ b.val ∨ b.val + 1 ≤ c.val by omega) with hc | hc
            · right
              have hc' : (c.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast hc
              linarith
            · left
              have hc' : (b.val : ℝ) + 1 ≤ (c.val : ℝ) := by exact_mod_cast hc
              linarith
          rw [hW, zero_mul]
        · exact fun h => (h (Finset.mem_univ b)).elim
      have hFL : f (n + 1) (2 * b.val) = f n b.val := by
        simpa [f] using (congrArg A (hsample n b.val 0)).symm
      have hFR : f (n + 1) (2 * b.val + 1 + 1) = f n (b.val + 1) := by
        have he := (congrArg A (hsample n b.val 2)).symm
        change f (n + 1) (2 * b.val + 2) = f n (b.val + 1)
        simpa [f, Nat.cast_add] using he
      have hB := b.isLt
      have hlN : 2 * b.val < (2 : ℕ) ^ (n + 1) := by
        rw [pow_succ]
        omega
      have hrN : 2 * b.val + 1 < (2 : ℕ) ^ (n + 1) := by
        rw [pow_succ]
        omega
      rw [hIb, hDb]
      by_cases hc : z n ≤ (b.val : ℝ) + 1 / 2
      · have hl' : ((2 * b.val : ℕ) : ℝ) ≤ z (n + 1) := by
          rw [hz]; push_cast; linarith
        have hr' : z (n + 1) ≤ ((2 * b.val : ℕ) : ℝ) + 1 := by
          rw [hz]; push_cast; linarith
        have hIf : I (n + 1) = (((2 * b.val : ℕ) : ℝ) + 1 - z (n + 1)) * f (n + 1) (2 * b.val) +
            (z (n + 1) - ((2 * b.val : ℕ) : ℝ)) * f (n + 1) (2 * b.val + 1) :=
          hcell _ _ hlN _ hl' hr' (f (n + 1))
        have hW : W (z (n + 1)) (2 * b.val + 1) = 2 * (z n - (b.val : ℝ)) := by
          dsimp only [W]
          rw [hz]
          push_cast
          rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
          ring
        rw [hIf, hFL, hW, hz]
        push_cast
        <;> ring
      · have hl' : ((2 * b.val + 1 : ℕ) : ℝ) ≤ z (n + 1) := by
          rw [hz]; push_cast; linarith
        have hr' : z (n + 1) ≤ ((2 * b.val + 1 : ℕ) : ℝ) + 1 := by
          rw [hz]; push_cast; linarith
        have hIf : I (n + 1) = (((2 * b.val + 1 : ℕ) : ℝ) + 1 - z (n + 1)) * f (n + 1) (2 * b.val + 1) +
            (z (n + 1) - ((2 * b.val + 1 : ℕ) : ℝ)) * f (n + 1) (2 * b.val + 1 + 1) :=
          hcell _ _ hrN _ hl' hr' (f (n + 1))
        have hW : W (z (n + 1)) (2 * b.val + 1) = 2 * ((b.val : ℝ) + 1 - z n) := by
          dsimp only [W]
          rw [hz]
          push_cast
          rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
          ring
        rw [hIf, hFR, hW, hz]
        push_cast
        <;> ring
    let E : ℝ := ∑ eps : Fin 2, TaylorDyadic.endpoint eps u * A (eps.val : ℝ)
    have hbase : I 0 = E := by
      have h0 : h 0 = 1 := by norm_num [h, TaylorDyadic.mesh]
      have hz0 : z 0 = u := by norm_num [z]
      have hl : ((0 : ℕ) : ℝ) ≤ z 0 := by simpa [hz0] using hu.1
      have hr : z 0 ≤ ((0 : ℕ) : ℝ) + 1 := by simpa [hz0] using hu.2
      have he : I 0 = (((0 : ℕ) : ℝ) + 1 - z 0) * f 0 0 +
          (z 0 - ((0 : ℕ) : ℝ)) * f 0 1 :=
        hcell 1 0 (by decide) (z 0) hl hr (f 0)
      rw [he]
      dsimp only [E, f]
      rw [Fin.sum_univ_two, hz0, h0]
      norm_num [TaylorDyadic.endpoint, Fin.val_zero, Fin.val_one]
    have htel (n : ℕ) : I n = E + ∑ ell : Fin n, D ell.val := by
      induction n with
      | zero => simpa using hbase
      | succ n ih =>
          rw [hstep, ih, Fin.sum_univ_castSucc]
          change E + (∑ ell : Fin n, D ell.val) + D n =
            E + ((∑ ell : Fin n, D ell.val) + D n)
          ring
    calc
      (∑ v : Fin (K + 1), hat v.val * a (P ((v.val : ℝ) * h J))) = I J := by
        apply Finset.sum_congr rfl
        intro v _
        exact congrArg (fun w : ℝ => w * f J v.val) (hnorm J v.val)
      _ = E + ∑ ell : Fin J, D ell.val := htel J
  · intro eps
    change eps.val * 2 ^ J ≤ 2 ^ J ∧ ((eps.val * 2 ^ J : ℕ) : ℝ) * h J = (eps.val : ℝ)
    constructor
    · calc
        eps.val * 2 ^ J ≤ 1 * 2 ^ J := Nat.mul_le_mul_right _ (by omega)
        _ = _ := one_mul _
    · rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, hmul, mul_one]
  · intro ell b nu
    have he : ell.val + 1 + (J - (ell.val + 1)) = J := by omega
    have hJ : (2 : ℕ) ^ (ell.val + 1) * 2 ^ (J - (ell.val + 1)) = 2 ^ J := by
      rw [← pow_add, he]
    have hr : (2 : ℝ) ^ ell.val * 2 * 2 ^ (J - (ell.val + 1)) = 2 ^ J := by
      rw [← pow_succ, ← pow_add, he]
    change (2 * b.val + nu.val) * 2 ^ (J - (ell.val + 1)) ≤ 2 ^ J ∧
      (((2 * b.val + nu.val) * 2 ^ (J - (ell.val + 1)) : ℕ) : ℝ) * h J = _
    constructor
    · rw [← hJ, pow_succ]
      apply Nat.mul_le_mul_right
      have hb := b.isLt
      have hn := nu.isLt
      omega
    · push_cast
      change (2 * (b.val : ℝ) + (nu.val : ℝ)) * 2 ^ (J - (ell.val + 1)) *
        ((2 : ℝ) ^ J)⁻¹ = ((b.val : ℝ) + (nu.val : ℝ) / 2) * ((2 : ℝ) ^ ell.val)⁻¹
      rw [← hr]
      field_simp
      <;> ring
  · intro he
    have hempty : IsEmpty (Fin J) := by subst J; infer_instance
    simp [detail]
  /- @proof-region region.target-node.session.e119e464a9b12423 end -/

end

end Statlib.Imported
