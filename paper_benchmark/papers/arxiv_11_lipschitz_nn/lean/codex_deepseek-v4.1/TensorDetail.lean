import Interpolation
import CenteredDifference
import Grid

set_option maxHeartbeats 4000000
open BigOperators

namespace LipschitzNN

/-! ## Linear coordinate interpolation operators -/

noncomputable def opILin {d : ℕ} (i : Fin d) (K : ℕ) :
    (E d → ℝ) →ₗ[ℝ] (E d → ℝ) where
  toFun := opI i K
  map_add' := by
    intro f g
    funext x
    simp only [opI_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c f
    funext x
    simp only [opI_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro m _
    ring

lemma opILin_apply {d : ℕ} (i : Fin d) (K : ℕ) (f : E d → ℝ) :
    opILin i K f = opI i K f := rfl

lemma updCoord_add_coord {d : ℕ} (i : Fin d) (v t : ℝ) (x : E d) :
    updCoord i v x + t • coord d i = updCoord i (v + t) x := by
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, updCoord_apply, coord_apply, smul_eq_mul]
  by_cases h : j = i
  · subst j
    simp
  · simp [h, add_zero]

lemma updCoord_sub_coord {d : ℕ} (i : Fin d) (v t : ℝ) (x : E d) :
    updCoord i v x - t • coord d i = updCoord i (v - t) x := by
  ext j
  simp only [PiLp.sub_apply, PiLp.smul_apply, updCoord_apply, coord_apply, smul_eq_mul]
  by_cases h : j = i
  · subst j
    simp
  · simp [h, sub_zero]

lemma centeredDelta_updCoord {d : ℕ} (i : Fin d) (h low mid high : ℝ) (f : E d → ℝ) (x : E d)
    (hvlow : low = mid - h / 2) (hvhigh : high = mid + h / 2) :
    centeredDelta d i h f (updCoord i mid x) =
      f (updCoord i mid x) - (1 / 2) * f (updCoord i low x) -
        (1 / 2) * f (updCoord i high x) := by
  unfold centeredDelta
  have hminus : updCoord i mid x - (h / 2) • coord d i = updCoord i low x := by
    rw [updCoord_sub_coord]
    congr 1
    linarith
  have hplus : updCoord i mid x + (h / 2) • coord d i = updCoord i high x := by
    rw [updCoord_add_coord]
    congr 1
    linarith
  rw [hminus, hplus]

noncomputable def opDeltaLin {d : ℕ} (i : Fin d) (l : ℕ) :
    (E d → ℝ) →ₗ[ℝ] (E d → ℝ) :=
  opILin i (2 ^ (l + 1)) - opILin i (2 ^ l)

lemma opDeltaLin_apply {d : ℕ} (i : Fin d) (l : ℕ) (f : E d → ℝ) :
    opDeltaLin i l f = opDelta i l f := by
  funext x
  rfl

/-! ## Univariate local forms of the interpolation and detail operators -/

lemma opI_local_scalar {d : ℕ} {i : Fin d} {K : ℕ} (hK : 0 < K)
    (f : E d → ℝ) {x : E d} (hx0 : 0 ≤ x.ofLp i) (hx1 : x.ofLp i ≤ 1)
    (a : Fin K) (ha0 : (a : ℝ) / (K : ℝ) ≤ x.ofLp i)
    (ha1 : x.ofLp i ≤ ((a : ℝ) + 1) / (K : ℝ)) :
    opI i K f x =
      (1 - ((K : ℝ) * x.ofLp i - (a : ℝ))) *
          f (updCoord i ((a : ℝ) / (K : ℝ)) x) +
        ((K : ℝ) * x.ofLp i - (a : ℝ)) *
          f (updCoord i (((a : ℝ) + 1) / (K : ℝ)) x) := by
  classical
  let z : ℝ := (K : ℝ) * x.ofLp i
  have hz0 : 0 ≤ z := mul_nonneg (by positivity) hx0
  have hzK : z ≤ (K : ℝ) := by
    have : (K : ℝ) * x.ofLp i ≤ (K : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hx1 (by positivity)
    simpa [z] using this
  have hza : (a : ℝ) ≤ z := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have h := mul_le_mul_of_nonneg_left ha0 (le_of_lt hKpos)
    have hdiv : (K : ℝ) * ((a : ℝ) / (K : ℝ)) = (a : ℝ) := by
      field_simp [ne_of_gt hKpos]
    simpa [z, hdiv] using h
  have hzb : z ≤ (a : ℝ) + 1 := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have h := mul_le_mul_of_nonneg_left ha1 (le_of_lt hKpos)
    have hdiv : (K : ℝ) * (((a : ℝ) + 1) / (K : ℝ)) = (a : ℝ) + 1 := by
      field_simp [ne_of_gt hKpos]
    simpa [z, hdiv] using h
  have hterm : ∀ m : Fin (K + 1),
      f (updCoord i ((m : ℝ) / (K : ℝ)) x) * tent (z - (m : ℝ)) =
        if m.val = a.val then
          f (updCoord i ((a : ℝ) / (K : ℝ)) x) * (1 - (z - (a : ℝ)))
        else if m.val = a.val + 1 then
          f (updCoord i (((a : ℝ) + 1) / (K : ℝ)) x) * (z - (a : ℝ))
        else 0 := by
    intro m
    by_cases hm0 : m.val = a.val
    · rw [if_pos hm0]
      have hmcast : (m : ℝ) = (a : ℝ) := by exact_mod_cast hm0
      have ht0 : 0 ≤ z - (m : ℝ) := by rw [hmcast]; linarith
      have ht1 : z - (m : ℝ) ≤ 1 := by rw [hmcast]; linarith
      rw [tent_eq_one_sub ht0 ht1]
      have hupd : updCoord i ((m : ℝ) / (K : ℝ)) x =
          updCoord i ((a : ℝ) / (K : ℝ)) x := by rw [hm0]
      rw [hupd, hmcast]
    · rw [if_neg hm0]
      by_cases hm1 : m.val = a.val + 1
      · rw [if_pos hm1]
        have hmcast : (m : ℝ) = (a : ℝ) + 1 := by exact_mod_cast hm1
        have ht : z - (m : ℝ) = (z - (a : ℝ)) - 1 := by rw [hmcast]; ring
        rw [ht, tent_eq_of_mem_Icc (by linarith) (by linarith) |>.2]
        have hupd : updCoord i ((m : ℝ) / (K : ℝ)) x =
            updCoord i (((a : ℝ) + 1) / (K : ℝ)) x := by
          rw [hm1]
          congr 1
          push_cast
          rfl
        rw [hupd]
      · rw [if_neg hm1]
        have hmne : (m : ℝ) ≠ (a : ℝ) ∧ (m : ℝ) ≠ (a : ℝ) + 1 := by
          constructor
          · intro h; apply hm0; exact_mod_cast h
          · intro h; apply hm1; exact_mod_cast h
        have habs : 1 ≤ |z - (m : ℝ)| := by
          rcases lt_or_gt_of_ne (by intro h; apply hm0; exact_mod_cast h) with hlt | hgt
          · have : (m : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (by omega : m.val + 1 ≤ a.val)
            have hle : (m : ℝ) ≤ (a : ℝ) - 1 := by linarith
            rw [abs_of_nonneg (by linarith)]
            linarith
          · have : (a : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (by omega : a.val + 2 ≤ m.val)
            rw [abs_of_nonpos (by linarith)]
            linarith
        rw [tent_eq_zero_of_abs_ge_one habs]
        ring
  rw [opI_apply]
  rw [Finset.sum_congr rfl (fun m _ => hterm m)]
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ =>
    if m = a.val then
      f (updCoord i ((a : ℝ) / (K : ℝ)) x) * (1 - (z - (a : ℝ)))
    else if m = a.val + 1 then
      f (updCoord i (((a : ℝ) + 1) / (K : ℝ)) x) * (z - (a : ℝ))
    else 0) (K + 1)]
  have hmem0 : a.val ∈ Finset.range (K + 1) := by simp
  have hmem1 : a.val + 1 ∈ Finset.range (K + 1) := by
    simp
  have hsplit : ∀ m : ℕ,
      (if m = a.val then
        f (updCoord i ((a : ℝ) / (K : ℝ)) x) * (1 - (z - (a : ℝ)))
      else if m = a.val + 1 then
        f (updCoord i (((a : ℝ) + 1) / (K : ℝ)) x) * (z - (a : ℝ))
      else 0) =
      (if m = a.val then
        f (updCoord i ((a : ℝ) / (K : ℝ)) x) * (1 - (z - (a : ℝ))) else 0) +
      (if m = a.val + 1 then
        f (updCoord i (((a : ℝ) + 1) / (K : ℝ)) x) * (z - (a : ℝ)) else 0) := by
    intro m
    by_cases h0 : m = a.val
    · simp [h0]
    · simp [h0]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hmem0,
    Finset.sum_ite_eq', if_pos hmem1]
  ring

lemma opDelta_cell_eq_centered {d : ℕ} {i : Fin d} {K : ℕ} (hK : 0 < K)
    (f : E d → ℝ) {x : E d} (hx0 : 0 ≤ x.ofLp i) (hx1 : x.ofLp i ≤ 1)
    (a : Fin K) (ha0 : (a : ℝ) / (K : ℝ) ≤ x.ofLp i)
    (ha1 : x.ofLp i ≤ ((a : ℝ) + 1) / (K : ℝ)) :
    opI i (2 * K) f x - opI i K f x =
      centeredDelta d i (1 / (K : ℝ)) f
          (updCoord i (((a : ℝ) + (1 / 2 : ℝ)) / (K : ℝ)) x) *
        tent (((2 * K : ℕ) : ℝ) * x.ofLp i - (2 * (a : ℝ) + 1)) := by
  classical
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let F0 : ℝ := f (updCoord i ((a : ℝ) / (K : ℝ)) x)
  let F1 : ℝ := f (updCoord i (((a : ℝ) + 1) / (K : ℝ)) x)
  let Fm : ℝ := f (updCoord i (((a : ℝ) + (1 / 2 : ℝ)) / (K : ℝ)) x)
  let t : ℝ := (K : ℝ) * x.ofLp i - (a : ℝ)
  have ht0 : 0 ≤ t := by
    dsimp [t]
    have := mul_le_mul_of_nonneg_left ha0 hKpos.le
    have hdiv : (K : ℝ) * ((a : ℝ) / (K : ℝ)) = (a : ℝ) := by
      field_simp [ne_of_gt hKpos]
    linarith
  have ht1 : t ≤ 1 := by
    dsimp [t]
    have := mul_le_mul_of_nonneg_left ha1 hKpos.le
    have hdiv : (K : ℝ) * (((a : ℝ) + 1) / (K : ℝ)) = (a : ℝ) + 1 := by
      field_simp [ne_of_gt hKpos]
    linarith
  have hcoarse : opI i K f x = (1 - t) * F0 + t * F1 := by
    have h := opI_local_scalar (i := i) hK f hx0 hx1 a ha0 ha1
    simpa [F0, F1, t] using h
  have hcent : centeredDelta d i (1 / (K : ℝ)) f
      (updCoord i (((a : ℝ) + (1 / 2 : ℝ)) / (K : ℝ)) x) =
      Fm - (1 / 2) * F0 - (1 / 2) * F1 := by
    have h1 : ((a : ℝ) / (K : ℝ)) =
        (((a : ℝ) + (1 / 2 : ℝ)) / (K : ℝ)) - (1 / (K : ℝ)) / 2 := by
      field_simp [ne_of_gt hKpos]; ring
    have h2 : (((a : ℝ) + 1) / (K : ℝ)) =
        (((a : ℝ) + (1 / 2 : ℝ)) / (K : ℝ)) + (1 / (K : ℝ)) / 2 := by
      field_simp [ne_of_gt hKpos]; ring
    have hc := centeredDelta_updCoord (d := d) i (1 / (K : ℝ))
      ((a : ℝ) / (K : ℝ)) (((a : ℝ) + (1 / 2 : ℝ)) / (K : ℝ))
      (((a : ℝ) + 1) / (K : ℝ)) f x h1 h2
    simpa [F0, F1, Fm] using hc
  have htwoK : (0 : ℝ) < ((2 * K : ℕ) : ℝ) := by positivity
  by_cases ht : t ≤ (1 / 2 : ℝ)
  · let b : Fin (2 * K) := ⟨2 * a.val, by omega⟩
    have hb0 : ((b : ℕ) : ℝ) = 2 * (a : ℝ) := by
      dsimp [b]
      norm_num [Nat.cast_mul]
    have hbdiv : ((b : ℝ) / ((2 * K : ℕ) : ℝ)) = (a : ℝ) / (K : ℝ) := by
      rw [hb0]
      norm_num only [Nat.cast_mul, Nat.cast_ofNat]
      field_simp [ne_of_gt hKpos]
    have hb1div : (((b : ℝ) + 1) / ((2 * K : ℕ) : ℝ)) =
        ((a : ℝ) + (1 / 2 : ℝ)) / (K : ℝ) := by
      rw [hb0]
      norm_num only [Nat.cast_mul, Nat.cast_ofNat]
      field_simp [ne_of_gt hKpos]
    have hfine0 : ((b : ℝ) / ((2 * K : ℕ) : ℝ)) ≤ x.ofLp i := by
      rwa [hbdiv]
    have hfine1 : x.ofLp i ≤ (((b : ℝ) + 1) / ((2 * K : ℕ) : ℝ)) := by
      rw [hb1div]
      dsimp [t] at ht
      apply (le_div_iff₀ hKpos).2
      nlinarith [hKpos, ht]
    have hfine := opI_local_scalar (i := i) (K := 2 * K) (by omega) f hx0 hx1 b
      hfine0 hfine1
    have hfine' : opI i (2 * K) f x = (1 - 2 * t) * F0 + (2 * t) * Fm := by
      have hprod : ((2 * K : ℕ) : ℝ) * x.ofLp i = 2 * t + 2 * (a : ℝ) := by
        dsimp [t]
        norm_num only [Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hfine, hprod, hbdiv, hb1div, hb0]
      ring
    have htent : tent (((2 * K : ℕ) : ℝ) * x.ofLp i - (2 * (a : ℝ) + 1)) = 2 * t := by
      have harg : (((2 * K : ℕ) : ℝ) * x.ofLp i - (2 * (a : ℝ) + 1)) = 2 * t - 1 := by
        dsimp [t]
        norm_num only [Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [harg]
      exact tent_two_mul_sub_one_le_half ht0 ht
    rw [hfine', hcoarse, hcent, htent]
    ring
  · have htge : (1 / 2 : ℝ) ≤ t := le_of_lt (lt_of_not_ge ht)
    let b : Fin (2 * K) := ⟨2 * a.val + 1, by omega⟩
    have hb0 : ((b : ℕ) : ℝ) = 2 * (a : ℝ) + 1 := by
      dsimp [b]
      norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    have hbdiv : ((b : ℝ) / ((2 * K : ℕ) : ℝ)) =
        ((a : ℝ) + (1 / 2 : ℝ)) / (K : ℝ) := by
      rw [hb0]
      norm_num only [Nat.cast_mul, Nat.cast_ofNat]
      field_simp [ne_of_gt hKpos]
    have hb1div : (((b : ℝ) + 1) / ((2 * K : ℕ) : ℝ)) =
        ((a : ℝ) + 1) / (K : ℝ) := by
      rw [hb0]
      norm_num only [Nat.cast_mul, Nat.cast_ofNat]
      field_simp [ne_of_gt hKpos]
      ring
    have hfine0 : ((b : ℝ) / ((2 * K : ℕ) : ℝ)) ≤ x.ofLp i := by
      rw [hbdiv]
      dsimp [t] at htge
      apply (div_le_iff₀ hKpos).2
      nlinarith [hKpos, htge]
    have hfine1 : x.ofLp i ≤ (((b : ℝ) + 1) / ((2 * K : ℕ) : ℝ)) := by
      rwa [hb1div]
    have hfine := opI_local_scalar (i := i) (K := 2 * K) (by omega) f hx0 hx1 b
      hfine0 hfine1
    have hfine' : opI i (2 * K) f x = (2 - 2 * t) * Fm + (2 * t - 1) * F1 := by
      have hprod : ((2 * K : ℕ) : ℝ) * x.ofLp i = 2 * t + 2 * (a : ℝ) := by
        dsimp [t]
        norm_num only [Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hfine, hprod, hbdiv, hb1div, hb0]
      ring
    have htent : tent (((2 * K : ℕ) : ℝ) * x.ofLp i - (2 * (a : ℝ) + 1)) = 2 - 2 * t := by
      have harg : (((2 * K : ℕ) : ℝ) * x.ofLp i - (2 * (a : ℝ) + 1)) = 2 * t - 1 := by
        dsimp [t]
        norm_num only [Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [harg]
      exact tent_two_mul_sub_one_ge_half ht0 htge ht1
    rw [hfine', hcoarse, hcent, htent]
    ring

end LipschitzNN
