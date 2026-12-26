import ProverJobs.job_paper_80d10284ed5441ab944c8ea56e6519a0.Vocabulary
import ProverJobs.job_paper_80d10284ed5441ab944c8ea56e6519a0.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem dyadic_square_refinement_8a1c7d28 : let a : ℕ → ℝ := fun i => ((2 : ℝ) ^ i)⁻¹
    let f : ℕ → ℝ → ℝ := fun i t =>
      let r : ℝ := Int.fract (t / a i)
      t ^ (2 : ℕ) + (a i) ^ (2 : ℕ) * r * (1 - r)
    
    let tent : ℕ → ℝ → ℝ :=
      Nat.rec (motive := fun _ => ℝ → ℝ)
        (fun t : ℝ => (1 : ℝ) / 2 - |t - (1 : ℝ) / 2|)
        (fun (n : ℕ) (prev : ℝ → ℝ) (t : ℝ) =>
          a (n + 1) / 2 - |prev t - a (n + 1) / 2|)
    let I : Set ℝ := Set.Icc 0 1
    (∀ i : ℕ, ConvexOn ℝ I (f i)) ∧
      (∀ i : ℕ, Set.MapsTo (f i) I I) ∧
      (∀ t : ℝ, t ∈ I → f 0 t = t) ∧
      (∀ (n : ℕ) (t : ℝ), t ∈ I → f (n + 1) t = f n t - a (n + 1) * tent n t) := by
  /- @proof-region region.target-node.session.90a8fb714d861f8d begin -/
  intro a f tent I
  have ap (i : ℕ) : 0 < a i := by
    dsimp [a]
    positivity
  have a0 : a 0 = 1 := by norm_num [a]
  have ah (i : ℕ) : a (i + 1) = a i / 2 := by
    dsimp [a]
    rw [pow_succ]
    field_simp
  let L (i : ℕ) (j : ℤ) (t : ℝ) := (2 * (j : ℝ) + 1) * a i * t - (j : ℝ) * ((j : ℝ) + 1) * (a i)^2
  have cell (i : ℕ) (j : ℤ) (t : ℝ) (hl : (j : ℝ) * a i ≤ t)
      (hr : t ≤ ((j : ℝ) + 1) * a i) : f i t = L i j t := by
    change t^2 + (a i)^2 * Int.fract (t / a i) * (1 - Int.fract (t / a i)) = L i j t
    rcases lt_or_eq_of_le hr with h | h
    · have hf : ⌊t / a i⌋ = j := Int.floor_eq_iff.mpr
        ⟨(le_div_iff₀ (ap i)).mpr hl, (div_lt_iff₀ (ap i)).mpr h⟩
      simp only [Int.fract, hf, L]
      field_simp [(ap i).ne']
      <;> ring
    · have hd : t / a i = ((j + 1 : ℤ) : ℝ) := by
        rw [Int.cast_add, Int.cast_one, h]
        field_simp [(ap i).ne']
      rw [hd, Int.fract_intCast]
      simp only [L]
      rw [h]
      ring
  have floorCell (i : ℕ) (t : ℝ) :
      (↑⌊t / a i⌋ : ℝ) * a i ≤ t ∧ t ≤ ((↑⌊t / a i⌋ : ℝ) + 1) * a i :=
    ⟨(le_div_iff₀ (ap i)).mp (Int.floor_le _),
      ((div_lt_iff₀ (ap i)).mp (Int.lt_floor_add_one _)).le⟩
  have dom (i : ℕ) (k : ℤ) (t : ℝ) : L i k t ≤ f i t := by
    let j : ℤ := ⌊t / a i⌋
    obtain ⟨hl, hr⟩ := floorCell i t
    change (j : ℝ) * a i ≤ t at hl
    change t ≤ ((j : ℝ) + 1) * a i at hr
    rw [cell i j t hl hr]
    have hd : L i j t - L i k t =
        ((j : ℝ) - k) * a i * (2 * t - ((j : ℝ) + k + 1) * a i) := by
      dsimp [L]
      ring
    apply sub_nonneg.mp
    rw [hd]
    rcases lt_trichotomy k j with h | h | h
    · have hk : (k : ℝ) + 1 ≤ j := by
        exact_mod_cast (show k + 1 ≤ j by omega)
      have hjk : (k : ℝ) ≤ j := by linarith
      have hm := mul_le_mul_of_nonneg_right hk (ap i).le
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hjk) (ap i).le) (by linarith)
    · rw [h]
      simp
    · have hk : (j : ℝ) + 1 ≤ k := by
        exact_mod_cast (show j + 1 ≤ k by omega)
      have hjk : (j : ℝ) ≤ k := by linarith
      have hm := mul_le_mul_of_nonneg_right hk (ap i).le
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hjk) (ap i).le) (by linarith)
  have cv (i : ℕ) : ConvexOn ℝ I (f i) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy u v hu hv huv
    change f i (u * x + v * y) ≤ u * f i x + v * f i y
    let t := u * x + v * y
    let j : ℤ := ⌊t / a i⌋
    obtain ⟨hl, hr⟩ := floorCell i t
    change f i t ≤ _
    rw [cell i j t hl hr]
    have hL : L i j t = u * L i j x + v * L i j y := by
      dsimp [t, L]
      linear_combination ((j : ℝ) * ((j : ℝ) + 1) * (a i)^2) * huv
    rw [hL]
    exact add_le_add (mul_le_mul_of_nonneg_left (dom i j x) hu)
      (mul_le_mul_of_nonneg_left (dom i j y) hv)
  have zeroVal (i : ℕ) : f i 0 = 0 := by
    change (0 : ℝ)^2 + (a i)^2 * Int.fract (0 / a i) * (1 - Int.fract (0 / a i)) = 0
    have hz : Int.fract (0 : ℝ) = 0 := by exact_mod_cast (Int.fract_intCast (R := ℝ) 0)
    simp [hz]
  have oneVal (i : ℕ) : f i 1 = 1 := by
    change (1 : ℝ)^2 + (a i)^2 * Int.fract (1 / a i) * (1 - Int.fract (1 / a i)) = 1
    have hd : (1 : ℝ) / a i = ((2 ^ i : ℤ) : ℝ) := by
      simp [a]
    rw [hd, Int.fract_intCast]
    ring
  have maps (i : ℕ) : Set.MapsTo (f i) I I := by
    intro t ht
    change 0 ≤ t ∧ t ≤ 1 at ht
    change 0 ≤ f i t ∧ f i t ≤ 1
    constructor
    · change 0 ≤ t^2 + (a i)^2 * Int.fract (t / a i) * (1 - Int.fract (t / a i))
      exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _)
        (Int.fract_nonneg _)) (sub_nonneg.mpr (Int.fract_lt_one _).le))
    · have h := (cv i).2 (show (0 : ℝ) ∈ I from ⟨by norm_num, by norm_num⟩)
          (show (1 : ℝ) ∈ I from ⟨by norm_num, by norm_num⟩)
          (sub_nonneg.mpr ht.2) ht.1 (show 1 - t + t = 1 by ring)
      change f i ((1 - t) * 0 + t * 1) ≤ (1 - t) * f i 0 + t * f i 1 at h
      simp only [zeroVal, oneVal, mul_zero, mul_one, zero_add] at h
      exact h.trans ht.2
  have base (t : ℝ) (ht : t ∈ I) : f 0 t = t := by
    change 0 ≤ t ∧ t ≤ 1 at ht
    rw [cell 0 0 t (by simpa using ht.1) (by simpa [a0] using ht.2)]
    norm_num [L, a0]
  let T (r : ℝ) := 1 / 2 - |r - 1 / 2|
  have dbl (u : ℝ) :
      T (Int.fract (2 * u)) = 1 / 2 - |2 * T (Int.fract u) - 1 / 2| ∧
      Int.fract u * (1 - Int.fract u) - Int.fract (2 * u) * (1 - Int.fract (2 * u)) / 4 =
        T (Int.fract u) / 2 := by
    let j : ℤ := ⌊u⌋
    let r := Int.fract u
    have hu : u = (j : ℝ) + r := by
      change u = (↑⌊u⌋ : ℝ) + (u - ↑⌊u⌋)
      ring
    have r0 : 0 ≤ r := Int.fract_nonneg u
    have r1 : r < 1 := Int.fract_lt_one u
    change T (Int.fract (2 * u)) = 1 / 2 - |2 * T r - 1 / 2| ∧
      r * (1 - r) - Int.fract (2 * u) * (1 - Int.fract (2 * u)) / 4 = T r / 2
    by_cases h : r < 1 / 2
    · have hs : Int.fract (2 * u) = 2 * r := by
        calc
          Int.fract (2 * u) = Int.fract (2 * r + ((j + j : ℤ) : ℝ)) := by
            congr 1
            rw [Int.cast_add]
            linarith only [hu]
          _ = Int.fract (2 * r) := Int.fract_add_intCast _ _
          _ = 2 * r := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      have hT : T r = r := by
        dsimp [T]
        rw [abs_of_nonpos (by linarith only [h] : r - 1 / 2 ≤ 0)]
        ring
      rw [hs, hT]
      exact ⟨rfl, by ring⟩
    · have hs : Int.fract (2 * u) = 2 * r - 1 := by
        calc
          Int.fract (2 * u) = Int.fract ((2 * r - 1) + ((j + j + 1 : ℤ) : ℝ)) := by
            congr 1
            rw [Int.cast_add, Int.cast_add, Int.cast_one]
            linarith only [hu]
          _ = Int.fract (2 * r - 1) := Int.fract_add_intCast _ _
          _ = 2 * r - 1 := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      have hT : T r = 1 - r := by
        dsimp [T]
        rw [abs_of_nonneg (by linarith : 0 ≤ r - 1 / 2)]
        ring
      rw [hs, hT]
      constructor
      · dsimp [T]
        rw [show 2 * r - 1 - 1 / 2 = -(2 * (1 - r) - 1 / 2) by ring, abs_neg]
      · ring
  have scale (n : ℕ) (t : ℝ) : t / a (n + 1) = 2 * (t / a n) := by
    rw [ah]
    field_simp [(ap n).ne']
    <;> ring
  have tentForm (t : ℝ) (ht : t ∈ I) (n : ℕ) :
      tent n t = a n * T (Int.fract (t / a n)) := by
    induction n with
    | zero =>
      change T t = a 0 * T (Int.fract (t / a 0))
      simp only [a0, div_one, one_mul]
      change 0 ≤ t ∧ t ≤ 1 at ht
      rcases lt_or_eq_of_le ht.2 with h | h
      · rw [Int.fract_eq_self.mpr ⟨ht.1, h⟩]
      · rw [h, Int.fract_one]
        norm_num [T, abs_of_nonneg, abs_of_nonpos]
    | succ n ih =>
      change a (n + 1) / 2 - |tent n t - a (n + 1) / 2| =
        a (n + 1) * T (Int.fract (t / a (n + 1)))
      rw [ih, scale, (dbl (t / a n)).1]
      rw [show a n * T (Int.fract (t / a n)) - a (n + 1) / 2 =
        a (n + 1) * (2 * T (Int.fract (t / a n)) - 1 / 2) by rw [ah]; ring]
      rw [abs_mul, abs_of_nonneg (ap (n + 1)).le]
      ring
  refine ⟨cv, maps, base, ?_⟩
  intro n t ht
  rw [tentForm t ht n]
  let r := Int.fract (t / a n)
  let s := Int.fract (2 * (t / a n))
  change t^2 + (a (n + 1))^2 * Int.fract (t / a (n + 1)) * (1 - Int.fract (t / a (n + 1))) =
    t^2 + (a n)^2 * r * (1 - r) - a (n + 1) * (a n * T r)
  rw [scale]
  change t^2 + (a (n + 1))^2 * s * (1 - s) =
    t^2 + (a n)^2 * r * (1 - r) - a (n + 1) * (a n * T r)
  have h : r * (1 - r) - s * (1 - s) / 4 = T r / 2 := (dbl (t / a n)).2
  rw [ah]
  linear_combination -(a n)^2 * h
  /- @proof-region region.target-node.session.90a8fb714d861f8d end -/

end Statlib.Imported
