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
theorem polarized_square_deficit_715b0ed9 : ∀ (delta : ℝ) (hdelta : 0 < delta) (f : ℝ → ℝ)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (hinterp : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      f t = t ^ 2 + delta ^ 2 * Int.fract (t / delta) * (1 - Int.fract (t / delta))),
    ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      2 * f ((x + y) / 2) - 2 * f (x / 2) - 2 * f (y / 2) ∈
        Set.Icc (max 0 (x * y - delta ^ 2)) (x * y) := by
  /- @proof-region region.target-node.session.31c9bc32196c4576 begin -/
  intro delta hdelta f hconv hinterp x y hx hy
  let a : ℝ := x / 2
  let b : ℝ := y / 2
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := by
    change 0 ≤ a ∧ a ≤ 1
    exact ⟨by dsimp [a]; linarith [hx.1], by dsimp [a]; linarith [hx.2]⟩
  have hb : b ∈ Set.Icc (0 : ℝ) 1 := by
    change 0 ≤ b ∧ b ≤ 1
    exact ⟨by dsimp [b]; linarith [hy.1], by dsimp [b]; linarith [hy.2]⟩
  have hab : a + b ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨add_nonneg ha.1 hb.1, by dsimp [a, b]; linarith [hx.2, hy.2]⟩
  have hsplit : (x + y) / 2 = a + b := by dsimp [a, b]; ring
  rw [hsplit]
  change max 0 (x * y - delta ^ 2) ≤ 2 * f (a + b) - 2 * f a - 2 * f b ∧
    2 * f (a + b) - 2 * f a - 2 * f b ≤ x * y
  have hz : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num [Set.mem_Icc]
  have hf0 : f 0 = 0 := by rw [hinterp 0 hz]; simp [Int.fract_zero]
  have hsuper : f a + f b ≤ f (a + b) := by
    by_cases hs : a + b = 0
    · have ha0 : a = 0 := by linarith [ha.1, hb.1]
      have hb0 : b = 0 := by linarith [ha.1, hb.1]
      rw [hs, ha0, hb0, hf0]
      norm_num
    · have hspos : 0 < a + b := lt_of_le_of_ne hab.1 (Ne.symm hs)
      have hscale (z : ℝ) (hz0 : 0 ≤ z) (hzs : z ≤ a + b) :
          f z ≤ (z / (a + b)) * f (a + b) := by
        have hw0 : 0 ≤ z / (a + b) := by positivity
        have hw1 : 0 ≤ 1 - z / (a + b) := by
          have hcancel := div_mul_cancel₀ z hs
          by_contra! hneg
          have hprod := mul_lt_mul_of_pos_right hneg hspos
          nlinarith
        have hc := hconv.2 hab hz hw0 hw1 (by ring)
        change f (z / (a + b) * (a + b) + (1 - z / (a + b)) * 0) ≤
          z / (a + b) * f (a + b) + (1 - z / (a + b)) * f 0 at hc
        simpa [div_mul_cancel₀ z hs, hf0] using hc
      calc
        f a + f b ≤ (a / (a + b)) * f (a + b) + (b / (a + b)) * f (a + b) :=
          add_le_add (hscale a ha.1 (by linarith [hb.1])) (hscale b hb.1 (by linarith [ha.1]))
        _ = f (a + b) := by field_simp [hs]
  have hP0 : 0 ≤ 2 * f (a + b) - 2 * f a - 2 * f b := by linarith
  let v : ℝ := Int.fract (a / delta)
  let w : ℝ := Int.fract (b / delta)
  let g (r : ℝ) : ℝ := r * (1 - r)
  have hv0 : 0 ≤ v := Int.fract_nonneg _
  have hw0 : 0 ≤ w := Int.fract_nonneg _
  have hv1 : v < 1 := Int.fract_lt_one _
  have hw1 : w < 1 := Int.fract_lt_one _
  let k : ℤ := Int.floor (a / delta) + Int.floor (b / delta)
  have hk : (a + b) / delta - (v + w) = (k : ℝ) := by
    dsimp only [k]
    rw [Int.cast_add]
    have hva : v + (Int.floor (a / delta) : ℝ) = a / delta := Int.fract_add_floor _
    have hwb : w + (Int.floor (b / delta) : ℝ) = b / delta := Int.fract_add_floor _
    rw [show (a + b) / delta = a / delta + b / delta by ring]
    linarith only [hva, hwb]
  have hbound (u t : ℝ) (hu : 0 ≤ u) (ht : 0 ≤ t) (hut : u + t ≤ 1) :
      0 ≤ 4 * u * t ∧ 4 * u * t ≤ 1 := by
    constructor
    · positivity
    · have hprod : 0 ≤ (1 - (u + t)) * (1 + (u + t)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith only [hprod, sq_nonneg (u - t)]
  have hgap : 0 ≤ 2 * (g v + g w - g (Int.fract ((a + b) / delta))) ∧
      2 * (g v + g w - g (Int.fract ((a + b) / delta))) ≤ 1 := by
    by_cases hc : v + w < 1
    · have hq : Int.fract ((a + b) / delta) = v + w :=
        Int.fract_eq_iff.mpr ⟨add_nonneg hv0 hw0, hc, ⟨k, hk⟩⟩
      rw [hq, show 2 * (g v + g w - g (v + w)) = 4 * v * w by dsimp [g]; ring]
      exact hbound v w hv0 hw0 hc.le
    · have hq : Int.fract ((a + b) / delta) = v + w - 1 := by
        apply Int.fract_eq_iff.mpr
        refine ⟨by linarith, by linarith, k + 1, ?_⟩
        push_cast
        linarith only [hk]
      rw [hq, show 2 * (g v + g w - g (v + w - 1)) = 4 * (1 - v) * (1 - w) by
        dsimp [g]; ring]
      exact hbound (1 - v) (1 - w) (by linarith) (by linarith) (by linarith)
  have hid : x * y - (2 * f (a + b) - 2 * f a - 2 * f b) =
      delta ^ 2 * (2 * (g v + g w - g (Int.fract ((a + b) / delta)))) := by
    rw [hinterp _ hab, hinterp _ ha, hinterp _ hb]
    dsimp [g, v, w, a, b]
    ring
  have hl := mul_nonneg (sq_nonneg delta) hgap.1
  have hu := mul_le_mul_of_nonneg_left hgap.2 (sq_nonneg delta)
  rw [← hid] at hl hu
  have hPlo : x * y - delta ^ 2 ≤ 2 * f (a + b) - 2 * f a - 2 * f b := by linarith
  exact ⟨by simpa using And.intro hP0 hPlo, by linarith⟩
  /- @proof-region region.target-node.session.31c9bc32196c4576 end -/

end Statlib.Imported
