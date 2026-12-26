import Grid
import CenteredDifference
import ScratchCheck
import CrossDetail

set_option maxHeartbeats 2000000
open BigOperators
open scoped BigOperators

namespace LipschitzNN

/-! ## Coordinate updates and one-dimensional hat interpolation -/

/-- Replace coordinate `i` of `x` by `v`. -/
noncomputable def updCoord {d : ℕ} (i : Fin d) (v : ℝ) (x : E d) : E d :=
  WithLp.toLp 2 (Function.update (fun j => x.ofLp j) i v)

@[simp] lemma updCoord_apply {d : ℕ} (i : Fin d) (v : ℝ) (x : E d) (j : Fin d) :
    (updCoord i v x).ofLp j = if j = i then v else x.ofLp j := by
  by_cases h : j = i
  · subst h
    simp [updCoord]
  · simp [updCoord, h]

@[simp] lemma updCoord_self {d : ℕ} (i : Fin d) (v : ℝ) (x : E d) :
    (updCoord i v x).ofLp i = v := by
  simp [updCoord]

lemma updCoord_of_ne {d : ℕ} {i j : Fin d} (hij : j ≠ i) (v : ℝ) (x : E d) :
    (updCoord i v x).ofLp j = x.ofLp j := by
  simp [updCoord, hij]

lemma updCoord_mem_cube {d : ℕ} {i : Fin d} {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {x : E d} (hx : x ∈ cube d) : updCoord i v x ∈ cube d := by
  intro j
  by_cases hji : j = i
  · subst j; simpa using ⟨hv0, hv1⟩
  · simp [updCoord, hji, hx j]

/-- One-dimensional hat interpolation in coordinate `i` at resolution `K`. -/
noncomputable def opI {d : ℕ} (i : Fin d) (K : ℕ) (f : E d → ℝ) : E d → ℝ :=
  fun x => ∑ m : Fin (K + 1),
    f (updCoord i ((m : ℝ) / (K : ℝ)) x) * tent ((K : ℝ) * x.ofLp i - (m : ℝ))

/-- Level-`m` (`K = 2^m`) one-dimensional hat interpolation in coordinate `i`. -/
noncomputable def opILevel {d : ℕ} (i : Fin d) (m : ℕ) (f : E d → ℝ) : E d → ℝ :=
  opI i (2 ^ m) f

/-- One-dimensional detail operator at level `m`. -/
noncomputable def opDelta {d : ℕ} (i : Fin d) (m : ℕ) (f : E d → ℝ) : E d → ℝ :=
  fun x => opILevel i (m + 1) f x - opILevel i m f x

lemma opI_apply {d : ℕ} (i : Fin d) (K : ℕ) (f : E d → ℝ) (x : E d) :
    opI i K f x = ∑ m : Fin (K + 1),
      f (updCoord i ((m : ℝ) / (K : ℝ)) x) *
        tent ((K : ℝ) * x.ofLp i - (m : ℝ)) := rfl

lemma opILevel_apply {d : ℕ} (i : Fin d) (m : ℕ) (f : E d → ℝ) (x : E d) :
    opILevel i m f x = opI i (2 ^ m) f x := rfl

lemma opDelta_apply {d : ℕ} (i : Fin d) (m : ℕ) (f : E d → ℝ) (x : E d) :
    opDelta i m f x = opILevel i (m + 1) f x - opILevel i m f x := rfl

/-! ## Elementary facts about tents -/

lemma tent_eq_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : tent t = 1 - t := by
  unfold tent
  rw [abs_of_nonneg ht0]
  exact max_eq_left (by linarith)

lemma tent_eq_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    tent t = 1 - t ∧ tent (t - 1) = t := by
  constructor
  · exact tent_eq_one_sub ht0 ht1
  · unfold tent
    have hle : t - 1 ≤ 0 := by linarith
    rw [abs_of_nonpos hle]
    have hmax : max (1 - (1 - t)) 0 = t := by
      rw [show 1 - (1 - t) = t by ring]
      exact max_eq_left ht0
    rwa [show -(t - 1) = 1 - t by ring]

lemma tent_eq_zero_of_abs_ge_one {z : ℝ} (hz : 1 ≤ |z|) : tent z = 0 := by
  unfold tent
  have : 1 - |z| ≤ 0 := by linarith
  rw [max_eq_right this]

lemma tent_eq_zero_of_le_m1 {z : ℝ} (hz : z ≤ -1) : tent z = 0 := by
  apply tent_eq_zero_of_abs_ge_one
  rw [abs_of_nonpos (by linarith)]
  linarith

lemma tent_eq_zero_of_ge_one {z : ℝ} (hz : 1 ≤ z) : tent z = 0 := by
  apply tent_eq_zero_of_abs_ge_one
  rw [abs_of_nonneg (by linarith)]
  exact hz

lemma tent_two_mul_le_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    tent (2 * t) = 1 - 2 * t := by
  unfold tent
  have h0 : 0 ≤ 2 * t := by linarith
  rw [abs_of_nonneg h0]
  exact max_eq_left (by linarith)

lemma tent_two_mul_sub_one_le_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    tent (2 * t - 1) = 2 * t := by
  unfold tent
  have hle : 2 * t - 1 ≤ 0 := by linarith
  rw [abs_of_nonpos hle]
  rw [show 1 - -(2 * t - 1) = 2 * t by ring]
  exact max_eq_left (by linarith)

lemma tent_two_mul_sub_two_le_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    tent (2 * t - 2) = 0 := by
  apply tent_eq_zero_of_le_m1
  linarith

lemma tent_two_mul_ge_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 1) :
    tent (2 * t) = 0 := by
  apply tent_eq_zero_of_ge_one
  linarith

lemma tent_two_mul_sub_one_ge_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 1) :
    tent (2 * t - 1) = 2 - 2 * t := by
  unfold tent
  have h0 : 0 ≤ 2 * t - 1 := by linarith
  rw [abs_of_nonneg h0]
  rw [show 1 - (2 * t - 1) = 2 - 2 * t by ring]
  exact max_eq_left (by linarith)

lemma tent_two_mul_sub_two_ge_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 1) :
    tent (2 * t - 2) = 2 * t - 1 := by
  unfold tent
  have hle : 2 * t - 2 ≤ 0 := by linarith
  rw [abs_of_nonpos hle]
  rw [show 1 - -(2 * t - 2) = 2 * t - 1 by ring]
  exact max_eq_left (by linarith)

lemma tentV_eq_max_dist {h : ℝ} (a : ℕ) (z : ℝ) :
    Scan.tentV h a z = max (h / 2 - |z - Scan.tentMid h a|) 0 := by
  unfold Scan.tentV Scan.tentRaw
  by_cases hle : z ≤ Scan.tentMid h a
  · have h1 : z - Scan.tentMid h a ≤ 0 := sub_nonpos.mpr hle
    have h2 : 0 ≤ Scan.tentMid h a - z := sub_nonneg.mpr hle
    rw [max_eq_right h1, max_eq_left h2]
    have habs : |z - Scan.tentMid h a| = Scan.tentMid h a - z := by
      rw [abs_of_nonpos h1]
      ring
    rw [habs]
    ring_nf
  · have hge : Scan.tentMid h a ≤ z := le_of_not_ge hle
    have h1 : 0 ≤ z - Scan.tentMid h a := sub_nonneg.mpr hge
    have h2 : Scan.tentMid h a - z ≤ 0 := sub_nonpos.mpr hge
    rw [max_eq_left h1, max_eq_right h2]
    have habs : |z - Scan.tentMid h a| = z - Scan.tentMid h a :=
      abs_of_nonneg h1
    rw [habs]
    ring

lemma tentV_eq_half_mul_tent {h : ℝ} (hh : 0 < h) (a : ℕ) (z : ℝ) :
    Scan.tentV h a z = h / 2 * tent (2 * z / h - (2 * (a : ℝ) + 1)) := by
  rw [tentV_eq_max_dist]
  unfold tent
  have hhalf : 0 < h / 2 := by positivity
  have harg : 2 * z / h - (2 * (a : ℝ) + 1) =
      (2 / h) * (z - Scan.tentMid h a) := by
    unfold Scan.tentMid
    field_simp [hh.ne']
  rw [harg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / h)]
  rw [mul_max_of_nonneg _ _ hhalf.le]
  have hscale : h / 2 * (1 - (2 / h) * |z - Scan.tentMid h a|) =
      h / 2 - |z - Scan.tentMid h a| := by
    field_simp [hh.ne']
  rw [hscale]
  simp

end LipschitzNN
