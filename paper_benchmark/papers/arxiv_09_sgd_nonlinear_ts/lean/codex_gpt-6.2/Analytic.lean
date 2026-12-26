import Mathlib

open scoped RealInnerProductSpace ENNReal NNReal Topology
open Set Filter Real MeasureTheory

noncomputable section
namespace SGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem pow_two_half (a : ℝ) (ha : 0 ≤ a) (p : ℝ) :
    (a ^ 2 : ℝ) ^ (p / 2) = a ^ p := by
  rw [← Real.rpow_two, ← Real.rpow_mul ha]
  congr 1
  ring

private theorem pow_succ (a : ℝ) (ha : 0 < a) (p : ℝ) :
    a ^ (p - 1) * a = a ^ p := by
  calc
    _ = a ^ (p - 1) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add ha]; congr 1; ring

private theorem pow_succ_two (a : ℝ) (ha : 0 < a) (p : ℝ) :
    a ^ (p - 2) * a ^ 2 = a ^ p := by
  rw [← Real.rpow_two, ← Real.rpow_add ha]
  congr 1
  ring

private theorem tangent_convex {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 < a) (hb : 0 ≤ b) :
    a ^ p + p * a ^ (p - 1) * (b - a) ≤ b ^ p := by
  have h := one_add_mul_self_le_rpow_one_add
    (s := b / a - 1) (by have := div_nonneg hb ha.le; linarith) hp
  have h' := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg ha.le p)
  rw [show 1 + (b / a - 1) = b / a by ring, Real.div_rpow hb ha.le] at h'
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos ha p).ne'] at h'
  have he := pow_succ a ha p
  calc
    _ = (1 + p * (b / a - 1)) * a ^ p := by rw [← he]; field_simp
    _ ≤ _ := h'

private theorem tangent_concave {q a b : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ha : 0 < a) (hb : 0 ≤ b) :
    b ^ q ≤ a ^ q + q * a ^ (q - 1) * (b - a) := by
  have h := rpow_one_add_le_one_add_mul_self
    (s := b / a - 1) (by have := div_nonneg hb ha.le; linarith) hq hq'
  have h' := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg ha.le q)
  rw [show 1 + (b / a - 1) = b / a by ring, Real.div_rpow hb ha.le] at h'
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos ha q).ne'] at h'
  calc
    _ ≤ _ := h'
    _ = _ := by rw [← pow_succ a ha q]; field_simp

-- (41)–(42): compare the two angular endpoints.
private theorem endpoint_compare {p a b : ℝ} (hp : 2 ≤ p) (ha : 0 < a) (hb : 0 ≤ b) :
    |a - b| ^ p + 2 * p * a ^ (p - 1) * b ≤ (a + b) ^ p := by
  let g : ℝ → ℝ := fun r => (a + r) ^ p - |a - r| ^ p - 2 * p * a ^ (p - 1) * r
  have hd (r : ℝ) : HasDerivAt g
      (p * (a + r) ^ (p - 1) + p * |a-r| ^ (p-2) * (a-r) - 2*p*a^(p-1)) r := by
    have h₁ := (Real.hasDerivAt_rpow_const (p := p) (x := a+r) (Or.inr (by linarith))).comp r
      ((hasDerivAt_const r a).add (hasDerivAt_id r))
    have h₂ := (hasDerivAt_abs_rpow (a-r) (p := p) (by linarith)).comp r
      ((hasDerivAt_const r a).sub (hasDerivAt_id r))
    convert (h₁.sub h₂).sub ((hasDerivAt_id r).const_mul (2*p*a^(p-1))) using 1 <;> simp [g] <;> ring
  have hm : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun r _ => (hd r).continuousAt.continuousWithinAt
    · exact fun r _ => (hd r).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      have hr0 : 0 < r := hr
      rw [ (hd r).deriv]
      rcases lt_trichotomy r a with h | h | h
      · rw [abs_of_pos (sub_pos.mpr h)]
        have hs : (a-r) ^ (p-2) * (a-r) = (a-r) ^ (p-1) := by
          convert pow_succ (a-r) (sub_pos.mpr h) (p-1) using 1 <;> ring
        rw [mul_assoc p, hs]
        have hc := (convexOn_rpow (p := p-1) (by linarith)).2
          (show a+r ∈ Ici 0 from by simp; linarith)
          (show a-r ∈ Ici 0 from sub_nonneg.mpr h.le)
          (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
        simp only [smul_eq_mul] at hc
        rw [show (1/2:ℝ)*(a+r)+(1/2:ℝ)*(a-r)=a by ring] at hc
        nlinarith
      · subst r
        simp
        have hh := Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num) (show 1 ≤ p-1 by linarith)
        rw [Real.rpow_one] at hh
        have h' : (a + a) ^ (p-1) ≥ 2 * a ^ (p-1) := by
          rw [← two_mul, Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) ha.le]
          exact mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg ha.le _)
        nlinarith
      · rw [show |a-r| = r-a by rw [abs_of_neg (sub_neg.mpr h)]; ring]
        have hs : (r-a) ^ (p-2) * (a-r) = - (r-a) ^ (p-1) := by
          calc
            _ = -((r-a) ^ (p-2) * (r-a)) := by ring
            _ = _ := by congr 1; convert pow_succ (r-a) (sub_pos.mpr h) (p-1) using 1 <;> ring
        rw [mul_assoc p, hs]
        have hh := Real.add_rpow_le_rpow_add (p := p-1) (a := r-a) (b := 2*a)
          (sub_nonneg.mpr h.le) (by positivity) (by linarith)
        rw [show r-a+2*a=a+r by ring, Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) ha.le] at hh
        have ht := Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num) (show 1 ≤ p-1 by linarith)
        rw [Real.rpow_one] at ht
        have := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg ha.le (p-1))
        nlinarith
  have h := hm (show (0:ℝ) ∈ Ici 0 from by simp) (show b ∈ Ici 0 from hb) hb
  simp [g, abs_of_pos ha] at h
  linarith


-- Lemma 1(i), first the upper bound (38).
theorem lemma1_large_upper {p : ℝ} (hp : 2 ≤ p) (x y : E) :
    ‖x+y‖ ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p-2) * ⟪x,y⟫
      ≤ (‖x‖+‖y‖) ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p-1) * ‖y‖ := by
  by_cases hx : x = 0
  · subst x
    simp [Real.zero_rpow (show p ≠ 0 by linarith), Real.zero_rpow (show p-1 ≠ 0 by linarith)]
  by_cases hy : y = 0
  · subst y
    simp
  let a := ‖x‖
  let b := ‖y‖
  let c := ⟪x,y⟫
  have ha : 0 < a := norm_pos_iff.mpr hx
  have hb : 0 < b := norm_pos_iff.mpr hy
  have hc : |c| ≤ a*b := abs_real_inner_le_norm x y
  have hc' := abs_le.mp hc
  let t := (a*b+c)/(2*a*b)
  have ht : 0 ≤ t := div_nonneg (by linarith [hc'.1]) (by positivity)
  have ht' : t ≤ 1 := (div_le_one (by positivity : 0 < 2*a*b)).2 (by linarith [hc'.2])
  have he : t * (a+b)^2 + (1-t)*(a-b)^2 = ‖x+y‖^2 := by
    rw [norm_add_sq_real]
    change t*(a+b)^2+(1-t)*(a-b)^2 = a^2+2*c+b^2
    dsimp [t]
    field_simp
    <;> ring
  have hh := (convexOn_rpow (p := p/2) (by linarith)).2
    (show (a+b)^2 ∈ Ici (0:ℝ) from by exact mem_Ici.mpr (sq_nonneg _))
    (show (a-b)^2 ∈ Ici (0:ℝ) from by exact mem_Ici.mpr (sq_nonneg _))
    ht (sub_nonneg.mpr ht') (by ring : t+(1-t)=1)
  simp only [smul_eq_mul] at hh
  rw [he, pow_two_half _ (norm_nonneg _), pow_two_half _ (by positivity : 0 ≤ a+b),
    ← sq_abs (a-b), pow_two_half _ (abs_nonneg _)] at hh
  have hend := endpoint_compare hp ha hb.le
  have hh' := mul_le_mul_of_nonneg_left hend (sub_nonneg.mpr ht')
  have hpow : a^(p-2)*a = a^(p-1) := by
    convert pow_succ a ha (p-1) using 1 <;> ring
  have htE : (1-t)* (2*a*b) = a*b-c := by
    dsimp [t]
    field_simp
    <;> ring
  have htE' : (1-t)*(2*p*a^(p-1)*b) = p*a^(p-2)*(a*b-c) := by
    rw [← hpow, ← htE]
    ring
  change ‖x+y‖ ^ p - a ^ p - p*a^(p-2)*c ≤ (a+b)^p - a^p - p*a^(p-1)*b
  rw [← hpow]
  have hcomb : t * (a+b)^p + (1-t)*|a-b|^p + (1-t)*(2*p*a^(p-1)*b) ≤ (a+b)^p := by nlinarith
  rw [htE' ] at hcomb
  nlinarith

-- Convexity gives the nonnegative first-order remainder (both cases of Lemma 1).
theorem remainder_nonneg {p : ℝ} (hp : 1 < p) (x y : E) :
    0 ≤ ‖x+y‖ ^ p - ‖x‖ ^ p - p*‖x‖^(p-2)*⟪x,y⟫ := by
  by_cases hx : x = 0
  · subst x
    simpa [Real.zero_rpow (show p ≠ 0 by linarith)] using Real.rpow_nonneg (norm_nonneg y) p
  have ha := norm_pos_iff.mpr hx
  have h := tangent_convex hp.le ha (norm_nonneg (x+y))
  have hc := real_inner_le_norm x (x+y)
  rw [inner_add_right, real_inner_self_eq_norm_sq] at hc
  have he : ‖x‖^(p-2)*‖x‖ = ‖x‖^(p-1) := by
    convert pow_succ ‖x‖ ha (p-1) using 1 <;> ring
  have hh := mul_le_mul_of_nonneg_left hc
    (show 0 ≤ p*‖x‖^(p-2) by positivity)
  rw [← he] at h
  nlinarith

theorem lemma1_large {p : ℝ} (hp : 2 ≤ p) (x y : E) :
    |‖x+y‖ ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p-2) * ⟪x,y⟫|
      ≤ (‖x‖+‖y‖) ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p-1) * ‖y‖ := by
  rw [abs_of_nonneg (remainder_nonneg (by linarith) x y)]
  exact lemma1_large_upper hp x y


-- Pinelis (2015), Proposition 1.8, scalar von Bahr–Esseen remainder.
axiom pinelis_scalar_remainder {p w : ℝ} (hp : 1 < p) (hp' : p < 2)
    (hw : 0 < w) (hw' : w < 1/2) :
    (1-w)^p - w^p + p*w^(p-1) ≤ (2:ℝ)^(2-p)

private theorem pow_sq_shift (a : ℝ) (ha : 0 ≤ a) (p : ℝ) :
    (a^2 : ℝ)^(p/2-1) = a^(p-2) := by
  rw [← Real.rpow_two, ← Real.rpow_mul ha]
  congr 1
  ring

-- (48): the two cases for the ratio of lengths in the angular remainder.
theorem lemma1_small_upper {p : ℝ} (hp : 1 < p) (hp' : p < 2) (x y : E) :
    ‖x+y‖ ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p-2) * ⟪x,y⟫ ≤ (2:ℝ)^(2-p)*‖y‖^p := by
  have htwo : 1 ≤ (2:ℝ)^(2-p) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num) (show 0 ≤ 2-p by linarith)
  by_cases hx : x = 0
  · subst x
    simp [Real.zero_rpow (show p ≠ 0 by linarith)]
    exact le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg _) _) htwo
  by_cases hy : y = 0
  · subst y
    simp [Real.zero_rpow (show p ≠ 0 by linarith)]
  let a := ‖x‖
  let b := ‖y‖
  let c := ⟪x,y⟫
  have ha : 0 < a := norm_pos_iff.mpr hx
  have hb : 0 < b := norm_pos_iff.mpr hy
  have hc := abs_le.mp (abs_real_inner_le_norm x y)
  change -(a*b) ≤ c ∧ c ≤ a*b at hc
  have hs : ‖x+y‖^2 = a^2+2*c+b^2 := norm_add_sq_real x y
  have hpow : a^(p-2)*a = a^(p-1) := by
    convert pow_succ a ha (p-1) using 1 <;> ring
  change ‖x+y‖^p - a^p - p*a^(p-2)*c ≤ (2:ℝ)^(2-p)*b^p
  by_cases hab : b/2 ≤ a
  · have ht := tangent_concave (q := p/2) (by linarith) (by linarith)
      (a := a^2) (b := ‖x+y‖^2) (by positivity) (sq_nonneg _)
    rw [pow_two_half _ (norm_nonneg _), pow_two_half _ ha.le, pow_sq_shift _ ha.le, hs] at ht
    have hm := Real.rpow_le_rpow_of_nonpos (x := b/2) (y := a) (z := p-2)
      (by positivity) hab (by linarith)
    have hEq : (b/2)^(p-2) * b^2 = (2:ℝ)^(2-p)*b^p := by
      rw [Real.div_rpow hb.le (by norm_num : 0 ≤ (2:ℝ)), div_mul_eq_mul_div,
        pow_succ_two b hb, show 2-p = -(p-2) by ring, Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ))]
      ring
    have hh := mul_le_mul_of_nonneg_right hm (sq_nonneg b)
    rw [hEq] at hh
    have hnn := Real.rpow_nonneg ha.le (p-2)
    nlinarith [mul_nonneg (show 0 ≤ 1-p/2 by linarith) (mul_nonneg hnn (sq_nonneg b))]
  · have hba : 0 < b-a := by linarith
    have hbale : a ≤ b-a := by linarith
    have ht := tangent_concave (q := p/2) (by linarith) (by linarith)
      (a := (b-a)^2) (b := ‖x+y‖^2) (by positivity) (sq_nonneg _)
    rw [pow_two_half _ (norm_nonneg _), pow_two_half _ hba.le, pow_sq_shift _ hba.le, hs] at ht
    have hm := Real.rpow_le_rpow_of_nonpos ha hbale (show p-2 ≤ 0 by linarith)
    have hh := mul_le_mul_of_nonneg_right hm (show 0 ≤ p*(c+a*b) by
      exact mul_nonneg (by linarith) (by linarith [hc.1]))
    have hratio := pinelis_scalar_remainder hp hp' (w := a/b) (div_pos ha hb)
      ((div_lt_iff₀ hb).2 (by linarith))
    have hscaled := mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg hb.le p)
    rw [show 1-a/b = (b-a)/b by field_simp,
      Real.div_rpow hba.le hb.le, Real.div_rpow ha.le hb.le,
      Real.div_rpow ha.le hb.le] at hscaled
    have hbPow : b^p = b^(p-1)*b := (pow_succ b hb p).symm
    have hbPos : 0 < b^p := Real.rpow_pos_of_pos hb _
    have hbPos' : 0 < b^(p-1) := Real.rpow_pos_of_pos hb _
    have hscaled' : (b-a)^p - a^p + p*a^(p-1)*b ≤ (2:ℝ)^(2-p)*b^p := by
      convert hscaled using 1
      field_simp
      rw [hbPow]
      ring
    have hu : ‖x+y‖^p ≤ (b-a)^p + p*a^(p-2)*(c+a*b) := by nlinarith
    rw [← hpow] at hscaled'
    nlinarith

theorem lemma1_small {p : ℝ} (hp : 1 < p) (hp' : p < 2) (x y : E) :
    |‖x+y‖ ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p-2) * ⟪x,y⟫| ≤ (2:ℝ)^(2-p)*‖y‖^p := by
  rw [abs_of_nonneg (remainder_nonneg hp x y)]
  exact lemma1_small_upper hp hp' x y


-- The radial Taylor remainder in (43)–(45).
def radialRemainder (p a r : ℝ) : ℝ :=
  (a+r)^p - a^p - p*a^(p-1)*r

theorem radial_mono {p a : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) :
    MonotoneOn (radialRemainder p a) (Ici 0) := by
  have hd (r : ℝ) : HasDerivAt (radialRemainder p a)
      (p*((a+r)^(p-1)-a^(p-1))) r := by
    convert (((Real.hasDerivAt_rpow_const (p := p) (Or.inr hp)).comp r
      ((hasDerivAt_const r a).add (hasDerivAt_id r))).sub
      (hasDerivAt_const r (a^p))).sub ((hasDerivAt_id r).const_mul (p*a^(p-1))) using 1 <;>
      simp [radialRemainder] <;> ring
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun r _ => (hd r).continuousAt.continuousWithinAt
  · exact fun r _ => (hd r).differentiableAt.differentiableWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    rw [(hd r).deriv]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr
      (Real.rpow_le_rpow ha (by have : 0 < r := hr; linarith) (by linarith)))

end SGD
