import Mathlib

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal Topology

lemma convexOn_norm_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 1 ≤ p) : ConvexOn ℝ Set.univ (fun x : E => ‖x‖ ^ p) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hxy_nonneg : 0 ≤ a * ‖x‖ + b * ‖y‖ := by positivity
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  calc
    ‖a • x + b • y‖ ^ p ≤ (a * ‖x‖ + b * ‖y‖) ^ p := by
      exact Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith)
    _ ≤ a * ‖x‖ ^ p + b * ‖y‖ ^ p := by
      simpa using (convexOn_rpow hp).2 (Set.mem_Ici.mpr (norm_nonneg x))
        (Set.mem_Ici.mpr (norm_nonneg y)) ha hb hab

lemma convexOn_line_norm_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun t : ℝ => ‖x + t • y‖ ^ p) := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ a b ha hb hab
  have hpoint : x + (a * s + b * t) • y = a • (x + s • y) + b • (x + t • y) := by
    symm
    calc
      a • (x + s • y) + b • (x + t • y)
          = (a • x + b • x) + (a • (s • y) + b • (t • y)) := by
              rw [smul_add, smul_add]
              abel
      _ = (a + b) • x + (a * s) • y + (b * t) • y := by
              rw [← add_smul]
              simp only [smul_smul]
              abel
      _ = x + (a * s + b * t) • y := by
              rw [hab, one_smul, add_smul]
              abel
  change ‖x + (a * s + b * t) • y‖ ^ p ≤ a * ‖x + s • y‖ ^ p + b * ‖x + t • y‖ ^ p
  rw [hpoint]
  simpa [smul_eq_mul] using (convexOn_norm_rpow hp).2 (Set.mem_univ (x + s • y))
    (Set.mem_univ (x + t • y)) ha hb hab

lemma hasDerivAt_line_norm_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {p : ℝ} (hp : 1 < p) :
    HasDerivAt (fun t : ℝ => ‖x + t • y‖ ^ p) (p * ‖x‖ ^ (p - 2) * inner ℝ x y) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const y
    simpa using h.const_add x
  have hcomp := (hasFDerivAt_norm_rpow (x + (0 : ℝ) • y) hp).comp_hasDerivAt 0 hline
  simpa [innerSL_apply_apply] using hcomp

lemma norm_rpow_add_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {p : ℝ} (hp : 1 < p) :
    ‖x‖ ^ p + p * ‖x‖ ^ (p - 2) * inner ℝ x y ≤ ‖x + y‖ ^ p := by
  have hconv := convexOn_line_norm_rpow x y hp.le
  have hderiv := hasDerivAt_line_norm_rpow x y hp
  have hslope := hconv.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num) hderiv
  have hslope' : p * ‖x‖ ^ (p - 2) * inner ℝ x y ≤ ‖x + y‖ ^ p - ‖x‖ ^ p := by
    simpa [slope_def_field, sub_eq_add_neg, one_smul] using hslope
  linarith

private lemma symmetric_rpow_diff_ge_of_le {a r p : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hle : r ≤ a) (hp : 2 ≤ p) :
    2 * r * p * a ^ (p - 1) ≤ (a + r) ^ p - (a - r) ^ p := by
  let G : ℝ → ℝ := fun s => (a + s) ^ p - (a - s) ^ p - 2 * p * a ^ (p - 1) * s
  have hp1 : 1 ≤ p := by linarith
  have hcont : ContinuousOn G (Set.Icc 0 a) := by
    apply Continuous.continuousOn
    have hplus : Continuous (fun s : ℝ => (a + s) ^ p) :=
      (Real.continuous_rpow_const (show 0 ≤ p by linarith)).comp
        (continuous_const.add continuous_id)
    have hminus : Continuous (fun s : ℝ => (a - s) ^ p) :=
      (Real.continuous_rpow_const (show 0 ≤ p by linarith)).comp
        (continuous_const.sub continuous_id)
    exact (hplus.sub hminus).sub (continuous_const.mul continuous_id)
  have hdiff : DifferentiableOn ℝ G (interior (Set.Icc 0 a)) := by
    intro s hs
    rw [interior_Icc] at hs
    have hlin1 : HasDerivAt (fun t : ℝ => a + t) 1 s := by
      simpa using (hasDerivAt_id s).const_add a
    have hlin2 : HasDerivAt (fun t : ℝ => a - t) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub a
    have hplus : HasDerivAt (fun t : ℝ => (a + t) ^ p) (p * (a + s) ^ (p - 1)) s := by
      have h := (Real.hasDerivAt_rpow_const (x := a + s) (p := p) (Or.inr hp1)).comp s hlin1
      simpa [Function.comp_def] using h
    have hminus : HasDerivAt (fun t : ℝ => (a - t) ^ p)
        (p * (a - s) ^ (p - 1) * (-1)) s := by
      have h := (Real.hasDerivAt_rpow_const (x := a - s) (p := p) (Or.inr hp1)).comp s hlin2
      simpa [Function.comp_def] using h
    have hlinear : HasDerivAt (fun t : ℝ => 2 * p * a ^ (p - 1) * t)
        (2 * p * a ^ (p - 1)) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * p * a ^ (p - 1))
    have hG := (hplus.sub hminus).sub hlinear
    refine hG.differentiableAt.differentiableWithinAt
  have hnonneg : ∀ s ∈ interior (Set.Icc 0 a), 0 ≤ deriv G s := by
    intro s hs
    rw [interior_Icc] at hs
    have hspos : 0 < s := hs.1
    have hslt : s < a := hs.2
    have hlin1 : HasDerivAt (fun t : ℝ => a + t) 1 s := by
      simpa using (hasDerivAt_id s).const_add a
    have hlin2 : HasDerivAt (fun t : ℝ => a - t) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub a
    have hplus : HasDerivAt (fun t : ℝ => (a + t) ^ p) (p * (a + s) ^ (p - 1)) s := by
      have h := (Real.hasDerivAt_rpow_const (x := a + s) (p := p) (Or.inr hp1)).comp s hlin1
      simpa [Function.comp_def] using h
    have hminus : HasDerivAt (fun t : ℝ => (a - t) ^ p)
        (p * (a - s) ^ (p - 1) * (-1)) s := by
      have h := (Real.hasDerivAt_rpow_const (x := a - s) (p := p) (Or.inr hp1)).comp s hlin2
      simpa [Function.comp_def] using h
    have hlinear : HasDerivAt (fun t : ℝ => 2 * p * a ^ (p - 1) * t)
        (2 * p * a ^ (p - 1)) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * p * a ^ (p - 1))
    have hG : HasDerivAt G
        (p * (a + s) ^ (p - 1) - p * (a - s) ^ (p - 1) * (-1) -
          2 * p * a ^ (p - 1)) s := by
      simpa [G] using (hplus.sub hminus).sub hlinear
    rw [hG.deriv]
    have hconv := convexOn_rpow (show 1 ≤ p - 1 by linarith)
    have hmid := hconv.2 (Set.mem_Ici.mpr (by linarith : 0 ≤ a + s))
      (Set.mem_Ici.mpr (by linarith : 0 ≤ a - s))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid' : a ^ (p - 1) ≤ (a + s) ^ (p - 1) / 2 + (a - s) ^ (p - 1) / 2 := by
      have hinv : (1 / 2 : ℝ) * (a + s) + (1 / 2 : ℝ) * (a - s) = a := by ring
      calc
        a ^ (p - 1) = ((1 / 2 : ℝ) * (a + s) + (1 / 2 : ℝ) * (a - s)) ^ (p - 1) := by rw [hinv]
        _ ≤ (1 / 2 : ℝ) * (a + s) ^ (p - 1) + (1 / 2 : ℝ) * (a - s) ^ (p - 1) := hmid
        _ = (a + s) ^ (p - 1) / 2 + (a - s) ^ (p - 1) / 2 := by ring
    nlinarith
  have hmono : MonotoneOn G (Set.Icc 0 a) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 a) hcont hdiff hnonneg
  have h0 : (0 : ℝ) ∈ Set.Icc 0 a := ⟨le_rfl, ha⟩
  have hrI : r ∈ Set.Icc 0 a := ⟨hr, hle⟩
  have hGr := hmono h0 hrI hr
  have hG0 : G 0 = 0 := by
    simp [G]
  rw [hG0] at hGr
  simpa [G, mul_comm, mul_left_comm, mul_assoc] using hGr

private lemma symmetric_rpow_diff_ge_of_ge {a r p : ℝ} (ha : 0 ≤ a) (hge : a ≤ r)
    (hp : 2 ≤ p) :
    2 * r * p * a ^ (p - 1) ≤ (a + r) ^ p - (r - a) ^ p := by
  let H : ℝ → ℝ := fun s => (a + s) ^ p - (s - a) ^ p - 2 * p * a ^ (p - 1) * s
  have hp1 : 1 ≤ p := by linarith
  have hcont : ContinuousOn H (Set.Ici a) := by
    apply Continuous.continuousOn
    have hplus : Continuous (fun s : ℝ => (a + s) ^ p) :=
      (Real.continuous_rpow_const (show 0 ≤ p by linarith)).comp
        (continuous_const.add continuous_id)
    have hminus : Continuous (fun s : ℝ => (s - a) ^ p) :=
      (Real.continuous_rpow_const (show 0 ≤ p by linarith)).comp
        (continuous_id.sub continuous_const)
    exact (hplus.sub hminus).sub (continuous_const.mul continuous_id)
  have hdiff : DifferentiableOn ℝ H (interior (Set.Ici a)) := by
    intro s hs
    rw [interior_Ici] at hs
    have hlin1 : HasDerivAt (fun t : ℝ => a + t) 1 s := by
      simpa using (hasDerivAt_id s).const_add a
    have hlin2 : HasDerivAt (fun t : ℝ => t - a) 1 s := by
      simpa using (hasDerivAt_id s).sub_const a
    have hplus : HasDerivAt (fun t : ℝ => (a + t) ^ p) (p * (a + s) ^ (p - 1)) s := by
      have h := (Real.hasDerivAt_rpow_const (x := a + s) (p := p) (Or.inr hp1)).comp s hlin1
      simpa [Function.comp_def] using h
    have hminus : HasDerivAt (fun t : ℝ => (t - a) ^ p) (p * (s - a) ^ (p - 1)) s := by
      have h := (Real.hasDerivAt_rpow_const (x := s - a) (p := p) (Or.inr hp1)).comp s hlin2
      simpa [Function.comp_def] using h
    have hlinear : HasDerivAt (fun t : ℝ => 2 * p * a ^ (p - 1) * t)
        (2 * p * a ^ (p - 1)) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * p * a ^ (p - 1))
    have hH := (hplus.sub hminus).sub hlinear
    refine hH.differentiableAt.differentiableWithinAt
  have hnonneg : ∀ s ∈ interior (Set.Ici a), 0 ≤ deriv H s := by
    intro s hs
    rw [interior_Ici] at hs
    have hsa : a < s := hs
    have hlin1 : HasDerivAt (fun t : ℝ => a + t) 1 s := by
      simpa using (hasDerivAt_id s).const_add a
    have hlin2 : HasDerivAt (fun t : ℝ => t - a) 1 s := by
      simpa using (hasDerivAt_id s).sub_const a
    have hplus : HasDerivAt (fun t : ℝ => (a + t) ^ p) (p * (a + s) ^ (p - 1)) s := by
      have h := (Real.hasDerivAt_rpow_const (x := a + s) (p := p) (Or.inr hp1)).comp s hlin1
      simpa [Function.comp_def] using h
    have hminus : HasDerivAt (fun t : ℝ => (t - a) ^ p) (p * (s - a) ^ (p - 1)) s := by
      have h := (Real.hasDerivAt_rpow_const (x := s - a) (p := p) (Or.inr hp1)).comp s hlin2
      simpa [Function.comp_def] using h
    have hlinear : HasDerivAt (fun t : ℝ => 2 * p * a ^ (p - 1) * t)
        (2 * p * a ^ (p - 1)) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * p * a ^ (p - 1))
    have hH : HasDerivAt H
        (p * (a + s) ^ (p - 1) - p * (s - a) ^ (p - 1) -
          2 * p * a ^ (p - 1)) s := by
      simpa [H] using (hplus.sub hminus).sub hlinear
    rw [hH.deriv]
    have hq : 1 ≤ p - 1 := by linarith
    have hadd := Real.add_rpow_le_rpow_add (p := p - 1)
      (by linarith : 0 ≤ s - a) (by linarith : 0 ≤ 2 * a) hq
    have h2pow : (2 : ℝ) ^ (p - 1) ≥ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq
      simpa using h
    have h2a : (2 * a) ^ (p - 1) ≥ 2 * a ^ (p - 1) := by
      calc
        2 * a ^ (p - 1) ≤ 2 ^ (p - 1) * a ^ (p - 1) := by gcongr
        _ = (2 * a) ^ (p - 1) := by
          rw [Real.mul_rpow (by norm_num) ha]
    have hsum : (s - a) ^ (p - 1) + 2 * a ^ (p - 1) ≤ (a + s) ^ (p - 1) := by
      have htmp : (s - a) ^ (p - 1) + 2 * a ^ (p - 1) ≤
          (s - a) ^ (p - 1) + (2 * a) ^ (p - 1) := by gcongr
      have htmp2 : (s - a) ^ (p - 1) + (2 * a) ^ (p - 1) ≤
          (a + s) ^ (p - 1) := by
        have harg : s - a + 2 * a = a + s := by ring
        rw [harg] at hadd
        exact hadd
      exact htmp.trans htmp2
    nlinarith
  have hmono : MonotoneOn H (Set.Ici a) :=
    monotoneOn_of_deriv_nonneg (convex_Ici a) hcont hdiff hnonneg
  have haI : a ∈ Set.Ici a := Set.mem_Ici.mpr le_rfl
  have hrI : r ∈ Set.Ici a := hge
  have hHr := hmono haI hrI hge
  have hHa : 0 ≤ H a := by
    by_cases ha0 : a = 0
    · subst a
      simp [H]
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h2p : 2 * p ≤ (2 : ℝ) ^ p := by
        have hbern := one_add_mul_self_le_rpow_one_add (s := (1 : ℝ)) (by norm_num) (p := p - 1)
          (show 1 ≤ p - 1 by linarith)
        have hbern' : p ≤ (2 : ℝ) ^ (p - 1) := by
          norm_num at hbern
          linarith
        have h2 : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
          conv_lhs => rw [show p = (p - 1) + 1 by ring]
          rw [Real.rpow_add (by norm_num), Real.rpow_one]
          ring
        rw [h2]
        nlinarith
      have haa : a + a = 2 * a := by ring
      have hHa' : H a = (2 : ℝ) ^ p * a ^ p - 2 * p * a ^ (p - 1) * a := by
        simp only [H]
        have hp0 : p ≠ 0 := by linarith
        rw [haa, sub_self, Real.zero_rpow hp0, Real.mul_rpow (by norm_num) ha]
        ring
      rw [hHa']
      have hpow : a ^ (p - 1) * a = a ^ p := by
        conv_rhs => rw [show p = (p - 1) + 1 by ring]
        rw [Real.rpow_add hapos, Real.rpow_one]
      rw [← hpow]
      have hap : 0 ≤ a ^ (p - 1) := Real.rpow_nonneg ha _
      have hprod := mul_le_mul_of_nonneg_right h2p (mul_nonneg hap ha)
      nlinarith
  have hHra : 0 ≤ H r := hHa.trans hHr
  simpa [H, mul_comm, mul_left_comm, mul_assoc] using hHra

private lemma symmetric_rpow_diff_ge {a r p : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hp : 2 ≤ p) :
    2 * r * p * a ^ (p - 1) ≤ (a + r) ^ p - |a - r| ^ p := by
  by_cases hle : r ≤ a
  · have h := symmetric_rpow_diff_ge_of_le ha hr hle hp
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact h
  · have hge : a ≤ r := le_of_not_ge hle
    have h := symmetric_rpow_diff_ge_of_ge ha hge hp
    rw [abs_of_nonpos (sub_nonpos.mpr hge), neg_sub]
    exact h

lemma sq_rpow_half {x p : ℝ} (hx : 0 ≤ x) :
    (x ^ 2) ^ (p / 2) = x ^ p := by
  calc
    (x ^ 2) ^ (p / 2) = (x ^ (2 : ℝ)) ^ (p / 2) := by rw [Real.rpow_two]
    _ = x ^ ((2 : ℝ) * (p / 2)) := by rw [← Real.rpow_mul hx]
    _ = x ^ p := by ring_nf

private lemma scalar_endpoint_max {a r p : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hp : 2 ≤ p) (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    (a ^ 2 + 2 * a * r * u + r ^ 2) ^ (p / 2) - a ^ p - p * a ^ (p - 1) * r * u
      ≤ (a + r) ^ p - a ^ p - p * a ^ (p - 1) * r := by
  let q : ℝ → ℝ := fun v => a ^ 2 + 2 * a * r * v + r ^ 2
  let F : ℝ → ℝ := fun v => (q v) ^ (p / 2) - a ^ p - p * a ^ (p - 1) * r * v
  have hq_nonneg : ∀ v ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ q v := by
    intro v hv
    have hv2 : v ^ 2 ≤ 1 := by
      have h1 : -1 ≤ v := hv.1
      have h2 : v ≤ 1 := hv.2
      nlinarith [mul_self_nonneg (v - 1), mul_self_nonneg (v + 1)]
    have hident : q v = (a + r * v) ^ 2 + r ^ 2 * (1 - v ^ 2) := by
      simp only [q]
      ring
    rw [hident]
    have h1 : 0 ≤ (a + r * v) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ r ^ 2 * (1 - v ^ 2) := mul_nonneg (sq_nonneg r) (by linarith)
    linarith
  have hFconv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) F := by
    refine ⟨convex_Icc (-1 : ℝ) 1, ?_⟩
    intro u hu v hv α β hα hβ hαβ
    have hqu : 0 ≤ q u := hq_nonneg u hu
    have hqv : 0 ≤ q v := hq_nonneg v hv
    have hq_lin : q (α * u + β * v) = α * q u + β * q v := by
      simp only [q]
      calc
        a ^ 2 + 2 * a * r * (α * u + β * v) + r ^ 2
            = (α + β) * (a ^ 2 + r ^ 2) + 2 * a * r * (α * u + β * v) := by
                rw [hαβ]
                ring
        _ = α * (a ^ 2 + 2 * a * r * u + r ^ 2) +
              β * (a ^ 2 + 2 * a * r * v + r ^ 2) := by ring
    have hpow := (convexOn_rpow (show 1 ≤ p / 2 by linarith)).2
      (Set.mem_Ici.mpr hqu) (Set.mem_Ici.mpr hqv) hα hβ hαβ
    have hpow' : (q (α * u + β * v)) ^ (p / 2) ≤
        α * (q u) ^ (p / 2) + β * (q v) ^ (p / 2) := by
      rw [hq_lin]
      simpa using hpow
    calc
      F (α * u + β * v)
          = (q (α * u + β * v)) ^ (p / 2) - a ^ p -
              p * a ^ (p - 1) * r * (α * u + β * v) := rfl
      _ ≤ α * (q u) ^ (p / 2) + β * (q v) ^ (p / 2) - a ^ p -
              p * a ^ (p - 1) * r * (α * u + β * v) := by
            gcongr
      _ = α * F u + β * F v := by
            simp only [F]
            have hlin : α + β = 1 := hαβ
            calc
              α * (q u) ^ (p / 2) + β * (q v) ^ (p / 2) - a ^ p -
                    p * a ^ (p - 1) * r * (α * u + β * v)
                  = α * (q u) ^ (p / 2) + β * (q v) ^ (p / 2) - (α + β) * a ^ p -
                      p * a ^ (p - 1) * r * (α * u + β * v) := by
                        rw [hlin]
                        ring
              _ = α * ((q u) ^ (p / 2) - a ^ p - p * a ^ (p - 1) * r * u) +
                    β * ((q v) ^ (p / 2) - a ^ p - p * a ^ (p - 1) * r * v) := by
                        ring
  have hmax := hFconv.le_max_of_mem_Icc (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
    (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩) hu
  have hflip : F (-1) ≤ F 1 := by
    have hsym := symmetric_rpow_diff_ge ha hr hp
    have hsq : (q 1) = (a + r) ^ 2 := by simp only [q]; ring
    have hsqneg : (q (-1)) = (a - r) ^ 2 := by simp only [q]; ring
    have hpow1 : (q 1) ^ (p / 2) = (a + r) ^ p := by
      rw [hsq]
      exact sq_rpow_half (by positivity)
    have hpowneg : (q (-1)) ^ (p / 2) = |a - r| ^ p := by
      rw [hsqneg]
      have hsqabs : (a - r) ^ 2 = |a - r| ^ 2 := by rw [sq_abs]
      rw [hsqabs]
      exact sq_rpow_half (abs_nonneg _)
    have hFneg : F (-1) = |a - r| ^ p - a ^ p + p * a ^ (p - 1) * r := by
      simp only [F, hpowneg]
      ring
    have hFpos : F 1 = (a + r) ^ p - a ^ p - p * a ^ (p - 1) * r := by
      simp only [F, hpow1]
      ring
    rw [hFneg, hFpos]
    linarith
  have hupper : F u ≤ F 1 := hmax.trans (max_le hflip le_rfl)
  have hsq1 : q 1 = (a + r) ^ 2 := by simp only [q]; ring
  have hF1 : F 1 = (a + r) ^ p - a ^ p - p * a ^ (p - 1) * r := by
    simp only [F, hsq1]
    rw [sq_rpow_half (by positivity : 0 ≤ a + r)]
    ring
  rw [hF1] at hupper
  simpa [F, q] using hupper

lemma norm_rpow_bregman_le_endpoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) {p : ℝ} (hp : 2 ≤ p) :
    ‖x + y‖ ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p - 2) * inner ℝ x y
      ≤ (‖x‖ + ‖y‖) ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p - 1) * ‖y‖ := by
  by_cases hx0 : ‖x‖ = 0
  · have hx : x = 0 := norm_eq_zero.mp hx0
    subst x
    have hp0 : p - 1 ≠ 0 := by linarith
    simp [Real.zero_rpow hp0]
  · by_cases hy0 : ‖y‖ = 0
    · have hy : y = 0 := norm_eq_zero.mp hy0
      subst y
      simp
    · have ha : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have hr : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
      let u : ℝ := inner ℝ x y / (‖x‖ * ‖y‖)
      have hprod : ‖x‖ * ‖y‖ ≠ 0 := by positivity
      have hinner : inner ℝ x y = ‖x‖ * ‖y‖ * u := by
        simp only [u]
        field_simp [hprod]
      have hu_abs : |u| ≤ 1 := by
        have h := abs_real_inner_le_norm x y
        have hdiv : |inner ℝ x y / (‖x‖ * ‖y‖)| ≤ 1 := by
          rw [abs_div, abs_of_pos (mul_pos ha hr)]
          exact (div_le_one (mul_pos ha hr)).mpr h
        simpa [u] using hdiv
      have hu : u ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hu_abs
      have hsq : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ‖x‖ * ‖y‖ * u + ‖y‖ ^ 2 := by
        rw [norm_add_sq_real, hinner]
        ring
      have hpow : ‖x + y‖ ^ p =
          (‖x‖ ^ 2 + 2 * ‖x‖ * ‖y‖ * u + ‖y‖ ^ 2) ^ (p / 2) := by
        conv_lhs => rw [← sq_rpow_half (norm_nonneg (x + y)) (p := p)]
        rw [hsq]
      have hscalar := scalar_endpoint_max (a := ‖x‖) (r := ‖y‖) (p := p)
        (norm_nonneg x) (norm_nonneg y) hp u hu
      have hlin : p * ‖x‖ ^ (p - 2) * inner ℝ x y
          = p * ‖x‖ ^ (p - 1) * ‖y‖ * u := by
        rw [hinner]
        have hpow' : ‖x‖ ^ (p - 1) = ‖x‖ ^ (p - 2) * ‖x‖ := by
          calc
            ‖x‖ ^ (p - 1) = ‖x‖ ^ ((p - 2) + 1) := by congr 1; ring
            _ = ‖x‖ ^ (p - 2) * ‖x‖ ^ (1 : ℝ) := Real.rpow_add ha _ _
            _ = ‖x‖ ^ (p - 2) * ‖x‖ := by rw [Real.rpow_one]
        rw [hpow']
        ring
      rw [hpow, hlin]
      exact hscalar

axiom pinelis_2015_prop_1_8 (p w : ℝ) (hp1 : 1 < p) (hp2 : p < 2)
    (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2) :
    (1 - w) ^ p - w ^ p + p * w ^ (p - 1) ≤ 2 ^ (2 - p)

private lemma scalar_psi_ge_half {w p : ℝ} (hw : 1 / 2 ≤ w) (hp1 : 1 < p) (hp2 : p < 2) :
    ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      (w ^ 2 + 1 + 2 * w * u) ^ (p / 2) - w ^ p - p * w ^ (p - 1) * u
        ≤ 2 ^ (2 - p) := by
  intro u hu
  let q : ℝ → ℝ := fun v => w ^ 2 + 1 + 2 * w * v
  let F : ℝ → ℝ := fun v => (q v) ^ (p / 2) - w ^ p - p * w ^ (p - 1) * v
  have hwpos : 0 < w := by linarith
  have hq_nonneg : ∀ v ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ q v := by
    intro v hv
    have hident : q v = (w + v) ^ 2 + (1 - v ^ 2) := by
      simp only [q]
      ring
    rw [hident]
    have hv2 : v ^ 2 ≤ 1 := by
      have h1 : -1 ≤ v := hv.1
      have h2 : v ≤ 1 := hv.2
      nlinarith [mul_self_nonneg (v - 1), mul_self_nonneg (v + 1)]
    nlinarith [sq_nonneg (w + v)]
  have hFconc : ConcaveOn ℝ (Set.Icc (-1 : ℝ) 1) F := by
    refine ⟨convex_Icc (-1 : ℝ) 1, ?_⟩
    intro a ha b hb α β hα hβ hαβ
    have hqa : 0 ≤ q a := hq_nonneg a ha
    have hqb : 0 ≤ q b := hq_nonneg b hb
    have hq_lin : q (α * a + β * b) = α * q a + β * q b := by
      simp only [q]
      calc
        w ^ 2 + 1 + 2 * w * (α * a + β * b)
            = (α + β) * (w ^ 2 + 1) + 2 * w * (α * a + β * b) := by
                rw [hαβ]
                ring
        _ = α * (w ^ 2 + 1 + 2 * w * a) + β * (w ^ 2 + 1 + 2 * w * b) := by ring
    have hpow := (Real.concaveOn_rpow (show 0 ≤ p / 2 by linarith)
      (show p / 2 ≤ 1 by linarith)).2 (Set.mem_Ici.mpr hqa) (Set.mem_Ici.mpr hqb)
      hα hβ hαβ
    have hpow' : α * (q a) ^ (p / 2) + β * (q b) ^ (p / 2) ≤
        (q (α * a + β * b)) ^ (p / 2) := by
      rw [hq_lin]
      simpa using hpow
    calc
      α * F a + β * F b
          = α * (q a) ^ (p / 2) + β * (q b) ^ (p / 2) - w ^ p -
              p * w ^ (p - 1) * (α * a + β * b) := by
                simp only [F]
                calc
                  α * ((q a) ^ (p / 2) - w ^ p - p * w ^ (p - 1) * a) +
                      β * ((q b) ^ (p / 2) - w ^ p - p * w ^ (p - 1) * b)
                      = α * (q a) ^ (p / 2) + β * (q b) ^ (p / 2) - (α + β) * w ^ p -
                          p * w ^ (p - 1) * (α * a + β * b) := by ring
                  _ = α * (q a) ^ (p / 2) + β * (q b) ^ (p / 2) - w ^ p -
                          p * w ^ (p - 1) * (α * a + β * b) := by rw [hαβ]; ring
      _ ≤ (q (α * a + β * b)) ^ (p / 2) - w ^ p -
              p * w ^ (p - 1) * (α * a + β * b) := by
            exact sub_le_sub_right (sub_le_sub_right hpow' _) _
      _ = F (α * a + β * b) := rfl
  let u0 : ℝ := -1 / (2 * w)
  have hu0_eq : u0 = -(1 / (2 * w)) := by
    simp only [u0]
    ring
  have hu0_val : q u0 = w ^ 2 := by
    simp only [q, u0]
    field_simp [hwpos.ne']
    ring
  have hu0_mem : u0 ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · rw [hu0_eq]
      have h2wpos : 0 < 2 * w := by positivity
      have hfrac : 1 / (2 * w) ≤ 1 := (div_le_one h2wpos).mpr (by linarith)
      linarith
    · rw [hu0_eq]
      have : 0 ≤ 1 / (2 * w) := by positivity
      linarith
  have hq_u0_pos : 0 < q u0 := by rw [hu0_val]; positivity
  have hlin : HasDerivAt q (2 * w) u0 := by
    simpa [q] using ((hasDerivAt_id u0).const_mul (2 * w)).const_add (w ^ 2 + 1)
  have hpowderiv : HasDerivAt (fun v => (q v) ^ (p / 2))
      ((p / 2) * (q u0) ^ (p / 2 - 1) * (2 * w)) u0 := by
    have h := (Real.hasDerivAt_rpow_const (x := q u0) (p := p / 2)
      (Or.inl hq_u0_pos.ne')).comp u0 hlin
    simpa [Function.comp_def] using h
  have hFderiv : HasDerivAt F
      ((p / 2) * (q u0) ^ (p / 2 - 1) * (2 * w) - p * w ^ (p - 1)) u0 := by
    have hlin2 : HasDerivAt (fun v : ℝ => p * w ^ (p - 1) * v)
        (p * w ^ (p - 1)) u0 := by
      simpa using (hasDerivAt_id u0).const_mul (p * w ^ (p - 1))
    have hconst : HasDerivAt (fun _ : ℝ => w ^ p) 0 u0 := hasDerivAt_const _ _
    simpa [F] using (hpowderiv.sub hconst).sub hlin2
  have hderiv0 : ((p / 2) * (q u0) ^ (p / 2 - 1) * (2 * w) - p * w ^ (p - 1)) = 0 := by
    rw [hu0_val]
    have hexp : (w ^ 2) ^ (p / 2 - 1) = w ^ (p - 2) := by
      calc
        (w ^ 2) ^ (p / 2 - 1) = (w ^ (2 : ℝ)) ^ (p / 2 - 1) := by rw [Real.rpow_two]
        _ = w ^ ((2 : ℝ) * (p / 2 - 1)) := by rw [Real.rpow_mul (by positivity : 0 ≤ w)]
        _ = w ^ (p - 2) := by congr 1; ring
    rw [hexp]
    have hw' : w ^ (p - 1) = w ^ (p - 2) * w := by
      calc
        w ^ (p - 1) = w ^ ((p - 2) + 1) := by congr 1; ring
        _ = w ^ (p - 2) * w ^ (1 : ℝ) := Real.rpow_add hwpos _ _
        _ = w ^ (p - 2) * w := by rw [Real.rpow_one]
    rw [hw']
    field_simp [hwpos.ne']
    ring
  have huI : u ∈ Set.Icc (-1 : ℝ) 1 := hu
  have hFu : F u ≤ F u0 := by
    rcases lt_trichotomy u u0 with hlt | heq | hgt
    · have hslope := hFconc.le_slope_of_hasDerivAt huI hu0_mem hlt hFderiv
      rw [hderiv0] at hslope
      have hu0sub : 0 < u0 - u := sub_pos.mpr hlt
      rw [slope_def_field] at hslope
      have h := (le_div_iff₀ hu0sub).mp hslope
      linarith
    · exact le_of_eq (by rw [heq])
    · have hslope := hFconc.slope_le_of_hasDerivAt hu0_mem huI hgt hFderiv
      rw [hderiv0] at hslope
      have hsub : 0 < u - u0 := sub_pos.mpr hgt
      rw [slope_def_field] at hslope
      have h := (div_le_iff₀ hsub).mp hslope
      linarith
  have hFu0 : F u0 = (p / 2) * w ^ (p - 2) := by
    simp only [F]
    rw [hu0_val]
    have hpow : (w ^ 2) ^ (p / 2) = w ^ p := by
      calc
        (w ^ 2) ^ (p / 2) = (w ^ (2 : ℝ)) ^ (p / 2) := by rw [Real.rpow_two]
        _ = w ^ ((2 : ℝ) * (p / 2)) := by rw [Real.rpow_mul (by positivity : 0 ≤ w)]
        _ = w ^ p := by congr 1; ring
    rw [hpow]
    have hw1 : w ^ (p - 1) = w ^ (p - 2) * w := by
      calc
        w ^ (p - 1) = w ^ ((p - 2) + 1) := by congr 1; ring
        _ = w ^ (p - 2) * w ^ (1 : ℝ) := Real.rpow_add hwpos _ _
        _ = w ^ (p - 2) * w := by rw [Real.rpow_one]
    simp only [u0]
    rw [hw1]
    field_simp [hwpos.ne']
    ring
  have hwpow : w ^ (p - 2) ≤ (1 / 2 : ℝ) ^ (p - 2) := by
    have hwle : (1 / 2 : ℝ) ≤ w := hw
    have hexpneg : p - 2 ≤ 0 := by linarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < 1 / 2) hwle hexpneg
  have h2pow : (1 / 2 : ℝ) ^ (p - 2) = 2 ^ (2 - p) := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hhalf : (p / 2) * w ^ (p - 2) ≤ (p / 2) * 2 ^ (2 - p) := by
    have hw2 : w ^ (p - 2) ≤ 2 ^ (2 - p) := hwpow.trans_eq h2pow
    exact mul_le_mul_of_nonneg_left hw2 (by positivity : 0 ≤ p / 2)
  have hp2le : p / 2 ≤ 1 := by linarith
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 - p) :=
    Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 - p)
  have hfinal : (p / 2) * 2 ^ (2 - p) ≤ 2 ^ (2 - p) := by
    nlinarith
  exact (hFu.trans hFu0.le).trans (hhalf.trans hfinal)

private lemma scalar_psi_lt_half {w p : ℝ} (hw0 : 0 ≤ w) (hw : w < 1 / 2)
    (hp1 : 1 < p) (hp2 : p < 2) :
    ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      (w ^ 2 + 1 + 2 * w * u) ^ (p / 2) - w ^ p - p * w ^ (p - 1) * u
        ≤ 2 ^ (2 - p) := by
  intro u hu
  by_cases hwz : w = 0
  · subst w
    have hbase : (1 : ℝ) ≤ 2 ^ (2 - p) := by
      have hle := Real.rpow_le_rpow zero_le_one (by norm_num : (1 : ℝ) ≤ 2)
        (show 0 ≤ 2 - p by linarith)
      simpa using hle
    have hp0 : p ≠ 0 := by linarith
    have hp1 : p - 1 ≠ 0 := by linarith
    simpa [Real.zero_rpow hp0, Real.zero_rpow hp1] using hbase
  let q : ℝ → ℝ := fun v => w ^ 2 + 1 + 2 * w * v
  let F : ℝ → ℝ := fun v => (q v) ^ (p / 2) - w ^ p - p * w ^ (p - 1) * v
  have hwpos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hwz)
  have hcont : ContinuousOn F (Set.Icc (-1 : ℝ) 1) := by
    apply Continuous.continuousOn
    have hqcont : Continuous q := by
      simp only [q]
      fun_prop
    exact ((Real.continuous_rpow_const (show 0 ≤ p / 2 by linarith)).comp hqcont).sub
      continuous_const |>.sub (continuous_const.mul continuous_id)
  have hdiff : DifferentiableOn ℝ F (interior (Set.Icc (-1 : ℝ) 1)) := by
    intro v hv
    rw [interior_Icc] at hv
    have hqpos : 0 < q v := by
      have hqeq : q v = w ^ 2 + (1 + 2 * w * v) := by simp only [q]; ring
      have hv' : -1 < v := hv.1
      have : 1 + 2 * w * v ≥ 1 - 2 * w := by nlinarith
      have hpos : 0 < 1 - 2 * w := by linarith
      nlinarith [sq_nonneg w]
    have hlin : HasDerivAt q (2 * w) v := by
      simpa [q] using ((hasDerivAt_id v).const_mul (2 * w)).const_add (w ^ 2 + 1)
    have hpow : HasDerivAt (fun z => (q z) ^ (p / 2))
        ((p / 2) * (q v) ^ (p / 2 - 1) * (2 * w)) v := by
      have h := (Real.hasDerivAt_rpow_const (x := q v) (p := p / 2)
        (Or.inl hqpos.ne')).comp v hlin
      simpa [Function.comp_def] using h
    have hlin2 : HasDerivAt (fun z : ℝ => p * w ^ (p - 1) * z)
        (p * w ^ (p - 1)) v := by
      simpa using (hasDerivAt_id v).const_mul (p * w ^ (p - 1))
    have hconst : HasDerivAt (fun _ : ℝ => w ^ p) 0 v := hasDerivAt_const _ _
    exact ((hpow.sub hconst).sub hlin2).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ v ∈ interior (Set.Icc (-1 : ℝ) 1), deriv F v ≤ 0 := by
    intro v hv
    rw [interior_Icc] at hv
    have hv' : -1 < v := hv.1
    have hqpos : 0 < q v := by
      have hqeq : q v = w ^ 2 + (1 + 2 * w * v) := by simp only [q]; ring
      have : 1 + 2 * w * v ≥ 1 - 2 * w := by nlinarith
      have hpos : 0 < 1 - 2 * w := by linarith
      nlinarith [sq_nonneg w]
    have hqgt : w ^ 2 < q v := by
      have hqeq : q v = w ^ 2 + (1 + 2 * w * v) := by simp only [q]; ring
      have : 1 + 2 * w * v ≥ 1 - 2 * w := by nlinarith
      nlinarith
    have hlin : HasDerivAt q (2 * w) v := by
      simpa [q] using ((hasDerivAt_id v).const_mul (2 * w)).const_add (w ^ 2 + 1)
    have hpow : HasDerivAt (fun z => (q z) ^ (p / 2))
        ((p / 2) * (q v) ^ (p / 2 - 1) * (2 * w)) v := by
      have h := (Real.hasDerivAt_rpow_const (x := q v) (p := p / 2)
        (Or.inl hqpos.ne')).comp v hlin
      simpa [Function.comp_def] using h
    have hlin2 : HasDerivAt (fun z : ℝ => p * w ^ (p - 1) * z)
        (p * w ^ (p - 1)) v := by
      simpa using (hasDerivAt_id v).const_mul (p * w ^ (p - 1))
    have hconst : HasDerivAt (fun _ : ℝ => w ^ p) 0 v := hasDerivAt_const _ _
    have hFderiv : HasDerivAt F ((p / 2) * (q v) ^ (p / 2 - 1) * (2 * w) -
        p * w ^ (p - 1)) v := by
      simpa [F] using (hpow.sub hconst).sub hlin2
    rw [hFderiv.deriv]
    have hexpneg : p / 2 - 1 < 0 := by linarith
    have hcompare : (q v) ^ (p / 2 - 1) ≤ (w ^ 2) ^ (p / 2 - 1) := by
      exact Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < w ^ 2) hqgt.le hexpneg.le
    have hw2 : (w ^ 2) ^ (p / 2 - 1) = w ^ (p - 2) := by
      calc
        (w ^ 2) ^ (p / 2 - 1) = (w ^ (2 : ℝ)) ^ (p / 2 - 1) := by rw [Real.rpow_two]
        _ = w ^ ((2 : ℝ) * (p / 2 - 1)) := by rw [Real.rpow_mul (by positivity : 0 ≤ w)]
        _ = w ^ (p - 2) := by congr 1; ring
    rw [hw2] at hcompare
    have hw1 : w ^ (p - 1) = w ^ (p - 2) * w := by
      calc
        w ^ (p - 1) = w ^ ((p - 2) + 1) := by congr 1; ring
        _ = w ^ (p - 2) * w ^ (1 : ℝ) := Real.rpow_add (by linarith : 0 < w) _ _
        _ = w ^ (p - 2) * w := by rw [Real.rpow_one]
    rw [hw1]
    have hmul : (p / 2) * (q v) ^ (p / 2 - 1) * (2 * w) ≤
        (p / 2) * w ^ (p - 2) * (2 * w) := by gcongr
    nlinarith [hmul, hwpos]
  have hanti : AntitoneOn F (Set.Icc (-1 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc (-1 : ℝ) 1) hcont hdiff hnonpos
  have hle_end : F u ≤ F (-1) := by
    have hneg_mem : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    exact hanti hneg_mem hu (by linarith [hu.1])
  have hFneg : F (-1) = (1 - w) ^ p - w ^ p + p * w ^ (p - 1) := by
    simp only [F, q]
    have hq : w ^ 2 + 1 + 2 * w * (-1) = (1 - w) ^ 2 := by ring
    rw [hq]
    have hpow : ((1 - w) ^ 2) ^ (p / 2) = (1 - w) ^ p := by
      have h1w : 0 ≤ 1 - w := by linarith
      exact sq_rpow_half (p := p) h1w
    rw [hpow]
    ring
  have hpin := pinelis_2015_prop_1_8 p w hp1 hp2 hw0 hw.le
  exact hle_end.trans (by rw [hFneg]; exact hpin)

private lemma scalar_psi_bound {w p : ℝ} (hw0 : 0 ≤ w)
    (hp1 : 1 < p) (hp2 : p < 2) :
    ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      (w ^ 2 + 1 + 2 * w * u) ^ (p / 2) - w ^ p - p * w ^ (p - 1) * u
        ≤ 2 ^ (2 - p) := by
  intro u hu
  by_cases hw : 1 / 2 ≤ w
  · exact scalar_psi_ge_half hw hp1 hp2 u hu
  · exact scalar_psi_lt_half hw0 (lt_of_not_ge hw) hp1 hp2 u hu

lemma norm_rpow_bregman_le_linf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ‖x + y‖ ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p - 2) * inner ℝ x y
      ≤ 2 ^ (2 - p) * ‖y‖ ^ p := by
  by_cases hx0 : ‖x‖ = 0
  · have hx : x = 0 := norm_eq_zero.mp hx0
    subst x
    have hp0 : p ≠ 0 := by linarith
    have hbase : (1 : ℝ) ≤ 2 ^ (2 - p) := by
      have hle := Real.rpow_le_rpow zero_le_one (by norm_num : (1 : ℝ) ≤ 2)
        (show 0 ≤ 2 - p by linarith)
      simpa using hle
    simp only [zero_add, norm_zero, inner_zero_left, mul_zero]
    rw [Real.zero_rpow hp0]
    have hy_nonneg : 0 ≤ ‖y‖ ^ p := Real.rpow_nonneg (norm_nonneg y) _
    have hmul : ‖y‖ ^ p ≤ 2 ^ (2 - p) * ‖y‖ ^ p := by
      simpa using mul_le_mul_of_nonneg_right hbase hy_nonneg
    simpa using hmul
  · by_cases hy0 : ‖y‖ = 0
    · have hy : y = 0 := norm_eq_zero.mp hy0
      subst y
      have hp0 : p ≠ 0 := by linarith
      simp [Real.zero_rpow hp0]
    · have ha : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have hr : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
      let w : ℝ := ‖x‖ / ‖y‖
      let u : ℝ := inner ℝ x y / (‖x‖ * ‖y‖)
      have hw0 : 0 ≤ w := by positivity
      have hprod : ‖x‖ * ‖y‖ ≠ 0 := by positivity
      have hinner : inner ℝ x y = ‖x‖ * ‖y‖ * u := by
        simp only [u]
        field_simp [hprod]
      have hu_abs : |u| ≤ 1 := by
        have h := abs_real_inner_le_norm x y
        have hdiv : |inner ℝ x y / (‖x‖ * ‖y‖)| ≤ 1 := by
          rw [abs_div, abs_of_pos (mul_pos ha hr)]
          exact (div_le_one (mul_pos ha hr)).mpr h
        simpa [u] using hdiv
      have hu : u ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hu_abs
      have hsq : ‖x + y‖ ^ 2 = ‖y‖ ^ 2 * (w ^ 2 + 1 + 2 * w * u) := by
        rw [norm_add_sq_real, hinner]
        simp only [w]
        field_simp [hr.ne']
        ring
      have hpow : ‖x + y‖ ^ p =
          (‖y‖ ^ p) * ((w ^ 2 + 1 + 2 * w * u) ^ (p / 2)) := by
        conv_lhs => rw [← sq_rpow_half (norm_nonneg (x + y)) (p := p)]
        rw [hsq]
        have hq_nonneg : 0 ≤ w ^ 2 + 1 + 2 * w * u := by
          have hterm : 2 * w * (-1) ≤ 2 * w * u := by gcongr; exact hu.1
          nlinarith [sq_nonneg (w - 1)]
        rw [Real.mul_rpow (sq_nonneg ‖y‖) hq_nonneg]
        rw [sq_rpow_half (p := p) (norm_nonneg y)]
      have hx_eq : ‖x‖ = ‖y‖ * w := by
        simp only [w]
        field_simp [hr.ne']
      have hlin : p * ‖x‖ ^ (p - 2) * inner ℝ x y
          = p * ‖y‖ ^ p * w ^ (p - 1) * u := by
        have ha1 : ‖y‖ ^ (p - 1) = ‖y‖ ^ (p - 2) * ‖y‖ := by
          calc
            ‖y‖ ^ (p - 1) = ‖y‖ ^ ((p - 2) + 1) := by congr 1; ring
            _ = ‖y‖ ^ (p - 2) * ‖y‖ ^ (1 : ℝ) := Real.rpow_add hr _ _
            _ = ‖y‖ ^ (p - 2) * ‖y‖ := by rw [Real.rpow_one]
        have ha2 : ‖y‖ ^ p = ‖y‖ ^ (p - 1) * ‖y‖ := by
          calc
            ‖y‖ ^ p = ‖y‖ ^ ((p - 1) + 1) := by congr 1; ring
            _ = ‖y‖ ^ (p - 1) * ‖y‖ ^ (1 : ℝ) := Real.rpow_add hr _ _
            _ = ‖y‖ ^ (p - 1) * ‖y‖ := by rw [Real.rpow_one]
        have hw1 : w ^ (p - 1) = w ^ (p - 2) * w := by
          have hwpos : 0 < w := by positivity
          calc
            w ^ (p - 1) = w ^ ((p - 2) + 1) := by congr 1; ring
            _ = w ^ (p - 2) * w ^ (1 : ℝ) := Real.rpow_add hwpos _ _
            _ = w ^ (p - 2) * w := by rw [Real.rpow_one]
        have hxp1 : ‖x‖ ^ (p - 2) = ‖y‖ ^ (p - 2) * w ^ (p - 2) := by
          rw [hx_eq, Real.mul_rpow (norm_nonneg y) hw0]
        rw [hxp1, hinner, hx_eq]
        calc
          p * (‖y‖ ^ (p - 2) * w ^ (p - 2)) * (‖y‖ * w * ‖y‖ * u)
              = p * (‖y‖ ^ (p - 2) * ‖y‖) * ‖y‖ * (w ^ (p - 2) * w) * u := by ring
          _ = p * ‖y‖ ^ (p - 1) * ‖y‖ * w ^ (p - 1) * u := by
                rw [← ha1, ← hw1]
          _ = p * (‖y‖ ^ (p - 1) * ‖y‖) * w ^ (p - 1) * u := by ring
          _ = p * ‖y‖ ^ p * w ^ (p - 1) * u := by rw [← ha2]
      have hxp : ‖x‖ ^ p = ‖y‖ ^ p * w ^ p := by
        calc
          ‖x‖ ^ p = (‖y‖ * w) ^ p := by rw [hx_eq]
          _ = ‖y‖ ^ p * w ^ p := Real.mul_rpow (norm_nonneg y) hw0
      have hscalar := scalar_psi_bound hw0 hp1 hp2 u hu
      rw [hpow, hlin, hxp]
      calc
        ‖y‖ ^ p * (w ^ 2 + 1 + 2 * w * u) ^ (p / 2) - ‖y‖ ^ p * w ^ p -
              p * ‖y‖ ^ p * w ^ (p - 1) * u
            = ‖y‖ ^ p * ((w ^ 2 + 1 + 2 * w * u) ^ (p / 2) - w ^ p -
                p * w ^ (p - 1) * u) := by ring
        _ ≤ ‖y‖ ^ p * 2 ^ (2 - p) := by
              exact mul_le_mul_of_nonneg_left hscalar (Real.rpow_nonneg (norm_nonneg y) _)
        _ = 2 ^ (2 - p) * ‖y‖ ^ p := by ring

private lemma hfun_eq_intervalIntegral {a r p : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hp : 2 ≤ p) :
    (a + r) ^ p - a ^ p - p * a ^ (p - 1) * r =
      ∫ t in (0 : ℝ)..1, (1 - t) * p * (p - 1) * (a + t * r) ^ (p - 2) * r ^ 2 := by
  let F : ℝ → ℝ :=
    fun t => ((1 - t) * p) * ((a + t * r) ^ (p - 1) * r) + (a + t * r) ^ p
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - t) * p * (p - 1) * (a + t * r) ^ (p - 2) * r ^ 2) t := by
    intro t ht
    have hp1 : 1 ≤ p - 1 := by linarith
    have hp0 : 1 ≤ p := by linarith
    have hlin : HasDerivAt (fun s : ℝ => a + s * r) r t := by
      simpa using ((hasDerivAt_id t).mul_const r).const_add a
    have hpow1 : HasDerivAt (fun s : ℝ => (a + s * r) ^ (p - 1))
        ((p - 1) * (a + t * r) ^ (p - 2) * r) t := by
      have h := (Real.hasDerivAt_rpow_const (x := a + t * r) (p := p - 1) (Or.inr hp1)).comp t hlin
      simpa [Function.comp_def, show p - 1 - 1 = p - 2 by ring] using h
    have hpow0 : HasDerivAt (fun s : ℝ => (a + s * r) ^ p)
        (p * (a + t * r) ^ (p - 1) * r) t := by
      have h := (Real.hasDerivAt_rpow_const (x := a + t * r) (p := p) (Or.inr hp0)).comp t hlin
      simpa [Function.comp_def] using h
    have hlin1 : HasDerivAt (fun s : ℝ => (1 - s) * p) (-p) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have h2 := h1.mul_const p
      convert h2 using 1
      ring
    have hpowr := hpow1.mul_const r
    have hprod := hlin1.mul hpowr
    have hsum := hprod.add hpow0
    convert hsum using 1
    ring
  let G : ℝ → ℝ := fun t => (1 - t) * p * (p - 1) * (a + t * r) ^ (p - 2) * r ^ 2
  have hGcont : Continuous G := by
    have hlin : Continuous (fun t : ℝ => a + t * r) := by fun_prop
    have hpow : Continuous (fun t : ℝ => (a + t * r) ^ (p - 2)) :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ p - 2)).comp hlin
    fun_prop
  have hint : IntervalIntegrable G volume (0 : ℝ) 1 := hGcont.continuousOn.intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hF0 : F 0 = p * a ^ (p - 1) * r + a ^ p := by
    simp only [F]
    ring
  have hF1 : F 1 = (a + r) ^ p := by
    simp only [F]
    ring
  rw [h, hF1, hF0]
  ring

private lemma endpoint_rpow_mono {a r₁ r₂ p : ℝ} (ha : 0 ≤ a) (hr₁ : 0 ≤ r₁)
    (h12 : r₁ ≤ r₂) (hp : 2 ≤ p) :
    (a + r₁) ^ p - a ^ p - p * a ^ (p - 1) * r₁
      ≤ (a + r₂) ^ p - a ^ p - p * a ^ (p - 1) * r₂ := by
  rw [hfun_eq_intervalIntegral ha hr₁ hp, hfun_eq_intervalIntegral ha (hr₁.trans h12) hp]
  let f : ℝ → ℝ := fun t => (1 - t) * p * (p - 1) * (a + t * r₁) ^ (p - 2) * r₁ ^ 2
  let g : ℝ → ℝ := fun t => (1 - t) * p * (p - 1) * (a + t * r₂) ^ (p - 2) * r₂ ^ 2
  have hf_cont : Continuous f := by
    have hbase : Continuous (fun t : ℝ => a + t * r₁) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hpow : Continuous (fun t : ℝ => (a + t * r₁) ^ (p - 2)) :=
      (Real.continuous_rpow_const (show 0 ≤ p - 2 by linarith)).comp hbase
    dsimp [f]
    fun_prop
  have hg_cont : Continuous g := by
    have hbase : Continuous (fun t : ℝ => a + t * r₂) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hpow : Continuous (fun t : ℝ => (a + t * r₂) ^ (p - 2)) :=
      (Real.continuous_rpow_const (show 0 ≤ p - 2 by linarith)).comp hbase
    dsimp [g]
    fun_prop
  have hfI : IntervalIntegrable f volume (0 : ℝ) 1 := hf_cont.intervalIntegrable _ _
  have hgI : IntervalIntegrable g volume (0 : ℝ) 1 := hg_cont.intervalIntegrable _ _
  refine intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1)
    (by norm_num) hfI hgI ?_
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hfac0 : 0 ≤ (1 - t) * p * (p - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hbasele : a + t * r₁ ≤ a + t * r₂ := by gcongr
  have hbase0 : 0 ≤ a + t * r₁ := add_nonneg ha (mul_nonneg ht0 hr₁)
  have hpowle : (a + t * r₁) ^ (p - 2) ≤ (a + t * r₂) ^ (p - 2) :=
    Real.rpow_le_rpow hbase0 hbasele (by linarith)
  have hsqle : r₁ ^ 2 ≤ r₂ ^ 2 := by gcongr
  have h1 := mul_le_mul_of_nonneg_left hpowle hfac0
  have h2 := mul_le_mul h1 hsqle (sq_nonneg r₁) (by
    have : 0 ≤ (a + t * r₂) ^ (p - 2) :=
      Real.rpow_nonneg (add_nonneg ha (mul_nonneg ht0 (hr₁.trans h12))) _
    exact mul_nonneg hfac0 this)
  simpa [mul_assoc] using h2

private lemma strictConvexOn_one_add_rpow {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u => (1 + u) ^ p) := by
  refine ⟨convex_Ici (0 : ℝ), ?_⟩
  intro x hx y hy hne a b ha hb hab
  have hx1 : 1 + x ∈ Set.Ici (0 : ℝ) := by
    exact Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hx])
  have hy1 : 1 + y ∈ Set.Ici (0 : ℝ) := by
    exact Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hy])
  have hne1 : 1 + x ≠ 1 + y := by
    intro h
    apply hne
    linarith
  have h := (strictConvexOn_rpow hp).2 hx1 hy1 hne1 ha hb hab
  have hcombo : 1 + (a • x + b • y) = a • (1 + x) + b • (1 + y) := by
    rw [show a • x + b • y = a * x + b * y by rw [smul_eq_mul, smul_eq_mul]]
    rw [smul_eq_mul, smul_eq_mul]
    nlinarith [hab]
  change (1 + (a • x + b • y)) ^ p < a • (1 + x) ^ p + b • (1 + y) ^ p
  rwa [hcombo]

private lemma one_add_rpow_secant_strictMono {p : ℝ} (hp : 1 < p) :
    StrictMonoOn (fun u : ℝ => ((1 + u) ^ p - 1) / u) (Set.Ioi (0 : ℝ)) := by
  intro u hu v hv huv
  have hupos : 0 < u := hu
  have hvpos : 0 < v := hv
  let α : ℝ := 1 - u / v
  let β : ℝ := u / v
  have hα : 0 < α := by
    dsimp [α]
    rw [sub_pos, div_lt_one hvpos]
    exact huv
  have hβ : 0 < β := div_pos hupos hvpos
  have hαβ : α + β = 1 := by
    dsimp [α, β]
    ring
  have hx0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := by simp
  have hyv : v ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr hvpos.le
  have hne : (0 : ℝ) ≠ v := Ne.symm hvpos.ne'
  have hstrict := (strictConvexOn_one_add_rpow hp).2 hx0 hyv hne hα hβ hαβ
  have hpoint : 1 + (α • (0 : ℝ) + β • v) = 1 + u := by
    rw [smul_eq_mul, smul_eq_mul]
    dsimp [α, β]
    field_simp [hvpos.ne']
    ring
  have hstrict' : (1 + u) ^ p < α * 1 + β * (1 + v) ^ p := by
    have hs : (1 + (α • (0 : ℝ) + β • v)) ^ p < α * 1 + β * (1 + v) ^ p := by
      simpa [smul_eq_mul] using hstrict
    rw [hpoint] at hs
    exact hs
  have hpow : (1 + u) ^ p < 1 + (u / v) * ((1 + v) ^ p - 1) := by
    calc
      (1 + u) ^ p < α * 1 + β * (1 + v) ^ p := hstrict'
      _ = 1 + (u / v) * ((1 + v) ^ p - 1) := by
            dsimp [α, β]
            ring
  have hstep : (1 + u) ^ p - 1 < (u / v) * ((1 + v) ^ p - 1) := by linarith
  rw [div_lt_div_iff₀ hupos hvpos]
  calc
    ((1 + u) ^ p - 1) * v < ((u / v) * ((1 + v) ^ p - 1)) * v :=
      mul_lt_mul_of_pos_right hstep hvpos
    _ = ((1 + v) ^ p - 1) * u := by
      field_simp [hvpos.ne']

private noncomputable def hstar (p u : ℝ) : ℝ := ((1 + u) ^ p - 1 - p * u) / u

private lemma hstar_strictMono {p : ℝ} (hp : 1 < p) :
    StrictMonoOn (hstar p) (Set.Ioi (0 : ℝ)) := by
  intro u hu v hv huv
  have hupos : 0 < u := hu
  have hvpos : 0 < v := hv
  have h := one_add_rpow_secant_strictMono hp hu hv huv
  have huval : hstar p u = ((1 + u) ^ p - 1) / u - p := by
    dsimp [hstar]
    field_simp [hupos.ne']
  have hvval : hstar p v = ((1 + v) ^ p - 1) / v - p := by
    dsimp [hstar]
    field_simp [hvpos.ne']
  rw [huval, hvval]
  linarith

private lemma hstar_le_quadratic {p u : ℝ} (hp : 2 ≤ p) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    hstar p u ≤ (p * (p - 1) * 2 ^ (p - 2)) * u := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  have hbase := hfun_eq_intervalIntegral (a := 1) (r := u) (p := p)
    (by norm_num) hu0.le hp
  have hleft : (1 + u) ^ p - 1 - p * u
      = ∫ t in (0 : ℝ)..1, (1 - t) * p * (p - 1) * (1 + t * u) ^ (p - 2) * u ^ 2 := by
    simpa using hbase
  let C : ℝ := p * (p - 1) * 2 ^ (p - 2)
  let K : ℝ → ℝ := fun t => (1 - t) * p * (p - 1) * (1 + t * u) ^ (p - 2) * u ^ 2
  have hK_cont : Continuous K := by
    have hlin : Continuous (fun t : ℝ => 1 + t * u) := by fun_prop
    have hpow : Continuous (fun t : ℝ => (1 + t * u) ^ (p - 2)) :=
      (Real.continuous_rpow_const hp2).comp hlin
    dsimp [K]
    fun_prop
  have hC_cont : Continuous (fun _ : ℝ => C * u ^ 2) := continuous_const
  have hK_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, K t ≤ C * u ^ 2 := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hbase0 : 0 ≤ 1 + t * u := by nlinarith [mul_nonneg ht0 hu0.le]
    have hbasele : 1 + t * u ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left ht1 hu0.le]
    have hpowle : (1 + t * u) ^ (p - 2) ≤ 2 ^ (p - 2) :=
      Real.rpow_le_rpow hbase0 hbasele hp2
    have hnonneg : 0 ≤ (1 - t) * p * (p - 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    dsimp [K, C]
    have h1 := mul_le_mul_of_nonneg_left hpowle hnonneg
    calc
      (1 - t) * p * (p - 1) * (1 + t * u) ^ (p - 2) * u ^ 2
          ≤ (1 - t) * p * (p - 1) * 2 ^ (p - 2) * u ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg u)
      _ ≤ 1 * p * (p - 1) * 2 ^ (p - 2) * u ^ 2 := by
            have hpcoef0 : 0 ≤ p * (p - 1) * (2 : ℝ) ^ (p - 2) * u ^ 2 := by
              exact mul_nonneg
                (mul_nonneg (mul_nonneg hp0.le (by linarith)) (Real.rpow_nonneg (by norm_num) _))
                (sq_nonneg u)
            have h1t : 1 - t ≤ 1 := by linarith
            nlinarith
      _ = p * (p - 1) * 2 ^ (p - 2) * u ^ 2 := by ring
  have hKI : IntervalIntegrable K volume (0 : ℝ) 1 := hK_cont.intervalIntegrable _ _
  have hCI : IntervalIntegrable (fun _ : ℝ => C * u ^ 2) volume (0 : ℝ) 1 :=
    hC_cont.intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1)
    (by norm_num) hKI hCI hK_le
  have hconst : ∫ t in (0 : ℝ)..1, C * u ^ 2 = C * u ^ 2 := by
    rw [intervalIntegral.integral_const]
    norm_num
  have hg_le : (1 + u) ^ p - 1 - p * u ≤ C * u ^ 2 := by
    rw [hleft]
    exact hmono.trans_eq hconst
  rw [hstar, div_le_iff₀ hu0]
  calc
    (1 + u) ^ p - 1 - p * u ≤ C * u ^ 2 := hg_le
    _ = (C * u) * u := by ring

private lemma hstar_ge_quadratic {p u : ℝ} (hp : 2 ≤ p) (hu0 : 0 < u) :
    (p * (p - 1) / 2) * u ≤ hstar p u := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  have hbase := hfun_eq_intervalIntegral (a := 1) (r := u) (p := p)
    (by norm_num) hu0.le hp
  let K : ℝ → ℝ := fun t =>
    (1 - t) * p * (p - 1) * (1 + t * u) ^ (p - 2) * u ^ 2
  let Lfun : ℝ → ℝ := fun t => (1 - t) * (p * (p - 1)) * u ^ 2
  have hK_cont : Continuous K := by
    have hlin : Continuous (fun t : ℝ => 1 + t * u) := by fun_prop
    have hpow : Continuous (fun t : ℝ => (1 + t * u) ^ (p - 2)) :=
      (Real.continuous_rpow_const hp2).comp hlin
    dsimp [K]
    fun_prop
  have hL_cont : Continuous Lfun := by
    dsimp [Lfun]
    fun_prop
  have hK_ge_L : ∀ t ∈ Set.Icc (0 : ℝ) 1, Lfun t ≤ K t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hbase1 : 1 ≤ 1 + t * u := by nlinarith [mul_nonneg ht0 hu0.le]
    have hpow1 : 1 ≤ (1 + t * u) ^ (p - 2) := by
      simpa using Real.rpow_le_rpow zero_le_one hbase1 hp2
    have hfac0 : 0 ≤ (1 - t) * p * (p - 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    dsimp [Lfun, K]
    calc
      (1 - t) * (p * (p - 1)) * u ^ 2
          = (1 - t) * p * (p - 1) * 1 * u ^ 2 := by ring
      _ ≤ (1 - t) * p * (p - 1) * (1 + t * u) ^ (p - 2) * u ^ 2 := by
            gcongr
  have hKI : IntervalIntegrable K volume (0 : ℝ) 1 := hK_cont.intervalIntegrable _ _
  have hLI : IntervalIntegrable Lfun volume (0 : ℝ) 1 := hL_cont.intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1)
    (by norm_num) hLI hKI hK_ge_L
  have hLint : ∫ t in (0 : ℝ)..1, Lfun t = (p * (p - 1) / 2) * u ^ 2 := by
    have hEq : Lfun = fun t : ℝ => (p * (p - 1) * u ^ 2) * (1 - t) := by
      ext t
      dsimp [Lfun]
      ring
    rw [hEq, intervalIntegral.integral_const_mul]
    have hlin : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
      have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
        continuous_const.intervalIntegrable _ _
      have hintid : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
        continuous_id.intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hint1 hintid]
      simp [integral_id]
      norm_num
    rw [hlin]
    ring
  have hbase' : (1 + u) ^ p - 1 - p * u =
      ∫ t in (0 : ℝ)..1, (1 - t) * p * (p - 1) * (1 + t * u) ^ (p - 2) * u ^ 2 := by
    simpa using hbase
  have hnum : (p * (p - 1) / 2) * u ^ 2 ≤ (1 + u) ^ p - 1 - p * u := by
    rw [hbase']
    exact hLint.symm.trans_le hmono
  rw [hstar, le_div_iff₀ hu0]
  calc
    (p * (p - 1) / 2) * u * u = (p * (p - 1) / 2) * u ^ 2 := by ring
    _ ≤ (1 + u) ^ p - 1 - p * u := hnum

private lemma hstar_ge_of_large {p u T : ℝ} (hp : 1 < p) (hu1 : 1 ≤ u)
    (hu : T + p + 1 ≤ u ^ (p - 1)) :
    T ≤ hstar p u := by
  have hupos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hp0 : 0 < p := by linarith
  have hupow_le : u ^ p ≤ (1 + u) ^ p := by
    exact Real.rpow_le_rpow (le_trans zero_le_one hu1) (by linarith) hp0.le
  have hpow_div : u ^ p / u = u ^ (p - 1) := by
    exact (Real.rpow_sub_one hupos.ne' p).symm
  have hinv_le : 1 / u ≤ 1 := by
    rw [div_le_one hupos]
    exact hu1
  have hlower : u ^ (p - 1) - 1 / u - p ≤ hstar p u := by
    dsimp [hstar]
    have hnum : u ^ p - 1 - p * u ≤ (1 + u) ^ p - 1 - p * u := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum hupos.le
    have hleft_eq : (u ^ p - 1 - p * u) / u = u ^ (p - 1) - 1 / u - p := by
      rw [← hpow_div]
      field_simp [hupos.ne']
    rwa [hleft_eq] at hdiv
  have hchain : u ^ (p - 1) - 1 / u - p ≤ hstar p u := hlower
  have hlowerT : T ≤ u ^ (p - 1) - 1 / u - p := by
    have h1 : u ^ (p - 1) - 1 - p ≤ u ^ (p - 1) - 1 / u - p := by linarith
    linarith
  exact hlowerT.trans hchain

private lemma hstar_exists_lt {p T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ hstar p u < T := by
  let C : ℝ := p * (p - 1) * 2 ^ (p - 2)
  have hp1 : 1 < p := by linarith
  have hCpos : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (by norm_num) _)
  let u : ℝ := min 1 (T / (2 * C))
  have hu0 : 0 < u := by
    dsimp [u]
    rw [lt_min_iff]
    constructor
    · norm_num
    · positivity
  have hu1 : u ≤ 1 := min_le_left 1 _
  have huT : u ≤ T / (2 * C) := min_le_right _ _
  refine ⟨u, hu0, hu1, ?_⟩
  have hle := hstar_le_quadratic hp hu0 hu1
  have hCu : C * u ≤ T / 2 := by
    have := mul_le_mul_of_nonneg_left huT hCpos.le
    field_simp [hCpos.ne'] at this ⊢
    linarith
  have hCu' : C * u < T := by linarith
  exact hle.trans_lt hCu'

private lemma hstar_exists_ge {p T : ℝ} (hp : 1 < p) (hT : 0 ≤ T) :
    ∃ u : ℝ, 1 ≤ u ∧ T ≤ hstar p u := by
  have hp0 : 0 < p := by linarith
  have hp1pos : 0 < p - 1 := by linarith
  let V : ℝ := T + p + 1
  have hV1 : 1 ≤ V := by
    dsimp [V]
    linarith
  let u : ℝ := V ^ (1 / (p - 1))
  have hu1 : 1 ≤ u := by
    dsimp [u]
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hV1
      (by positivity : 0 ≤ 1 / (p - 1))
    simpa using h
  have hupow : u ^ (p - 1) = V := by
    dsimp [u]
    rw [← Real.rpow_mul (by linarith : 0 ≤ V)]
    have hmul : (1 / (p - 1)) * (p - 1) = 1 := by
      field_simp [hp1pos.ne']
    rw [hmul, Real.rpow_one]
  refine ⟨u, hu1, ?_⟩
  apply hstar_ge_of_large hp hu1
  rw [hupow]

private lemma hstar_sublevel_nonempty {p mu L : ℝ} (hp2 : 2 ≤ p) (hmu : 0 < mu) (hL : 0 < L) :
    ({u : ℝ | 0 < u ∧ hstar p u < p * mu / L}).Nonempty := by
  have hp1 : 1 < p := by linarith
  have hT : 0 < p * mu / L := div_pos (mul_pos (by linarith) hmu) hL
  obtain ⟨u, hu0, _, huT⟩ := hstar_exists_lt hp2 hT
  exact ⟨u, hu0, huT⟩

private lemma hstar_sublevel_bddAbove {p mu L : ℝ} (hp1 : 1 < p) (hmu : 0 < mu)
    (hL : 0 < L) :
    BddAbove {u : ℝ | 0 < u ∧ hstar p u < p * mu / L} := by
  have hT : 0 < p * mu / L := div_pos (mul_pos (by linarith) hmu) hL
  obtain ⟨u1, hu1ge, hu1T⟩ := hstar_exists_ge hp1 hT.le
  refine ⟨u1, ?_⟩
  intro v hv
  by_contra hnot
  have hlt : u1 < v := lt_of_not_ge hnot
  have hu1pos : 0 < u1 := lt_of_lt_of_le zero_lt_one hu1ge
  have hmono := hstar_strictMono hp1 hu1pos hv.1 hlt
  linarith [hv.2]

private lemma hstar_sublevel_sSup_pos {p mu L : ℝ} (hp1 : 1 < p) (hp2 : 2 ≤ p)
    (hmu : 0 < mu) (hL : 0 < L) :
    0 < sSup {u : ℝ | 0 < u ∧ hstar p u < p * mu / L} := by
  let S : Set ℝ := {u : ℝ | 0 < u ∧ hstar p u < p * mu / L}
  have hne : S.Nonempty := hstar_sublevel_nonempty hp2 hmu hL
  have hbdd : BddAbove S := hstar_sublevel_bddAbove hp1 hmu hL
  obtain ⟨u0, hu0S⟩ := hne
  exact lt_of_lt_of_le hu0S.1 (le_csSup hbdd hu0S)

noncomputable def gammaP (p mu L : ℝ) : ℝ := by
  classical
  exact if 2 ≤ p then sSup {u : ℝ | 0 < u ∧ hstar p u < p * mu / L} / L
    else (p * mu / (2 ^ (2 - p) * L ^ p)) ^ (1 / (p - 1))

noncomputable def rhoPow (p mu L γ : ℝ) : ℝ := by
  classical
  exact if 2 ≤ p then (1 + γ * L) ^ p - p * γ * L - p * mu * γ
    else 1 - p * mu * γ + 2 ^ (2 - p) * L ^ p * γ ^ p

private lemma gammaP_pos {p mu L : ℝ} (hp1 : 1 < p) (hmu : 0 < mu) (hL : 0 < L) :
    0 < gammaP p mu L := by
  by_cases hp2 : 2 ≤ p
  · rw [gammaP, if_pos hp2]
    exact div_pos (hstar_sublevel_sSup_pos hp1 hp2 hmu hL) hL
  · rw [gammaP, if_neg hp2]
    have hCpos : 0 < (2 : ℝ) ^ (2 - p) * L ^ p :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hL _)
    have hBpos : 0 < p * mu / ((2 : ℝ) ^ (2 - p) * L ^ p) :=
      div_pos (mul_pos (by linarith) hmu) hCpos
    exact Real.rpow_pos_of_pos hBpos _

private lemma gammaP_ge_two_hstar {p mu L γ : ℝ} (hp1 : 1 < p) (hp2 : 2 ≤ p)
    (hmu : 0 < mu) (hL : 0 < L) (hγ0 : 0 < γ) (hγlt : γ < gammaP p mu L) :
    hstar p (γ * L) < p * mu / L := by
  let S : Set ℝ := {u : ℝ | 0 < u ∧ hstar p u < p * mu / L}
  have hne : S.Nonempty := hstar_sublevel_nonempty hp2 hmu hL
  have hmul : γ * L < sSup S := by
    have h := mul_lt_mul_of_pos_right hγlt hL
    rw [gammaP, if_pos hp2] at h
    rw [div_mul_cancel₀ _ hL.ne'] at h
    exact h
  obtain ⟨v, hvS, huv⟩ := exists_lt_of_lt_csSup hne hmul
  have hupos : 0 < γ * L := mul_pos hγ0 hL
  exact (hstar_strictMono hp1 hupos hvS.1 huv).trans hvS.2

private lemma gammaP_lt_two_rpow {p mu L γ : ℝ} (hp1 : 1 < p) (hp2 : ¬ 2 ≤ p)
    (hmu : 0 < mu) (hL : 0 < L) (hγ0 : 0 < γ) (hγlt : γ < gammaP p mu L) :
    γ ^ (p - 1) < p * mu / ((2 : ℝ) ^ (2 - p) * L ^ p) := by
  have hpm1 : 0 < p - 1 := by linarith
  have hCpos : 0 < (2 : ℝ) ^ (2 - p) * L ^ p :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hL _)
  have hBpos : 0 < p * mu / ((2 : ℝ) ^ (2 - p) * L ^ p) :=
    div_pos (mul_pos (by linarith) hmu) hCpos
  have hstep := Real.rpow_lt_rpow hγ0.le hγlt hpm1
  rw [gammaP, if_neg hp2] at hstep
  have hpow : (((p * mu / ((2 : ℝ) ^ (2 - p) * L ^ p)) ^ (1 / (p - 1))) ^ (p - 1))
      = p * mu / ((2 : ℝ) ^ (2 - p) * L ^ p) := by
    rw [← Real.rpow_mul hBpos.le]
    have h1 : (1 / (p - 1)) * (p - 1) = 1 := by field_simp [hpm1.ne']
    rw [h1, Real.rpow_one]
  rwa [hpow] at hstep

private lemma rhoPow_ge_two_eq {p mu L γ : ℝ} (hp2 : 2 ≤ p) :
    rhoPow p mu L γ = (1 - p * mu * γ) + ((1 + γ * L) ^ p - 1 - p * γ * L) := by
  rw [rhoPow, if_pos hp2]
  ring

private lemma rhoPow_lt_two_eq {p mu L γ : ℝ} (hp2 : ¬ 2 ≤ p) :
    rhoPow p mu L γ = 1 - p * mu * γ + 2 ^ (2 - p) * L ^ p * γ ^ p := by
  rw [rhoPow, if_neg hp2]

private lemma rhoPow_lt_one {p mu L γ : ℝ} (hp1 : 1 < p) (hmu : 0 < mu) (hL : 0 < L)
    (hγ0 : 0 < γ) (hγlt : γ < gammaP p mu L) : rhoPow p mu L γ < 1 := by
  by_cases hp2 : 2 ≤ p
  · have hcond := gammaP_ge_two_hstar hp1 hp2 hmu hL hγ0 hγlt
    have huLpos : 0 < γ * L := mul_pos hγ0 hL
    have hmul := mul_lt_mul_of_pos_right hcond huLpos
    rw [hstar] at hmul
    have hsimpl : ((1 + (γ * L)) ^ p - 1 - p * (γ * L)) / (γ * L) * (γ * L)
        = (1 + (γ * L)) ^ p - 1 - p * (γ * L) := by
      field_simp [huLpos.ne']
    have hrhs : p * mu / L * (γ * L) = p * mu * γ := by
      field_simp [hL.ne']
    rw [hsimpl, hrhs] at hmul
    rw [rhoPow_ge_two_eq hp2]
    linarith
  · have hcond := gammaP_lt_two_rpow hp1 hp2 hmu hL hγ0 hγlt
    let C : ℝ := (2 : ℝ) ^ (2 - p) * L ^ p
    have hCpos : 0 < C := by
      dsimp [C]
      exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hL _)
    have hCpow : C * (γ ^ (p - 1)) < p * mu := by
      have h := mul_lt_mul_of_pos_left hcond hCpos
      have hrhs : C * (p * mu / C) = p * mu := by
        field_simp [hCpos.ne']
      rw [hrhs] at h
      exact h
    have hγp : γ ^ p = γ ^ (p - 1) * γ := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring]
      rw [Real.rpow_add hγ0]
      rw [Real.rpow_one]
    have hmul : C * γ ^ p < p * mu * γ := by
      rw [hγp]
      have := mul_lt_mul_of_pos_right hCpow hγ0
      simpa [mul_assoc, mul_left_comm, mul_comm] using this
    rw [rhoPow_lt_two_eq hp2]
    dsimp [C] at hmul
    linarith

private lemma rhoPow_nonneg {p mu L γ : ℝ} (hp1 : 1 < p) (hmu : 0 < mu) (hL : 0 < L)
    (hmuL : mu ≤ L) (hγ0 : 0 < γ) (hγlt : γ < gammaP p mu L) :
    0 ≤ rhoPow p mu L γ := by
  by_cases hp2 : 2 ≤ p
  · have hstar_lb := hstar_ge_quadratic hp2 (mul_pos hγ0 hL)
    have hnum_lb : (p * (p - 1) / 2) * (γ * L) ^ 2
        ≤ (1 + γ * L) ^ p - 1 - p * γ * L := by
      have hu := mul_pos hγ0 hL
      have h := mul_le_mul_of_nonneg_right hstar_lb hu.le
      rw [hstar, div_mul_cancel₀ _ hu.ne'] at h
      have hLHS : p * (p - 1) / 2 * (γ * L) ^ 2
          = p * (p - 1) / 2 * (γ * L) * (γ * L) := by ring
      have hpR : p * (γ * L) = p * γ * L := by ring
      rw [hpR] at h
      rw [hLHS]
      exact h
    let z : ℝ := γ * L
    have hz0 : 0 ≤ z := mul_nonneg hγ0.le hL.le
    have hpm1pos : 0 < p - 1 := by linarith
    have hsq : 0 ≤ p * (p - 1) * (z - 1 / (p - 1)) ^ 2 := by
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    have hfrac : 0 ≤ (p - 2) / (p - 1) := by
      exact div_nonneg (by linarith) hpm1pos.le
    have hquad : 0 ≤ 2 - 2 * p * z + p * (p - 1) * z ^ 2 := by
      have heq : 2 - 2 * p * z + p * (p - 1) * z ^ 2 =
          p * (p - 1) * (z - 1 / (p - 1)) ^ 2 + (p - 2) / (p - 1) := by
        field_simp [hpm1pos.ne']
        ring
      rw [heq]
      linarith
    have hquad' : 0 ≤ 1 - p * z + p * (p - 1) / 2 * z ^ 2 := by nlinarith
    have hμterm : -p * z ≤ -p * mu * γ := by
      have hmul : mu * γ ≤ z := by
        simpa [z, mul_comm] using mul_le_mul_of_nonneg_right hmuL hγ0.le
      have hp0 : 0 ≤ p := by linarith
      have : p * mu * γ ≤ p * z := by
        calc
          p * mu * γ = p * (mu * γ) := by ring
          _ ≤ p * z := mul_le_mul_of_nonneg_left hmul hp0
      linarith
    have hbase : 0 ≤ 1 - p * mu * γ + p * (p - 1) / 2 * z ^ 2 := by linarith
    have hbase' : 0 ≤ 1 - p * mu * γ + p * (p - 1) / 2 * (γ * L) ^ 2 := by
      simpa [z] using hbase
    have hnum_lb' : p * (p - 1) / 2 * (γ * L) ^ 2 ≤ (1 + γ * L) ^ p - 1 - p * γ * L := by
      simpa [mul_assoc] using hnum_lb
    rw [rhoPow_ge_two_eq hp2]
    nlinarith
  · rw [rhoPow_lt_two_eq hp2]
    let C : ℝ := (2 : ℝ) ^ (2 - p) * L ^ p
    have hCpos : 0 < C := by
      dsimp [C]
      exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hL _)
    let γc : ℝ := (mu / C) ^ (1 / (p - 1))
    have hpm1pos : 0 < p - 1 := by linarith
    have hγcpos : 0 < γc := Real.rpow_pos_of_pos (div_pos hmu hCpos) _
    have hγcpow : γc ^ (p - 1) = mu / C := by
      dsimp [γc]
      rw [← Real.rpow_mul (div_nonneg hmu.le hCpos.le)]
      have h1 : (1 / (p - 1)) * (p - 1) = 1 := by field_simp [hpm1pos.ne']
      rw [h1, Real.rpow_one]
    let a : ℝ := mu * γc
    have ha0 : 0 ≤ a := mul_nonneg hmu.le hγcpos.le
    have ha_pow : a ^ (p - 1) = mu ^ p / C := by
      dsimp [a]
      rw [Real.mul_rpow hmu.le hγcpos.le, hγcpow]
      have hmuadd : mu ^ (p - 1) * mu = mu ^ p := by
        conv_rhs => rw [show p = (p - 1) + 1 by ring]
        rw [Real.rpow_add hmu]
        rw [Real.rpow_one]
      field_simp [hCpos.ne']
      rw [← hmuadd]
    have hmu_pow_le_C : mu ^ p ≤ C := by
      have h1 : mu ^ p ≤ L ^ p := Real.rpow_le_rpow hmu.le hmuL (by linarith)
      have h2pow : 1 ≤ (2 : ℝ) ^ (2 - p) := by
        have hpos : 0 < 2 - p := by linarith
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hpos.le
        simpa using this
      have hLp0 : 0 ≤ L ^ p := Real.rpow_nonneg hL.le _
      have h2 : L ^ p ≤ (2 : ℝ) ^ (2 - p) * L ^ p := by
        simpa using mul_le_mul_of_nonneg_right h2pow hLp0
      exact h1.trans h2
    have ha_pow_le_one : a ^ (p - 1) ≤ 1 := by
      rw [ha_pow]
      exact (div_le_one hCpos).mpr hmu_pow_le_C
    have ha_le_one : a ≤ 1 := by
      have h := (Real.rpow_le_rpow_iff ha0 zero_le_one hpm1pos).mp ?_
      · exact h
      · simpa using ha_pow_le_one
    have hpa_le : (p - 1) * a ≤ 1 := by
      have hpminus : p - 1 ≤ 1 := by linarith
      nlinarith [ha0, ha_le_one]
    let t : ℝ := γ / γc
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have ht_eq : γ = t * γc := by
      dsimp [t]
      field_simp [hγcpos.ne']
    have hbern := one_add_mul_self_le_rpow_one_add (s := t - 1)
      (by linarith : (-1 : ℝ) ≤ t - 1) hp1.le
    have htp_ge : p * t - (p - 1) ≤ t ^ p := by
      have hbase : (1 : ℝ) + (t - 1) = t := by ring
      rw [hbase] at hbern
      linarith
    have hmuγ : mu * γ = a * t := by
      rw [ht_eq]
      dsimp [a]
      ring
    have hCγp : C * γ ^ p = a * t ^ p := by
      rw [ht_eq]
      have htp : (t * γc) ^ p = t ^ p * γc ^ p := Real.mul_rpow ht0 hγcpos.le
      rw [htp]
      have hγc_p : γc ^ p = γc ^ (p - 1) * γc := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring]
        rw [Real.rpow_add hγcpos]
        rw [Real.rpow_one]
      rw [hγc_p, hγcpow]
      dsimp [a]
      field_simp [hCpos.ne']
    have hpt_pow : p * t - t ^ p ≤ p - 1 := by linarith
    have hprod_le : a * (p * t - t ^ p) ≤ a * (p - 1) :=
      mul_le_mul_of_nonneg_left hpt_pow ha0
    dsimp [C] at hCγp hCpos
    have hrho : 1 - p * mu * γ + C * γ ^ p = 1 - a * (p * t - t ^ p) := by
      have hμterm : p * mu * γ = p * (a * t) := by
        rw [mul_assoc, hmuγ]
      rw [hμterm, hCγp]
      ring
    rw [hrho]
    linarith

noncomputable def rho (p mu L γ : ℝ) : ℝ := (rhoPow p mu L γ) ^ (1 / p)

private lemma rho_nonneg {p mu L γ : ℝ} (hp1 : 1 < p) (hmu : 0 < mu) (hL : 0 < L)
    (hmuL : mu ≤ L) (hγ0 : 0 < γ) (hγlt : γ < gammaP p mu L) :
    0 ≤ rho p mu L γ :=
  Real.rpow_nonneg (rhoPow_nonneg hp1 hmu hL hmuL hγ0 hγlt) _

private lemma rho_lt_one {p mu L γ : ℝ} (hp1 : 1 < p) (hmu : 0 < mu) (hL : 0 < L)
    (hmuL : mu ≤ L) (hγ0 : 0 < γ) (hγlt : γ < gammaP p mu L) :
    rho p mu L γ < 1 := by
  have hp0 : 0 < p := by linarith
  have h0 : 0 ≤ rhoPow p mu L γ := rhoPow_nonneg hp1 hmu hL hmuL hγ0 hγlt
  have h1 : rhoPow p mu L γ < 1 := rhoPow_lt_one hp1 hmu hL hγ0 hγlt
  have h := Real.rpow_lt_rpow h0 h1 (show 0 < 1 / p by positivity)
  simpa [rho] using h

noncomputable section Theorem1

noncomputable def lpNorm {Ω : Type*} [MeasurableSpace Ω] {F : Type*}
    [NormedAddCommGroup F] (μ : Measure Ω) (f : Ω → F) (p : ℝ) : ℝ :=
  (∫ ω, ‖f ω‖ ^ p ∂μ) ^ (1 / p)

lemma lpNorm_eq_eLpNorm_toReal {Ω : Type*} [MeasurableSpace Ω] {F : Type*}
    [NormedAddCommGroup F] {μ : Measure Ω} {f : Ω → F} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal = lpNorm μ f p := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [hf.eLpNorm_eq_integral_rpow_norm hp0 hptop]
  rw [ENNReal.toReal_ofReal]
  · simp only [lpNorm, ENNReal.toReal_ofReal hp.le, one_div]
  · positivity

lemma lpNorm_rpow {Ω : Type*} [MeasurableSpace Ω] {F : Type*} [NormedAddCommGroup F]
    {μ : Measure Ω} (f : Ω → F) {p : ℝ} (hp : 0 < p) :
    (lpNorm μ f p) ^ p = ∫ ω, ‖f ω‖ ^ p ∂μ := by
  have hI : 0 ≤ ∫ ω, ‖f ω‖ ^ p ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _
  simp only [lpNorm]
  rw [← Real.rpow_mul hI]
  have h : (1 / p) * p = 1 := by field_simp [hp.ne']
  rw [h, Real.rpow_one]

lemma lpNorm_const {Ω : Type*} [MeasurableSpace Ω] {F : Type*} [NormedAddCommGroup F]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (c : F) {p : ℝ} (hp : 0 < p) :
    lpNorm μ (fun _ : Ω => c) p = ‖c‖ := by
  simp only [lpNorm]
  rw [integral_const, probReal_univ, one_smul, ← Real.rpow_mul (norm_nonneg c)]
  have h : p * (1 / p) = 1 := by field_simp [hp.ne']
  rw [h, Real.rpow_one]

lemma lpNorm_const_mul {Ω : Type*} [MeasurableSpace Ω] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure Ω} (c : ℝ) (f : Ω → F) {p : ℝ} (hp : 0 < p) :
    lpNorm μ (fun ω => c • f ω) p = |c| * lpNorm μ f p := by
  have hI : 0 ≤ ∫ ω, ‖f ω‖ ^ p ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _
  have hpow : |c| ^ p * (∫ ω, ‖f ω‖ ^ p ∂μ) = ∫ ω, ‖c • f ω‖ ^ p ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    change |c| ^ p * ‖f ω‖ ^ p = ‖c • f ω‖ ^ p
    rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg c) (norm_nonneg (f ω))]
  simp only [lpNorm]
  rw [← hpow]
  have hmul : (|c| ^ p * (∫ ω, ‖f ω‖ ^ p ∂μ)) ^ (1 / p) =
      (|c| ^ p) ^ (1 / p) * (∫ ω, ‖f ω‖ ^ p ∂μ) ^ (1 / p) :=
    Real.mul_rpow (x := |c| ^ p) (y := ∫ ω, ‖f ω‖ ^ p ∂μ) (z := 1 / p)
      (Real.rpow_nonneg (abs_nonneg c) p) hI
  rw [hmul]
  have hc : (|c| ^ p) ^ (1 / p) = |c| := by
    rw [← Real.rpow_mul (abs_nonneg c)]
    have h : p * (1 / p) = 1 := by field_simp [hp.ne']
    rw [h, Real.rpow_one]
  rw [hc]

lemma lpNorm_add_le {Ω : Type*} [MeasurableSpace Ω] {F : Type*} [NormedAddCommGroup F]
    {μ : Measure Ω} {f g : Ω → F} {p : ℝ} (hp1 : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    lpNorm μ (fun ω => f ω + g ω) p ≤ lpNorm μ f p + lpNorm μ g p := by
  have hp : 0 < p := by linarith
  have hpof : 1 ≤ ENNReal.ofReal p := by
    simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp1
  have hfg : MemLp (fun ω => f ω + g ω) (ENNReal.ofReal p) μ := by
    simpa [Pi.add_apply] using hf.add hg
  have hle := eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable hpof
  change eLpNorm (f + g) (ENNReal.ofReal p) μ ≤ _ at hle
  have hfg' : MemLp (f + g) (ENNReal.ofReal p) μ := by
    simpa [Pi.add_apply] using hfg
  have hRHS : eLpNorm f (ENNReal.ofReal p) μ + eLpNorm g (ENNReal.ofReal p) μ < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩
  have ht := ENNReal.toReal_mono hRHS.ne hle
  rw [ENNReal.toReal_add hf.2.ne hg.2.ne] at ht
  simpa [lpNorm_eq_eLpNorm_toReal hp hfg', lpNorm_eq_eLpNorm_toReal hp hf,
    lpNorm_eq_eLpNorm_toReal hp hg] using ht

lemma lpNorm_nonneg {Ω : Type*} [MeasurableSpace Ω] {F : Type*} [NormedAddCommGroup F]
    (μ : Measure Ω) (f : Ω → F) (p : ℝ) : 0 ≤ lpNorm μ f p :=
  Real.rpow_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _) _

lemma integral_norm_le_lpNorm {Ω : Type*} [MeasurableSpace Ω] {F : Type*} [NormedAddCommGroup F]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → F} {p : ℝ} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∫ ω, ‖f ω‖ ∂μ ≤ lpNorm μ f p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpenn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hf1 : Integrable (fun ω => ‖f ω‖) μ := (hf.integrable hpenn).norm
  have hgi : Integrable (fun ω => ‖f ω‖ ^ p) μ := by
    simpa [ENNReal.toReal_ofReal hp0.le] using
      (hf.integrable_norm_rpow' (μ := μ) (p := ENNReal.ofReal p))
  have hJ : (∫ ω, ‖f ω‖ ∂μ) ^ p ≤ ∫ ω, ‖f ω‖ ^ p ∂μ := by
    have h := (convexOn_rpow hp).map_integral_le
      (Real.continuous_rpow_const hp0.le).continuousOn isClosed_Ici
      (Eventually.of_forall fun ω => Set.mem_Ici.mpr (norm_nonneg (f ω))) hf1 hgi
    simpa [Function.comp_def] using h
  have hA : 0 ≤ ∫ ω, ‖f ω‖ ∂μ := integral_nonneg fun ω => norm_nonneg (f ω)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hA p) hJ (by positivity : 0 ≤ 1 / p)
  have hleft : ((∫ ω, ‖f ω‖ ∂μ) ^ p) ^ (1 / p) = ∫ ω, ‖f ω‖ ∂μ := by
    rw [← Real.rpow_mul hA]
    have hpp : p * (1 / p) = 1 := by field_simp [hp0.ne']
    rw [hpp, Real.rpow_one]
  rw [hleft] at hpow
  simpa [lpNorm, one_div] using hpow

private lemma rpow_kernel_scalar_bound {a t r p : ℝ} (ha : 0 ≤ a) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hr0 : 0 ≤ r) (hp : 2 ≤ p) :
    (a + t * r) ^ (p - 2) * r ^ 2 ≤
      (a + 1) ^ (p - 2) + 2 ^ (p - 1) * (a ^ p + r ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  have h2pnonneg : 0 ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
  by_cases hrle : r ≤ 1
  · have hat : a + t * r ≤ a + 1 := by nlinarith
    have hpow : (a + t * r) ^ (p - 2) ≤ (a + 1) ^ (p - 2) :=
      Real.rpow_le_rpow (by positivity) hat hp2
    have hr2 : r ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
    have hbase : 0 ≤ (a + 1) ^ (p - 2) := Real.rpow_nonneg (by linarith) _
    have hleft : (a + t * r) ^ (p - 2) * r ^ 2 ≤ (a + 1) ^ (p - 2) := by
      calc
        (a + t * r) ^ (p - 2) * r ^ 2 ≤ (a + 1) ^ (p - 2) * 1 :=
          mul_le_mul hpow hr2 (sq_nonneg r) hbase
        _ = (a + 1) ^ (p - 2) := mul_one _
    have hright : 0 ≤ 2 ^ (p - 1) * (a ^ p + r ^ p) :=
      mul_nonneg h2pnonneg (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hr0 _))
    linarith
  · have hrge : 1 ≤ r := le_of_not_ge hrle
    have hat : a + t * r ≤ a + r := by nlinarith
    have hpow : (a + t * r) ^ (p - 2) ≤ (a + r) ^ (p - 2) :=
      Real.rpow_le_rpow (by positivity) hat hp2
    have hrr : r ^ 2 ≤ (a + r) ^ 2 := by
      have har : r ≤ a + r := by linarith
      exact pow_le_pow_left₀ hr0 har 2
    have hmul : (a + t * r) ^ (p - 2) * r ^ 2 ≤ (a + r) ^ (p - 2) * (a + r) ^ 2 :=
      mul_le_mul hpow hrr (sq_nonneg r) (Real.rpow_nonneg (by linarith) _)
    have hcollapse : (a + r) ^ (p - 2) * (a + r) ^ 2 = (a + r) ^ p := by
      calc
        (a + r) ^ (p - 2) * (a + r) ^ 2
            = (a + r) ^ (p - 2) * (a + r) ^ (2 : ℝ) := by rw [Real.rpow_two]
        _ = (a + r) ^ ((p - 2) + 2) := (Real.rpow_add (by linarith) _ _).symm
        _ = (a + r) ^ p := by ring_nf
    have hconv := (convexOn_rpow hp1).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hr0)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hconv' : ((1 / 2 : ℝ) * a + (1 / 2) * r) ^ p ≤
        (1 / 2) * a ^ p + (1 / 2) * r ^ p := by
      simpa [smul_eq_mul] using hconv
    have h2 : (a + r) ^ p ≤ 2 ^ (p - 1) * (a ^ p + r ^ p) := by
      have hfac : a + r = (2 : ℝ) * ((1 / 2) * a + (1 / 2) * r) := by ring
      have hleft : (a + r) ^ p = (2 : ℝ) ^ p * ((1 / 2) * a + (1 / 2) * r) ^ p := by
        rw [hfac, Real.mul_rpow (by norm_num) (by positivity)]
      have h2p : (2 : ℝ) ^ p = 2 * 2 ^ (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring]
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
        ring
      calc
        (a + r) ^ p = 2 ^ p * ((1 / 2) * a + (1 / 2) * r) ^ p := hleft
        _ ≤ 2 ^ p * ((1 / 2) * a ^ p + (1 / 2) * r ^ p) := by
          exact mul_le_mul_of_nonneg_left hconv' (Real.rpow_nonneg (by norm_num) _)
        _ = 2 ^ (p - 1) * (a ^ p + r ^ p) := by
          rw [h2p]
          ring
    have hA0 : 0 ≤ (a + 1) ^ (p - 2) := Real.rpow_nonneg (by linarith) _
    have h2' : (a + r) ^ p ≤ (a + 1) ^ (p - 2) + 2 ^ (p - 1) * (a ^ p + r ^ p) := by
      linarith
    exact hmul.trans (hcollapse.le.trans h2')

private lemma memo_lpNorm_add_const_mul_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : Ω → ℝ} {p : ℝ} (hp1 : 1 ≤ p)
    (hr0 : ∀ ω, 0 ≤ r ω) (hr : MemLp r (ENNReal.ofReal p) μ)
    (a t : ℝ) (ha : 0 ≤ a) (ht0 : 0 ≤ t) :
    lpNorm μ (fun ω => a + t * r ω) p ≤ a + t * lpNorm μ r p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hconst : MemLp (fun _ : Ω => a) (ENNReal.ofReal p) μ :=
    memLp_const a
  have hscaled : MemLp (fun ω => t * r ω) (ENNReal.ofReal p) μ := by
    simpa [Pi.smul_apply, smul_eq_mul] using hr.const_smul t
  have hadd := lpNorm_add_le hp1 hconst hscaled
  have hc : lpNorm μ (fun _ : Ω => a) p = a := by
    rw [lpNorm_const (μ := μ) (c := a) (p := p) hp0]
    exact Real.norm_of_nonneg ha
  have hs : lpNorm μ (fun ω => t * r ω) p = t * lpNorm μ r p := by
    have hsmul : (fun ω => t * r ω) = (fun ω => t • r ω) := by
      ext ω; simp [smul_eq_mul]
    rw [hsmul, lpNorm_const_mul (μ := μ) t r hp0]
    rw [abs_of_nonneg ht0]
  rw [hc, hs] at hadd
  simpa [Pi.add_apply] using hadd

private lemma inner_kernel_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r : Ω → ℝ} {p a t : ℝ} (hp : 2 < p) (ha : 0 ≤ a)
    (hr0 : ∀ ω, 0 ≤ r ω) (hr_meas : Measurable r)
    (hr_mem : MemLp r (ENNReal.ofReal p) μ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ ω, (a + t * r ω) ^ (p - 2) * (r ω) ^ 2 ∂μ
      ≤ (a + t * lpNorm μ r p) ^ (p - 2) * (lpNorm μ r p) ^ 2 := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hp2pos : 0 < p - 2 := by linarith
  let q1 : ℝ := p / (p - 2)
  let q2 : ℝ := p / 2
  have hq : q1.HolderConjugate q2 := by
    dsimp [q1, q2]
    rw [Real.holderConjugate_iff]
    constructor
    · rw [one_lt_div hp2pos]
      linarith
    · have hpn : p ≠ 0 := hp0.ne'
      have h2n : p - 2 ≠ 0 := hp2pos.ne'
      field_simp [hpn, h2n]
      ring
  have hq1pos : 0 < q1 := by
    dsimp [q1]
    exact div_pos hp0 hp2pos
  have hq2pos : 0 < q2 := by
    dsimp [q2]
    positivity
  let ft : Ω → ℝ := fun ω => a + t * r ω
  have hft_nonneg : ∀ ω, 0 ≤ ft ω := fun ω =>
    add_nonneg ha (mul_nonneg ht0 (hr0 ω))
  have hft_mem : MemLp ft (ENNReal.ofReal p) μ := by
    have hcst : MemLp (fun _ : Ω => a) (ENNReal.ofReal p) μ := memLp_const a
    have hscale : MemLp (fun ω => t * r ω) (ENNReal.ofReal p) μ := hr_mem.const_mul t
    simpa [ft, Pi.add_apply] using hcst.add hscale
  have hA_mem : MemLp (fun ω => ft ω ^ (p - 2)) (ENNReal.ofReal q1) μ := by
    have h := hft_mem.norm_rpow_div (ENNReal.ofReal (p - 2))
    convert h using 1
    · ext ω
      rw [ENNReal.toReal_ofReal hp2pos.le, Real.norm_of_nonneg (hft_nonneg ω)]
    · dsimp [q1]
      rw [← ENNReal.ofReal_div_of_pos hp2pos]
  have hB_mem : MemLp (fun ω => (r ω) ^ 2) (ENNReal.ofReal q2) μ := by
    have h := hr_mem.norm_rpow_div (ENNReal.ofReal 2)
    convert h using 1
    · ext ω
      rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
        Real.norm_of_nonneg (hr0 ω), Real.rpow_two]
    · dsimp [q2]
      rw [← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hHolder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hq
    (Eventually.of_forall fun ω => Real.rpow_nonneg (hft_nonneg ω) _)
    (Eventually.of_forall fun ω => sq_nonneg (r ω)) hA_mem hB_mem
  have hIntA : ∫ ω, (ft ω ^ (p - 2)) ^ q1 ∂μ = (lpNorm μ ft p) ^ p := by
    have hcongr : (fun ω => (ft ω ^ (p - 2)) ^ q1) = (fun ω => ‖ft ω‖ ^ p) := by
      ext ω
      rw [Real.norm_of_nonneg (hft_nonneg ω), ← Real.rpow_mul (hft_nonneg ω)]
      congr 1
      dsimp [q1]
      field_simp [hp2pos.ne']
    rw [hcongr]
    exact (lpNorm_rpow (μ := μ) ft hp0).symm
  have hIntB : ∫ ω, ((r ω) ^ 2) ^ q2 ∂μ = (lpNorm μ r p) ^ p := by
    rw [lpNorm_rpow (μ := μ) r hp0]
    congr 1
    ext ω
    rw [Real.norm_of_nonneg (hr0 ω), sq_rpow_half (hr0 ω)]
  rw [hIntA, hIntB] at hHolder
  have hLpow : ((lpNorm μ ft p) ^ p) ^ (1 / q1) = (lpNorm μ ft p) ^ (p - 2) := by
    rw [← Real.rpow_mul (lpNorm_nonneg μ ft p)]
    congr 1
    have hq1inv : 1 / q1 = (p - 2) / p := by
      dsimp [q1]
      field_simp [hp0.ne', hp2pos.ne']
    rw [hq1inv]
    field_simp [hp0.ne']
  have hRpow : ((lpNorm μ r p) ^ p) ^ (1 / q2) = (lpNorm μ r p) ^ 2 := by
    rw [← Real.rpow_mul (lpNorm_nonneg μ r p)]
    rw [← Real.rpow_two]
    congr 1
    dsimp [q2]
    field_simp [hp0.ne']
  rw [hLpow, hRpow] at hHolder
  have hft_lp : lpNorm μ ft p ≤ a + t * lpNorm μ r p := by
    exact memo_lpNorm_add_const_mul_le hp1 (fun ω => hr0 ω)
      hr_mem a t ha ht0
  have hft_lp_nonneg : 0 ≤ lpNorm μ ft p := lpNorm_nonneg μ ft p
  have hpowle : (lpNorm μ ft p) ^ (p - 2) ≤ (a + t * lpNorm μ r p) ^ (p - 2) :=
    Real.rpow_le_rpow hft_lp_nonneg hft_lp hp2pos.le
  have hrlp0 : 0 ≤ lpNorm μ r p := lpNorm_nonneg μ r p
  have hmul := mul_le_mul_of_nonneg_right hpowle (sq_nonneg (lpNorm μ r p))
  exact hHolder.trans hmul

private lemma integral_endpoint_le_lpNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r : Ω → ℝ} {p a : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a)
    (hr0 : ∀ ω, 0 ≤ r ω) (hr_meas : Measurable r)
    (hr_mem : MemLp r (ENNReal.ofReal p) μ) :
    ∫ ω, ((a + r ω) ^ p - a ^ p - p * a ^ (p - 1) * r ω) ∂μ
      ≤ (a + lpNorm μ r p) ^ p - a ^ p - p * a ^ (p - 1) * lpNorm μ r p := by
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  let b : ℝ := lpNorm μ r p
  have hb0 : 0 ≤ b := lpNorm_nonneg μ r p
  have hp_ne_zero : (p : ℝ) ≠ 0 := hp0.ne'
  by_cases hp_eq : p = 2
  · subst p
    have hleft : ∀ ω, (a + r ω) ^ (2 : ℝ) - a ^ (2 : ℝ) -
        2 * a ^ ((2 : ℝ) - 1) * r ω = r ω ^ 2 := by
      intro ω
      simp only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      ring
    have hright : (a + b) ^ (2 : ℝ) - a ^ (2 : ℝ) - 2 * a ^ ((2 : ℝ) - 1) * b = b ^ 2 := by
      simp only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      ring
    rw [hright]
    have hint : ∫ ω, ((a + r ω) ^ (2 : ℝ) - a ^ (2 : ℝ) -
        2 * a ^ ((2 : ℝ) - 1) * r ω) ∂μ = ∫ ω, r ω ^ 2 ∂μ := by
      congr 1
      ext ω
      exact hleft ω
    rw [hint]
    have hbpow : b ^ 2 = ∫ ω, r ω ^ 2 ∂μ := by
      have hpow := lpNorm_rpow (μ := μ) r (p := (2 : ℝ)) (by norm_num)
      have hbpow' : b ^ (2 : ℝ) = ∫ ω, ‖r ω‖ ^ (2 : ℝ) ∂μ := by
        simpa [b] using hpow
      have hrn : ∀ ω, ‖r ω‖ ^ (2 : ℝ) = r ω ^ 2 := by
        intro ω
        rw [Real.norm_of_nonneg (hr0 ω), Real.rpow_two]
      have hbpow'' : b ^ (2 : ℝ) = ∫ ω, r ω ^ 2 ∂μ := by
        rw [hbpow']
        congr 1
        ext ω
        exact hrn ω
      calc
        b ^ 2 = b ^ (2 : ℝ) := by rw [Real.rpow_two]
        _ = ∫ ω, r ω ^ 2 ∂μ := hbpow''
    rw [hbpow]
  · have hpgt : 2 < p := lt_of_le_of_ne hp (Ne.symm hp_eq)
    let K : ℝ → Ω → ℝ := fun t ω =>
      (1 - t) * p * (p - 1) * (a + t * r ω) ^ (p - 2) * (r ω) ^ 2
    have hK_cont : ∀ ω, Continuous (fun t : ℝ => (a + t * r ω) ^ (p - 2)) := by
      intro ω
      exact (Real.continuous_rpow_const (show 0 ≤ p - 2 by linarith)).comp
        (continuous_const.add (continuous_id.mul continuous_const))
    have hK_measurable : Measurable (Function.uncurry K) := by
      have h1 : Measurable (fun z : ℝ × Ω => 1 - z.1) := measurable_const.sub measurable_fst
      have h2 : Measurable (fun z : ℝ × Ω => a + z.1 * r z.2) :=
        measurable_const.add (measurable_fst.mul (hr_meas.comp measurable_snd))
      have h3 : Measurable (fun z : ℝ × Ω => (a + z.1 * r z.2) ^ (p - 2)) :=
        (Real.continuous_rpow_const (show 0 ≤ p - 2 by linarith)).measurable.comp h2
      have h4 : Measurable (fun z : ℝ × Ω => (r z.2) ^ 2) :=
        (continuous_pow 2).measurable.comp (hr_meas.comp measurable_snd)
      exact (((h1.mul measurable_const).mul measurable_const).mul h3).mul h4
    let C : ℝ := p * (p - 1)
    have hC0 : 0 ≤ C := by
      dsimp [C]
      exact mul_nonneg (by linarith) (by linarith)
    let D : ℝ := C * ((a + 1) ^ (p - 2) + 2 ^ (p - 1) * a ^ p + 2 ^ (p - 1))
    have hD0 : 0 ≤ D := by
      dsimp [D]
      refine mul_nonneg hC0 ?_
      exact add_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _)
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg ha _)))
        (Real.rpow_nonneg (by norm_num) _)
    have hrpow_int : Integrable (fun ω => r ω ^ p) μ := by
      have h := hr_mem.integrable_norm_rpow' (μ := μ) (p := ENNReal.ofReal p)
      have hEq : (fun ω => ‖r ω‖ ^ (ENNReal.ofReal p).toReal) = (fun ω => r ω ^ p) := by
        ext ω
        rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (hr0 ω)]
      rwa [hEq] at h
    have hbound_int : Integrable (fun ω => D * (1 + r ω ^ p)) μ :=
      (integrable_const (1 : ℝ)).add hrpow_int |>.const_mul D
    have hK_slice_bound : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ ω,
        |K t ω| ≤ D * (1 + r ω ^ p) := by
      intro t ht0 ht1 ω
      have hbase0 : 0 ≤ a + t * r ω := add_nonneg ha (mul_nonneg ht0 (hr0 ω))
      have hnonneg : 0 ≤ K t ω := by
        dsimp [K, C]
        have h1t : 0 ≤ 1 - t := by linarith
        have hpow0 : 0 ≤ (a + t * r ω) ^ (p - 2) := Real.rpow_nonneg hbase0 _
        have hr20 : 0 ≤ (r ω) ^ 2 := sq_nonneg _
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1t (by linarith))
          (by linarith)) hpow0) hr20
      rw [abs_of_nonneg hnonneg]
      have hscalar := rpow_kernel_scalar_bound ha ht0 ht1 (hr0 ω) hp
      have hDle : 0 ≤ D := hD0
      have hrp0 : 0 ≤ r ω ^ p := Real.rpow_nonneg (hr0 ω) _
      have h1 : K t ω = (1 - t) * C * ((a + t * r ω) ^ (p - 2) * (r ω) ^ 2) := by
        dsimp [K, C]
        ring
      rw [h1]
      have h1t : 0 ≤ 1 - t := by linarith
      have hmul1 : (1 - t) * C * ((a + t * r ω) ^ (p - 2) * r ω ^ 2) ≤
          (1 - t) * C * ((a + 1) ^ (p - 2) + 2 ^ (p - 1) * (a ^ p + r ω ^ p)) := by
        exact mul_le_mul_of_nonneg_left hscalar (mul_nonneg h1t hC0)
      have h1tC : (1 - t) * C ≤ C := by
        have h1t1 : 1 - t ≤ 1 := by linarith
        nlinarith [hC0, h1t]
      have h2 : (1 - t) * C * ((a + 1) ^ (p - 2) + 2 ^ (p - 1) * (a ^ p + r ω ^ p)) ≤
          C * ((a + 1) ^ (p - 2) + 2 ^ (p - 1) * (a ^ p + r ω ^ p)) := by
        have hnonneg_rhs : 0 ≤ (a + 1) ^ (p - 2) +
            2 ^ (p - 1) * (a ^ p + r ω ^ p) := by
          exact add_nonneg (Real.rpow_nonneg (by linarith) _)
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
              (add_nonneg (Real.rpow_nonneg ha _) hrp0))
        exact mul_le_mul_of_nonneg_right h1tC hnonneg_rhs
      have h3 : C * ((a + 1) ^ (p - 2) + 2 ^ (p - 1) * (a ^ p + r ω ^ p)) ≤
          D * (1 + r ω ^ p) := by
        dsimp [D]
        have h2pow0 : 0 ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
        have hap0 : 0 ≤ a ^ p := Real.rpow_nonneg ha _
        have h4 : (a + 1) ^ (p - 2) + 2 ^ (p - 1) * (a ^ p + r ω ^ p) ≤
            ((a + 1) ^ (p - 2) + 2 ^ (p - 1) * a ^ p + 2 ^ (p - 1)) * (1 + r ω ^ p) := by
          have hAplusP : 0 ≤ (a + 1) ^ (p - 2) + 2 ^ (p - 1) * a ^ p :=
            add_nonneg (Real.rpow_nonneg (by linarith) _) (mul_nonneg h2pow0 hap0)
          have hconst0 : 0 ≤ (a + 1) ^ (p - 2) + 2 ^ (p - 1) * a ^ p + 2 ^ (p - 1) := by
            exact add_nonneg hAplusP h2pow0
          have hB2 : 2 ≤ (a + 1) ^ (p - 2) + 2 ^ (p - 1) * a ^ p + 2 ^ (p - 1) := by
            have h2ge2 : 2 ≤ (2 : ℝ) ^ (p - 1) := by
              have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
                (show (1 : ℝ) ≤ p - 1 by linarith)
              simpa using h
            linarith
          have hmul := mul_le_mul_of_nonneg_right hB2 hrp0
          have htail : 0 ≤ ((a + 1) ^ (p - 2) + 2 ^ (p - 1) * a ^ p) * r ω ^ p :=
            mul_nonneg hAplusP hrp0
          nlinarith
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h4 hC0
      exact hmul1.trans (h2.trans h3)
    have hK_int_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
        Integrable (fun ω => K t ω) μ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      refine Integrable.mono' hbound_int ?_ ?_
      · have hslice : AEStronglyMeasurable (fun ω => K t ω) μ := by
          have hm : Measurable (fun ω => K t ω) := hK_measurable.comp
            (measurable_const.prodMk measurable_id)
          exact hm.aestronglyMeasurable
        exact hslice
      · filter_upwards with ω
        exact hK_slice_bound t (le_of_lt ht.1) ht.2 ω
    have hK_prod_meas : AEStronglyMeasurable (Function.uncurry K)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod μ) :=
      hK_measurable.aestronglyMeasurable
    have hK_outer_int : Integrable (fun t : ℝ => ∫ ω, ‖K t ω‖ ∂μ)
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      have hmeas := hK_prod_meas.norm.integral_prod_right'
      refine Integrable.of_bound hmeas (∫ ω, D * (1 + r ω ^ p) ∂μ) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hK_int_ae] with t ht hKt
      have hint_norm : Integrable (fun ω => ‖K t ω‖) μ := hKt.norm
      have hmono : ∫ ω, ‖K t ω‖ ∂μ ≤ ∫ ω, D * (1 + r ω ^ p) ∂μ := by
        refine integral_mono hint_norm hbound_int ?_
        · intro ω
          simpa [Real.norm_eq_abs] using
            hK_slice_bound t (le_of_lt ht.1) ht.2 ω
      have hnonneg_integral : 0 ≤ ∫ ω, ‖K t ω‖ ∂μ :=
        integral_nonneg fun ω => norm_nonneg _
      simpa only [Real.norm_of_nonneg hnonneg_integral] using hmono
    have hK_prod_int : Integrable (Function.uncurry K)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod μ) := by
      rw [integrable_prod_iff hK_prod_meas]
      exact ⟨hK_int_ae, hK_outer_int⟩
    have hswap := (MeasureTheory.integral_integral_swap hK_prod_int).symm
    let b0 : ℝ := b
    have hleft_eq :
        ∫ ω, ((a + r ω) ^ p - a ^ p - p * a ^ (p - 1) * r ω) ∂μ
          = ∫ ω, (∫ t, K t ω ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) ∂μ := by
      congr 1
      ext ω
      rw [hfun_eq_intervalIntegral ha (hr0 ω) hp]
      exact intervalIntegral.integral_of_le (μ := volume) (f := fun t => K t ω)
        (by norm_num : (0 : ℝ) ≤ 1)
    rw [hleft_eq, hswap]
    let h : ℝ → ℝ := fun t =>
      (1 - t) * p * (p - 1) * (a + t * b) ^ (p - 2) * b ^ 2
    have hinner_ae : (fun t : ℝ => ∫ ω, K t ω ∂μ) ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] h := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 ≤ t := le_of_lt ht.1
      have ht1 : t ≤ 1 := ht.2
      have hfac0 : 0 ≤ (1 - t) * p * (p - 1) := by
        exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have hbound := inner_kernel_bound (μ := μ) (r := r) (p := p) hpgt ha hr0 hr_meas hr_mem ht0 ht1
      have hK_eq : (fun ω => K t ω) =
          fun ω => ((1 - t) * p * (p - 1)) * ((a + t * r ω) ^ (p - 2) * (r ω) ^ 2) := by
        ext ω
        dsimp [K]
        ring
      rw [hK_eq, integral_const_mul]
      simpa [h, mul_assoc] using mul_le_mul_of_nonneg_left hbound hfac0
    let ν := volume.restrict (Set.Ioc (0 : ℝ) 1)
    have hleft_int : Integrable (fun t : ℝ => ∫ ω, K t ω ∂μ) ν :=
      hK_prod_int.integral_prod_left
    have hh_cont : Continuous h := by
      have hbase : Continuous (fun t : ℝ => a + t * b) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have hpow : Continuous (fun t : ℝ => (a + t * b) ^ (p - 2)) :=
        (Real.continuous_rpow_const (show 0 ≤ p - 2 by linarith)).comp hbase
      dsimp [h]
      fun_prop
    have hh_int : Integrable h ν := hh_cont.integrableOn_Ioc
    have hmono : ∫ t, ∫ ω, K t ω ∂μ ∂ν ≤ ∫ t, h t ∂ν :=
      integral_mono_ae hleft_int hh_int hinner_ae
    have hh_eq : ∫ t, h t ∂ν = (a + b) ^ p - a ^ p - p * a ^ (p - 1) * b := by
      rw [← intervalIntegral.integral_of_le (μ := volume) (f := h) (by norm_num : (0 : ℝ) ≤ 1)]
      exact (hfun_eq_intervalIntegral ha hb0 hp).symm
    simpa [hh_eq] using hmono

noncomputable def randomMapKernel {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) (F : E × Ω → E) : Kernel E E :=
  ((Kernel.id : Kernel E E) ×ₖ Kernel.const E μ).map F

lemma randomMapKernel_isMarkov {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : E × Ω → E} (hF : Measurable F) :
    IsMarkovKernel (randomMapKernel μ F) := by
  unfold randomMapKernel
  exact Kernel.IsMarkovKernel.map (Kernel.id ×ₖ Kernel.const E μ) hF

lemma randomMapKernel_apply {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : E × Ω → E} (hF : Measurable F) (x : E) :
    randomMapKernel μ F x = μ.map (fun ω => F (x, ω)) := by
  ext s hs
  unfold randomMapKernel
  rw [Kernel.map_apply' _ hF x hs]
  rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  rw [Measure.dirac_prod]
  rw [Measure.map_apply (μ := μ) (f := fun ω : Ω => (x, ω))
    (measurable_const.prodMk measurable_id) (hF hs)]
  have hslice : Measurable (fun ω : Ω => F (x, ω)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply (μ := μ) (f := fun ω : Ω => F (x, ω)) hslice hs]
  congr 1

noncomputable def kernelLaw {E : Type*} [MeasurableSpace E] (κ : Kernel E E)
    [IsMarkovKernel κ] (n : ℕ) (θ : E) : ProbabilityMeasure E := by
  letI : IsMarkovKernel (κ ^ n) := by
    induction n with
    | zero => simpa using (inferInstance : IsMarkovKernel (Kernel.id : Kernel E E))
    | succ n ih =>
        haveI : IsMarkovKernel (κ ^ n) := ih
        rw [pow_succ]
        change IsMarkovKernel ((κ ^ n) ∘ₖ κ)
        infer_instance
  exact ⟨(κ ^ n) θ, inferInstance⟩

structure SGDModel (E Ω : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] (p : ℝ) where
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  g : E → Ω → ℝ
  grad : E → Ω → E
  meas_grad : Measurable (Function.uncurry grad)
  objective : E → ℝ
  objective_eq : ∀ θ, objective θ = ∫ ω, g θ ω ∂μ
  m : E → E
  hm : ∀ θ, m θ = ∫ ω, grad θ ω ∂μ
  thetaStar : E
  objective_min : ∀ θ, objective thetaStar ≤ objective θ
  objective_has_grad : ∀ θ, HasFDerivAt objective (innerSL ℝ (m θ)) θ
  mu : ℝ
  L : ℝ
  hmu : 0 < mu
  hL : 0 < L
  assumption1 : ∀ θ θ',
    mu * ‖θ - θ'‖ ^ 2 ≤ inner ℝ (m θ - m θ') (θ - θ')
  assumption2_i : MemLp (fun ω => grad thetaStar ω) (ENNReal.ofReal p) μ
  assumption2_ii : ∀ θ θ',
    MemLp (fun ω => grad θ ω - grad θ' ω) (ENNReal.ofReal p) μ ∧
      lpNorm μ (fun ω => grad θ ω - grad θ' ω) p ≤ L * ‖θ - θ'‖

instance {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] {p : ℝ}
    (M : SGDModel E Ω p) : IsProbabilityMeasure M.μ := M.prob

namespace SGDModel

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] {p : ℝ}

noncomputable def step (M : SGDModel E Ω p) (γ : ℝ) (θ : E) (ω : Ω) : E :=
  θ - γ • M.grad θ ω

lemma measurable_step (M : SGDModel E Ω p) (γ : ℝ) :
    Measurable (Function.uncurry (M.step γ)) := by
  change Measurable (fun z : E × Ω => z.1 - γ • M.grad z.1 z.2)
  exact measurable_fst.sub (measurable_const.smul M.meas_grad)

lemma measurable_step_slice (M : SGDModel E Ω p) (γ : ℝ) (θ : E) :
    Measurable (M.step γ θ) := by
  exact (M.measurable_step γ).comp (measurable_const.prodMk measurable_id)

noncomputable def markovKernel (M : SGDModel E Ω p) (γ : ℝ) : Kernel E E :=
  randomMapKernel M.μ (Function.uncurry (M.step γ))

instance markovKernel_isMarkov (M : SGDModel E Ω p) (γ : ℝ) :
    IsMarkovKernel (M.markovKernel γ) :=
  randomMapKernel_isMarkov M.μ (M.measurable_step γ)

lemma markovKernel_apply (M : SGDModel E Ω p) (γ : ℝ) (θ : E) :
    M.markovKernel γ θ = M.μ.map (M.step γ θ) := by
  ext s hs
  unfold markovKernel randomMapKernel
  rw [Kernel.map_apply' _ (M.measurable_step γ) θ hs]
  rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  rw [Measure.dirac_prod]
  rw [Measure.map_apply (μ := M.μ) (f := fun ω : Ω => (θ, ω))
    (measurable_const.prodMk measurable_id) ((M.measurable_step γ) hs)]
  rw [Measure.map_apply (M.measurable_step_slice γ θ) hs]
  congr 1

noncomputable def pairStep (M : SGDModel E Ω p) (γ : ℝ) (z : (E × E) × Ω) : E × E :=
  (M.step γ z.1.1 z.2, M.step γ z.1.2 z.2)

lemma measurable_pairStep (M : SGDModel E Ω p) (γ : ℝ) : Measurable (M.pairStep γ) := by
  change Measurable (fun z : (E × E) × Ω =>
    (M.step γ z.1.1 z.2, M.step γ z.1.2 z.2))
  have h1 : Measurable (fun z : (E × E) × Ω => (z.1.1, z.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have h2 : Measurable (fun z : (E × E) × Ω => (z.1.2, z.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  exact ((M.measurable_step γ).comp h1).prodMk ((M.measurable_step γ).comp h2)

noncomputable def pairKernel (M : SGDModel E Ω p) (γ : ℝ) : Kernel (E × E) (E × E) :=
  randomMapKernel M.μ (M.pairStep γ)

instance pairKernel_isMarkov (M : SGDModel E Ω p) (γ : ℝ) :
    IsMarkovKernel (M.pairKernel γ) :=
  randomMapKernel_isMarkov M.μ (M.measurable_pairStep γ)

lemma pairKernel_apply (M : SGDModel E Ω p) (γ : ℝ) (θ θ' : E) :
    M.pairKernel γ (θ, θ') = M.μ.map (fun ω => (M.step γ θ ω, M.step γ θ' ω)) := by
  exact randomMapKernel_apply M.μ (M.measurable_pairStep γ) (θ, θ')

lemma measurable_grad_slice (M : SGDModel E Ω p) (θ : E) :
    AEStronglyMeasurable (fun ω => M.grad θ ω) M.μ :=
  (M.meas_grad.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

lemma grad_memLp (M : SGDModel E Ω p) (θ : E) :
    MemLp (fun ω => M.grad θ ω) (ENNReal.ofReal p) M.μ := by
  have h := M.assumption2_i.add ((M.assumption2_ii θ M.thetaStar).1)
  convert h using 1
  ext ω
  simp [sub_add_cancel]

lemma integrable_grad (M : SGDModel E Ω p) (hp : 1 < p) (θ : E) :
    Integrable (fun ω => M.grad θ ω) M.μ := by
  refine (M.grad_memLp θ).integrable ?_
  simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le

lemma m_eq_integral (M : SGDModel E Ω p) (θ : E) :
    M.m θ = ∫ ω, M.grad θ ω ∂M.μ := M.hm θ

lemma m_thetaStar_eq_zero (M : SGDModel E Ω p) : M.m M.thetaStar = 0 := by
  have hminOn : IsMinOn M.objective Set.univ M.thetaStar := by
    rw [isMinOn_iff]
    intro θ _
    exact M.objective_min θ
  have hloc : IsLocalMin M.objective M.thetaStar :=
    hminOn.isLocalMin (by simp)
  have hzero : innerSL ℝ (M.m M.thetaStar) = 0 :=
    hloc.hasFDerivAt_eq_zero (M.objective_has_grad M.thetaStar)
  have hinner : inner ℝ (M.m M.thetaStar) (M.m M.thetaStar) = 0 := by
    have := congrArg (fun L : E →L[ℝ] ℝ => L (M.m M.thetaStar)) hzero
    simpa [innerSL_apply_apply] using this
  exact inner_self_eq_zero.mp hinner

lemma m_lipschitz (M : SGDModel E Ω p) (hp : 1 < p) (θ θ' : E) :
    ‖M.m θ - M.m θ'‖ ≤ M.L * ‖θ - θ'‖ := by
  have hg : Integrable (fun ω => M.grad θ ω - M.grad θ' ω) M.μ :=
    (M.assumption2_ii θ θ').1.integrable (by
      simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le)
  have hsub : M.m θ - M.m θ' = ∫ ω, M.grad θ ω - M.grad θ' ω ∂M.μ := by
    rw [M.hm θ, M.hm θ']
    symm
    exact integral_sub (M.integrable_grad hp θ) (M.integrable_grad hp θ')
  calc
    ‖M.m θ - M.m θ'‖ = ‖∫ ω, M.grad θ ω - M.grad θ' ω ∂M.μ‖ := by rw [hsub]
    _ ≤ ∫ ω, ‖M.grad θ ω - M.grad θ' ω‖ ∂M.μ := norm_integral_le_integral_norm _
    _ ≤ lpNorm M.μ (fun ω => M.grad θ ω - M.grad θ' ω) p :=
      integral_norm_le_lpNorm hp.le (M.assumption2_ii θ θ').1
    _ ≤ M.L * ‖θ - θ'‖ := (M.assumption2_ii θ θ').2

lemma mu_le_L [Nontrivial E] (M : SGDModel E Ω p) (hp : 1 < p) : M.mu ≤ M.L := by
  obtain ⟨v, hv⟩ : ∃ v : E, v ≠ 0 := exists_ne 0
  let θ : E := M.thetaStar + v
  have hδ : θ - M.thetaStar = v := by simp [θ]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hA := M.assumption1 θ M.thetaStar
  have hCauchy : inner ℝ (M.m θ - M.m M.thetaStar) (θ - M.thetaStar) ≤
      ‖M.m θ - M.m M.thetaStar‖ * ‖θ - M.thetaStar‖ := by
    simpa [mul_comm] using real_inner_le_norm (M.m θ - M.m M.thetaStar) (θ - M.thetaStar)
  have hL := M.m_lipschitz hp θ M.thetaStar
  rw [hδ, M.m_thetaStar_eq_zero, sub_zero] at hA hCauchy hL
  have hmul : M.mu * ‖v‖ ^ 2 ≤ M.L * ‖v‖ ^ 2 :=
    hA.trans (hCauchy.trans (by
      have h := mul_le_mul_of_nonneg_right hL (norm_nonneg v)
      nlinarith [sq_nonneg ‖v‖]))
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity
  nlinarith

lemma one_step_contraction_ge_two (M : SGDModel E Ω p) (hp : 2 ≤ p)
    (γ : ℝ) (hγ : 0 ≤ γ) (θ θ' : E) :
    ∫ ω, ‖(θ - γ • M.grad θ ω) - (θ' - γ • M.grad θ' ω)‖ ^ p ∂M.μ
      ≤ (1 - p * M.mu * γ + ((1 + γ * M.L) ^ p - 1 - p * γ * M.L)) * ‖θ - θ'‖ ^ p := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  let d : Ω → E := fun ω => M.grad θ ω - M.grad θ' ω
  let y : Ω → E := fun ω => (-γ) • d ω
  let x : E := θ - θ'
  let a : ℝ := ‖x‖
  let r : Ω → ℝ := fun ω => ‖y ω‖
  let z : Ω → E := fun ω => x + y ω
  have hd_mem : MemLp d (ENNReal.ofReal p) M.μ := (M.assumption2_ii θ θ').1
  have hd_lp : lpNorm M.μ d p ≤ M.L * a := by
    simpa [d, a, x] using (M.assumption2_ii θ θ').2
  have hy_mem : MemLp y (ENNReal.ofReal p) M.μ := by
    simpa [y] using hd_mem.const_smul (-γ)
  have hr_mem : MemLp r (ENNReal.ofReal p) M.μ := by
    simpa [r] using hy_mem.norm
  have hr0 : ∀ ω, 0 ≤ r ω := fun ω => norm_nonneg _
  have hgrad_meas : Measurable (fun ω => M.grad θ ω) :=
    M.meas_grad.comp (measurable_const.prodMk measurable_id)
  have hgrad'_meas : Measurable (fun ω => M.grad θ' ω) :=
    M.meas_grad.comp (measurable_const.prodMk measurable_id)
  have hy_meas : Measurable y := by
    dsimp [y, d]
    exact measurable_const.smul (hgrad_meas.sub hgrad'_meas)
  have hr_meas : Measurable r := by
    dsimp [r]
    exact continuous_norm.measurable.comp hy_meas
  have hpenn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp1.le
  have hy_int : Integrable y M.μ := hy_mem.integrable hpenn
  have hr_int : Integrable r M.μ := hr_mem.integrable hpenn
  have hq_int : Integrable (fun ω => (a + r ω) ^ p - a ^ p - p * a ^ (p - 1) * r ω) M.μ := by
    have hsum_mem : MemLp (fun ω => a + r ω) (ENNReal.ofReal p) M.μ :=
      (memLp_const (μ := M.μ) a).add hr_mem
    have harp_int : Integrable (fun ω => (a + r ω) ^ p) M.μ := by
      have h := hsum_mem.integrable_norm_rpow' (μ := M.μ) (p := ENNReal.ofReal p)
      convert h using 1
      ext ω
      rw [ENNReal.toReal_ofReal hp0.le,
        Real.norm_of_nonneg (add_nonneg (norm_nonneg x) (hr0 ω))]
    exact (harp_int.sub (integrable_const (a ^ p))).sub (hr_int.const_mul (p * a ^ (p - 1)))
  let inpt : Ω → ℝ := fun ω => inner ℝ x (y ω)
  have hin_int : Integrable inpt M.μ := by
    simpa [inpt] using hy_int.const_inner (𝕜 := ℝ) x
  let c : ℝ := p * a ^ (p - 2)
  have hc0 : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg x) _)
  have hpoint : ∀ ω,
      ‖z ω‖ ^ p ≤ ((a + r ω) ^ p - p * a ^ (p - 1) * r ω) + c * inpt ω := by
    intro ω
    have h := norm_rpow_bregman_le_endpoint x (y ω) hp
    have h' : ‖x + y ω‖ ^ p - a ^ p - p * a ^ (p - 2) * inner ℝ x (y ω)
        ≤ (a + r ω) ^ p - a ^ p - p * a ^ (p - 1) * r ω := by
      simpa [a, r] using h
    dsimp [z, c, inpt]
    linarith
  have hq2_int : Integrable (fun ω => (a + r ω) ^ p - p * a ^ (p - 1) * r ω) M.μ := by
    have hsum_mem : MemLp (fun ω => a + r ω) (ENNReal.ofReal p) M.μ :=
      (memLp_const (μ := M.μ) a).add hr_mem
    have harp_int : Integrable (fun ω => (a + r ω) ^ p) M.μ := by
      have h := hsum_mem.integrable_norm_rpow' (μ := M.μ) (p := ENNReal.ofReal p)
      convert h using 1
      ext ω
      rw [ENNReal.toReal_ofReal hp0.le,
        Real.norm_of_nonneg (add_nonneg (norm_nonneg x) (hr0 ω))]
    exact harp_int.sub (hr_int.const_mul (p * a ^ (p - 1)))
  have hmain0 : ∫ ω, ‖z ω‖ ^ p ∂M.μ
      ≤ ∫ ω, (((a + r ω) ^ p - p * a ^ (p - 1) * r ω) + c * inpt ω) ∂M.μ :=
    integral_mono_of_nonneg
      (Eventually.of_forall fun ω => Real.rpow_nonneg (norm_nonneg (z ω)) _)
      (hq2_int.add (hin_int.const_mul c)) (Eventually.of_forall hpoint)
  have hmain : ∫ ω, ‖z ω‖ ^ p ∂M.μ
      ≤ (∫ ω, ((a + r ω) ^ p - p * a ^ (p - 1) * r ω) ∂M.μ)
        + c * (∫ ω, inpt ω ∂M.μ) := by
    simpa [integral_add hq2_int (hin_int.const_mul c), integral_const_mul] using hmain0
  have hq_le := integral_endpoint_le_lpNorm (μ := M.μ) (r := r) (p := p) (a := a)
    hp (norm_nonneg x) hr0 hr_meas hr_mem
  have hq_prev : ∫ ω, ((a + r ω) ^ p - p * a ^ (p - 1) * r ω) ∂M.μ
      = (∫ ω, ((a + r ω) ^ p - a ^ p - p * a ^ (p - 1) * r ω) ∂M.μ) + a ^ p := by
    have hsub : ∫ ω, ((a + r ω) ^ p - a ^ p - p * a ^ (p - 1) * r ω) ∂M.μ
        = (∫ ω, ((a + r ω) ^ p - p * a ^ (p - 1) * r ω) ∂M.μ) - a ^ p := by
      rw [show (fun ω => (a + r ω) ^ p - a ^ p - p * a ^ (p - 1) * r ω)
          = fun ω => ((a + r ω) ^ p - p * a ^ (p - 1) * r ω) - a ^ p by
            ext ω; ring]
      rw [integral_sub hq2_int (integrable_const (a ^ p))]
      simp [integral_const, probReal_univ]
    linarith
  have hr_eq_y : lpNorm M.μ r p = lpNorm M.μ y p := by
    simp [lpNorm, r]
  have hy_lp : lpNorm M.μ y p = γ * lpNorm M.μ d p := by
    have h := lpNorm_const_mul (μ := M.μ) (-γ) d (p := p) hp0
    simpa [y, abs_neg, abs_of_nonneg hγ] using h
  have hb_le : lpNorm M.μ r p ≤ γ * M.L * a := by
    rw [hr_eq_y, hy_lp]
    calc
      γ * lpNorm M.μ d p ≤ γ * (M.L * a) :=
        mul_le_mul_of_nonneg_left hd_lp hγ
      _ = γ * M.L * a := by ring
  have hend_le : (a + lpNorm M.μ r p) ^ p - a ^ p - p * a ^ (p - 1) * lpNorm M.μ r p
      ≤ (a + γ * M.L * a) ^ p - a ^ p - p * a ^ (p - 1) * (γ * M.L * a) :=
    endpoint_rpow_mono (norm_nonneg x) (lpNorm_nonneg M.μ r p) hb_le hp
  have hd_int_eq : ∫ ω, d ω ∂M.μ = M.m θ - M.m θ' := by
    dsimp [d]
    rw [integral_sub (M.integrable_grad hp1 θ) (M.integrable_grad hp1 θ')]
    rw [← M.hm θ, ← M.hm θ']
  have hy_integral : ∫ ω, y ω ∂M.μ = (-γ) • (M.m θ - M.m θ') := by
    calc
      ∫ ω, y ω ∂M.μ = ∫ ω, (-γ) • d ω ∂M.μ := rfl
      _ = (-γ) • (∫ ω, d ω ∂M.μ) := integral_smul (-γ) d
      _ = (-γ) • (M.m θ - M.m θ') := by rw [hd_int_eq]
  have hin_eval : ∫ ω, inpt ω ∂M.μ = (-γ) * inner ℝ x (M.m θ - M.m θ') := by
    dsimp [inpt]
    rw [integral_inner hy_int x, hy_integral, inner_smul_right]
  have hconv : M.mu * a ^ 2 ≤ inner ℝ x (M.m θ - M.m θ') := by
    have h := M.assumption1 θ θ'
    have hnorm : ‖θ - θ'‖ = a := rfl
    rw [hnorm] at h
    rw [real_inner_comm (M.m θ - M.m θ') x]
    exact h
  have hinner_le : ∫ ω, inpt ω ∂M.μ ≤ -γ * M.mu * a ^ 2 := by
    rw [hin_eval]
    have hneg : (-γ) * inner ℝ x (M.m θ - M.m θ') ≤ (-γ) * (M.mu * a ^ 2) :=
      mul_le_mul_of_nonpos_left hconv (by linarith)
    convert hneg using 1 <;> ring
  have hcin_le : c * (∫ ω, inpt ω ∂M.μ) ≤ c * (-γ * M.mu * a ^ 2) :=
    mul_le_mul_of_nonneg_left hinner_le hc0
  have hcombine : ∫ ω, ‖z ω‖ ^ p ∂M.μ
      ≤ ((a + γ * M.L * a) ^ p - p * a ^ (p - 1) * (γ * M.L * a))
        + c * (-γ * M.mu * a ^ 2) := by
    calc
      ∫ ω, ‖z ω‖ ^ p ∂M.μ
          ≤ (∫ ω, ((a + r ω) ^ p - p * a ^ (p - 1) * r ω) ∂M.μ)
              + c * (∫ ω, inpt ω ∂M.μ) := hmain
      _ ≤ ((a + lpNorm M.μ r p) ^ p - p * a ^ (p - 1) * lpNorm M.μ r p)
              + c * (∫ ω, inpt ω ∂M.μ) := by
            have hq_le' : (∫ ω, ((a + r ω) ^ p - p * a ^ (p - 1) * r ω) ∂M.μ)
                ≤ (a + lpNorm M.μ r p) ^ p - p * a ^ (p - 1) * lpNorm M.μ r p := by
              rw [hq_prev]
              linarith
            exact add_le_add hq_le' le_rfl
      _ ≤ ((a + lpNorm M.μ r p) ^ p - p * a ^ (p - 1) * lpNorm M.μ r p)
              + c * (-γ * M.mu * a ^ 2) := add_le_add le_rfl hcin_le
      _ ≤ ((a + γ * M.L * a) ^ p - p * a ^ (p - 1) * (γ * M.L * a))
              + c * (-γ * M.mu * a ^ 2) := by
            have hend_le' : (a + lpNorm M.μ r p) ^ p - p * a ^ (p - 1) * lpNorm M.μ r p
                ≤ (a + γ * M.L * a) ^ p - p * a ^ (p - 1) * (γ * M.L * a) := by
              linarith [hend_le]
            exact add_le_add hend_le' le_rfl
  have ha_eq : (a + γ * M.L * a) ^ p - p * a ^ (p - 1) * (γ * M.L * a)
      = ((1 + γ * M.L) ^ p - p * γ * M.L) * a ^ p := by
    have hbase : a + γ * M.L * a = (1 + γ * M.L) * a := by ring
    have hcoef0 : 0 ≤ 1 + γ * M.L := by
      have : 0 ≤ γ * M.L := mul_nonneg hγ M.hL.le
      linarith
    rw [hbase, Real.mul_rpow hcoef0 (norm_nonneg x)]
    have hapow : a ^ (p - 1) * a = a ^ p := by
      calc
        a ^ (p - 1) * a = a ^ (p - 1) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = a ^ ((p - 1) + 1) := by
          rw [← Real.rpow_add_of_nonneg (norm_nonneg x) (by linarith) (by norm_num)]
        _ = a ^ p := by congr 1; ring
    have hmul : p * a ^ (p - 1) * (γ * M.L * a) = p * γ * M.L * (a ^ (p - 1) * a) := by ring
    rw [hmul, hapow]
    ring
  have hc_mul : c * (-γ * M.mu * a ^ 2) = -p * γ * M.mu * a ^ p := by
    have hapow : a ^ (p - 2) * a ^ 2 = a ^ p := by
      calc
        a ^ (p - 2) * a ^ 2 = a ^ (p - 2) * a ^ (2 : ℝ) := by rw [Real.rpow_two]
        _ = a ^ ((p - 2) + 2) := by
          rw [← Real.rpow_add_of_nonneg (norm_nonneg x) (by linarith) (by norm_num)]
        _ = a ^ p := by congr 1; ring
    dsimp [c]
    calc
      p * a ^ (p - 2) * (-γ * M.mu * a ^ 2)
          = -p * γ * M.mu * (a ^ (p - 2) * a ^ 2) := by ring
      _ = -p * γ * M.mu * a ^ p := by rw [hapow]
  have hrhs : ((a + γ * M.L * a) ^ p - p * a ^ (p - 1) * (γ * M.L * a))
        + c * (-γ * M.mu * a ^ 2)
      = (1 - p * M.mu * γ + ((1 + γ * M.L) ^ p - 1 - p * γ * M.L)) * a ^ p := by
    rw [ha_eq, hc_mul]
    ring
  have hzeq : (fun ω => ‖(θ - γ • M.grad θ ω) - (θ' - γ • M.grad θ' ω)‖ ^ p)
      = (fun ω => ‖z ω‖ ^ p) := by
    ext ω
    dsimp [z, x, y, d]
    simp only [smul_sub, neg_smul]
    congr 2
    abel
  rw [hzeq]
  exact hcombine.trans_eq hrhs

lemma one_step_contraction_lt_two (M : SGDModel E Ω p) (hp1 : 1 < p) (hp2 : p < 2)
    (γ : ℝ) (hγ : 0 ≤ γ) (θ θ' : E) :
    ∫ ω, ‖(θ - γ • M.grad θ ω) - (θ' - γ • M.grad θ' ω)‖ ^ p ∂M.μ
      ≤ (1 - p * M.mu * γ + 2 ^ (2 - p) * M.L ^ p * γ ^ p) * ‖θ - θ'‖ ^ p := by
  have hp0 : 0 < p := by linarith
  let d : Ω → E := fun ω => M.grad θ ω - M.grad θ' ω
  let y : Ω → E := fun ω => (-γ) • d ω
  let x : E := θ - θ'
  let a : ℝ := ‖x‖
  let r : Ω → ℝ := fun ω => ‖y ω‖
  let z : Ω → E := fun ω => x + y ω
  have hd_mem : MemLp d (ENNReal.ofReal p) M.μ := (M.assumption2_ii θ θ').1
  have hd_lp : lpNorm M.μ d p ≤ M.L * a := by
    simpa [d, a, x] using (M.assumption2_ii θ θ').2
  have hy_mem : MemLp y (ENNReal.ofReal p) M.μ := by
    simpa [y] using hd_mem.const_smul (-γ)
  have hr_mem : MemLp r (ENNReal.ofReal p) M.μ := by
    simpa [r] using hy_mem.norm
  have hpenn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp1.le
  have hy_int : Integrable y M.μ := hy_mem.integrable hpenn
  let inpt : Ω → ℝ := fun ω => inner ℝ x (y ω)
  have hin_int : Integrable inpt M.μ := by
    simpa [inpt] using hy_int.const_inner (𝕜 := ℝ) x
  have hrpow_int : Integrable (fun ω => r ω ^ p) M.μ := by
    have h := hr_mem.integrable_norm_rpow' (μ := M.μ) (p := ENNReal.ofReal p)
    convert h using 1
    ext ω
    rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (norm_nonneg (y ω))]
  let c : ℝ := p * a ^ (p - 2)
  have hc0 : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg x) _)
  have hpoint : ∀ ω,
      ‖z ω‖ ^ p ≤ a ^ p + c * inpt ω + 2 ^ (2 - p) * r ω ^ p := by
    intro ω
    have h := norm_rpow_bregman_le_linf x (y ω) hp1 hp2
    have h' : ‖x + y ω‖ ^ p - a ^ p - c * inner ℝ x (y ω)
        ≤ 2 ^ (2 - p) * r ω ^ p := by
      simpa [a, r, c] using h
    dsimp [z, inpt]
    linarith
  have hR_int : Integrable (fun ω => a ^ p + c * inpt ω + 2 ^ (2 - p) * r ω ^ p) M.μ :=
    ((integrable_const (a ^ p)).add (hin_int.const_mul c)).add
      (hrpow_int.const_mul (2 ^ (2 - p)))
  have hmain0 : ∫ ω, ‖z ω‖ ^ p ∂M.μ
      ≤ ∫ ω, (a ^ p + c * inpt ω + 2 ^ (2 - p) * r ω ^ p) ∂M.μ :=
    integral_mono_of_nonneg
      (Eventually.of_forall fun ω => Real.rpow_nonneg (norm_nonneg (z ω)) _)
      hR_int (Eventually.of_forall hpoint)
  have hmain : ∫ ω, ‖z ω‖ ^ p ∂M.μ
      ≤ a ^ p + c * (∫ ω, inpt ω ∂M.μ) + 2 ^ (2 - p) * (lpNorm M.μ r p) ^ p := by
    have hrhspow : ∫ ω, r ω ^ p ∂M.μ = (lpNorm M.μ r p) ^ p := by
      have h := lpNorm_rpow (μ := M.μ) r hp0
      have hnorm : (fun ω => ‖r ω‖ ^ p) = (fun ω => r ω ^ p) := by
        ext ω
        simp [r]
      rw [hnorm] at h
      exact h.symm
    have h1 : ∫ ω, (a ^ p + c * inpt ω + 2 ^ (2 - p) * r ω ^ p) ∂M.μ
        = a ^ p + c * (∫ ω, inpt ω ∂M.μ) + 2 ^ (2 - p) * ∫ ω, r ω ^ p ∂M.μ := by
      have hI1 : ∫ ω, ((fun ω => a ^ p + c * inpt ω) +
          (fun ω => 2 ^ (2 - p) * r ω ^ p)) ω ∂M.μ
          = (∫ ω, a ^ p + c * inpt ω ∂M.μ)
            + 2 ^ (2 - p) * (∫ ω, r ω ^ p ∂M.μ) := by
        simpa [integral_const_mul] using
          integral_add (μ := M.μ) (f := fun ω => a ^ p + c * inpt ω)
            (g := fun ω => 2 ^ (2 - p) * r ω ^ p)
            ((integrable_const (a ^ p)).add (hin_int.const_mul c))
            (hrpow_int.const_mul (2 ^ (2 - p)))
      have hI2 : ∫ ω, a ^ p + c * inpt ω ∂M.μ
          = a ^ p + c * (∫ ω, inpt ω ∂M.μ) := by
        have hsub := integral_add (μ := M.μ) (f := fun _ : Ω => a ^ p)
          (g := fun ω => c * inpt ω) (integrable_const (a ^ p)) (hin_int.const_mul c)
        have hconst : ∫ _ : Ω, a ^ p ∂M.μ = a ^ p := by
          rw [integral_const, probReal_univ, one_smul]
        have hcint : ∫ ω, c * inpt ω ∂M.μ = c * ∫ ω, inpt ω ∂M.μ :=
          integral_const_mul c inpt
        calc
          ∫ ω, a ^ p + c * inpt ω ∂M.μ
              = ∫ ω, ((fun _ : Ω => a ^ p) + (fun ω => c * inpt ω)) ω ∂M.μ := rfl
          _ = (∫ ω, (fun _ : Ω => a ^ p) ω ∂M.μ)
                + ∫ ω, (fun ω => c * inpt ω) ω ∂M.μ := by
              simpa only [Pi.add_apply] using hsub
          _ = a ^ p + c * ∫ ω, inpt ω ∂M.μ := by
              simpa [hconst, hcint]
      calc
        ∫ ω, a ^ p + c * inpt ω + 2 ^ (2 - p) * r ω ^ p ∂M.μ
            = ∫ ω, ((fun ω => a ^ p + c * inpt ω) +
                (fun ω => 2 ^ (2 - p) * r ω ^ p)) ω ∂M.μ := rfl
        _ = (∫ ω, a ^ p + c * inpt ω ∂M.μ)
              + 2 ^ (2 - p) * (∫ ω, r ω ^ p ∂M.μ) := hI1
        _ = a ^ p + c * (∫ ω, inpt ω ∂M.μ)
              + 2 ^ (2 - p) * (∫ ω, r ω ^ p ∂M.μ) := by rw [hI2]
    rw [h1, hrhspow] at hmain0
    exact hmain0
  have hd_int_eq : ∫ ω, d ω ∂M.μ = M.m θ - M.m θ' := by
    dsimp [d]
    rw [integral_sub (M.integrable_grad hp1 θ) (M.integrable_grad hp1 θ')]
    rw [← M.hm θ, ← M.hm θ']
  have hy_integral : ∫ ω, y ω ∂M.μ = (-γ) • (M.m θ - M.m θ') := by
    calc
      ∫ ω, y ω ∂M.μ = ∫ ω, (-γ) • d ω ∂M.μ := rfl
      _ = (-γ) • (∫ ω, d ω ∂M.μ) := integral_smul (-γ) d
      _ = (-γ) • (M.m θ - M.m θ') := by rw [hd_int_eq]
  have hin_eval : ∫ ω, inpt ω ∂M.μ = (-γ) * inner ℝ x (M.m θ - M.m θ') := by
    dsimp [inpt]
    rw [integral_inner hy_int x, hy_integral, inner_smul_right]
  have hconv : M.mu * a ^ 2 ≤ inner ℝ x (M.m θ - M.m θ') := by
    have h := M.assumption1 θ θ'
    have hnorm : ‖θ - θ'‖ = a := rfl
    rw [hnorm] at h
    rw [real_inner_comm (M.m θ - M.m θ') x]
    exact h
  have hinner_le : c * (∫ ω, inpt ω ∂M.μ) ≤ -p * M.mu * γ * a ^ p := by
    have hin_le : ∫ ω, inpt ω ∂M.μ ≤ -γ * M.mu * a ^ 2 := by
      rw [hin_eval]
      have hneg : (-γ) * inner ℝ x (M.m θ - M.m θ') ≤ (-γ) * (M.mu * a ^ 2) :=
        mul_le_mul_of_nonpos_left hconv (by linarith)
      convert hneg using 1 <;> ring
    have hmul := mul_le_mul_of_nonneg_left hin_le hc0
    have hapow : a ^ (p - 2) * a ^ 2 = a ^ p := by
      calc
        a ^ (p - 2) * a ^ 2 = a ^ (p - 2) * a ^ (2 : ℝ) := by rw [Real.rpow_two]
        _ = a ^ ((p - 2) + 2) := by
          rw [Real.rpow_add' (x := a) (y := p - 2) (z := 2) (norm_nonneg x)
            (by simpa using hp0.ne')]
        _ = a ^ p := by congr 1; ring
    calc
      c * (∫ ω, inpt ω ∂M.μ) ≤ c * (-γ * M.mu * a ^ 2) := hmul
      _ = -p * M.mu * γ * (a ^ (p - 2) * a ^ 2) := by dsimp [c]; ring
      _ = -p * M.mu * γ * a ^ p := by rw [hapow]
  have hr_eq_y : lpNorm M.μ r p = lpNorm M.μ y p := by
    simp [lpNorm, r]
  have hy_lp : lpNorm M.μ y p = γ * lpNorm M.μ d p := by
    have h := lpNorm_const_mul (μ := M.μ) (-γ) d (p := p) hp0
    simpa [y, abs_neg, abs_of_nonneg hγ] using h
  have hb_le : lpNorm M.μ r p ≤ γ * M.L * a := by
    rw [hr_eq_y, hy_lp]
    calc
      γ * lpNorm M.μ d p ≤ γ * (M.L * a) :=
        mul_le_mul_of_nonneg_left hd_lp hγ
      _ = γ * M.L * a := by ring
  have hrpow_le : (lpNorm M.μ r p) ^ p ≤ M.L ^ p * γ ^ p * a ^ p := by
    have hb0 : 0 ≤ lpNorm M.μ r p := lpNorm_nonneg M.μ r p
    have hγML0 : 0 ≤ γ * M.L := mul_nonneg hγ M.hL.le
    have h1 : (lpNorm M.μ r p) ^ p ≤ (γ * M.L * a) ^ p :=
      Real.rpow_le_rpow hb0 hb_le hp0.le
    have h2 : (γ * M.L * a) ^ p = γ ^ p * M.L ^ p * a ^ p := by
      rw [show γ * M.L * a = (γ * M.L) * a by ring]
      rw [Real.mul_rpow hγML0 (norm_nonneg x)]
      rw [Real.mul_rpow hγ M.hL.le]
    rw [h2] at h1
    linarith [mul_comm (M.L ^ p) (γ ^ p)]
  have hR_le : 2 ^ (2 - p) * (lpNorm M.μ r p) ^ p
      ≤ 2 ^ (2 - p) * M.L ^ p * γ ^ p * a ^ p := by
    have hc2 : 0 ≤ (2 : ℝ) ^ (2 - p) := Real.rpow_nonneg (by norm_num) (2 - p)
    have := mul_le_mul_of_nonneg_left hrpow_le hc2
    simpa [mul_assoc] using this
  have hcombine : ∫ ω, ‖z ω‖ ^ p ∂M.μ
      ≤ (1 - p * M.mu * γ + 2 ^ (2 - p) * M.L ^ p * γ ^ p) * a ^ p := by
    calc
      ∫ ω, ‖z ω‖ ^ p ∂M.μ
          ≤ a ^ p + c * (∫ ω, inpt ω ∂M.μ) + 2 ^ (2 - p) * (lpNorm M.μ r p) ^ p := hmain
      _ ≤ a ^ p + (-p * M.mu * γ * a ^ p) + 2 ^ (2 - p) * M.L ^ p * γ ^ p * a ^ p :=
        add_le_add (add_le_add le_rfl hinner_le) hR_le
      _ = (1 - p * M.mu * γ + 2 ^ (2 - p) * M.L ^ p * γ ^ p) * a ^ p := by ring
  have hzeq : (fun ω => ‖(θ - γ • M.grad θ ω) - (θ' - γ • M.grad θ' ω)‖ ^ p)
      = (fun ω => ‖z ω‖ ^ p) := by
    ext ω
    dsimp [z, x, y, d]
    simp only [smul_sub, neg_smul]
    congr 2
    abel
  rw [hzeq]
  exact hcombine

lemma one_step_contraction_lp [Nontrivial E] (M : SGDModel E Ω p)
    (hp1 : 1 < p) (hγ0 : 0 < γ) (hγlt : γ < gammaP p M.mu M.L) (θ θ' : E) :
    lpNorm M.μ
        (fun ω => (θ - γ • M.grad θ ω) - (θ' - γ • M.grad θ' ω)) p
      ≤ rho p M.mu M.L γ * ‖θ - θ'‖ := by
  have hp0 : 0 < p := by linarith
  have hmuL : M.mu ≤ M.L := M.mu_le_L hp1
  let f : Ω → E := fun ω => (θ - γ • M.grad θ ω) - (θ' - γ • M.grad θ' ω)
  let a : ℝ := ‖θ - θ'‖
  have hint : ∫ ω, ‖f ω‖ ^ p ∂M.μ ≤ rhoPow p M.mu M.L γ * a ^ p := by
    by_cases hp2 : 2 ≤ p
    · have h := M.one_step_contraction_ge_two hp2 γ hγ0.le θ θ'
      have hpow_eq : 1 - p * M.mu * γ + ((1 + γ * M.L) ^ p - 1 - p * γ * M.L)
          = (1 + γ * M.L) ^ p - p * γ * M.L - p * M.mu * γ := by ring
      rw [hpow_eq] at h
      simpa [f, a, rhoPow, if_pos hp2] using h
    · have hp2lt : p < 2 := lt_of_not_ge hp2
      have h := M.one_step_contraction_lt_two hp1 hp2lt γ hγ0.le θ θ'
      simpa [f, a, rhoPow, if_neg hp2] using h
  have hrhoPow0 : 0 ≤ rhoPow p M.mu M.L γ :=
    rhoPow_nonneg hp1 M.hmu M.hL hmuL hγ0 hγlt
  have hrho0 : 0 ≤ rho p M.mu M.L γ := rho_nonneg hp1 M.hmu M.hL hmuL hγ0 hγlt
  have hrpow : (rho p M.mu M.L γ) ^ p = rhoPow p M.mu M.L γ := by
    rw [rho, ← Real.rpow_mul hrhoPow0]
    have h : (1 / p) * p = 1 := by field_simp [hp0.ne']
    rw [h, Real.rpow_one]
  have hlp_pow : (lpNorm M.μ f p) ^ p = ∫ ω, ‖f ω‖ ^ p ∂M.μ :=
    lpNorm_rpow (μ := M.μ) f hp0
  have hpow_le : (lpNorm M.μ f p) ^ p ≤ (rho p M.mu M.L γ * a) ^ p := by
    rw [hlp_pow, Real.mul_rpow hrho0 (norm_nonneg (θ - θ')), hrpow]
    exact hint
  have hle : lpNorm M.μ f p ≤ rho p M.mu M.L γ * a :=
    (Real.rpow_le_rpow_iff (lpNorm_nonneg M.μ f p)
      (mul_nonneg hrho0 (norm_nonneg (θ - θ'))) hp0).mp hpow_le
  simpa [f, a] using hle

lemma step_sub_memLp (M : SGDModel E Ω p) (hp0 : 0 < p) (γ : ℝ) (θ θ' : E) :
    MemLp (fun ω => M.step γ θ ω - M.step γ θ' ω) (ENNReal.ofReal p) M.μ := by
  have hd := (M.assumption2_ii θ θ').1
  have h := (memLp_const (μ := M.μ) (θ - θ')).add (hd.const_smul (-γ))
  convert h using 1
  ext ω
  change θ - γ • M.grad θ ω - (θ' - γ • M.grad θ' ω)
    = (θ - θ') + (-γ) • (M.grad θ ω - M.grad θ' ω)
  simp only [smul_sub, neg_smul]
  abel

lemma step_sub_norm_rpow_integrable (M : SGDModel E Ω p) (hp0 : 0 < p)
    (γ : ℝ) (θ θ' : E) :
    Integrable (fun ω => ‖M.step γ θ ω - M.step γ θ' ω‖ ^ p) M.μ := by
  have hmem := M.step_sub_memLp hp0 γ θ θ'
  have h := hmem.integrable_norm_rpow' (μ := M.μ) (p := ENNReal.ofReal p)
  convert h using 1
  ext ω
  rw [ENNReal.toReal_ofReal hp0.le]

lemma lintegral_step_sub_le [Nontrivial E] (M : SGDModel E Ω p)
    (hp1 : 1 < p) (hγ0 : 0 < γ) (hγlt : γ < gammaP p M.mu M.L) (θ θ' : E) :
    ∫⁻ ω, ENNReal.ofReal (‖M.step γ θ ω - M.step γ θ' ω‖ ^ p) ∂M.μ
      ≤ ENNReal.ofReal (rhoPow p M.mu M.L γ * ‖θ - θ'‖ ^ p) := by
  have hp0 : 0 < p := by linarith
  have hintble := M.step_sub_norm_rpow_integrable hp0 γ θ θ'
  have hInt : ∫ ω, ‖M.step γ θ ω - M.step γ θ' ω‖ ^ p ∂M.μ
      ≤ rhoPow p M.mu M.L γ * ‖θ - θ'‖ ^ p := by
    by_cases hp2 : 2 ≤ p
    · have h := M.one_step_contraction_ge_two hp2 γ hγ0.le θ θ'
      have hpow_eq : 1 - p * M.mu * γ + ((1 + γ * M.L) ^ p - 1 - p * γ * M.L)
          = (1 + γ * M.L) ^ p - p * γ * M.L - p * M.mu * γ := by ring
      rw [hpow_eq] at h
      simpa [step, rhoPow, if_pos hp2] using h
    · have hp2lt : p < 2 := lt_of_not_ge hp2
      have h := M.one_step_contraction_lt_two hp1 hp2lt γ hγ0.le θ θ'
      simpa [step, rhoPow, if_neg hp2] using h
  have hof := ofReal_integral_eq_lintegral_ofReal hintble
    (Eventually.of_forall fun ω => Real.rpow_nonneg (norm_nonneg _) _)
  rw [← hof]
  exact ENNReal.ofReal_le_ofReal hInt

lemma measurable_pair_gap_rpow (p : ℝ) (hp0 : 0 < p) :
    Measurable (fun z : E × E => ENNReal.ofReal (‖z.1 - z.2‖ ^ p)) := by
  have hgap : Continuous (fun z : E × E => ‖z.1 - z.2‖) := by fun_prop
  have hpow : Continuous (fun z : E × E => ‖z.1 - z.2‖ ^ p) :=
    (Real.continuous_rpow_const hp0.le).comp hgap
  exact ENNReal.measurable_ofReal.comp hpow.measurable

lemma pairKernel_one_step_lintegral [Nontrivial E] (M : SGDModel E Ω p)
    (hp1 : 1 < p) (hγ0 : 0 < γ) (hγlt : γ < gammaP p M.mu M.L)
    (ν : Measure (E × E)) :
    ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ p) ∂(ν.bind (M.pairKernel γ))
      ≤ ENNReal.ofReal (rhoPow p M.mu M.L γ) *
          ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ p) ∂ν := by
  have hp0 : 0 < p := by linarith
  have hmuL : M.mu ≤ M.L := M.mu_le_L hp1
  have hrhoPow0 : 0 ≤ rhoPow p M.mu M.L γ :=
    rhoPow_nonneg hp1 M.hmu M.hL hmuL hγ0 hγlt
  let g : E × E → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z.1 - z.2‖ ^ p)
  have hg : Measurable g := measurable_pair_gap_rpow p hp0
  have hinner : ∀ x : E × E,
      ∫⁻ z, g z ∂(M.pairKernel γ x)
        = ∫⁻ ω, ENNReal.ofReal
            (‖M.step γ x.1 ω - M.step γ x.2 ω‖ ^ p) ∂M.μ := by
    intro x
    have hxmap : M.pairKernel γ x =
        M.μ.map (fun ω => (M.step γ x.1 ω, M.step γ x.2 ω)) := by
      simpa using M.pairKernel_apply γ x.1 x.2
    rw [hxmap]
    have hslice : Measurable (fun ω : Ω => (M.step γ x.1 ω, M.step γ x.2 ω)) :=
      (M.measurable_step_slice γ x.1).prodMk (M.measurable_step_slice γ x.2)
    rw [lintegral_map hg hslice]
  calc
    ∫⁻ z, g z ∂(ν.bind (M.pairKernel γ))
        = ∫⁻ x, ∫⁻ z, g z ∂(M.pairKernel γ x) ∂ν := by
          rw [Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable]
    _ = ∫⁻ x, ∫⁻ ω, ENNReal.ofReal
            (‖M.step γ x.1 ω - M.step γ x.2 ω‖ ^ p) ∂M.μ ∂ν := by
          apply lintegral_congr
          intro x
          exact hinner x
    _ ≤ ∫⁻ x, ENNReal.ofReal (rhoPow p M.mu M.L γ * ‖x.1 - x.2‖ ^ p) ∂ν := by
          apply lintegral_mono
          intro x
          exact M.lintegral_step_sub_le hp1 hγ0 hγlt x.1 x.2
    _ = ENNReal.ofReal (rhoPow p M.mu M.L γ) *
          ∫⁻ z, g z ∂ν := by
          calc
            ∫⁻ x, ENNReal.ofReal (rhoPow p M.mu M.L γ * ‖x.1 - x.2‖ ^ p) ∂ν
                = ∫⁻ x, ENNReal.ofReal (rhoPow p M.mu M.L γ) *
                    ENNReal.ofReal (‖x.1 - x.2‖ ^ p) ∂ν := by
                  apply lintegral_congr
                  intro x
                  rw [ENNReal.ofReal_mul hrhoPow0]
            _ = ENNReal.ofReal (rhoPow p M.mu M.L γ) *
                    ∫⁻ z, g z ∂ν := by
                  rw [lintegral_const_mul']
                  exact ENNReal.ofReal_ne_top

end SGDModel

axiom rio_2009_martingale_difference
    {E Θ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Θ] [MeasurableSpace Ω]
    (ρ : Measure Θ) [IsProbabilityMeasure ρ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 2 ≤ p)
    (X : Θ → E) (Y : Θ × Ω → E)
    (hX : MemLp X (ENNReal.ofReal p) ρ)
    (hY : MemLp Y (ENNReal.ofReal p) (ρ.prod μ))
    (hYmean : ∀ θ, ∫ ω, Y (θ, ω) ∂μ = 0) :
    (lpNorm (ρ.prod μ) (fun z : Θ × Ω => X z.1 + Y z) p) ^ 2 ≤
      (lpNorm (ρ.prod μ) (fun z : Θ × Ω => X z.1) p) ^ 2 +
        (p - 1) * (lpNorm (ρ.prod μ) Y p) ^ 2

noncomputable def pairRandomMapKernel {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) (F : E → Ω → E) : Kernel (E × E) (E × E) :=
  randomMapKernel μ (fun z : (E × E) × Ω => (F z.1.1 z.2, F z.1.2 z.2))

noncomputable def kernelLawFromMap {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : E → Ω → E)
    (hF : Measurable (Function.uncurry F)) (n : ℕ) (x : E) : ProbabilityMeasure E :=
  @kernelLaw E _ (randomMapKernel μ (Function.uncurry F))
    (randomMapKernel_isMarkov μ hF) n x

axiom wu_shao_2004_diaconis_freedman_1999
    {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [TopologicalSpace E]
    [BorelSpace E] [PolishSpace E] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : E → Ω → E) (hF : Measurable (Function.uncurry F))
    {p c : ℝ} (hp : 1 < p) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hanchor : ∃ x : E, ∫⁻ ω, ENNReal.ofReal (‖F x ω - x‖ ^ p) ∂μ < ⊤)
    (hcontract : ∀ n x y, ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ p)
      ∂((pairRandomMapKernel μ F ^ n) (x, y))
      ≤ ENNReal.ofReal (c ^ n * ‖x - y‖ ^ p)) :
    ∃! rho : ProbabilityMeasure E,
      Kernel.Invariant (randomMapKernel μ (Function.uncurry F)) rho.toMeasure ∧
      MemLp (fun x : E => x) (ENNReal.ofReal p) rho.toMeasure ∧
      ∀ x : E, Tendsto (fun n => kernelLawFromMap μ F hF n x) atTop (𝓝 rho)

noncomputable def coupledLaw {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] {p : ℝ} (M : SGDModel E Ω p) (γ : ℝ)
    (rho : ProbabilityMeasure E) (θ : E) (k : ℕ) : Measure (E × E) := by
  let κpow : Kernel (E × E) (E × E) := (M.pairKernel γ) ^ k
  exact ((Measure.dirac θ).prod rho.toMeasure).bind κpow

namespace SGDModel

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] {p : ℝ}

lemma pairKernel_lintegral_pow_le_point [Nontrivial E] (M : SGDModel E Ω p)
    (hp1 : 1 < p) (hγ0 : 0 < γ) (hγlt : γ < gammaP p M.mu M.L)
    (n : ℕ) (z : E × E) :
    ∫⁻ w, ENNReal.ofReal (‖w.1 - w.2‖ ^ p) ∂((M.pairKernel γ ^ n) z)
      ≤ ENNReal.ofReal (rhoPow p M.mu M.L γ) ^ n *
          ENNReal.ofReal (‖z.1 - z.2‖ ^ p) := by
  have hp0 : 0 < p := by linarith
  induction n with
  | zero =>
      rw [pow_zero]
      change ∫⁻ w, ENNReal.ofReal (‖w.1 - w.2‖ ^ p)
          ∂(@Kernel.id (E × E) _ z) ≤
        ENNReal.ofReal (rhoPow p M.mu M.L γ) ^ 0 *
          ENNReal.ofReal (‖z.1 - z.2‖ ^ p)
      rw [Kernel.lintegral_id' (measurable_pair_gap_rpow p hp0)]
      simp
  | succ n ih =>
      have hsucc : (M.pairKernel γ ^ (n + 1)) z =
          ((M.pairKernel γ ^ n) z).bind (M.pairKernel γ) := by
        rw [pow_succ']
        rfl
      rw [hsucc]
      calc
        ∫⁻ w, ENNReal.ofReal (‖w.1 - w.2‖ ^ p)
              ∂(((M.pairKernel γ ^ n) z).bind (M.pairKernel γ))
            ≤ ENNReal.ofReal (rhoPow p M.mu M.L γ) *
                ∫⁻ w, ENNReal.ofReal (‖w.1 - w.2‖ ^ p)
                  ∂((M.pairKernel γ ^ n) z) :=
              M.pairKernel_one_step_lintegral hp1 hγ0 hγlt ((M.pairKernel γ ^ n) z)
        _ ≤ ENNReal.ofReal (rhoPow p M.mu M.L γ) *
              (ENNReal.ofReal (rhoPow p M.mu M.L γ) ^ n *
                ENNReal.ofReal (‖z.1 - z.2‖ ^ p)) := by
              gcongr
        _ = ENNReal.ofReal (rhoPow p M.mu M.L γ) ^ (n + 1) *
              ENNReal.ofReal (‖z.1 - z.2‖ ^ p) := by
              rw [pow_succ]
              ring

lemma pairKernel_pow_lintegral_le [Nontrivial E] (M : SGDModel E Ω p)
    (hp1 : 1 < p) (hγ0 : 0 < γ) (hγlt : γ < gammaP p M.mu M.L)
    (n : ℕ) (ν : Measure (E × E)) :
    ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ p)
        ∂(ν.bind ((M.pairKernel γ) ^ n))
      ≤ ENNReal.ofReal (rhoPow p M.mu M.L γ) ^ n *
          ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ p) ∂ν := by
  have hp0 : 0 < p := by linarith
  let g : E × E → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z.1 - z.2‖ ^ p)
  have hg : Measurable g := measurable_pair_gap_rpow p hp0
  calc
    ∫⁻ z, g z ∂(ν.bind ((M.pairKernel γ) ^ n))
        = ∫⁻ x, ∫⁻ z, g z ∂((M.pairKernel γ ^ n) x) ∂ν := by
          rw [Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable]
    _ ≤ ∫⁻ x, ENNReal.ofReal (rhoPow p M.mu M.L γ) ^ n * g x ∂ν := by
          apply lintegral_mono
          intro x
          exact M.pairKernel_lintegral_pow_le_point hp1 hγ0 hγlt n x
    _ = ENNReal.ofReal (rhoPow p M.mu M.L γ) ^ n *
          ∫⁻ z, g z ∂ν := by
          rw [lintegral_const_mul']
          exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

end SGDModel

end Theorem1

lemma memLp_of_lintegral_rpow_ne_top {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {μ : Measure α} {f : α → F} {p : ℝ} (hp0 : 0 < p)
    (hf : AEStronglyMeasurable f μ)
    (hfin : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂μ ≠ ⊤) :
    MemLp f (ENNReal.ofReal p) μ := by
  have hnorm : AEStronglyMeasurable (fun x : α => ‖f x‖) μ := hf.norm
  have hpow : AEStronglyMeasurable (fun x : α => ‖f x‖ ^ p) μ :=
    (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable hnorm
  have hnonneg : 0 ≤ᵐ[μ] (fun x : α => ‖f x‖ ^ p) :=
    Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg (f x)) p
  have hInt : Integrable (fun x : α => ‖f x‖ ^ p) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hpow hnonneg).mp hfin
  have hInt' : Integrable (fun x : α => ‖f x‖ ^ (ENNReal.ofReal p).toReal) μ := by
    simpa [ENNReal.toReal_ofReal hp0.le] using hInt
  have hpz : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  exact (integrable_norm_rpow_iff (f := f) (p := ENNReal.ofReal p) hf hpz
    ENNReal.ofReal_ne_top).mp hInt'

lemma lpNorm_neg {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    (μ : Measure Ω) (f : Ω → F) (p : ℝ) :
    lpNorm μ (fun ω => -f ω) p = lpNorm μ f p := by
  simp [lpNorm]

lemma lpNorm_prod_snd_eq {Θ Ω F : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    [NormedAddCommGroup F]
    {ρ : Measure Θ} [IsProbabilityMeasure ρ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → F} {p : ℝ} (hp0 : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    lpNorm (ρ.prod μ) (fun z : Θ × Ω => f z.2) p = lpNorm μ f p := by
  have hfprod : MemLp (fun z : Θ × Ω => f z.2) (ENNReal.ofReal p) (ρ.prod μ) :=
    hf.comp_snd ρ
  have hintprod : Integrable (fun z : Θ × Ω => ‖f z.2‖ ^ p) (ρ.prod μ) := by
    have h := hfprod.integrable_norm_rpow' (μ := ρ.prod μ) (p := ENNReal.ofReal p)
    simpa [ENNReal.toReal_ofReal hp0.le] using h
  have hpow : (lpNorm (ρ.prod μ) (fun z : Θ × Ω => f z.2) p) ^ p
      = (lpNorm μ f p) ^ p := by
    rw [lpNorm_rpow (μ := ρ.prod μ) (f := fun z : Θ × Ω => f z.2) hp0,
      lpNorm_rpow (μ := μ) (f := f) hp0]
    calc
      ∫ z : Θ × Ω, ‖f z.2‖ ^ p ∂(ρ.prod μ)
          = ∫ θ, ∫ ω, ‖f ω‖ ^ p ∂μ ∂ρ := integral_prod _ hintprod
      _ = ∫ ω, ‖f ω‖ ^ p ∂μ := by
            rw [integral_const, probReal_univ, one_smul]
  apply le_antisymm
  · exact (Real.rpow_le_rpow_iff (lpNorm_nonneg (ρ.prod μ) (fun z : Θ × Ω => f z.2) p)
      (lpNorm_nonneg μ f p) hp0).mp (le_of_eq hpow)
  · exact (Real.rpow_le_rpow_iff (lpNorm_nonneg μ f p)
      (lpNorm_nonneg (ρ.prod μ) (fun z : Θ × Ω => f z.2) p) hp0).mp (le_of_eq hpow.symm)

lemma lpNorm_prod_fst_eq {Θ Ω F : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    [NormedAddCommGroup F]
    {ρ : Measure Θ} [IsProbabilityMeasure ρ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Θ → F} {p : ℝ} (hp0 : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) ρ) :
    lpNorm (ρ.prod μ) (fun z : Θ × Ω => f z.1) p = lpNorm ρ f p := by
  have hfprod : MemLp (fun z : Θ × Ω => f z.1) (ENNReal.ofReal p) (ρ.prod μ) :=
    hf.comp_fst μ
  have hintprod : Integrable (fun z : Θ × Ω => ‖f z.1‖ ^ p) (ρ.prod μ) := by
    have h := hfprod.integrable_norm_rpow' (μ := ρ.prod μ) (p := ENNReal.ofReal p)
    simpa [ENNReal.toReal_ofReal hp0.le] using h
  have hpow : (lpNorm (ρ.prod μ) (fun z : Θ × Ω => f z.1) p) ^ p
      = (lpNorm ρ f p) ^ p := by
    rw [lpNorm_rpow (μ := ρ.prod μ) (f := fun z : Θ × Ω => f z.1) hp0,
      lpNorm_rpow (μ := ρ) (f := f) hp0]
    calc
      ∫ z : Θ × Ω, ‖f z.1‖ ^ p ∂(ρ.prod μ)
          = ∫ θ, ∫ ω, ‖f θ‖ ^ p ∂μ ∂ρ := integral_prod _ hintprod
      _ = ∫ θ, ‖f θ‖ ^ p ∂ρ := by
            simp [integral_const, probReal_univ]
  apply le_antisymm
  · exact (Real.rpow_le_rpow_iff (lpNorm_nonneg (ρ.prod μ) (fun z : Θ × Ω => f z.1) p)
      (lpNorm_nonneg ρ f p) hp0).mp (le_of_eq hpow)
  · exact (Real.rpow_le_rpow_iff (lpNorm_nonneg ρ f p)
      (lpNorm_nonneg (ρ.prod μ) (fun z : Θ × Ω => f z.1) p) hp0).mp (le_of_eq hpow.symm)

lemma memLp_prod_of_slice_lpNorm_bound
    {Θ Ω F : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {ρ : Measure Θ} [IsProbabilityMeasure ρ]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Θ → Ω → F} {c : Θ → ℝ} {p : ℝ} (hp0 : 0 < p)
    (hf : Measurable (fun z : Θ × Ω => f z.1 z.2))
    (hc_mem : MemLp c (ENNReal.ofReal p) ρ)
    (hc_nonneg : ∀ θ, 0 ≤ c θ)
    (hslice : ∀ θ, MemLp (f θ) (ENNReal.ofReal p) μ)
    (hbound : ∀ θ, lpNorm μ (f θ) p ≤ c θ) :
    MemLp (fun z : Θ × Ω => f z.1 z.2) (ENNReal.ofReal p) (ρ.prod μ) ∧
      lpNorm (ρ.prod μ) (fun z : Θ × Ω => f z.1 z.2) p ≤ lpNorm ρ c p := by
  have hslice_int : ∀ θ, Integrable (fun ω => ‖f θ ω‖ ^ p) μ := by
    intro θ
    have h := (hslice θ).integrable_norm_rpow' (μ := μ) (p := ENNReal.ofReal p)
    simpa [ENNReal.toReal_ofReal hp0.le] using h
  have hslice_pow_le : ∀ θ, ∫ ω, ‖f θ ω‖ ^ p ∂μ ≤ c θ ^ p := by
    intro θ
    calc
      ∫ ω, ‖f θ ω‖ ^ p ∂μ = (lpNorm μ (f θ) p) ^ p :=
        (lpNorm_rpow (μ := μ) (f := f θ) hp0).symm
      _ ≤ c θ ^ p := Real.rpow_le_rpow (lpNorm_nonneg μ (f θ) p) (hbound θ) hp0.le
  have hc_int : Integrable (fun θ => c θ ^ p) ρ := by
    have h := hc_mem.integrable_norm_rpow' (μ := ρ) (p := ENNReal.ofReal p)
    convert h using 1
    ext θ
    rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (hc_nonneg θ)]
  have hH_meas : Measurable (fun z : Θ × Ω => ‖f z.1 z.2‖ ^ p) :=
    (hf.norm).pow_const p
  have hH_lin : ∫⁻ z, ENNReal.ofReal (‖f z.1 z.2‖ ^ p) ∂(ρ.prod μ)
      ≤ ENNReal.ofReal ((lpNorm ρ c p) ^ p) := by
    calc
      ∫⁻ z, ENNReal.ofReal (‖f z.1 z.2‖ ^ p) ∂(ρ.prod μ)
          = ∫⁻ θ, ∫⁻ ω, ENNReal.ofReal (‖f θ ω‖ ^ p) ∂μ ∂ρ := by
            rw [lintegral_prod]
            exact (ENNReal.measurable_ofReal.comp hH_meas).aemeasurable
      _ = ∫⁻ θ, ENNReal.ofReal (∫ ω, ‖f θ ω‖ ^ p ∂μ) ∂ρ := by
            apply lintegral_congr
            intro θ
            exact (ofReal_integral_eq_lintegral_ofReal (hslice_int θ)
              (Eventually.of_forall fun ω => Real.rpow_nonneg (norm_nonneg (f θ ω)) p)).symm
      _ ≤ ∫⁻ θ, ENNReal.ofReal (c θ ^ p) ∂ρ := by
            apply lintegral_mono
            intro θ
            exact ENNReal.ofReal_le_ofReal (hslice_pow_le θ)
      _ = ENNReal.ofReal (∫ θ, c θ ^ p ∂ρ) := by
            exact (ofReal_integral_eq_lintegral_ofReal hc_int
              (Eventually.of_forall fun θ => Real.rpow_nonneg (hc_nonneg θ) p)).symm
      _ = ENNReal.ofReal ((lpNorm ρ c p) ^ p) := by
            rw [lpNorm_rpow (μ := ρ) (f := c) hp0]
            congr 1
            apply integral_congr_ae
            exact Eventually.of_forall fun θ => by
              change c θ ^ p = ‖c θ‖ ^ p
              rw [Real.norm_of_nonneg (hc_nonneg θ)]
  have hH_fin : ∫⁻ z, ENNReal.ofReal (‖f z.1 z.2‖ ^ p) ∂(ρ.prod μ) ≠ ⊤ :=
    (lt_of_le_of_lt hH_lin ENNReal.ofReal_lt_top).ne
  have hH_int : Integrable (fun z : Θ × Ω => ‖f z.1 z.2‖ ^ p) (ρ.prod μ) :=
    (lintegral_ofReal_ne_top_iff_integrable hH_meas.aestronglyMeasurable
      (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg (f z.1 z.2)) p)).mp hH_fin
  have hprod_mem : MemLp (fun z : Θ × Ω => f z.1 z.2) (ENNReal.ofReal p) (ρ.prod μ) := by
    have hf_ae : AEStronglyMeasurable (fun z : Θ × Ω => f z.1 z.2) (ρ.prod μ) :=
      hf.aestronglyMeasurable
    have hpz : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
    have hH_int' : Integrable
        (fun z : Θ × Ω => ‖f z.1 z.2‖ ^ (ENNReal.ofReal p).toReal) (ρ.prod μ) := by
      simpa [ENNReal.toReal_ofReal hp0.le] using hH_int
    exact (integrable_norm_rpow_iff (f := fun z : Θ × Ω => f z.1 z.2)
      (p := ENNReal.ofReal p) hf_ae hpz ENNReal.ofReal_ne_top).mp hH_int'
  have hreal_le : ∫ z : Θ × Ω, ‖f z.1 z.2‖ ^ p ∂(ρ.prod μ) ≤ (lpNorm ρ c p) ^ p := by
    calc
      ∫ z : Θ × Ω, ‖f z.1 z.2‖ ^ p ∂(ρ.prod μ)
          = ∫ θ, ∫ ω, ‖f θ ω‖ ^ p ∂μ ∂ρ := integral_prod _ hH_int
      _ ≤ ∫ θ, c θ ^ p ∂ρ := by
            apply integral_mono hH_int.integral_prod_left hc_int
            intro θ
            exact hslice_pow_le θ
      _ = (lpNorm ρ c p) ^ p := by
            rw [lpNorm_rpow (μ := ρ) (f := c) hp0]
            apply integral_congr_ae
            exact Eventually.of_forall fun θ => by
              change c θ ^ p = ‖c θ‖ ^ p
              rw [Real.norm_of_nonneg (hc_nonneg θ)]
  have hpow_le : (lpNorm (ρ.prod μ) (fun z : Θ × Ω => f z.1 z.2) p) ^ p
      ≤ (lpNorm ρ c p) ^ p := by
    calc
      (lpNorm (ρ.prod μ) (fun z : Θ × Ω => f z.1 z.2) p) ^ p
          = ∫ z : Θ × Ω, ‖f z.1 z.2‖ ^ p ∂(ρ.prod μ) :=
            lpNorm_rpow (μ := ρ.prod μ) (f := fun z : Θ × Ω => f z.1 z.2) hp0
      _ ≤ (lpNorm ρ c p) ^ p := hreal_le
  refine ⟨hprod_mem, ?_⟩
  exact (Real.rpow_le_rpow_iff (lpNorm_nonneg (ρ.prod μ) (fun z : Θ × Ω => f z.1 z.2) p)
    (lpNorm_nonneg ρ c p) hp0).mp hpow_le

namespace SGDModel

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] {p : ℝ}

lemma measurable_m (M : SGDModel E Ω p) : Measurable M.m := by
  have hsm : StronglyMeasurable (fun θ : E => ∫ ω, M.grad θ ω ∂M.μ) :=
    M.meas_grad.stronglyMeasurable.integral_prod_right
  have hEq : (fun θ : E => ∫ ω, M.grad θ ω ∂M.μ) = M.m := by
    funext θ
    exact (M.hm θ).symm
  simpa [hEq] using hsm.measurable

lemma memLp_m (M : SGDModel E Ω p) (hp1 : 1 < p) (ρ : ProbabilityMeasure E)
    (hρ : MemLp (fun θ : E => θ) (ENNReal.ofReal p) ρ.toMeasure) :
    MemLp (fun θ : E => M.m θ) (ENNReal.ofReal p) ρ.toMeasure := by
  have hshift : MemLp (fun θ : E => θ - M.thetaStar) (ENNReal.ofReal p) ρ.toMeasure :=
    hρ.sub (memLp_const M.thetaStar)
  have hrhs : MemLp (fun θ : E => M.L * ‖θ - M.thetaStar‖) (ENNReal.ofReal p) ρ.toMeasure :=
    (hshift.norm).const_mul M.L
  refine MemLp.of_le_mul (f := fun θ : E => M.m θ) (g := fun θ : E => M.L * ‖θ - M.thetaStar‖)
    (c := 1) hrhs (M.measurable_m.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun θ => ?_
  have h := M.m_lipschitz hp1 θ M.thetaStar
  rw [M.m_thetaStar_eq_zero, sub_zero] at h
  simpa [abs_of_pos M.hL] using h

end SGDModel

lemma lpNorm_norm_eq {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    (μ : Measure Ω) (f : Ω → F) (p : ℝ) :
    lpNorm μ (fun ω => ‖f ω‖) p = lpNorm μ f p := by
  simp [lpNorm]

lemma lpNorm_le_of_pointwise_le {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → F} {p : ℝ} (hp0 : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (h : ∀ ω, ‖f ω‖ ≤ ‖g ω‖) : lpNorm μ f p ≤ lpNorm μ g p := by
  have hfi : Integrable (fun ω => ‖f ω‖ ^ p) μ := by
    have h' := hf.integrable_norm_rpow' (μ := μ) (p := ENNReal.ofReal p)
    simpa [ENNReal.toReal_ofReal hp0.le] using h'
  have hgi : Integrable (fun ω => ‖g ω‖ ^ p) μ := by
    have h' := hg.integrable_norm_rpow' (μ := μ) (p := ENNReal.ofReal p)
    simpa [ENNReal.toReal_ofReal hp0.le] using h'
  have hint : ∫ ω, ‖f ω‖ ^ p ∂μ ≤ ∫ ω, ‖g ω‖ ^ p ∂μ :=
    integral_mono hfi hgi (fun ω => Real.rpow_le_rpow (norm_nonneg _) (h ω) hp0.le)
  have hpow : (lpNorm μ f p) ^ p ≤ (lpNorm μ g p) ^ p := by
    rw [lpNorm_rpow (μ := μ) (f := f) hp0, lpNorm_rpow (μ := μ) (f := g) hp0]
    exact hint
  exact (Real.rpow_le_rpow_iff (lpNorm_nonneg μ f p) (lpNorm_nonneg μ g p) hp0).mp hpow

namespace SGDModel

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] {p : ℝ}

lemma memLp_grad_sub_prod (M : SGDModel E Ω p) (hp0 : 0 < p)
    (ρ : ProbabilityMeasure E)
    (hρ : MemLp (fun θ : E => θ) (ENNReal.ofReal p) ρ.toMeasure) :
    MemLp (fun z : E × Ω => M.grad z.1 z.2 - M.grad M.thetaStar z.2)
      (ENNReal.ofReal p) (ρ.toMeasure.prod M.μ) := by
  have hshift : MemLp (fun θ : E => θ - M.thetaStar) (ENNReal.ofReal p) ρ.toMeasure :=
    hρ.sub (memLp_const M.thetaStar)
  have hc_mem : MemLp (fun θ : E => M.L * ‖θ - M.thetaStar‖)
      (ENNReal.ofReal p) ρ.toMeasure :=
    (hshift.norm).const_mul M.L
  have hgrad_meas : Measurable (fun z : E × Ω => M.grad z.1 z.2) :=
    M.meas_grad.comp (measurable_fst.prodMk (measurable_snd : Measurable (fun z : E × Ω => z.2)))
  have hgrad_star_meas : Measurable (fun z : E × Ω => M.grad M.thetaStar z.2) :=
    M.meas_grad.comp (measurable_const.prodMk
      (measurable_snd : Measurable (fun z : E × Ω => z.2)))
  have hf : Measurable (fun z : E × Ω => M.grad z.1 z.2 - M.grad M.thetaStar z.2) :=
    hgrad_meas.sub hgrad_star_meas
  exact (memLp_prod_of_slice_lpNorm_bound (ρ := ρ.toMeasure) (μ := M.μ)
    (f := fun θ ω => M.grad θ ω - M.grad M.thetaStar ω)
    (c := fun θ => M.L * ‖θ - M.thetaStar‖) hp0 hf hc_mem
    (fun θ => mul_nonneg M.hL.le (norm_nonneg _))
    (fun θ => (M.assumption2_ii θ M.thetaStar).1)
    (fun θ => (M.assumption2_ii θ M.thetaStar).2)).1

lemma lpNorm_grad_sub_prod_le (M : SGDModel E Ω p) (hp0 : 0 < p)
    (ρ : ProbabilityMeasure E)
    (hρ : MemLp (fun θ : E => θ) (ENNReal.ofReal p) ρ.toMeasure) :
    lpNorm (ρ.toMeasure.prod M.μ)
        (fun z : E × Ω => M.grad z.1 z.2 - M.grad M.thetaStar z.2) p
      ≤ M.L * lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar) p := by
  have hshift : MemLp (fun θ : E => θ - M.thetaStar) (ENNReal.ofReal p) ρ.toMeasure :=
    hρ.sub (memLp_const M.thetaStar)
  have hc_mem : MemLp (fun θ : E => M.L * ‖θ - M.thetaStar‖)
      (ENNReal.ofReal p) ρ.toMeasure :=
    (hshift.norm).const_mul M.L
  have hgrad_meas : Measurable (fun z : E × Ω => M.grad z.1 z.2) :=
    M.meas_grad.comp (measurable_fst.prodMk (measurable_snd : Measurable (fun z : E × Ω => z.2)))
  have hgrad_star_meas : Measurable (fun z : E × Ω => M.grad M.thetaStar z.2) :=
    M.meas_grad.comp (measurable_const.prodMk
      (measurable_snd : Measurable (fun z : E × Ω => z.2)))
  have hf : Measurable (fun z : E × Ω => M.grad z.1 z.2 - M.grad M.thetaStar z.2) :=
    hgrad_meas.sub hgrad_star_meas
  have hres := (memLp_prod_of_slice_lpNorm_bound (ρ := ρ.toMeasure) (μ := M.μ)
    (f := fun θ ω => M.grad θ ω - M.grad M.thetaStar ω)
    (c := fun θ => M.L * ‖θ - M.thetaStar‖) hp0 hf hc_mem
    (fun θ => mul_nonneg M.hL.le (norm_nonneg _))
    (fun θ => (M.assumption2_ii θ M.thetaStar).1)
    (fun θ => (M.assumption2_ii θ M.thetaStar).2)).2
  have hc_eq : (fun θ : E => M.L * ‖θ - M.thetaStar‖)
      = fun θ : E => M.L • ‖θ - M.thetaStar‖ := by
    funext θ
    simp [smul_eq_mul]
  calc
    lpNorm (ρ.toMeasure.prod M.μ)
        (fun z : E × Ω => M.grad z.1 z.2 - M.grad M.thetaStar z.2) p
        ≤ lpNorm ρ.toMeasure (fun θ : E => M.L * ‖θ - M.thetaStar‖) p := hres
    _ = lpNorm ρ.toMeasure (fun θ : E => M.L • ‖θ - M.thetaStar‖) p := by rw [hc_eq]
    _ = |M.L| * lpNorm ρ.toMeasure (fun θ : E => ‖θ - M.thetaStar‖) p :=
          lpNorm_const_mul M.L (fun θ : E => ‖θ - M.thetaStar‖) hp0
    _ = M.L * lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar) p := by
          rw [abs_of_pos M.hL, lpNorm_norm_eq]

lemma lpNorm_m_sub_le (M : SGDModel E Ω p) (hp1 : 1 < p)
    (ρ : ProbabilityMeasure E)
    (hρ : MemLp (fun θ : E => θ) (ENNReal.ofReal p) ρ.toMeasure) :
    lpNorm ρ.toMeasure (fun θ : E => M.m θ - M.m M.thetaStar) p
      ≤ M.L * lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar) p := by
  have hp0 : 0 < p := by linarith
  have hshift : MemLp (fun θ : E => θ - M.thetaStar) (ENNReal.ofReal p) ρ.toMeasure :=
    hρ.sub (memLp_const M.thetaStar)
  have hf : MemLp (fun θ : E => M.m θ - M.m M.thetaStar)
      (ENNReal.ofReal p) ρ.toMeasure :=
    (M.memLp_m hp1 ρ hρ).sub (memLp_const (M.m M.thetaStar))
  have hg : MemLp (fun θ : E => M.L • (θ - M.thetaStar))
      (ENNReal.ofReal p) ρ.toMeasure :=
    hshift.const_smul M.L
  have hpoint : ∀ θ : E, ‖M.m θ - M.m M.thetaStar‖ ≤ ‖M.L • (θ - M.thetaStar)‖ := by
    intro θ
    have h := M.m_lipschitz hp1 θ M.thetaStar
    rw [norm_smul, Real.norm_of_nonneg M.hL.le]
    exact h
  have hle := lpNorm_le_of_pointwise_le hp0 hf hg hpoint
  have hg_eq : lpNorm ρ.toMeasure (fun θ : E => M.L • (θ - M.thetaStar)) p
      = M.L * lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar) p := by
    rw [lpNorm_const_mul M.L (fun θ : E => θ - M.thetaStar) hp0, abs_of_pos M.hL]
  rwa [hg_eq] at hle

lemma memLp_grad_centered_prod (M : SGDModel E Ω p) (hp1 : 1 < p)
    (ρ : ProbabilityMeasure E)
    (hρ : MemLp (fun θ : E => θ) (ENNReal.ofReal p) ρ.toMeasure) :
    MemLp (fun z : E × Ω => M.grad z.1 z.2 - M.m z.1)
      (ENNReal.ofReal p) (ρ.toMeasure.prod M.μ) := by
  have hp0 : 0 < p := by linarith
  have hshift : MemLp (fun θ : E => θ - M.thetaStar) (ENNReal.ofReal p) ρ.toMeasure :=
    hρ.sub (memLp_const M.thetaStar)
  let B : ℝ := lpNorm M.μ (fun ω : Ω => M.grad M.thetaStar ω) p
  have hc_mem : MemLp (fun θ : E => 2 * M.L * ‖θ - M.thetaStar‖ + B)
      (ENNReal.ofReal p) ρ.toMeasure :=
    (((hshift.norm).const_mul (2 * M.L)).add (memLp_const B))
  have hgrad_meas : Measurable (fun z : E × Ω => M.grad z.1 z.2) :=
    M.meas_grad.comp (measurable_fst.prodMk (measurable_snd : Measurable (fun z : E × Ω => z.2)))
  have hm_meas : Measurable (fun z : E × Ω => M.m z.1) :=
    M.measurable_m.comp measurable_fst
  have hf : Measurable (fun z : E × Ω => M.grad z.1 z.2 - M.m z.1) :=
    hgrad_meas.sub hm_meas
  have hslice : ∀ θ : E, MemLp (fun ω => M.grad θ ω - M.m θ)
      (ENNReal.ofReal p) M.μ := by
    intro θ
    exact (M.grad_memLp θ).sub (memLp_const (M.m θ))
  have hbound : ∀ θ : E, lpNorm M.μ (fun ω => M.grad θ ω - M.m θ) p
      ≤ 2 * M.L * ‖θ - M.thetaStar‖ + B := by
    intro θ
    have hgem1 : MemLp (fun ω => M.grad θ ω - M.grad M.thetaStar ω)
        (ENNReal.ofReal p) M.μ := (M.assumption2_ii θ M.thetaStar).1
    have hconst : MemLp (fun _ : Ω => M.m M.thetaStar - M.m θ)
        (ENNReal.ofReal p) M.μ := memLp_const _
    have hstar : MemLp (fun ω : Ω => M.grad M.thetaStar ω)
        (ENNReal.ofReal p) M.μ := M.assumption2_i
    have hXY : MemLp (fun ω : Ω => (M.grad θ ω - M.grad M.thetaStar ω)
        + (M.m M.thetaStar - M.m θ)) (ENNReal.ofReal p) M.μ := hgem1.add hconst
    have htri1 := lpNorm_add_le (μ := M.μ) hp1.le hgem1 hconst
    have htri2 := lpNorm_add_le (μ := M.μ) hp1.le hXY hstar
    have hfun : (fun ω : Ω => ((M.grad θ ω - M.grad M.thetaStar ω)
          + (M.m M.thetaStar - M.m θ)) + M.grad M.thetaStar ω)
        = fun ω => M.grad θ ω - M.m θ := by
      funext ω
      have hm0 : M.m M.thetaStar = 0 := M.m_thetaStar_eq_zero
      rw [hm0]
      abel
    rw [hfun] at htri2
    have hconst_lp : lpNorm M.μ (fun _ : Ω => M.m M.thetaStar - M.m θ) p
        = ‖M.m M.thetaStar - M.m θ‖ := lpNorm_const _ hp0
    rw [hconst_lp] at htri1
    have hmlip : ‖M.m M.thetaStar - M.m θ‖ ≤ M.L * ‖θ - M.thetaStar‖ := by
      have h := M.m_lipschitz hp1 M.thetaStar θ
      simpa [norm_sub_rev] using h
    have hgrad_lip : lpNorm M.μ (fun ω => M.grad θ ω - M.grad M.thetaStar ω) p
        ≤ M.L * ‖θ - M.thetaStar‖ := (M.assumption2_ii θ M.thetaStar).2
    have hXYle : lpNorm M.μ (fun ω => (M.grad θ ω - M.grad M.thetaStar ω)
        + (M.m M.thetaStar - M.m θ)) p ≤ 2 * M.L * ‖θ - M.thetaStar‖ := by
      linarith
    have hZeq : lpNorm M.μ (fun ω : Ω => M.grad M.thetaStar ω) p = B := rfl
    rw [hZeq] at htri2
    linarith
  exact (memLp_prod_of_slice_lpNorm_bound (ρ := ρ.toMeasure) (μ := M.μ)
    (f := fun θ ω => M.grad θ ω - M.m θ)
    (c := fun θ => 2 * M.L * ‖θ - M.thetaStar‖ + B) hp0 hf hc_mem
    (fun θ => add_nonneg (mul_nonneg (by linarith [M.hL]) (norm_nonneg _))
      (lpNorm_nonneg _ _ _))
    hslice hbound).1

lemma lpNorm_grad_centered_prod_bound (M : SGDModel E Ω p) (hp2 : 2 ≤ p)
    (ρ : ProbabilityMeasure E)
    (hρ : MemLp (fun θ : E => θ) (ENNReal.ofReal p) ρ.toMeasure) :
    (lpNorm (ρ.toMeasure.prod M.μ) (fun z : E × Ω => M.grad z.1 z.2 - M.m z.1) p) ^ 2
      ≤ 6 * M.L ^ 2 * (lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar) p) ^ 2
        + 3 * (lpNorm M.μ (fun ω : Ω => M.grad M.thetaStar ω) p) ^ 2 := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp1le : 1 ≤ p := by linarith
  let A : ℝ := lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar) p
  let B : ℝ := lpNorm M.μ (fun ω : Ω => M.grad M.thetaStar ω) p
  let X : E × Ω → E := fun z => M.grad z.1 z.2 - M.grad M.thetaStar z.2
  let Y : E × Ω → E := fun z => M.m z.1 - M.m M.thetaStar
  let Z : E × Ω → E := fun z => M.grad M.thetaStar z.2
  have hX : MemLp X (ENNReal.ofReal p) (ρ.toMeasure.prod M.μ) :=
    memLp_grad_sub_prod M hp0 ρ hρ
  have hYρ : MemLp (fun θ : E => M.m θ - M.m M.thetaStar)
      (ENNReal.ofReal p) ρ.toMeasure :=
    (M.memLp_m hp1 ρ hρ).sub (memLp_const (M.m M.thetaStar))
  have hY : MemLp Y (ENNReal.ofReal p) (ρ.toMeasure.prod M.μ) := by
    simpa [Y] using hYρ.comp_fst M.μ
  have hZ : MemLp Z (ENNReal.ofReal p) (ρ.toMeasure.prod M.μ) := by
    simpa [Z] using M.assumption2_i.comp_snd ρ.toMeasure
  have hdecomp : (fun z : E × Ω => M.grad z.1 z.2 - M.m z.1)
      = fun z => X z + (-Y) z + Z z := by
    funext z
    simp only [X, Y, Z, Pi.neg_apply]
    rw [M.m_thetaStar_eq_zero]
    abel
  have hXY : MemLp (fun z : E × Ω => X z + (-Y) z)
      (ENNReal.ofReal p) (ρ.toMeasure.prod M.μ) := by
    simpa using hX.add hY.neg
  have hsum1 := lpNorm_add_le (μ := ρ.toMeasure.prod M.μ) hp1le hXY hZ
  have hsum2 := lpNorm_add_le (μ := ρ.toMeasure.prod M.μ) hp1le hX hY.neg
  have hneg_eq : lpNorm (ρ.toMeasure.prod M.μ) (fun z : E × Ω => (-Y) z) p
      = lpNorm (ρ.toMeasure.prod M.μ) Y p := by
    simpa [Pi.neg_apply] using lpNorm_neg (ρ.toMeasure.prod M.μ) Y p
  have hXle : lpNorm (ρ.toMeasure.prod M.μ) X p ≤ M.L * A :=
    lpNorm_grad_sub_prod_le M hp0 ρ hρ
  have hYρle : lpNorm ρ.toMeasure (fun θ : E => M.m θ - M.m M.thetaStar) p
      ≤ M.L * A := lpNorm_m_sub_le M hp1 ρ hρ
  have hYle : lpNorm (ρ.toMeasure.prod M.μ) Y p ≤ M.L * A := by
    have hYeq : lpNorm (ρ.toMeasure.prod M.μ) Y p
        = lpNorm ρ.toMeasure (fun θ : E => M.m θ - M.m M.thetaStar) p := by
      simpa [Y] using lpNorm_prod_fst_eq (ρ := ρ.toMeasure) (μ := M.μ)
        (f := fun θ : E => M.m θ - M.m M.thetaStar) hp0 hYρ
    rwa [hYeq]
  have hZeq : lpNorm (ρ.toMeasure.prod M.μ) Z p = B := by
    simpa [Z, B] using lpNorm_prod_snd_eq (ρ := ρ.toMeasure) (μ := M.μ)
      (f := fun ω : Ω => M.grad M.thetaStar ω) hp0 M.assumption2_i
  have hle : lpNorm (ρ.toMeasure.prod M.μ)
      (fun z : E × Ω => M.grad z.1 z.2 - M.m z.1) p ≤ 2 * M.L * A + B := by
    rw [hdecomp]
    calc
      lpNorm (ρ.toMeasure.prod M.μ) (fun z : E × Ω => X z + (-Y) z + Z z) p
          ≤ lpNorm (ρ.toMeasure.prod M.μ) (fun z : E × Ω => X z + (-Y) z) p
            + lpNorm (ρ.toMeasure.prod M.μ) Z p := hsum1
      _ ≤ (lpNorm (ρ.toMeasure.prod M.μ) X p
            + lpNorm (ρ.toMeasure.prod M.μ) (fun z : E × Ω => (-Y) z) p)
            + lpNorm (ρ.toMeasure.prod M.μ) Z p := by linarith [hsum2]
      _ ≤ M.L * A + M.L * A + B := by
            rw [hneg_eq, hZeq]
            linarith [hXle, hYle]
      _ = 2 * M.L * A + B := by ring
  have hA0 : 0 ≤ A := lpNorm_nonneg ρ.toMeasure _ p
  have hB0 : 0 ≤ B := lpNorm_nonneg M.μ _ p
  have hL0 : 0 ≤ M.L := M.hL.le
  have hrhs0 : 0 ≤ 2 * M.L * A + B := by positivity
  have hsq : (lpNorm (ρ.toMeasure.prod M.μ)
      (fun z : E × Ω => M.grad z.1 z.2 - M.m z.1) p) ^ 2 ≤ (2 * M.L * A + B) ^ 2 := by
    nlinarith [hle, lpNorm_nonneg (ρ.toMeasure.prod M.μ)
      (fun z : E × Ω => M.grad z.1 z.2 - M.m z.1) p, hrhs0]
  have hquad : (2 * M.L * A + B) ^ 2 ≤ 6 * M.L ^ 2 * A ^ 2 + 3 * B ^ 2 := by
    nlinarith [sq_nonneg (M.L * A - B)]
  linarith

lemma lpNorm_det_step_le [Nontrivial E] (M : SGDModel E Ω p) (hp2 : 2 ≤ p)
    (γ : ℝ) (hγ0 : 0 < γ) (ρ : ProbabilityMeasure E)
    (hρ : MemLp (fun θ : E => θ) (ENNReal.ofReal p) ρ.toMeasure) :
    (lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar - γ • M.m θ) p) ^ 2
      ≤ (1 - 2 * M.mu * γ + M.L ^ 2 * γ ^ 2) *
          (lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar) p) ^ 2 := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hmuL : M.mu ≤ M.L := M.mu_le_L hp1
  let c : ℝ := 1 - 2 * M.mu * γ + M.L ^ 2 * γ ^ 2
  have hc_nonneg : 0 ≤ c := by
    have hL2 : M.mu ^ 2 ≤ M.L ^ 2 := by nlinarith [M.hmu, M.hL, hmuL]
    have hL2γ : M.mu ^ 2 * γ ^ 2 ≤ M.L ^ 2 * γ ^ 2 :=
      mul_le_mul_of_nonneg_right hL2 (sq_nonneg γ)
    have hsq : 0 ≤ (1 - M.mu * γ) ^ 2 := sq_nonneg _
    dsimp [c]
    nlinarith
  have hshift : MemLp (fun θ : E => θ - M.thetaStar) (ENNReal.ofReal p) ρ.toMeasure :=
    hρ.sub (memLp_const M.thetaStar)
  have hf : MemLp (fun θ : E => θ - M.thetaStar - γ • M.m θ)
      (ENNReal.ofReal p) ρ.toMeasure :=
    hshift.sub ((M.memLp_m hp1 ρ hρ).const_smul γ)
  have hg : MemLp (fun θ : E => Real.sqrt c • (θ - M.thetaStar))
      (ENNReal.ofReal p) ρ.toMeasure :=
    hshift.const_smul (Real.sqrt c)
  have hpoint : ∀ θ : E, ‖θ - M.thetaStar - γ • M.m θ‖
      ≤ ‖Real.sqrt c • (θ - M.thetaStar)‖ := by
    intro θ
    have hsq : ‖θ - M.thetaStar - γ • M.m θ‖ ^ 2
        ≤ c * ‖θ - M.thetaStar‖ ^ 2 := by
      set x : E := θ - M.thetaStar
      have hconv := M.assumption1 θ M.thetaStar
      rw [M.m_thetaStar_eq_zero, sub_zero] at hconv
      have hconv_x : M.mu * ‖x‖ ^ 2 ≤ inner ℝ x (M.m θ) := by
        rw [real_inner_comm]
        simpa [x] using hconv
      have hlip := M.m_lipschitz hp1 θ M.thetaStar
      rw [M.m_thetaStar_eq_zero, sub_zero] at hlip
      have hlip_x : ‖M.m θ‖ ≤ M.L * ‖x‖ := by simpa [x] using hlip
      have hnorm : ‖θ - M.thetaStar - γ • M.m θ‖ = ‖x - γ • M.m θ‖ := by rfl
      rw [hnorm, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hγ0.le]
      have h1 : 2 * (γ * inner ℝ x (M.m θ)) ≥ 2 * M.mu * γ * ‖x‖ ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hconv_x (by positivity : 0 ≤ 2 * γ)
        nlinarith
      have hml : (γ * ‖M.m θ‖) ^ 2 ≤ M.L ^ 2 * γ ^ 2 * ‖x‖ ^ 2 := by
        have hle' : γ * ‖M.m θ‖ ≤ γ * (M.L * ‖x‖) :=
          mul_le_mul_of_nonneg_left hlip_x hγ0.le
        have hn0 : 0 ≤ γ * ‖M.m θ‖ := mul_nonneg hγ0.le (norm_nonneg _)
        have hsq' : (γ * ‖M.m θ‖) ^ 2 ≤ (γ * (M.L * ‖x‖)) ^ 2 := by nlinarith
        have heq : (γ * (M.L * ‖x‖)) ^ 2 = M.L ^ 2 * γ ^ 2 * ‖x‖ ^ 2 := by ring
        rwa [heq] at hsq'
      dsimp [c]
      nlinarith
    have hn0 : 0 ≤ ‖θ - M.thetaStar - γ • M.m θ‖ := norm_nonneg _
    have hsqrt : ‖θ - M.thetaStar - γ • M.m θ‖
        ≤ Real.sqrt (c * ‖θ - M.thetaStar‖ ^ 2) := by
      rw [← Real.sqrt_sq hn0]
      exact Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul hc_nonneg, Real.sqrt_sq (norm_nonneg _)] at hsqrt
    calc
      ‖θ - M.thetaStar - γ • M.m θ‖ ≤ Real.sqrt c * ‖θ - M.thetaStar‖ := hsqrt
      _ = ‖Real.sqrt c • (θ - M.thetaStar)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg c)]
  have hle := lpNorm_le_of_pointwise_le hp0 hf hg hpoint
  have hg_eq : lpNorm ρ.toMeasure (fun θ : E => Real.sqrt c • (θ - M.thetaStar)) p
      = Real.sqrt c * lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar) p := by
    rw [lpNorm_const_mul (Real.sqrt c) (fun θ : E => θ - M.thetaStar) hp0,
      abs_of_nonneg (Real.sqrt_nonneg c)]
  rw [hg_eq] at hle
  have hnonneg_f : 0 ≤ lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar - γ • M.m θ) p :=
    lpNorm_nonneg ρ.toMeasure _ p
  have hnonneg_rhs : 0 ≤ Real.sqrt c * lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar) p :=
    mul_nonneg (Real.sqrt_nonneg c) (lpNorm_nonneg ρ.toMeasure _ p)
  have hsq_le : (lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar - γ • M.m θ) p) ^ 2
      ≤ (Real.sqrt c * lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar) p) ^ 2 := by
    simpa [sq] using mul_le_mul hle hle hnonneg_f hnonneg_rhs
  calc
    (lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar - γ • M.m θ) p) ^ 2
        ≤ (Real.sqrt c * lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar) p) ^ 2 := hsq_le
    _ = c * (lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar) p) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hc_nonneg]
    _ = (1 - 2 * M.mu * γ + M.L ^ 2 * γ ^ 2) *
          (lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar) p) ^ 2 := by rfl

lemma stationary_step_second_moment_bound [Nontrivial E] (M : SGDModel E Ω p) (hp2 : 2 ≤ p)
    (γ : ℝ) (hγ0 : 0 < γ) (ρ : ProbabilityMeasure E)
    (hρ : MemLp (fun θ : E => θ) (ENNReal.ofReal p) ρ.toMeasure) :
    (lpNorm (ρ.toMeasure.prod M.μ) (fun z : E × Ω => M.step γ z.1 z.2 - M.thetaStar) p) ^ 2
      ≤ (1 - 2 * M.mu * γ + (6 * p - 5) * M.L ^ 2 * γ ^ 2) *
          (lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar) p) ^ 2
        + 3 * (p - 1) * γ ^ 2 *
          (lpNorm M.μ (fun ω : Ω => M.grad M.thetaStar ω) p) ^ 2 := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  let X : E → E := fun θ => θ - M.thetaStar - γ • M.m θ
  let Y : E × Ω → E := fun z => (-γ) • (M.grad z.1 z.2 - M.m z.1)
  have hXρ : MemLp X (ENNReal.ofReal p) ρ.toMeasure := by
    exact ((hρ.sub (memLp_const M.thetaStar)).sub ((M.memLp_m hp1 ρ hρ).const_smul γ))
  have hXprod : MemLp (fun z : E × Ω => X z.1) (ENNReal.ofReal p)
      (ρ.toMeasure.prod M.μ) := hXρ.comp_fst M.μ
  have hgrad_centered_mem := memLp_grad_centered_prod M hp1 ρ hρ
  have hY : MemLp Y (ENNReal.ofReal p) (ρ.toMeasure.prod M.μ) := by
    simpa [Y] using hgrad_centered_mem.const_smul (-γ)
  have hYmean : ∀ θ : E, ∫ ω, Y (θ, ω) ∂M.μ = 0 := by
    intro θ
    have hg_int : Integrable (fun ω : Ω => M.grad θ ω) M.μ := M.integrable_grad hp1 θ
    have hm_int : Integrable (fun _ : Ω => M.m θ) M.μ := integrable_const _
    have hsub_int : Integrable (fun ω : Ω => M.grad θ ω - M.m θ) M.μ :=
      hg_int.sub hm_int
    have hzero : ∫ ω : Ω, (M.grad θ ω - M.m θ) ∂M.μ = 0 := by
      rw [integral_sub hg_int hm_int, M.hm θ, integral_const, probReal_univ, one_smul]
      simp
    calc
      ∫ ω : Ω, Y (θ, ω) ∂M.μ
          = ∫ ω : Ω, (-γ) • (M.grad θ ω - M.m θ) ∂M.μ := by rfl
      _ = (-γ) • ∫ ω : Ω, (M.grad θ ω - M.m θ) ∂M.μ := integral_smul _ _
      _ = 0 := by rw [hzero, smul_zero]
  have hRio := rio_2009_martingale_difference (ρ := ρ.toMeasure) (μ := M.μ) (p := p) hp2
    X Y hXρ hY hYmean
  have hStepEq : (fun z : E × Ω => X z.1 + Y z)
      = fun z : E × Ω => M.step γ z.1 z.2 - M.thetaStar := by
    funext z
    change (z.1 - M.thetaStar - γ • M.m z.1)
        + (-γ) • (M.grad z.1 z.2 - M.m z.1)
      = M.step γ z.1 z.2 - M.thetaStar
    have hstep : M.step γ z.1 z.2 = z.1 - γ • M.grad z.1 z.2 := rfl
    rw [hstep]
    simp only [smul_sub, neg_smul]
    abel
  rw [hStepEq] at hRio
  let A : ℝ := lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar) p
  let B : ℝ := lpNorm M.μ (fun ω : Ω => M.grad M.thetaStar ω) p
  have hXterm : lpNorm (ρ.toMeasure.prod M.μ) (fun z : E × Ω => X z.1) p
      = lpNorm ρ.toMeasure X p :=
    lpNorm_prod_fst_eq (ρ := ρ.toMeasure) (μ := M.μ) (f := X) hp0 hXρ
  have hXbound : (lpNorm (ρ.toMeasure.prod M.μ) (fun z : E × Ω => X z.1) p) ^ 2
      ≤ (1 - 2 * M.mu * γ + M.L ^ 2 * γ ^ 2) * A ^ 2 := by
    rw [hXterm]
    simpa [X, A] using lpNorm_det_step_le M hp2 γ hγ0 ρ hρ
  have hYeq : lpNorm (ρ.toMeasure.prod M.μ) Y p
      = γ * lpNorm (ρ.toMeasure.prod M.μ)
          (fun z : E × Ω => M.grad z.1 z.2 - M.m z.1) p := by
    change lpNorm (ρ.toMeasure.prod M.μ)
      (fun z : E × Ω => (-γ) • (M.grad z.1 z.2 - M.m z.1)) p = _
    rw [lpNorm_const_mul (-γ) (fun z : E × Ω => M.grad z.1 z.2 - M.m z.1) hp0]
    have habs : |(-γ)| = γ := by rw [abs_neg, abs_of_pos hγ0]
    rw [habs]
  have hYbound : (lpNorm (ρ.toMeasure.prod M.μ) Y p) ^ 2
      ≤ γ ^ 2 * (6 * M.L ^ 2 * A ^ 2 + 3 * B ^ 2) := by
    rw [hYeq, mul_pow]
    have hgrad := lpNorm_grad_centered_prod_bound M hp2 ρ hρ
    have hAB : (lpNorm (ρ.toMeasure.prod M.μ)
        (fun z : E × Ω => M.grad z.1 z.2 - M.m z.1) p) ^ 2
        ≤ 6 * M.L ^ 2 * A ^ 2 + 3 * B ^ 2 := by
      simpa [A, B] using hgrad
    have hγ2 : 0 ≤ γ ^ 2 := sq_nonneg γ
    nlinarith [hAB, hγ2]
  have hcoef : 0 ≤ p - 1 := by linarith
  have hYterm : (p - 1) * (lpNorm (ρ.toMeasure.prod M.μ) Y p) ^ 2
      ≤ (p - 1) * (γ ^ 2 * (6 * M.L ^ 2 * A ^ 2 + 3 * B ^ 2)) :=
    mul_le_mul_of_nonneg_left hYbound hcoef
  have hmain : (lpNorm (ρ.toMeasure.prod M.μ)
      (fun z : E × Ω => M.step γ z.1 z.2 - M.thetaStar) p) ^ 2
      ≤ (1 - 2 * M.mu * γ + M.L ^ 2 * γ ^ 2) * A ^ 2
        + (p - 1) * (γ ^ 2 * (6 * M.L ^ 2 * A ^ 2 + 3 * B ^ 2)) := by
    linarith [hRio, hXbound, hYterm]
  calc
    (lpNorm (ρ.toMeasure.prod M.μ)
      (fun z : E × Ω => M.step γ z.1 z.2 - M.thetaStar) p) ^ 2
        ≤ (1 - 2 * M.mu * γ + M.L ^ 2 * γ ^ 2) * A ^ 2
          + (p - 1) * (γ ^ 2 * (6 * M.L ^ 2 * A ^ 2 + 3 * B ^ 2)) := hmain
    _ = (1 - 2 * M.mu * γ + (6 * p - 5) * M.L ^ 2 * γ ^ 2) * A ^ 2
          + 3 * (p - 1) * γ ^ 2 * B ^ 2 := by ring
    _ = (1 - 2 * M.mu * γ + (6 * p - 5) * M.L ^ 2 * γ ^ 2) *
          (lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar) p) ^ 2
        + 3 * (p - 1) * γ ^ 2 *
          (lpNorm M.μ (fun ω : Ω => M.grad M.thetaStar ω) p) ^ 2 := by rfl

lemma lintegral_prod_step_eq_bind (M : SGDModel E Ω p) (γ : ℝ)
    (ρ : Measure E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (M.step γ z.1 z.2) ∂(ρ.prod M.μ)
      = ∫⁻ y, f y ∂(ρ.bind (M.markovKernel γ)) := by
  rw [lintegral_prod]
  · rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
    apply lintegral_congr
    intro θ
    rw [M.markovKernel_apply γ θ]
    exact (lintegral_map hf (M.measurable_step_slice γ θ)).symm
  · exact (hf.comp (M.measurable_step γ)).aemeasurable

lemma memLp_step_thetaStar_prod (M : SGDModel E Ω p) (hp1 : 1 < p) (γ : ℝ)
    (ρ : ProbabilityMeasure E)
    (hρ : MemLp (fun θ : E => θ) (ENNReal.ofReal p) ρ.toMeasure) :
    MemLp (fun z : E × Ω => M.step γ z.1 z.2 - M.thetaStar)
      (ENNReal.ofReal p) (ρ.toMeasure.prod M.μ) := by
  have hp0 : 0 < p := by linarith
  have hshift_fst : MemLp (fun z : E × Ω => z.1 - M.thetaStar)
      (ENNReal.ofReal p) (ρ.toMeasure.prod M.μ) :=
    (hρ.comp_fst M.μ).sub (memLp_const M.thetaStar)
  have hgrad_meas : Measurable (fun z : E × Ω => M.grad z.1 z.2) :=
    M.meas_grad.comp (measurable_fst.prodMk (measurable_snd : Measurable (fun z : E × Ω => z.2)))
  have hc_mem : MemLp (fun θ : E => M.L * ‖θ - M.thetaStar‖
        + lpNorm M.μ (fun ω : Ω => M.grad M.thetaStar ω) p)
      (ENNReal.ofReal p) ρ.toMeasure :=
    (((hρ.sub (memLp_const M.thetaStar)).norm).const_mul M.L).add (memLp_const _)
  have hbound : ∀ θ : E, lpNorm M.μ (fun ω => M.grad θ ω) p
      ≤ M.L * ‖θ - M.thetaStar‖ + lpNorm M.μ (fun ω : Ω => M.grad M.thetaStar ω) p := by
    intro θ
    have htri := lpNorm_add_le (μ := M.μ) hp1.le
      (M.assumption2_ii θ M.thetaStar).1 M.assumption2_i
    have hfun : (fun ω : Ω => (M.grad θ ω - M.grad M.thetaStar ω)
        + M.grad M.thetaStar ω) = fun ω => M.grad θ ω := by
      funext ω
      abel
    rw [hfun] at htri
    calc
      lpNorm M.μ (fun ω => M.grad θ ω) p
          ≤ lpNorm M.μ (fun ω => M.grad θ ω - M.grad M.thetaStar ω) p
            + lpNorm M.μ (fun ω : Ω => M.grad M.thetaStar ω) p := htri
      _ ≤ M.L * ‖θ - M.thetaStar‖ + lpNorm M.μ (fun ω : Ω => M.grad M.thetaStar ω) p := by
            gcongr
            exact (M.assumption2_ii θ M.thetaStar).2
  have hgrad_prod : MemLp (fun z : E × Ω => M.grad z.1 z.2)
      (ENNReal.ofReal p) (ρ.toMeasure.prod M.μ) :=
    (memLp_prod_of_slice_lpNorm_bound (ρ := ρ.toMeasure) (μ := M.μ)
      (f := fun θ ω => M.grad θ ω)
      (c := fun θ => M.L * ‖θ - M.thetaStar‖
        + lpNorm M.μ (fun ω : Ω => M.grad M.thetaStar ω) p) hp0 hgrad_meas hc_mem
      (fun θ => add_nonneg (mul_nonneg M.hL.le (norm_nonneg _))
        (lpNorm_nonneg _ _ _))
      (fun θ => M.grad_memLp θ) hbound).1
  have hstep_eq : (fun z : E × Ω => M.step γ z.1 z.2 - M.thetaStar)
      = fun z => (z.1 - M.thetaStar) - γ • M.grad z.1 z.2 := by
    funext z
    change z.1 - γ • M.grad z.1 z.2 - M.thetaStar
      = z.1 - M.thetaStar - γ • M.grad z.1 z.2
    abel
  rw [hstep_eq]
  exact hshift_fst.sub (hgrad_prod.const_smul γ)

lemma lpNorm_step_sub_thetaStar_prod_eq (M : SGDModel E Ω p) (hp1 : 1 < p) (γ : ℝ)
    (ρ : ProbabilityMeasure E)
    (hρ : MemLp (fun θ : E => θ) (ENNReal.ofReal p) ρ.toMeasure)
    (hinv : Kernel.Invariant (M.markovKernel γ) ρ.toMeasure) :
    lpNorm (ρ.toMeasure.prod M.μ) (fun z : E × Ω => M.step γ z.1 z.2 - M.thetaStar) p
      = lpNorm ρ.toMeasure (fun θ : E => θ - M.thetaStar) p := by
  have hp0 : 0 < p := by linarith
  have hstep_mem := memLp_step_thetaStar_prod M hp1 γ ρ hρ
  have hid_mem : MemLp (fun θ : E => θ - M.thetaStar)
      (ENNReal.ofReal p) ρ.toMeasure :=
    hρ.sub (memLp_const M.thetaStar)
  have hint_step : Integrable (fun z : E × Ω => ‖M.step γ z.1 z.2 - M.thetaStar‖ ^ p)
      (ρ.toMeasure.prod M.μ) := by
    have h := hstep_mem.integrable_norm_rpow'
      (μ := ρ.toMeasure.prod M.μ) (p := ENNReal.ofReal p)
    simpa [ENNReal.toReal_ofReal hp0.le] using h
  have hint_id : Integrable (fun θ : E => ‖θ - M.thetaStar‖ ^ p) ρ.toMeasure := by
    have h := hid_mem.integrable_norm_rpow' (μ := ρ.toMeasure) (p := ENNReal.ofReal p)
    simpa [ENNReal.toReal_ofReal hp0.le] using h
  have hg : Measurable (fun y : E => ENNReal.ofReal (‖y - M.thetaStar‖ ^ p)) := by
    have hcont : Continuous (fun y : E => ‖y - M.thetaStar‖ ^ p) :=
      (Real.continuous_rpow_const hp0.le).comp
        (continuous_norm.comp (continuous_id.sub continuous_const))
    exact ENNReal.measurable_ofReal.comp hcont.measurable
  have hlin := lintegral_prod_step_eq_bind M γ ρ.toMeasure hg
  rw [hinv.def] at hlin
  have hof1 := ofReal_integral_eq_lintegral_ofReal hint_step
    (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) p)
  have hof2 := ofReal_integral_eq_lintegral_ofReal hint_id
    (Eventually.of_forall fun θ => Real.rpow_nonneg (norm_nonneg _) p)
  have hEq : ∫ z : E × Ω, ‖M.step γ z.1 z.2 - M.thetaStar‖ ^ p
        ∂(ρ.toMeasure.prod M.μ)
      = ∫ θ : E, ‖θ - M.thetaStar‖ ^ p ∂ρ.toMeasure := by
    have hzero : ENNReal.ofReal (∫ z : E × Ω, ‖M.step γ z.1 z.2 - M.thetaStar‖ ^ p
          ∂(ρ.toMeasure.prod M.μ))
        = ENNReal.ofReal (∫ θ : E, ‖θ - M.thetaStar‖ ^ p ∂ρ.toMeasure) := by
      calc
        ENNReal.ofReal (∫ z : E × Ω, ‖M.step γ z.1 z.2 - M.thetaStar‖ ^ p
            ∂(ρ.toMeasure.prod M.μ))
            = ∫⁻ z : E × Ω, ENNReal.ofReal (‖M.step γ z.1 z.2 - M.thetaStar‖ ^ p)
                ∂(ρ.toMeasure.prod M.μ) := hof1
        _ = ∫⁻ y : E, ENNReal.ofReal (‖y - M.thetaStar‖ ^ p) ∂ρ.toMeasure := hlin
        _ = ENNReal.ofReal (∫ θ : E, ‖θ - M.thetaStar‖ ^ p ∂ρ.toMeasure) := hof2.symm
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) p)
      (integral_nonneg fun θ => Real.rpow_nonneg (norm_nonneg _) p)).mp hzero
  simp only [lpNorm]
  rw [hEq]

end SGDModel

namespace SGDModel

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] {p : ℝ}

lemma coupledLaw_integral_le [Nontrivial E] (M : SGDModel E Ω p)
    (hp1 : 1 < p) (hγ0 : 0 < γ) (hγlt : γ < gammaP p M.mu M.L)
    (ρ : ProbabilityMeasure E) (θ : E) (k : ℕ)
    (hρθ : MemLp (fun y : E => θ - y) (ENNReal.ofReal p) ρ.toMeasure) :
    ∫ z, ‖z.1 - z.2‖ ^ p ∂(coupledLaw M γ ρ θ k)
      ≤ rhoPow p M.mu M.L γ ^ k * ∫ y, ‖θ - y‖ ^ p ∂ρ.toMeasure := by
  have hp0 : 0 < p := by linarith
  let g : E × E → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z.1 - z.2‖ ^ p)
  have hg : Measurable g := measurable_pair_gap_rpow p hp0
  have hpair_lin := M.pairKernel_pow_lintegral_le hp1 hγ0 hγlt k
    ((Measure.dirac θ).prod ρ.toMeasure)
  have hcoup_eq : coupledLaw M γ ρ θ k =
      ((Measure.dirac θ).prod ρ.toMeasure).bind ((M.pairKernel γ) ^ k) := by
    simp [coupledLaw]
  have hpair : ∫⁻ z, g z ∂(coupledLaw M γ ρ θ k)
      ≤ ENNReal.ofReal (rhoPow p M.mu M.L γ) ^ k *
        ∫⁻ z, g z ∂((Measure.dirac θ).prod ρ.toMeasure) := by
    rw [hcoup_eq]
    exact hpair_lin
  have hdirac : ∫⁻ z, g z ∂((Measure.dirac θ).prod ρ.toMeasure)
      = ∫⁻ y, ENNReal.ofReal (‖θ - y‖ ^ p) ∂ρ.toMeasure := by
    rw [Measure.dirac_prod]
    have hmeas : Measurable (fun y : E => (θ, y)) :=
      measurable_const.prodMk (measurable_id : Measurable (fun y : E => y))
    have hmap := lintegral_map (μ := ρ.toMeasure) hg hmeas
    simpa [g] using hmap
  rw [hdirac] at hpair
  have hintθ : Integrable (fun y : E => ‖θ - y‖ ^ p) ρ.toMeasure := by
    have h := hρθ.integrable_norm_rpow' (μ := ρ.toMeasure) (p := ENNReal.ofReal p)
    simpa [ENNReal.toReal_ofReal hp0.le] using h
  have hofθ := ofReal_integral_eq_lintegral_ofReal hintθ
    (Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) p)
  have h0 : 0 ≤ rhoPow p M.mu M.L γ :=
    rhoPow_nonneg hp1 M.hmu M.hL (M.mu_le_L hp1) hγ0 hγlt
  have hpair3 : ∫⁻ z, g z ∂(coupledLaw M γ ρ θ k)
      ≤ ENNReal.ofReal (rhoPow p M.mu M.L γ ^ k *
          ∫ y, ‖θ - y‖ ^ p ∂ρ.toMeasure) := by
    calc
      ∫⁻ z, g z ∂(coupledLaw M γ ρ θ k)
          ≤ ENNReal.ofReal (rhoPow p M.mu M.L γ) ^ k *
              ∫⁻ y, ENNReal.ofReal (‖θ - y‖ ^ p) ∂ρ.toMeasure := hpair
      _ = ENNReal.ofReal (rhoPow p M.mu M.L γ) ^ k *
              ENNReal.ofReal (∫ y, ‖θ - y‖ ^ p ∂ρ.toMeasure) := by rw [← hofθ]
      _ = ENNReal.ofReal (rhoPow p M.mu M.L γ ^ k) *
              ENNReal.ofReal (∫ y, ‖θ - y‖ ^ p ∂ρ.toMeasure) := by
            rw [← ENNReal.ofReal_pow h0 k]
      _ = ENNReal.ofReal (rhoPow p M.mu M.L γ ^ k *
              ∫ y, ‖θ - y‖ ^ p ∂ρ.toMeasure) := by
            rw [ENNReal.ofReal_mul (pow_nonneg h0 k)]
  have hfin : ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ p) ∂(coupledLaw M γ ρ θ k) < ⊤ :=
    lt_of_le_of_lt hpair3 ENNReal.ofReal_lt_top
  have hcont : Continuous (fun z : E × E => ‖z.1 - z.2‖ ^ p) :=
    (Real.continuous_rpow_const hp0.le).comp
      (continuous_norm.comp (continuous_fst.sub continuous_snd))
  have hintc : Integrable (fun z : E × E => ‖z.1 - z.2‖ ^ p)
      (coupledLaw M γ ρ θ k) :=
    (lintegral_ofReal_ne_top_iff_integrable hcont.measurable.aestronglyMeasurable
      (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) p)).mp hfin.ne
  have hofc := ofReal_integral_eq_lintegral_ofReal hintc
    (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) p)
  have hR0 : 0 ≤ rhoPow p M.mu M.L γ ^ k *
      ∫ y, ‖θ - y‖ ^ p ∂ρ.toMeasure :=
    mul_nonneg (pow_nonneg h0 k)
      (integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) p)
  have hof_le : ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ p ∂(coupledLaw M γ ρ θ k))
      ≤ ENNReal.ofReal (rhoPow p M.mu M.L γ ^ k *
          ∫ y, ‖θ - y‖ ^ p ∂ρ.toMeasure) := by
    rw [hofc]
    exact hpair3
  exact (ENNReal.ofReal_le_ofReal_iff hR0).mp hof_le

lemma lpNorm_coupledLaw_le [Nontrivial E] (M : SGDModel E Ω p)
    (hp1 : 1 < p) (hγ0 : 0 < γ) (hγlt : γ < gammaP p M.mu M.L)
    (ρ : ProbabilityMeasure E)
    (hρ : MemLp (fun y : E => y) (ENNReal.ofReal p) ρ.toMeasure)
    (θ : E) (k : ℕ) :
    lpNorm (coupledLaw M γ ρ θ k) (fun z : E × E => z.1 - z.2) p
      ≤ rho p M.mu M.L γ ^ k * lpNorm ρ.toMeasure (fun y : E => θ - y) p := by
  have hp0 : 0 < p := by linarith
  have hθmem : MemLp (fun y : E => θ - y) (ENNReal.ofReal p) ρ.toMeasure :=
    (memLp_const θ).sub hρ
  have hInt := coupledLaw_integral_le M hp1 hγ0 hγlt ρ θ k hθmem
  have h0 : 0 ≤ rhoPow p M.mu M.L γ :=
    rhoPow_nonneg hp1 M.hmu M.hL (M.mu_le_L hp1) hγ0 hγlt
  have hI0 : 0 ≤ ∫ y, ‖θ - y‖ ^ p ∂ρ.toMeasure :=
    integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) p
  have hbase0 : 0 ≤ ∫ z, ‖z.1 - z.2‖ ^ p ∂(coupledLaw M γ ρ θ k) :=
    integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) p
  have hpow_comm : ((rhoPow p M.mu M.L γ) ^ k) ^ (1 / p)
      = (rho p M.mu M.L γ) ^ k := by
    rw [rho]
    exact (Real.rpow_pow_comm h0 (1 / p) k).symm
  have hle_rpow : (∫ z, ‖z.1 - z.2‖ ^ p ∂(coupledLaw M γ ρ θ k)) ^ (1 / p)
      ≤ (rhoPow p M.mu M.L γ ^ k * ∫ y, ‖θ - y‖ ^ p ∂ρ.toMeasure) ^ (1 / p) :=
    Real.rpow_le_rpow hbase0 hInt (by positivity)
  have hmul : (rhoPow p M.mu M.L γ ^ k * ∫ y, ‖θ - y‖ ^ p ∂ρ.toMeasure) ^ (1 / p)
      = (rhoPow p M.mu M.L γ ^ k) ^ (1 / p)
        * (∫ y, ‖θ - y‖ ^ p ∂ρ.toMeasure) ^ (1 / p) :=
    Real.mul_rpow (pow_nonneg h0 k) hI0
  calc
    lpNorm (coupledLaw M γ ρ θ k) (fun z : E × E => z.1 - z.2) p
        = (∫ z, ‖z.1 - z.2‖ ^ p ∂(coupledLaw M γ ρ θ k)) ^ (1 / p) := rfl
    _ ≤ (rhoPow p M.mu M.L γ ^ k * ∫ y, ‖θ - y‖ ^ p ∂ρ.toMeasure) ^ (1 / p) := hle_rpow
    _ = (rhoPow p M.mu M.L γ ^ k) ^ (1 / p)
          * (∫ y, ‖θ - y‖ ^ p ∂ρ.toMeasure) ^ (1 / p) := hmul
    _ = (rho p M.mu M.L γ) ^ k
          * (∫ y, ‖θ - y‖ ^ p ∂ρ.toMeasure) ^ (1 / p) := by rw [hpow_comm]
    _ = rho p M.mu M.L γ ^ k * lpNorm ρ.toMeasure (fun y : E => θ - y) p := rfl

lemma stationary_O_gamma [Nontrivial E] (M : SGDModel E Ω p) (hp2 : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ < γ₀ → ∀ ρ : ProbabilityMeasure E,
        Kernel.Invariant (M.markovKernel γ) ρ.toMeasure →
        MemLp (fun y : E => y) (ENNReal.ofReal p) ρ.toMeasure →
        (lpNorm ρ.toMeasure (fun y : E => y - M.thetaStar) p) ^ 2 ≤ C * γ := by
  have hp1 : 1 < p := by linarith
  let B : ℝ := (lpNorm M.μ (fun ω : Ω => M.grad M.thetaStar ω) p) ^ 2
  let C0 : ℝ := 3 * (p - 1) * B / M.mu
  let C : ℝ := C0 + 1
  let γ₀ : ℝ := min (gammaP p M.mu M.L) (M.mu / ((6 * p - 5) * M.L ^ 2))
  have hB0 : 0 ≤ B := sq_nonneg _
  have hpm : 0 ≤ p - 1 := by linarith
  have hC0_0 : 0 ≤ C0 := by
    dsimp [C0]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hpm) hB0) M.hmu.le
  have hCpos : 0 < C := by dsimp [C]; linarith
  have hDpos : 0 < (6 * p - 5) * M.L ^ 2 := by
    have hp65 : 0 < 6 * p - 5 := by linarith
    exact mul_pos hp65 (sq_pos_of_pos M.hL)
  have hγ00 : 0 < γ₀ := by
    dsimp [γ₀]
    apply lt_min
    · exact gammaP_pos hp1 M.hmu M.hL
    · exact div_pos M.hmu hDpos
  refine ⟨C, hCpos, γ₀, hγ00, ?_⟩
  intro γ hγ0 hγlt0 ρ hinv hρ
  have hγlt : γ < gammaP p M.mu M.L := lt_of_lt_of_le hγlt0 (min_le_left _ _)
  have hγsmall : γ < M.mu / ((6 * p - 5) * M.L ^ 2) :=
    lt_of_lt_of_le hγlt0 (min_le_right _ _)
  let A : ℝ := (lpNorm ρ.toMeasure (fun y : E => y - M.thetaStar) p) ^ 2
  let r : ℝ := 1 - 2 * M.mu * γ + (6 * p - 5) * M.L ^ 2 * γ ^ 2
  have hDγ : (6 * p - 5) * M.L ^ 2 * γ < M.mu := by
    have h := (lt_div_iff₀ hDpos).mp hγsmall
    nlinarith [h]
  have h1r_eq : 1 - r = γ * (2 * M.mu - (6 * p - 5) * M.L ^ 2 * γ) := by
    dsimp [r]
    ring
  have hinner : M.mu < 2 * M.mu - (6 * p - 5) * M.L ^ 2 * γ := by linarith
  have hmug_lt : M.mu * γ < 1 - r := by
    rw [h1r_eq]
    calc
      M.mu * γ = γ * M.mu := by ring
      _ < γ * (2 * M.mu - (6 * p - 5) * M.L ^ 2 * γ) :=
            mul_lt_mul_of_pos_left hinner hγ0
  have h1r_pos : 0 < 1 - r := lt_trans (mul_pos M.hmu hγ0) hmug_lt
  have hstep := stationary_step_second_moment_bound M hp2 γ hγ0 ρ hρ
  have hlp_eq := lpNorm_step_sub_thetaStar_prod_eq M hp1 γ ρ hρ hinv
  have hAeq : (lpNorm (ρ.toMeasure.prod M.μ)
      (fun z : E × Ω => M.step γ z.1 z.2 - M.thetaStar) p) ^ 2 = A := by
    dsimp [A]
    rw [hlp_eq]
  have hrec : A ≤ r * A + 3 * (p - 1) * γ ^ 2 * B := by
    have h := hstep
    rw [hAeq] at h
    dsimp [B, r] at h ⊢
    exact h
  have hD0 : 0 ≤ 3 * (p - 1) * γ ^ 2 * B := by
    have hγ2 : 0 ≤ γ ^ 2 := sq_nonneg γ
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hpm) hγ2) hB0
  have hAineq : A * (1 - r) ≤ 3 * (p - 1) * γ ^ 2 * B := by
    nlinarith [hrec]
  have hA_le : A ≤ (3 * (p - 1) * γ ^ 2 * B) / (1 - r) :=
    (le_div_iff₀ h1r_pos).mpr hAineq
  have hdiv_le : (3 * (p - 1) * γ ^ 2 * B) / (1 - r)
      ≤ (3 * (p - 1) * γ ^ 2 * B) / (M.mu * γ) :=
    div_le_div_of_nonneg_left hD0 (mul_pos M.hmu hγ0) hmug_lt.le
  have hsimp : (3 * (p - 1) * γ ^ 2 * B) / (M.mu * γ) = C0 * γ := by
    dsimp [C0]
    field_simp [M.hmu.ne', hγ0.ne']
  have hA_C0 : A ≤ C0 * γ := by
    calc
      A ≤ (3 * (p - 1) * γ ^ 2 * B) / (1 - r) := hA_le
      _ ≤ (3 * (p - 1) * γ ^ 2 * B) / (M.mu * γ) := hdiv_le
      _ = C0 * γ := hsimp
  have hC0_le : C0 ≤ C := by dsimp [C]; linarith
  calc
    A ≤ C0 * γ := hA_C0
    _ ≤ C * γ := mul_le_mul_of_nonneg_right hC0_le hγ0.le

end SGDModel

set_option maxHeartbeats 1000000 in
theorem theorem1_fixed {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] [Nontrivial E] {p : ℝ} (M : SGDModel E Ω p) (hp1 : 1 < p)
    (γ : ℝ) (hγ0 : 0 < γ) (hγlt : γ < gammaP p M.mu M.L) :
    (∀ θ θ' : E, lpNorm M.μ (fun ω => M.step γ θ ω - M.step γ θ' ω) p
        ≤ rho p M.mu M.L γ * ‖θ - θ'‖) ∧
    (∃! nu : ProbabilityMeasure E,
      Kernel.Invariant (M.markovKernel γ) nu.toMeasure ∧
      MemLp (fun y : E => y) (ENNReal.ofReal p) nu.toMeasure ∧
      (∀ θ : E, Tendsto (fun k => kernelLaw (M.markovKernel γ) k θ) atTop (𝓝 nu)) ∧
      (∀ θ : E, ∀ k : ℕ,
        lpNorm (coupledLaw M γ nu θ k) (fun z : E × E => z.1 - z.2) p
          ≤ rho p M.mu M.L γ ^ k *
            lpNorm nu.toMeasure (fun y : E => θ - y) p)) := by
  have hp0 : 0 < p := by linarith
  have hmuL : M.mu ≤ M.L := M.mu_le_L hp1
  have hrhoPow0 : 0 ≤ rhoPow p M.mu M.L γ :=
    rhoPow_nonneg hp1 M.hmu M.hL hmuL hγ0 hγlt
  have hrhoPow1 : rhoPow p M.mu M.L γ < 1 :=
    rhoPow_lt_one hp1 M.hmu M.hL hγ0 hγlt
  have hanchor : ∃ x : E, ∫⁻ ω, ENNReal.ofReal (‖M.step γ x ω - x‖ ^ p) ∂M.μ < ⊤ := by
    refine ⟨M.thetaStar, ?_⟩
    have hgrad_int : Integrable (fun ω : Ω => ‖M.grad M.thetaStar ω‖ ^ p) M.μ := by
      have h := M.assumption2_i.integrable_norm_rpow' (μ := M.μ) (p := ENNReal.ofReal p)
      simpa [ENNReal.toReal_ofReal hp0.le] using h
    have hlin : ∫⁻ ω, ENNReal.ofReal (‖M.grad M.thetaStar ω‖ ^ p) ∂M.μ < ⊤ :=
      hgrad_int.lintegral_lt_top
    have hEq : (fun ω : Ω => ENNReal.ofReal (‖M.step γ M.thetaStar ω - M.thetaStar‖ ^ p))
        = fun ω => ENNReal.ofReal (|γ| ^ p) * ENNReal.ofReal (‖M.grad M.thetaStar ω‖ ^ p) := by
      funext ω
      have hnorm : ‖M.step γ M.thetaStar ω - M.thetaStar‖ = |γ| * ‖M.grad M.thetaStar ω‖ := by
        change ‖M.thetaStar - γ • M.grad M.thetaStar ω - M.thetaStar‖ = _
        have h1 : M.thetaStar - γ • M.grad M.thetaStar ω - M.thetaStar
            = -(γ • M.grad M.thetaStar ω) := by abel
        rw [h1, norm_neg, norm_smul, Real.norm_eq_abs]
      rw [hnorm, Real.mul_rpow (abs_nonneg γ) (norm_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg γ) p)]
    rw [hEq, lintegral_const_mul']
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlin
    · exact ENNReal.ofReal_ne_top
  have hκ : pairRandomMapKernel M.μ (fun θ ω => M.step γ θ ω) = M.pairKernel γ := rfl
  have hcontract : ∀ n x y, ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ p)
        ∂((pairRandomMapKernel M.μ (fun θ ω => M.step γ θ ω) ^ n) (x, y))
        ≤ ENNReal.ofReal (rhoPow p M.mu M.L γ ^ n * ‖x - y‖ ^ p) := by
    intro n x y
    rw [hκ]
    have h := M.pairKernel_lintegral_pow_le_point hp1 hγ0 hγlt n (x, y)
    have h' : ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ p) ∂((M.pairKernel γ ^ n) (x, y))
        ≤ ENNReal.ofReal (rhoPow p M.mu M.L γ) ^ n *
            ENNReal.ofReal (‖x - y‖ ^ p) := by
      simpa [Prod.fst, Prod.snd] using h
    have hpow0 : 0 ≤ (rhoPow p M.mu M.L γ) ^ n := pow_nonneg hrhoPow0 n
    have hof : ENNReal.ofReal ((rhoPow p M.mu M.L γ) ^ n * ‖x - y‖ ^ p)
        = ENNReal.ofReal (rhoPow p M.mu M.L γ) ^ n * ENNReal.ofReal (‖x - y‖ ^ p) := by
      rw [ENNReal.ofReal_mul hpow0, ENNReal.ofReal_pow hrhoPow0 n]
    rw [← hof] at h'
    exact h'
  have hWS := wu_shao_2004_diaconis_freedman_1999
    (μ := M.μ) (F := fun θ ω => M.step γ θ ω) (hF := M.measurable_step γ)
    (p := p) (c := rhoPow p M.mu M.L γ) hp1 hrhoPow0 hrhoPow1 hanchor hcontract
  obtain ⟨nu, hP, huniq⟩ := hWS
  refine ⟨?_, ?_⟩
  · intro θ θ'
    exact M.one_step_contraction_lp hp1 hγ0 hγlt θ θ'
  · refine ⟨nu, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · change Kernel.Invariant (M.markovKernel γ) nu.toMeasure
      exact hP.1
    · exact hP.2.1
    · intro θ
      simpa [kernelLawFromMap, kernelLaw, SGDModel.markovKernel] using hP.2.2 θ
    · intro θ k
      exact SGDModel.lpNorm_coupledLaw_le M hp1 hγ0 hγlt nu hP.2.1 θ k
    · intro nu' hP'
      apply huniq nu'
      refine ⟨?_, ?_, ?_⟩
      · change Kernel.Invariant
          (randomMapKernel M.μ (Function.uncurry (fun θ ω => M.step γ θ ω))) nu'.toMeasure
        exact hP'.1
      · exact hP'.2.1
      · intro θ
        simpa [kernelLawFromMap, kernelLaw, SGDModel.markovKernel] using hP'.2.2.1 θ

set_option maxHeartbeats 1000000 in
theorem theorem1 {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] [Nontrivial E] {p : ℝ} (M : SGDModel E Ω p) (hp1 : 1 < p) :
    (∀ γ : ℝ, 0 < γ → γ < gammaP p M.mu M.L →
      (∀ θ θ' : E, lpNorm M.μ (fun ω => M.step γ θ ω - M.step γ θ' ω) p
          ≤ rho p M.mu M.L γ * ‖θ - θ'‖) ∧
      (∃! nu : ProbabilityMeasure E,
        Kernel.Invariant (M.markovKernel γ) nu.toMeasure ∧
        MemLp (fun y : E => y) (ENNReal.ofReal p) nu.toMeasure ∧
        (∀ θ : E, Tendsto (fun k => kernelLaw (M.markovKernel γ) k θ) atTop (𝓝 nu)) ∧
        (∀ θ : E, ∀ k : ℕ,
          lpNorm (coupledLaw M γ nu θ k) (fun z : E × E => z.1 - z.2) p
            ≤ rho p M.mu M.L γ ^ k *
              lpNorm nu.toMeasure (fun y : E => θ - y) p))) ∧
    (2 ≤ p → ∃ C : ℝ, 0 < C ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ < γ₀ → ∀ nu : ProbabilityMeasure E,
        Kernel.Invariant (M.markovKernel γ) nu.toMeasure →
        MemLp (fun y : E => y) (ENNReal.ofReal p) nu.toMeasure →
        (lpNorm nu.toMeasure (fun y : E => y - M.thetaStar) p) ^ 2 ≤ C * γ) := by
  constructor
  · intro γ hγ0 hγlt
    exact theorem1_fixed M hp1 γ hγ0 hγlt
  · intro hp2
    exact SGDModel.stationary_O_gamma M hp2

#print axioms theorem1
