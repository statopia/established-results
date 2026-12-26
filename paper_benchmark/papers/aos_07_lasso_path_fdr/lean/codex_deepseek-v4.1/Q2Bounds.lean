import AnalyticBounds

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

namespace LassoFDR
noncomputable section

def Q2TaylorLow (t : ℝ) : ℝ :=
  4 * ((3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2)) ^ 2 * t ^ 2
  + 4 * ((3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2)) * t ^ 3
      * (2 * (3989 / 10000 : ℝ) * pWlow t)
  + 4 * ((3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2)) * t
      * (2 * (3989 / 10000 : ℝ) * pWlow t)
  + (2 * (3989 / 10000 : ℝ) * pWlow t)
  + t ^ 4 * (2 * (3989 / 10000 : ℝ) * pWlow t) ^ 2
  + 2 * t ^ 2 * (2 * (3989 / 10000 : ℝ) * pWlow t) ^ 2
  - (2 * ((399 / 1000 : ℝ) * phiTay4 (t ^ 2 / 2)) * t ^ 3
      + 2 * ((399 / 1000 : ℝ) * phiTay4 (t ^ 2 / 2)) * t
      + t ^ 4 * (2 * (399 / 1000 : ℝ) * pWhigh t)
      + 2 * t ^ 2 * (2 * (399 / 1000 : ℝ) * pWhigh t)
      + (2 * (399 / 1000 : ℝ) * pWhigh t) ^ 2)

lemma Q2_ge_taylor {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Q2TaylorLow t ≤ Q2Fun t (phi t) (wFun t) := by
  let fl : ℝ := (3989 / 10000 : ℝ) * phiTay3 (t ^ 2 / 2)
  let fu : ℝ := (399 / 1000 : ℝ) * phiTay4 (t ^ 2 / 2)
  let wl : ℝ := 2 * (3989 / 10000 : ℝ) * pWlow t
  let wu : ℝ := 2 * (399 / 1000 : ℝ) * pWhigh t
  have hfl : fl ≤ phi t := phi_ge_taylor3 ht0
  have hfu : phi t ≤ fu := phi_le_taylor4 ht0 ht1
  have hwl : wl ≤ wFun t := wFun_ge_taylor7 ht0 ht1
  have hwu : wFun t ≤ wu := wFun_le_taylor9 ht0 ht1
  have hphi0 : 0 ≤ phi t := (phi_pos t).le
  have hw0 : 0 ≤ wFun t := wFun_nonneg ht0
  have hfl0 : 0 ≤ fl := by
    have h := phiTay3_nonneg ht0 ht1
    dsimp [fl]
    positivity
  have hfu0 : 0 ≤ fu := by
    have h3 := phiTay3_nonneg ht0 ht1
    have hx : 0 ≤ (t ^ 2 / 2) ^ 4 := by positivity
    dsimp [fu, phiTay4]
    positivity
  have hwl0 : 0 ≤ wl := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hp : 0 ≤ pWlow t := by
      unfold pWlow
      have h1 : 0 ≤ t - t ^ 3 / 6 := by
        have : t ^ 3 ≤ t := by
          simpa using pow_le_pow_of_le_one ht0 ht1 (by norm_num : 1 ≤ 3)
        nlinarith
      have h2 : 0 ≤ t ^ 5 / 40 - t ^ 7 / 336 := by
        have h57 : t ^ 7 ≤ t ^ 5 := by
          simpa using pow_le_pow_of_le_one ht0 ht1 (by norm_num : 5 ≤ 7)
        nlinarith [h57, pow_nonneg ht0 5]
      linarith
    dsimp [wl]
    positivity
  have hwu0 : 0 ≤ wu := by
    have hp : 0 ≤ pWhigh t := by
      have hlow := pWlow t
      unfold pWhigh
      have : 0 ≤ pWlow t := by
        unfold pWlow
        have h1 : 0 ≤ t - t ^ 3 / 6 := by
          have : t ^ 3 ≤ t := by
            simpa using pow_le_pow_of_le_one ht0 ht1 (by norm_num : 1 ≤ 3)
          nlinarith
        have h2 : 0 ≤ t ^ 5 / 40 - t ^ 7 / 336 := by
          have h57 : t ^ 7 ≤ t ^ 5 := by
            simpa using pow_le_pow_of_le_one ht0 ht1 (by norm_num : 5 ≤ 7)
          nlinarith [h57, pow_nonneg ht0 5]
        linarith
      positivity
    dsimp [wu]
    positivity
  have h1 : 4 * fl ^ 2 * t ^ 2 ≤ 4 * (phi t) ^ 2 * t ^ 2 := by
    have hsq : fl ^ 2 ≤ (phi t) ^ 2 := by nlinarith [hfl, hfl0, hphi0]
    have h := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * t ^ 2)
    nlinarith [h]
  have h2 : 4 * fl * t ^ 3 * wl ≤ 4 * phi t * t ^ 3 * wFun t := by
    have hflw : fl * wl ≤ phi t * wFun t := by
      exact mul_le_mul hfl hwl hwl0 hphi0
    nlinarith [mul_nonneg (pow_nonneg ht0 3) (sub_nonneg.mpr hflw)]
  have h3 : 4 * fl * t * wl ≤ 4 * phi t * t * wFun t := by
    have hflw : fl * wl ≤ phi t * wFun t := mul_le_mul hfl hwl hwl0 hphi0
    nlinarith [hflw, ht0]
  have h5 : t ^ 4 * wl ^ 2 ≤ t ^ 4 * (wFun t) ^ 2 := by
    have hsq : wl ^ 2 ≤ (wFun t) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hsq (pow_nonneg ht0 4)
  have h6 : 2 * t ^ 2 * wl ^ 2 ≤ 2 * t ^ 2 * (wFun t) ^ 2 := by
    have hsq : wl ^ 2 ≤ (wFun t) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have h7 : 2 * fu * t ^ 3 + 2 * fu * t ≥ 2 * phi t * t ^ 3 + 2 * phi t * t := by
    have htu : t ^ 3 ≤ t := by
      simpa using pow_le_pow_of_le_one ht0 ht1 (by norm_num : 1 ≤ 3)
    have h1 := mul_le_mul_of_nonneg_right hfu (pow_nonneg ht0 3)
    have h2 := mul_le_mul_of_nonneg_right hfu ht0
    linarith
  have h8 : t ^ 4 * wu ≥ t ^ 4 * wFun t := by
    exact mul_le_mul_of_nonneg_left hwu (pow_nonneg ht0 4)
  have h9 : 2 * t ^ 2 * wu ≥ 2 * t ^ 2 * wFun t := by
    exact mul_le_mul_of_nonneg_left hwu (by positivity)
  have h10 : wu ^ 2 ≥ (wFun t) ^ 2 := by nlinarith
  unfold Q2TaylorLow Q2Fun
  dsimp [fl, fu, wl, wu] at h1 h2 h3 hwl h5 h6 h7 h8 h9 h10 ⊢
  linarith

lemma Q2TaylorLow_expand (t : ℝ) :
    Q2TaylorLow t =
      (-1 / 5000 : ℝ) * t + (31816263 / 25000000 : ℝ) * t ^ 2
      + (-63839 / 30000 : ℝ) * t ^ 3 + (19096141 / 15000000 : ℝ) * t ^ 4
      + (-42561 / 200000 : ℝ) * t ^ 5 + (-53059021 / 750000000 : ℝ) * t ^ 6
      + (12769 / 1680000 : ℝ) * t ^ 7 + (44568301 / 3150000000 : ℝ) * t ^ 8
      + (-209 / 320000 : ℝ) * t ^ 9 + (-4698672131 / 504000000000 : ℝ) * t ^ 10
      + (-19 / 115200 : ℝ) * t ^ 11 + (-373401517 / 360000000000 : ℝ) * t ^ 12
      + (-133 / 576000 : ℝ) * t ^ 13 + (439023727 / 10080000000000 : ℝ) * t ^ 14
      + (-48170609 / 14112000000000 : ℝ) * t ^ 16
      + (2269676399 / 406425600000000 : ℝ) * t ^ 18 := by
  simp only [Q2TaylorLow, phiTay3, phiTay4, pWlow, pWhigh]
  ring

def Q2P4 (t : ℝ) : ℝ :=
  (-1 / 5000 : ℝ) * t + (31816263 / 25000000 : ℝ) * t ^ 2
    + (-63839 / 30000 : ℝ) * t ^ 3
    + (19096141 / 15000000 - 3 / 10 : ℝ) * t ^ 4

lemma Q2Rest_ge (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (-3 / 10 : ℝ) * t ^ 4 ≤
      (-42561 / 200000 : ℝ) * t ^ 5 + (-53059021 / 750000000 : ℝ) * t ^ 6
      + (12769 / 1680000 : ℝ) * t ^ 7 + (44568301 / 3150000000 : ℝ) * t ^ 8
      + (-209 / 320000 : ℝ) * t ^ 9 + (-4698672131 / 504000000000 : ℝ) * t ^ 10
      + (-19 / 115200 : ℝ) * t ^ 11 + (-373401517 / 360000000000 : ℝ) * t ^ 12
      + (-133 / 576000 : ℝ) * t ^ 13 + (439023727 / 10080000000000 : ℝ) * t ^ 14
      + (-48170609 / 14112000000000 : ℝ) * t ^ 16
      + (2269676399 / 406425600000000 : ℝ) * t ^ 18 := by
  have hpow : ∀ k : ℕ, 5 ≤ k → t ^ k ≤ t ^ 4 := by
    intro k hk
    exact pow_le_pow_of_le_one ht0 ht1 (by omega)
  have h4 : 0 ≤ t ^ 4 := pow_nonneg ht0 4
  have h5 := hpow 5 (by norm_num)
  have h6 := hpow 6 (by norm_num)
  have h7 := hpow 7 (by norm_num)
  have h8 := hpow 8 (by norm_num)
  have h9 := hpow 9 (by norm_num)
  have h10 := hpow 10 (by norm_num)
  have h11 := hpow 11 (by norm_num)
  have h12 := hpow 12 (by norm_num)
  have h13 := hpow 13 (by norm_num)
  have h14 := hpow 14 (by norm_num)
  have h16 := hpow 16 (by norm_num)
  have h18 := hpow 18 (by norm_num)
  have e5 : (-42561 / 200000 : ℝ) * t ^ 4 ≤ (-42561 / 200000 : ℝ) * t ^ 5 :=
    mul_le_mul_of_nonpos_left h5 (by norm_num)
  have e6 : (-53059021 / 750000000 : ℝ) * t ^ 4 ≤ (-53059021 / 750000000 : ℝ) * t ^ 6 :=
    mul_le_mul_of_nonpos_left h6 (by norm_num)
  have e7 : 0 ≤ (12769 / 1680000 : ℝ) * t ^ 7 := by positivity
  have e8 : 0 ≤ (44568301 / 3150000000 : ℝ) * t ^ 8 := by positivity
  have e9 : (-209 / 320000 : ℝ) * t ^ 4 ≤ (-209 / 320000 : ℝ) * t ^ 9 :=
    mul_le_mul_of_nonpos_left h9 (by norm_num)
  have e10 : (-4698672131 / 504000000000 : ℝ) * t ^ 4 ≤
      (-4698672131 / 504000000000 : ℝ) * t ^ 10 :=
    mul_le_mul_of_nonpos_left h10 (by norm_num)
  have e11 : (-19 / 115200 : ℝ) * t ^ 4 ≤ (-19 / 115200 : ℝ) * t ^ 11 :=
    mul_le_mul_of_nonpos_left h11 (by norm_num)
  have e12 : (-373401517 / 360000000000 : ℝ) * t ^ 4 ≤
      (-373401517 / 360000000000 : ℝ) * t ^ 12 :=
    mul_le_mul_of_nonpos_left h12 (by norm_num)
  have e13 : (-133 / 576000 : ℝ) * t ^ 4 ≤ (-133 / 576000 : ℝ) * t ^ 13 :=
    mul_le_mul_of_nonpos_left h13 (by norm_num)
  have e14 : 0 ≤ (439023727 / 10080000000000 : ℝ) * t ^ 14 := by positivity
  have e16 : (-48170609 / 14112000000000 : ℝ) * t ^ 4 ≤
      (-48170609 / 14112000000000 : ℝ) * t ^ 16 :=
    mul_le_mul_of_nonpos_left h16 (by norm_num)
  have e18 : 0 ≤ (2269676399 / 406425600000000 : ℝ) * t ^ 18 := by positivity
  have hcoef : (-6937523214799 / 23520000000000 : ℝ) * t ^ 4 ≤
      (-42561 / 200000 : ℝ) * t ^ 4 + (-53059021 / 750000000 : ℝ) * t ^ 4
      + (-209 / 320000 : ℝ) * t ^ 4 + (-4698672131 / 504000000000 : ℝ) * t ^ 4
      + (-19 / 115200 : ℝ) * t ^ 4 + (-373401517 / 360000000000 : ℝ) * t ^ 4
      + (-133 / 576000 : ℝ) * t ^ 4 + (-48170609 / 14112000000000 : ℝ) * t ^ 4 := by
    have heq : (-42561 / 200000 : ℝ) + (-53059021 / 750000000 : ℝ)
      + (-209 / 320000 : ℝ) + (-4698672131 / 504000000000 : ℝ)
      + (-19 / 115200 : ℝ) + (-373401517 / 360000000000 : ℝ)
      + (-133 / 576000 : ℝ) + (-48170609 / 14112000000000 : ℝ)
      = (-6937523214799 / 23520000000000 : ℝ) := by norm_num
    nlinarith [mul_le_mul_of_nonneg_right (le_of_eq heq.symm) h4]
  have hb : (-3 / 10 : ℝ) ≤ (-6937523214799 / 23520000000000 : ℝ) := by norm_num
  nlinarith [mul_le_mul_of_nonneg_right hb h4]

lemma Q2P4_pos {t : ℝ} (ht0 : (1 / 10 : ℝ) ≤ t) (ht1 : t ≤ 1) :
    0 < Q2P4 t := by
  let s : ℝ := 1 - t
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs9 : s ≤ 9 / 10 := by dsimp [s]; linarith
  have htpos : 0 < t := by linarith
  have hs_sq : s ^ 2 ≤ (9 / 10 : ℝ) * s := by
    have h := mul_le_mul_of_nonneg_right hs9 hs0
    nlinarith
  have hs_cube : s ^ 3 ≤ (9 / 10 : ℝ) * s ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hs9 (sq_nonneg s)
    nlinarith
  let R : ℝ := (-1 / 5000 : ℝ) + (31816263 / 25000000 : ℝ) * t
    + (-63839 / 30000 : ℝ) * t ^ 2 + (19096141 / 15000000 - 3 / 10 : ℝ) * t ^ 3
  have hQ2P4 : Q2P4 t = t * R := by
    unfold Q2P4
    dsimp [R]
    ring
  have hR_id : R = (-14596141 / 15000000 : ℝ) * s ^ 3
      + (11868923 / 15000000 : ℝ) * s ^ 2
      + (75064 / 1171875 : ℝ) * s + (1469499 / 12500000 : ℝ) := by
    dsimp [R, s]
    ring
  have hR_pos : 0 < R := by
    have e1 : (-14596141 / 15000000 : ℝ) * ((9 / 10 : ℝ) * s ^ 2) ≤
        (-14596141 / 15000000 : ℝ) * s ^ 3 := by
      exact mul_le_mul_of_nonpos_left hs_cube (by norm_num)
    have hc2 : (-12676039 / 150000000 : ℝ) * s ^ 2 ≤
        (-14596141 / 15000000 : ℝ) * s ^ 3 + (11868923 / 15000000 : ℝ) * s ^ 2 := by
      have heq : (-14596141 / 15000000 : ℝ) * ((9 / 10 : ℝ) * s ^ 2)
          + (11868923 / 15000000 : ℝ) * s ^ 2
          = (-12676039 / 150000000 : ℝ) * s ^ 2 := by ring
      linarith
    have e2 : (-12676039 / 150000000 : ℝ) * ((9 / 10 : ℝ) * s) ≤
        (-12676039 / 150000000 : ℝ) * s ^ 2 := by
      exact mul_le_mul_of_nonpos_left hs_sq (by norm_num)
    have hc1 : (-18002431 / 1500000000 : ℝ) * s + (1469499 / 12500000 : ℝ) ≤
        (-12676039 / 150000000 : ℝ) * s ^ 2 + (75064 / 1171875 : ℝ) * s
          + (1469499 / 12500000 : ℝ) := by
      have heq : (-12676039 / 150000000 : ℝ) * ((9 / 10 : ℝ) * s)
          + (75064 / 1171875 : ℝ) * s + (1469499 / 12500000 : ℝ)
          = (-18002431 / 1500000000 : ℝ) * s + (1469499 / 12500000 : ℝ) := by ring
      linarith
    have hlast : 0 < (-18002431 / 1500000000 : ℝ) * s + (1469499 / 12500000 : ℝ) := by
      have hb : (-18002431 / 1500000000 : ℝ) * (9 / 10) ≤
          (-18002431 / 1500000000 : ℝ) * s := by
        exact mul_le_mul_of_nonpos_left hs9 (by norm_num)
      have hval : (0 : ℝ) < (-18002431 / 1500000000 : ℝ) * (9 / 10)
          + (1469499 / 12500000 : ℝ) := by norm_num
      linarith
    rw [hR_id]
    linarith
  rw [hQ2P4]
  exact mul_pos htpos hR_pos

lemma Q2TaylorLow_pos_of_ge_tenth {t : ℝ} (ht0 : (1 / 10 : ℝ) ≤ t) (ht1 : t ≤ 1) :
    0 < Q2TaylorLow t := by
  have h0 : 0 ≤ t := by linarith
  rw [Q2TaylorLow_expand]
  have hrest := Q2Rest_ge t h0 ht1
  have hp4 := Q2P4_pos ht0 ht1
  have hsplit : (-1 / 5000 : ℝ) * t + (31816263 / 25000000 : ℝ) * t ^ 2
      + (-63839 / 30000 : ℝ) * t ^ 3 + (19096141 / 15000000 : ℝ) * t ^ 4
      + (-42561 / 200000 : ℝ) * t ^ 5 + (-53059021 / 750000000 : ℝ) * t ^ 6
      + (12769 / 1680000 : ℝ) * t ^ 7 + (44568301 / 3150000000 : ℝ) * t ^ 8
      + (-209 / 320000 : ℝ) * t ^ 9 + (-4698672131 / 504000000000 : ℝ) * t ^ 10
      + (-19 / 115200 : ℝ) * t ^ 11 + (-373401517 / 360000000000 : ℝ) * t ^ 12
      + (-133 / 576000 : ℝ) * t ^ 13 + (439023727 / 10080000000000 : ℝ) * t ^ 14
      + (-48170609 / 14112000000000 : ℝ) * t ^ 16
      + (2269676399 / 406425600000000 : ℝ) * t ^ 18
      = Q2P4 t + ((3 / 10 : ℝ) * t ^ 4
        + ((-42561 / 200000 : ℝ) * t ^ 5 + (-53059021 / 750000000 : ℝ) * t ^ 6
        + (12769 / 1680000 : ℝ) * t ^ 7 + (44568301 / 3150000000 : ℝ) * t ^ 8
        + (-209 / 320000 : ℝ) * t ^ 9 + (-4698672131 / 504000000000 : ℝ) * t ^ 10
        + (-19 / 115200 : ℝ) * t ^ 11 + (-373401517 / 360000000000 : ℝ) * t ^ 12
        + (-133 / 576000 : ℝ) * t ^ 13 + (439023727 / 10080000000000 : ℝ) * t ^ 14
        + (-48170609 / 14112000000000 : ℝ) * t ^ 16
        + (2269676399 / 406425600000000 : ℝ) * t ^ 18)) := by
    unfold Q2P4
    ring
  rw [hsplit]
  linarith

lemma Q2_pos_of_le_tenth {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 10) :
    0 < Q2Fun t (phi t) (wFun t) := by
  let f : ℝ := phi t
  let w : ℝ := wFun t
  let d : ℝ := deltaFun t
  have hfpos : 0 < f := phi_pos t
  have hd0 : 0 ≤ d := deltaFun_nonneg ht0.le
  have hd1 : d ≤ 1 := by
    have h := deltaFun_le ht0.le
    have ht3 : t ^ 3 ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ ht0.le ht1 3
    dsimp [d]
    nlinarith
  have ht2 : t ^ 2 ≤ (1 / 100 : ℝ) := by
    have := pow_le_pow_left₀ ht0.le ht1 2
    norm_num at this ⊢
    exact this
  have ht4 : t ^ 4 ≤ (1 / 10000 : ℝ) := by
    have := pow_le_pow_left₀ ht0.le ht1 4
    norm_num at this ⊢
    exact this
  have hM : t ^ 4 + 2 * t ^ 2 - 1 < 0 := by nlinarith
  have hw : w = 2 * f * t + d := by
    dsimp [f, w, d, deltaFun]
    ring
  have hident : Q2Fun t f w =
      d ^ 2 * (t ^ 4 + 2 * t ^ 2 - 1) + 4 * d * f * t ^ 3 * (t ^ 2 + 3)
        - d * (t ^ 4 + 2 * t ^ 2 - 1)
        + f ^ 2 * (4 * t ^ 6 + 16 * t ^ 4 + 8 * t ^ 2)
        - 2 * f * t ^ 3 * (t ^ 2 + 3) := by
    unfold Q2Fun
    rw [hw]
    ring
  have hA : 0 ≤ d ^ 2 * (t ^ 4 + 2 * t ^ 2 - 1) - d * (t ^ 4 + 2 * t ^ 2 - 1) := by
    have hmul : 0 ≤ (-(t ^ 4 + 2 * t ^ 2 - 1)) * (d * (1 - d)) := by
      exact mul_nonneg (by linarith) (mul_nonneg hd0 (by linarith))
    nlinarith
  have hB : 0 ≤ 4 * d * f * t ^ 3 * (t ^ 2 + 3) := by positivity
  have hC : 0 < f ^ 2 * (4 * t ^ 6 + 16 * t ^ 4 + 8 * t ^ 2)
      - 2 * f * t ^ 3 * (t ^ 2 + 3) := by
    have hf5 : (1 / 5 : ℝ) ≤ f := phi_ge_one_fifth ht0.le (by linarith)
    have hinner : t * (t ^ 2 + 3) < 2 * f * (t ^ 4 + 4 * t ^ 2 + 2) := by
      have h1 : t * (t ^ 2 + 3) ≤ (1 / 10) * ((1 / 100 : ℝ) + 3) := by nlinarith
      have h2 : 2 * (1 / 5 : ℝ) * 2 ≤ 2 * f * (t ^ 4 + 4 * t ^ 2 + 2) := by
        nlinarith [pow_nonneg ht0.le 4, sq_nonneg t, hf5]
      linarith
    have hfac : f ^ 2 * (4 * t ^ 6 + 16 * t ^ 4 + 8 * t ^ 2)
        - 2 * f * t ^ 3 * (t ^ 2 + 3)
        = 2 * f * t ^ 2 * (2 * f * (t ^ 4 + 4 * t ^ 2 + 2) - t * (t ^ 2 + 3)) := by
      ring
    rw [hfac]
    exact mul_pos (by positivity) (by linarith)
  rw [hident]
  linarith

lemma Q2_pos_of_le_one {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 < Q2Fun t (phi t) (wFun t) := by
  by_cases h : t ≤ 1 / 10
  · exact Q2_pos_of_le_tenth ht0 h
  · push_neg at h
    exact lt_of_lt_of_le (Q2TaylorLow_pos_of_ge_tenth h.le ht1) (Q2_ge_taylor ht0.le ht1)

lemma Q2_pos {t : ℝ} (ht : 0 < t) : 0 < Q2Fun t (phi t) (wFun t) := by
  by_cases h : t ≤ 1
  · exact Q2_pos_of_le_one ht h
  · push_neg at h
    exact Q2_pos_of_one_le h.le

end
end LassoFDR
