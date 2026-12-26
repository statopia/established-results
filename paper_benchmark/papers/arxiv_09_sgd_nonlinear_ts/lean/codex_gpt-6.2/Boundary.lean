import Contraction

open scoped Topology
open Set Filter Real

noncomputable section
namespace SGD

theorem large_limit_exists {p μ L : ℝ} (hp : 2 ≤ p) (hμ : 0 < μ) (hL : 0 < L) :
    ∃! t : ℝ, 0 < t ∧ (1+t*L)^p = 1+p*t*L+p*μ*t := by
  let f : ℝ → ℝ := fun t => (1+t*L)^p - 1 - p*t*L - p*μ*t
  have h0 : f 0 = 0 := by simp [f]
  have hd : HasDerivAt f (-p*μ) 0 := by
    have h := (Real.hasDerivAt_rpow_const (p := p) (x := 1+0*L) (Or.inr (by linarith))).comp 0
      ((hasDerivAt_const 0 (1:ℝ)).add ((hasDerivAt_id 0).mul_const L))
    convert ((h.sub (hasDerivAt_const 0 (1:ℝ))).sub
      (((hasDerivAt_id 0).const_mul p).mul_const L)).sub
      ((hasDerivAt_id 0).const_mul (p*μ)) using 1 <;> simp [f] <;> ring
  have hlim := hd.tendsto_slope_zero_right
  have hneg : ∀ᶠ t in 𝓝[>] (0:ℝ), t⁻¹ * (f t) < 0 := by
    have h := hlim.eventually (gt_mem_nhds (show -p*μ < 0 by nlinarith))
    simpa [h0] using h
  obtain ⟨a,ha,hfa⟩ : ∃ a : ℝ, 0 < a ∧ f a < 0 := by
    have he : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ f t < 0 := by
      filter_upwards [self_mem_nhdsWithin, hneg] with t ht h
      have ht' : 0 < t := ht
      exact ⟨ht', neg_of_mul_neg_right h (inv_nonneg.mpr ht'.le)⟩
    exact he.exists
  let b := max a (1+p*(μ+L)/L^2)
  have hab : a ≤ b := le_max_left _ _
  have hb : 0 < b := ha.trans_le hab
  have hB : 1+p*(μ+L)/L^2 ≤ b := le_max_right _ _
  have hbb := (div_le_iff₀ (sq_pos_of_pos hL)).mp (show p*(μ+L)/L^2 ≤ b-1 by linarith)
  have hfb : 0 ≤ f b := by
    have hpow := Real.rpow_le_rpow_of_exponent_le (x := 1+b*L) (by nlinarith) hp
    rw [Real.rpow_two] at hpow
    have hh := mul_le_mul_of_nonneg_right hbb hb.le
    dsimp [f]
    nlinarith
  have hc : Continuous f := by
    dsimp [f]
    exact ((((continuous_const.add (continuous_id.mul continuous_const)).rpow_const
      (fun _ => Or.inr (by linarith))).sub continuous_const).sub
      ((continuous_const.mul continuous_id).mul continuous_const)).sub (continuous_const.mul continuous_id)
  obtain ⟨t,ht,htf⟩ := intermediate_value_Icc hab hc.continuousOn
    (show 0 ∈ Icc (f a) (f b) from ⟨hfa.le,hfb⟩)
  have ht0 : 0 < t := ha.trans_le ht.1
  have hroot : (1+t*L)^p = 1+p*t*L+p*μ*t := by
    dsimp [f] at htf
    linarith
  refine ⟨t,⟨ht0,hroot⟩,?_⟩
  intro w hw
  rcases lt_trichotomy w t with h | h | h
  · have hA := (large_limit_iff hp hL hw.1 ht0 hroot).mpr h
    unfold admissible contractionPower at hA
    rw [if_neg (not_lt.mpr hp), hw.2] at hA
    linarith [hA.2]
  · exact h
  · have hA := (large_limit_iff hp hL ht0 hw.1 hw.2).mpr h
    unfold admissible contractionPower at hA
    rw [if_neg (not_lt.mpr hp), hroot] at hA
    linarith [hA.2]

-- Equations (10) and (11), with the positive root chosen using its uniqueness.
def stepLimit (p μ L : ℝ) : ℝ :=
  if h : 2 ≤ p ∧ 0 < μ ∧ 0 < L then Classical.choose (large_limit_exists h.1 h.2.1 h.2.2).exists
  else (p*μ / ((2:ℝ)^(2-p)*L^p))^(1/(p-1))

theorem stepLimit_pos {p μ L : ℝ} (hp : 1 < p) (hμ : 0 < μ) (hL : 0 < L) :
    0 < stepLimit p μ L := by
  unfold stepLimit
  split
  · rename_i h
    exact (Classical.choose_spec (large_limit_exists h.1 h.2.1 h.2.2).exists).1
  · positivity

theorem stepLimit_iff {p μ L γ : ℝ} (hp : 1 < p) (hμ : 0 < μ) (hL : 0 < L) :
    admissible p μ L γ ↔ 0 < γ ∧ γ < stepLimit p μ L := by
  by_cases hγ : 0 < γ
  · rw [and_iff_right hγ]
    unfold stepLimit
    split
    · rename_i h
      have hr := Classical.choose_spec (large_limit_exists h.1 h.2.1 h.2.2).exists
      exact large_limit_iff h.1 hL hγ hr.1 hr.2
    · rename_i h
      have hp' : p < 2 := by
        by_contra! hn
        exact h ⟨hn,hμ,hL⟩
      exact small_limit_iff hp hp' hμ hL hγ
  · simp [admissible,hγ]

end SGD
