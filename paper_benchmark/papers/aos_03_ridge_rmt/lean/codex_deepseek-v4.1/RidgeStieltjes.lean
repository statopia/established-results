import RidgeAnalytic
import RidgeEquicont

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Matrix Uniformity

namespace RidgeRMT

section SpectralSupport

noncomputable def spectralMeasure {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (hS : S.PosSemidef) (hp : 0 < p) : ProbabilityMeasure ℝ := by
  classical
  refine ⟨(p : ℝ≥0∞)⁻¹ • ∑ i : Fin p, Measure.dirac (hS.1.eigenvalues i), ?_⟩
  constructor
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  simp [Finset.sum_apply]
  exact ENNReal.inv_mul_cancel hp0 ENNReal.coe_ne_top

lemma integral_spectralMeasure {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (hS : S.PosSemidef) (hp : 0 < p) (f : ℝ → ℝ)
    (hf : ∀ i, f (hS.1.eigenvalues i) = 0) :
    ∫ t, f t ∂((spectralMeasure S hS hp) : Measure ℝ) = 0 := by
  classical
  rw [spectralMeasure]
  change ∫ t, f t ∂((p : ℝ≥0∞)⁻¹ •
    ∑ i : Fin p, Measure.dirac (hS.1.eigenvalues i)) = 0
  rw [integral_smul_measure, integral_finset_sum_measure]
  · simp [hf]
  · intro i _
    exact integrable_dirac (f := f) (a := hS.1.eigenvalues i) (by simp)

lemma bounded_div_nonneg_le_one (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ x / (1 + x) ∧ x / (1 + x) ≤ 1 := by
  constructor
  · positivity
  · rw [div_le_one (by linarith)]
    linarith

noncomputable def truncAbove (C : ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun t => max (t - C) 0 / (1 + max (t - C) 0), by
      apply Continuous.div
      · fun_prop
      · fun_prop
      · intro t
        have h : 0 ≤ max (t - C) 0 := le_max_right _ _
        linarith
    ⟩
    1
    (by
      intro x y
      have hx := bounded_div_nonneg_le_one (max (x - C) 0) (le_max_right _ _)
      have hy := bounded_div_nonneg_le_one (max (y - C) 0) (le_max_right _ _)
      show |max (x - C) 0 / (1 + max (x - C) 0) -
            max (y - C) 0 / (1 + max (y - C) 0)| ≤ 1
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])

noncomputable def truncBelow : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun t => max (-t) 0 / (1 + max (-t) 0), by
      apply Continuous.div
      · fun_prop
      · fun_prop
      · intro t
        have h : 0 ≤ max (-t) 0 := le_max_right _ _
        linarith
    ⟩
    1
    (by
      intro x y
      have hx := bounded_div_nonneg_le_one (max (-x) 0) (le_max_right _ _)
      have hy := bounded_div_nonneg_le_one (max (-y) 0) (le_max_right _ _)
      show |max (-x) 0 / (1 + max (-x) 0) -
            max (-y) 0 / (1 + max (-y) 0)| ≤ 1
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])

lemma truncAbove_zero_iff {C t : ℝ} : truncAbove C t = 0 ↔ t ≤ C := by
  constructor
  · intro h
    have h' : max (t - C) 0 / (1 + max (t - C) 0) = 0 := by simpa [truncAbove] using h
    have hden : 1 + max (t - C) 0 ≠ 0 := by
      have := le_max_right (t - C) 0
      linarith
    have hnum : max (t - C) 0 = 0 := by
      rcases div_eq_zero_iff.mp h' with h1 | h2
      · exact h1
      · exfalso; exact hden h2
    have : t - C ≤ 0 := by
      by_contra hlt
      push_neg at hlt
      have : max (t - C) 0 = t - C := max_eq_left hlt.le
      linarith
    linarith
  · intro h
    have hnum : max (t - C) 0 = 0 := max_eq_right (sub_nonpos.mpr h)
    simp [truncAbove, hnum]

lemma truncBelow_zero_iff {t : ℝ} : truncBelow t = 0 ↔ 0 ≤ t := by
  constructor
  · intro h
    have h' : max (-t) 0 / (1 + max (-t) 0) = 0 := by simpa [truncBelow] using h
    have hden : 1 + max (-t) 0 ≠ 0 := by
      have := le_max_right (-t) 0
      linarith
    have hnum : max (-t) 0 = 0 := by
      rcases div_eq_zero_iff.mp h' with h1 | h2
      · exact h1
      · exfalso; exact hden h2
    by_contra hlt
    push_neg at hlt
    have hpos : 0 < -t := by linarith
    have : max (-t) 0 = -t := max_eq_left hpos.le
    linarith
  · intro h
    have hnum : max (-t) 0 = 0 := max_eq_right (by linarith : -t ≤ 0)
    simp [truncBelow, hnum]

lemma support_of_spectral_convergence
    {p : ℕ → ℕ}
    {S : (k : ℕ) → Matrix (Fin (p k)) (Fin (p k)) ℝ}
    (hS : ∀ k, (S k).PosSemidef) (hp : ∀ k, 0 < p k)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hbound : ∀ k (i : Fin (p k)), ((hS k).1.eigenvalues i) ≤ C₀)
    {H : ProbabilityMeasure ℝ}
    (hconv : Tendsto (fun k => spectralMeasure (S k) (hS k) (hp k)) atTop (𝓝 H)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂(H : Measure ℝ), 0 ≤ t ∧ t ≤ C := by
  have hconv' := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv)
  have hzero_above : ∫ t, (truncAbove C₀) t ∂(H : Measure ℝ) = 0 := by
    have hlim := hconv' (truncAbove C₀)
    have hseq : (fun k => ∫ t, (truncAbove C₀) t ∂
        ((spectralMeasure (S k) (hS k) (hp k)) : Measure ℝ)) = fun _ => 0 := by
      funext k
      apply integral_spectralMeasure
      intro i
      exact (truncAbove_zero_iff).mpr (hbound k i)
    rw [hseq] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hae_above : (fun t => (truncAbove C₀) t) =ᵐ[(H : Measure ℝ)] 0 := by
    rw [← integral_eq_zero_iff_of_nonneg]
    · exact hzero_above
    · intro t
      exact (bounded_div_nonneg_le_one (max (t - C₀) 0) (le_max_right _ _)).1
    · exact (truncAbove C₀).integrable (μ := (H : Measure ℝ))
  have hle_ae : ∀ᵐ t ∂(H : Measure ℝ), t ≤ C₀ := by
    filter_upwards [hae_above] with t ht
    exact truncAbove_zero_iff.mp ht
  have hzero_below : ∫ t, truncBelow t ∂(H : Measure ℝ) = 0 := by
    have hlim := hconv' truncBelow
    have hseq : (fun k => ∫ t, truncBelow t ∂
        ((spectralMeasure (S k) (hS k) (hp k)) : Measure ℝ)) = fun _ => 0 := by
      funext k
      apply integral_spectralMeasure
      intro i
      exact (truncBelow_zero_iff).mpr ((hS k).eigenvalues_nonneg i)
    rw [hseq] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hae_below : (fun t => truncBelow t) =ᵐ[(H : Measure ℝ)] 0 := by
    rw [← integral_eq_zero_iff_of_nonneg]
    · exact hzero_below
    · intro t
      exact (bounded_div_nonneg_le_one (max (-t) 0) (le_max_right _ _)).1
    · exact truncBelow.integrable (μ := (H : Measure ℝ))
  have hge_ae : ∀ᵐ t ∂(H : Measure ℝ), 0 ≤ t := by
    filter_upwards [hae_below] with t ht
    exact truncBelow_zero_iff.mp ht
  refine ⟨C₀, hC₀, ?_⟩
  filter_upwards [hle_ae, hge_ae] with t hle hge
  exact ⟨hge, hle⟩

def SupportedOnNonnegBounded (H : ProbabilityMeasure ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂(H : Measure ℝ), 0 ≤ t ∧ t ≤ C

lemma support_of_spectral_convergence' {H : ProbabilityMeasure ℝ}
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂(H : Measure ℝ), 0 ≤ t ∧ t ≤ C) :
    SupportedOnNonnegBounded H := h

end SpectralSupport

section StieltjesTransform

noncomputable def stieltjesI (H : ProbabilityMeasure ℝ) (v : ℝ) : ℝ :=
  ∫ t : ℝ, (1 + t * v)⁻¹ ∂(H : Measure ℝ)

noncomputable def stieltjesJ (H : ProbabilityMeasure ℝ) (v : ℝ) : ℝ :=
  ∫ t : ℝ, t * ((1 + t * v) ^ 2)⁻¹ ∂(H : Measure ℝ)

lemma integrable_stieltjesI_of_nonneg (H : ProbabilityMeasure ℝ)
    (hH : SupportedOnNonnegBounded H) {v : ℝ} (hv : 0 ≤ v) :
    Integrable (fun t : ℝ => (1 + t * v)⁻¹) (H : Measure ℝ) := by
  rcases hH with ⟨C, hC, hHae⟩
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (1 + t * v)⁻¹) (H : Measure ℝ) := by
    have hm : Measurable (fun t : ℝ => (1 + t * v)⁻¹) :=
      (measurable_const.add (measurable_id.mul_const v)).inv
    exact hm.aestronglyMeasurable
  refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas ?_
  filter_upwards [hHae] with t ht
  have htv : 0 ≤ t * v := mul_nonneg ht.1 hv
  have hden : 0 < 1 + t * v := by linarith
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden)]
  rw [inv_le_one₀ hden]
  linarith

lemma integrable_stieltjesJ_of_nonneg (H : ProbabilityMeasure ℝ)
    (hH : SupportedOnNonnegBounded H) {v : ℝ} (hv : 0 ≤ v) :
    Integrable (fun t : ℝ => t * ((1 + t * v) ^ 2)⁻¹) (H : Measure ℝ) := by
  rcases hH with ⟨C, hC, hHae⟩
  have hmeas : AEStronglyMeasurable (fun t : ℝ => t * ((1 + t * v) ^ 2)⁻¹)
      (H : Measure ℝ) := by
    have h1 : Measurable (fun t : ℝ => 1 + t * v) :=
      measurable_const.add (measurable_id.mul_const v)
    have hm : Measurable (fun t : ℝ => t * ((1 + t * v) ^ 2)⁻¹) :=
      measurable_id.mul ((h1.pow_const 2).inv)
    exact hm.aestronglyMeasurable
  refine Integrable.mono' (integrable_const C) hmeas ?_
  filter_upwards [hHae] with t ht
  have htv : 0 ≤ t * v := mul_nonneg ht.1 hv
  have hden : 0 < 1 + t * v := by linarith
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |t| = t := abs_of_nonneg ht.1
  have h2 : |((1 + t * v) ^ 2)⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos hden 2))]
    rw [inv_le_one₀ (pow_pos hden 2)]
    nlinarith [hden]
  rw [h1]
  calc
    t * |((1 + t * v) ^ 2)⁻¹| ≤ t * 1 := mul_le_mul_of_nonneg_left h2 ht.1
    _ = t := mul_one t
    _ ≤ C := ht.2

lemma stieltjesI_zero (H : ProbabilityMeasure ℝ) : stieltjesI H 0 = 1 := by
  unfold stieltjesI
  simp

lemma stieltjesI_nonneg (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {v : ℝ} (hv : 0 ≤ v) : 0 ≤ stieltjesI H v := by
  rcases hH with ⟨C, hC, hHae⟩
  unfold stieltjesI
  have hnonneg : 0 ≤ᶠ[ae (H : Measure ℝ)] fun t : ℝ => (1 + t * v)⁻¹ := by
    filter_upwards [hHae] with t ht
    have htv : 0 ≤ t * v := mul_nonneg ht.1 hv
    exact inv_nonneg.mpr (by linarith : 0 ≤ 1 + t * v)
  exact integral_nonneg_of_ae hnonneg

lemma stieltjesI_le_one (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {v : ℝ} (hv : 0 ≤ v) : stieltjesI H v ≤ 1 := by
  rcases hH with ⟨C, hC, hHae⟩
  unfold stieltjesI
  have hint1 := integrable_stieltjesI_of_nonneg H ⟨C, hC, hHae⟩ hv
  have hint2 : Integrable (fun _ : ℝ => (1 : ℝ)) (H : Measure ℝ) := integrable_const 1
  have hle : (fun t : ℝ => (1 + t * v)⁻¹) ≤ᶠ[ae (H : Measure ℝ)] fun _ => (1 : ℝ) := by
    filter_upwards [hHae] with t ht
    have htv : 0 ≤ t * v := mul_nonneg ht.1 hv
    have hden : 0 < 1 + t * v := by linarith
    rw [inv_le_one₀ hden]
    linarith
  calc
    ∫ t, (1 + t * v)⁻¹ ∂(H : Measure ℝ) ≤ ∫ _t, (1 : ℝ) ∂(H : Measure ℝ) :=
      integral_mono_ae hint1 hint2 hle
    _ = 1 := by simp

lemma stieltjesI_antitone (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₁₂ : v₁ ≤ v₂) :
    stieltjesI H v₂ ≤ stieltjesI H v₁ := by
  rcases hH with ⟨C, hC, hHae⟩
  unfold stieltjesI
  have hv₂ : 0 ≤ v₂ := le_trans hv₁ hv₁₂
  have hint₁ := integrable_stieltjesI_of_nonneg H ⟨C, hC, hHae⟩ hv₁
  have hint₂ := integrable_stieltjesI_of_nonneg H ⟨C, hC, hHae⟩ hv₂
  have hle : (fun t : ℝ => (1 + t * v₂)⁻¹) ≤ᶠ[ae (H : Measure ℝ)]
      fun t : ℝ => (1 + t * v₁)⁻¹ := by
    filter_upwards [hHae] with t ht
    have ht0 : 0 ≤ t := ht.1
    have hmul : t * v₁ ≤ t * v₂ := mul_le_mul_of_nonneg_left hv₁₂ ht0
    have hden₁ : 0 < 1 + t * v₁ := by nlinarith [mul_nonneg ht0 hv₁]
    have hden₂ : 0 < 1 + t * v₂ := by nlinarith [mul_nonneg ht0 hv₂]
    exact inv_anti₀ hden₁ (by linarith)
  exact integral_mono_ae hint₂ hint₁ hle

lemma stieltjesJ_nonneg (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {v : ℝ} (hv : 0 ≤ v) : 0 ≤ stieltjesJ H v := by
  rcases hH with ⟨C, hC, hHae⟩
  unfold stieltjesJ
  have hnonneg : 0 ≤ᶠ[ae (H : Measure ℝ)]
      fun t : ℝ => t * ((1 + t * v) ^ 2)⁻¹ := by
    filter_upwards [hHae] with t ht
    have hden : 0 < 1 + t * v := by nlinarith [mul_nonneg ht.1 hv]
    have hsq : 0 < (1 + t * v) ^ 2 := pow_pos hden 2
    exact mul_nonneg ht.1 (inv_nonneg.mpr hsq.le)
  exact integral_nonneg_of_ae hnonneg

lemma continuousOn_stieltjesI (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H) :
    ContinuousOn (stieltjesI H) (Set.Ici (0 : ℝ)) := by
  rcases hH with ⟨C, hC, hHae⟩
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun v : Set.Ici (0 : ℝ) => stieltjesI H (v : ℝ))
  let F : Set.Ici (0 : ℝ) → ℝ → ℝ := fun v t => (1 + t * (v : ℝ))⁻¹
  have hF : (fun v : Set.Ici (0 : ℝ) => stieltjesI H (v : ℝ)) =
      fun v => ∫ t : ℝ, F v t ∂(H : Measure ℝ) := rfl
  rw [hF]
  apply MeasureTheory.continuous_of_dominated
  · intro v
    have hm : Measurable (fun t : ℝ => (1 + t * (v : ℝ))⁻¹) :=
      (measurable_const.add (measurable_id.mul_const _)).inv
    exact hm.aestronglyMeasurable
  · intro v
    filter_upwards [hHae] with t ht
    have htv : 0 ≤ t * (v : ℝ) := mul_nonneg ht.1 v.2
    have hden : 0 < 1 + t * (v : ℝ) := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hden)]
    rw [inv_le_one₀ hden]
    linarith
  · exact integrable_const (1 : ℝ)
  · filter_upwards [hHae] with t ht
    have hcont : Continuous (fun v : Set.Ici (0 : ℝ) => 1 + t * (v : ℝ)) := by fun_prop
    have hne : ∀ v : Set.Ici (0 : ℝ), 1 + t * (v : ℝ) ≠ 0 := by
      intro v
      have htv : 0 ≤ t * (v : ℝ) := mul_nonneg ht.1 v.2
      have hden : 0 < 1 + t * (v : ℝ) := by linarith
      exact hden.ne'
    exact hcont.inv₀ hne

lemma continuousOn_stieltjesJ (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H) :
    ContinuousOn (stieltjesJ H) (Set.Ici (0 : ℝ)) := by
  rcases hH with ⟨C, hC, hHae⟩
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun v : Set.Ici (0 : ℝ) => stieltjesJ H (v : ℝ))
  let F : Set.Ici (0 : ℝ) → ℝ → ℝ :=
    fun v t => t * ((1 + t * (v : ℝ)) ^ 2)⁻¹
  have hF : (fun v : Set.Ici (0 : ℝ) => stieltjesJ H (v : ℝ)) =
      fun v => ∫ t : ℝ, F v t ∂(H : Measure ℝ) := rfl
  rw [hF]
  apply MeasureTheory.continuous_of_dominated
  · intro v
    have h1 : Measurable (fun t : ℝ => 1 + t * (v : ℝ)) :=
      measurable_const.add (measurable_id.mul_const _)
    have hm : Measurable (fun t : ℝ => t * ((1 + t * (v : ℝ)) ^ 2)⁻¹) :=
      measurable_id.mul ((h1.pow_const 2).inv)
    exact hm.aestronglyMeasurable
  · intro v
    filter_upwards [hHae] with t ht
    have htv : 0 ≤ t * (v : ℝ) := mul_nonneg ht.1 v.2
    have hden : 0 < 1 + t * (v : ℝ) := by linarith
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |t| = t := abs_of_nonneg ht.1
    have h2 : |((1 + t * (v : ℝ)) ^ 2)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (pow_pos hden 2))]
      rw [inv_le_one₀ (pow_pos hden 2)]
      nlinarith [hden]
    rw [h1]
    calc
      t * |((1 + t * (v : ℝ)) ^ 2)⁻¹| ≤ t * 1 := mul_le_mul_of_nonneg_left h2 ht.1
      _ = t := mul_one t
      _ ≤ C := ht.2
  · exact integrable_const C
  · filter_upwards [hHae] with t ht
    have hcont : Continuous (fun v : Set.Ici (0 : ℝ) =>
        t * ((1 + t * (v : ℝ)) ^ 2)⁻¹) := by
      have hnum : Continuous (fun v : Set.Ici (0 : ℝ) => 1 + t * (v : ℝ)) := by fun_prop
      have hden : Continuous (fun v : Set.Ici (0 : ℝ) => (1 + t * (v : ℝ)) ^ 2) :=
        hnum.pow 2
      have hne : ∀ v : Set.Ici (0 : ℝ), (1 + t * (v : ℝ)) ^ 2 ≠ 0 := by
        intro v
        have htv : 0 ≤ t * (v : ℝ) := mul_nonneg ht.1 v.2
        have hden' : 0 < 1 + t * (v : ℝ) := by linarith
        exact (pow_pos hden' 2).ne'
      exact continuous_const.mul (hden.inv₀ hne)
    exact hcont

noncomputable def silversteinG (H : ProbabilityMeasure ℝ) (γ lam v : ℝ) : ℝ :=
  v - (γ / lam) * stieltjesI H v + (γ - 1) / lam

lemma silversteinG_strictMono (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) {v₁ v₂ : ℝ}
    (hv₁ : 0 ≤ v₁) (hlt : v₁ < v₂) :
    silversteinG H γ lam v₁ < silversteinG H γ lam v₂ := by
  have hv₂ : 0 ≤ v₂ := le_trans hv₁ hlt.le
  have hanti := stieltjesI_antitone H hH hv₁ hlt.le
  have hγinv : 0 < γ / lam := div_pos hγ hlam
  have hterm : 0 ≤ (γ / lam) * (stieltjesI H v₁ - stieltjesI H v₂) :=
    mul_nonneg hγinv.le (sub_nonneg.mpr hanti)
  unfold silversteinG
  nlinarith

lemma silversteinG_mono (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) {v₁ v₂ : ℝ}
    (hv₁ : 0 ≤ v₁) (hle : v₁ ≤ v₂) :
    silversteinG H γ lam v₁ ≤ silversteinG H γ lam v₂ := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact (silversteinG_strictMono H hH hγ hlam hv₁ hlt).le
  · rw [heq]

lemma silversteinG_continuousOn (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ lam : ℝ} :
    ContinuousOn (fun v => silversteinG H γ lam v) (Set.Ici (0 : ℝ)) := by
  unfold silversteinG
  have hI := continuousOn_stieltjesI H hH
  have h1 : ContinuousOn (fun v : ℝ => (γ / lam) * stieltjesI H v) (Set.Ici (0 : ℝ)) :=
    continuousOn_const.mul hI
  exact (continuousOn_id.sub h1).add continuousOn_const

lemma silversteinG_zero (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    silversteinG H γ lam 0 < 0 := by
  unfold silversteinG
  rw [stieltjesI_zero]
  have hval : (0 : ℝ) - (γ / lam) * 1 + (γ - 1) / lam = -1 / lam := by
    field_simp [hlam.ne']
    ring
  rw [hval]
  have heq : -1 / lam = -(1 / lam) := by ring
  rw [heq]
  exact neg_lt_zero.mpr (div_pos one_pos hlam)

lemma silversteinG_inv_lam_nonneg (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    0 ≤ silversteinG H γ lam (1 / lam) := by
  unfold silversteinG
  have hI := stieltjesI_le_one H hH (v := 1 / lam) (by positivity)
  have hγl : 0 < γ / lam := div_pos hγ hlam
  have hval : (1 / lam) - (γ / lam) * stieltjesI H (1 / lam) + (γ - 1) / lam =
      (γ / lam) * (1 - stieltjesI H (1 / lam)) := by
    field_simp [hlam.ne']
    ring
  rw [hval]
  exact mul_nonneg hγl.le (by linarith)

lemma exists_silversteinG_root (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    ∃ v : ℝ, 0 < v ∧ silversteinG H γ lam v = 0 := by
  have h0 : silversteinG H γ lam 0 < 0 := silversteinG_zero H hH hγ hlam
  have h1 : 0 ≤ silversteinG H γ lam (1 / lam) :=
    silversteinG_inv_lam_nonneg H hH hγ hlam
  have hle : (0 : ℝ) ≤ 1 / lam := le_of_lt (div_pos one_pos hlam)
  have hcont : ContinuousOn (fun v => silversteinG H γ lam v) (Set.Icc 0 (1 / lam)) :=
    (silversteinG_continuousOn H hH).mono (fun v hv => hv.1)
  have h0mem : (0 : ℝ) ∈ Set.Icc (silversteinG H γ lam 0) (silversteinG H γ lam (1 / lam)) :=
    ⟨h0.le, h1⟩
  rcases intermediate_value_Icc hle hcont h0mem with ⟨v, hvIcc, hv0⟩
  refine ⟨v, ?_, hv0⟩
  rcases lt_or_eq_of_le hvIcc.1 with hpos | heq
  · exact hpos
  · exfalso
    rw [← heq] at hv0
    linarith

lemma silversteinG_root_unique (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (h₁ : silversteinG H γ lam v₁ = 0) (h₂ : silversteinG H γ lam v₂ = 0) :
    v₁ = v₂ := by
  rcases lt_trichotomy v₁ v₂ with hlt | heq | hgt
  · have hmono := silversteinG_strictMono H hH hγ hlam hv₁.le hlt
    linarith
  · exact heq
  · have hmono := silversteinG_strictMono H hH hγ hlam hv₂.le hgt
    linarith

lemma exists_unique_silversteinRoot (H : ProbabilityMeasure ℝ)
    (hH : SupportedOnNonnegBounded H) {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    ∃! v : ℝ, 0 < v ∧ silversteinG H γ lam v = 0 := by
  rcases exists_silversteinG_root H hH hγ hlam with ⟨v, hv, hG⟩
  refine ⟨v, ⟨hv, hG⟩, ?_⟩
  intro w hw
  exact silversteinG_root_unique H hH hγ hlam hw.1 hv hw.2 hG

lemma silversteinG_eq_zero_iff (H : ProbabilityMeasure ℝ) {γ lam v : ℝ} :
    silversteinG H γ lam v = 0 ↔
      v = (γ / lam) * stieltjesI H v - (γ - 1) / lam := by
  unfold silversteinG
  constructor <;> intro h <;> linarith

noncomputable def vNeg (H : ProbabilityMeasure ℝ) (γ lam : ℝ) : ℝ := by
  classical
  exact if h : 0 < γ ∧ 0 < lam ∧ SupportedOnNonnegBounded H then
    Classical.choose (exists_unique_silversteinRoot H h.2.2 h.1 h.2.1)
  else 0

lemma vNeg_pos (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) : 0 < vNeg H γ lam := by
  unfold vNeg
  rw [dif_pos ⟨hγ, hlam, hH⟩]
  exact (Classical.choose_spec (exists_unique_silversteinRoot H hH hγ hlam)).1.1

lemma silversteinG_vNeg (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    silversteinG H γ lam (vNeg H γ lam) = 0 := by
  unfold vNeg
  rw [dif_pos ⟨hγ, hlam, hH⟩]
  exact (Classical.choose_spec (exists_unique_silversteinRoot H hH hγ hlam)).1.2

lemma vNeg_eq_fixed (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    vNeg H γ lam = (γ / lam) * stieltjesI H (vNeg H γ lam) - (γ - 1) / lam :=
  (silversteinG_eq_zero_iff H).mp (silversteinG_vNeg H hH hγ hlam)

lemma vNeg_le_inv_lam (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    vNeg H γ lam ≤ 1 / lam := by
  by_contra hgt
  push_neg at hgt
  have hmono : silversteinG H γ lam (1 / lam) < silversteinG H γ lam (vNeg H γ lam) :=
    silversteinG_strictMono H hH hγ hlam (by positivity) hgt
  rw [silversteinG_vNeg H hH hγ hlam] at hmono
  linarith [silversteinG_inv_lam_nonneg H hH hγ hlam]

lemma eq_vNeg_of_fixed (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ lam v : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hv : 0 < v)
    (hfix : v = (γ / lam) * stieltjesI H v - (γ - 1) / lam) :
    v = vNeg H γ lam := by
  have hvG : silversteinG H γ lam v = 0 := (silversteinG_eq_zero_iff H).mpr hfix
  have hG := silversteinG_vNeg H hH hγ hlam
  exact silversteinG_root_unique H hH hγ hlam hv (vNeg_pos H hH hγ hlam) hvG hG

lemma continuousOn_vNeg (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ : ℝ} (hγ : 0 < γ) :
    ContinuousOn (vNeg H γ) (Set.Ioi (0 : ℝ)) := by
  intro lam₀ hlam₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let v₀ := vNeg H γ lam₀
  have hv₀ : 0 < v₀ := vNeg_pos H hH hγ hlam₀
  have hG₀ : silversteinG H γ lam₀ v₀ = 0 := silversteinG_vNeg H hH hγ hlam₀
  let δ : ℝ := min (ε / 2) (v₀ / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  let vlo : ℝ := v₀ - δ
  let vhi : ℝ := v₀ + δ
  have hδv : δ ≤ v₀ / 2 := min_le_right _ _
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hvlo : 0 < vlo := by dsimp [vlo]; linarith
  have hvlo_le : vlo < v₀ := by dsimp [vlo]; linarith
  have hv₀_lt_vhi : v₀ < vhi := by dsimp [vhi]; linarith
  have hGlo_neg : silversteinG H γ lam₀ vlo < 0 := by
    rw [show (0 : ℝ) = silversteinG H γ lam₀ v₀ from hG₀.symm]
    exact silversteinG_strictMono H hH hγ hlam₀ hvlo.le hvlo_le
  have hGhi_pos : 0 < silversteinG H γ lam₀ vhi := by
    rw [show (0 : ℝ) = silversteinG H γ lam₀ v₀ from hG₀.symm]
    exact silversteinG_strictMono H hH hγ hlam₀ hv₀.le hv₀_lt_vhi
  have hcont_lam : ∀ v : ℝ, ContinuousAt (fun lam : ℝ => silversteinG H γ lam v) lam₀ := by
    intro v
    unfold silversteinG
    have hdiv : ContinuousAt (fun lam : ℝ => γ / lam) lam₀ :=
      continuousAt_const.div continuousAt_id hlam₀.ne'
    have h1 : ContinuousAt (fun lam : ℝ => (γ / lam) * stieltjesI H v) lam₀ :=
      hdiv.mul continuousAt_const
    have h2 : ContinuousAt (fun lam : ℝ => (γ - 1) / lam) lam₀ :=
      continuousAt_const.div continuousAt_id hlam₀.ne'
    exact (continuousAt_const.sub h1).add h2
  have hev_lo : ∀ᶠ lam in 𝓝 lam₀, silversteinG H γ lam vlo < 0 :=
    (hcont_lam vlo).eventually (eventually_lt_nhds hGlo_neg)
  have hev_hi : ∀ᶠ lam in 𝓝 lam₀, 0 < silversteinG H γ lam vhi :=
    (hcont_lam vhi).eventually (eventually_gt_nhds hGhi_pos)
  have hev : ∀ᶠ lam in 𝓝 lam₀, silversteinG H γ lam vlo < 0 ∧ 0 < silversteinG H γ lam vhi :=
    hev_lo.and hev_hi
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨η, hη, hηprop⟩
  refine ⟨min η δ, lt_min hη hδ, ?_⟩
  intro lam hlamI hdist
  have hlampos : 0 < lam := hlamI
  have hlamclose : dist lam lam₀ < η := lt_of_lt_of_le hdist (min_le_left _ _)
  have hprop := hηprop hlamclose
  have hglo : silversteinG H γ lam vlo < 0 := hprop.1
  have hghi : 0 < silversteinG H γ lam vhi := hprop.2
  have hvpos : 0 < vNeg H γ lam := vNeg_pos H hH hγ hlampos
  have hGroot : silversteinG H γ lam (vNeg H γ lam) = 0 := silversteinG_vNeg H hH hγ hlampos
  have hgt_lo : vlo < vNeg H γ lam := by
    by_contra hle
    push_neg at hle
    have hmono : silversteinG H γ lam (vNeg H γ lam) ≤ silversteinG H γ lam vlo :=
      silversteinG_mono H hH hγ hlampos hvpos.le hle
    linarith
  have hlt_hi : vNeg H γ lam < vhi := by
    by_contra hle
    push_neg at hle
    have hmono : silversteinG H γ lam vhi ≤ silversteinG H γ lam (vNeg H γ lam) :=
      silversteinG_mono H hH hγ hlampos (by dsimp [vhi]; linarith) hle
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> dsimp [vlo, vhi] at hgt_lo hlt_hi <;> linarith

noncomputable def vPrime (H : ProbabilityMeasure ℝ) (γ lam : ℝ) : ℝ :=
  vNeg H γ lam / (lam + γ * stieltjesJ H (vNeg H γ lam))

noncomputable def Rlim (H : ProbabilityMeasure ℝ) (γ α2 lam : ℝ) : ℝ :=
  Rlambda γ α2 (vNeg H γ lam) (vPrime H γ lam) lam

lemma continuousOn_stieltjesJ_comp_vNeg (H : ProbabilityMeasure ℝ)
    (hH : SupportedOnNonnegBounded H) {γ : ℝ} (hγ : 0 < γ) :
    ContinuousOn (fun lam => stieltjesJ H (vNeg H γ lam)) (Set.Ioi (0 : ℝ)) := by
  have hcomp := (continuousOn_stieltjesJ H hH).comp (continuousOn_vNeg H hH hγ)
    (by
      intro lam hlam
      have hv : 0 < vNeg H γ lam := vNeg_pos H hH hγ hlam
      exact hv.le)
  exact hcomp

lemma continuousOn_vPrime (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ : ℝ} (hγ : 0 < γ) :
    ContinuousOn (vPrime H γ) (Set.Ioi (0 : ℝ)) := by
  have hv := continuousOn_vNeg H hH hγ
  have hJ := continuousOn_stieltjesJ_comp_vNeg H hH hγ
  have hden : ContinuousOn (fun lam => lam + γ * stieltjesJ H (vNeg H γ lam))
      (Set.Ioi (0 : ℝ)) := continuousOn_id.add (continuousOn_const.mul hJ)
  have hne : ∀ lam ∈ Set.Ioi (0 : ℝ), lam + γ * stieltjesJ H (vNeg H γ lam) ≠ 0 := by
    intro lam hlam
    have hlampos : 0 < lam := hlam
    have hvpos : 0 < vNeg H γ lam := vNeg_pos H hH hγ hlampos
    have hJnonneg : 0 ≤ stieltjesJ H (vNeg H γ lam) :=
      stieltjesJ_nonneg H hH hvpos.le
    have hγJ : 0 ≤ γ * stieltjesJ H (vNeg H γ lam) := mul_nonneg hγ.le hJnonneg
    have : 0 < lam + γ * stieltjesJ H (vNeg H γ lam) := by linarith
    exact this.ne'
  exact hv.div hden hne

lemma continuousOn_Rlim (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ α2 : ℝ} (hγ : 0 < γ) :
    ContinuousOn (Rlim H γ α2) (Set.Ioi (0 : ℝ)) := by
  unfold Rlim Rlambda
  have hv := continuousOn_vNeg H hH hγ
  have hvp := continuousOn_vPrime H hH hγ
  have hlam : ContinuousOn (fun lam : ℝ => lam) (Set.Ioi (0 : ℝ)) := continuousOn_id
  have hvne : ∀ lam ∈ Set.Ioi (0 : ℝ), vNeg H γ lam ≠ 0 :=
    fun lam hlam => (vNeg_pos H hH hγ hlam).ne'
  have hprod_ne : ∀ lam ∈ Set.Ioi (0 : ℝ), lam * vNeg H γ lam ≠ 0 :=
    fun lam hlam => mul_ne_zero hlam.ne' (hvne lam hlam)
  have hden : ContinuousOn (fun lam : ℝ => lam * vNeg H γ lam) (Set.Ioi (0 : ℝ)) :=
    hlam.mul hv
  have h1 : ContinuousOn (fun lam : ℝ => 1 / (lam * vNeg H γ lam)) (Set.Ioi (0 : ℝ)) :=
    continuousOn_const.div hden hprod_ne
  have h2 : ContinuousOn (fun lam : ℝ => lam * α2 / γ - 1) (Set.Ioi (0 : ℝ)) :=
    ((hlam.mul continuousOn_const).div_const γ).sub continuousOn_const
  have h3 : ContinuousOn (fun lam : ℝ => 1 - lam * vPrime H γ lam / vNeg H γ lam)
      (Set.Ioi (0 : ℝ)) := by
    have hnum : ContinuousOn (fun lam : ℝ => lam * vPrime H γ lam) (Set.Ioi (0 : ℝ)) :=
      hlam.mul hvp
    have hquot := hnum.div hv hvne
    exact continuousOn_const.sub hquot
  exact h1.mul (continuousOn_const.add (h2.mul h3))

lemma Rlim_eq_risk_limit (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ α2 lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    Rlim H γ α2 lam =
      1 + γ * kappa γ (vNeg H γ) lam +
        lam * (lam * α2 - γ) *
          ((vNeg H γ lam - lam * vPrime H γ lam) / (γ * (lam * vNeg H γ lam) ^ 2)) := by
  unfold Rlim kappa
  rw [Rlambda_eq_kappa_route (ne_of_gt hγ) (ne_of_gt hlam)
    (ne_of_gt (vNeg_pos H hH hγ hlam))]
  ring

lemma Rlim_eq_paper_formula (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ α2 lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    Rlim H γ α2 lam =
      (1 / (lam * vNeg H γ lam)) *
        (1 + (lam * α2 / γ - 1) * (1 - lam * vPrime H γ lam / vNeg H γ lam)) := rfl

lemma part1_limit_eq (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ α2 : ℝ} (hγ : 0 < γ) (hα2 : 0 < α2) :
    1 + γ * kappa γ (vNeg H γ) (γ / α2) =
      1 / ((γ / α2) * vNeg H γ (γ / α2)) := by
  have hlam : 0 < γ / α2 := div_pos hγ hα2
  exact one_add_gamma_kappa_eq (ne_of_gt hγ) (ne_of_gt hlam)
    (ne_of_gt (vNeg_pos H hH hγ hlam))

section StieltjesDerivative

lemma exists_slope_of_hasDerivAt_nhds {f f' : ℝ → ℝ} {x₀ u c : ℝ}
    (hderiv : ∀ x, |x - x₀| < c → HasDerivAt f (f' x) x)
    (hu : |u - x₀| < c) (hne : u ≠ x₀) :
    ∃ z, |z - x₀| < c ∧ f' z = (f u - f x₀) / (u - x₀) := by
  have hcont : ContinuousOn f (Set.Ioo (x₀ - c) (x₀ + c)) := by
    intro x hx
    have hdist : |x - x₀| < c := by
      rw [abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    exact (hderiv x hdist).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hu_low : x₀ - c < u := by
      have := (abs_lt.mp hu).1
      linarith
    have hsub : Set.Icc u x₀ ⊆ Set.Ioo (x₀ - c) (x₀ + c) := by
      intro x hx
      constructor
      · linarith [hx.1]
      · linarith [hx.2]
    have hff' : ∀ x ∈ Set.Ioo u x₀, HasDerivAt f (f' x) x := by
      intro x hx
      have hxdist : |x - x₀| < c := by
        have : x₀ - c < x := by linarith [hu_low, hx.1]
        have : x < x₀ := hx.2
        have hneg : x - x₀ < 0 := by linarith
        rw [abs_of_neg hneg]
        linarith
      exact hderiv x hxdist
    have hcont_sub : ContinuousOn f (Set.Icc u x₀) := hcont.mono hsub
    rcases exists_hasDerivAt_eq_slope (f := f) (f' := f') (a := u) (b := x₀) hlt
        hcont_sub hff' with ⟨z, hz, hz_eq⟩
    refine ⟨z, ?_, ?_⟩
    · have hz1 : z < x₀ := hz.2
      have hz2 : x₀ - c < z := by linarith [hu_low, hz.1]
      rw [abs_of_neg (by linarith)]
      linarith
    · rw [hz_eq]
      have hx0 : x₀ - u ≠ 0 := by linarith
      have hu0 : u - x₀ ≠ 0 := by linarith
      field_simp [hx0, hu0]
      ring
  · have hu_hi : u < x₀ + c := by
      linarith [(abs_lt.mp hu).2]
    have hsub : Set.Icc x₀ u ⊆ Set.Ioo (x₀ - c) (x₀ + c) := by
      intro x hx
      constructor
      · linarith [hx.1]
      · linarith [hx.2]
    have hff' : ∀ x ∈ Set.Ioo x₀ u, HasDerivAt f (f' x) x := by
      intro x hx
      have hxdist : |x - x₀| < c := by
        have : x₀ < x := hx.1
        have : x < u := hx.2
        rw [abs_of_pos (by linarith)]
        linarith
      exact hderiv x hxdist
    have hcont_sub : ContinuousOn f (Set.Icc x₀ u) := hcont.mono hsub
    rcases exists_hasDerivAt_eq_slope (f := f) (f' := f') (a := x₀) (b := u) hgt
        hcont_sub hff' with ⟨z, hz, hz_eq⟩
    refine ⟨z, ?_, hz_eq⟩
    have hz1 : x₀ < z := hz.1
    have hz2 : z ≤ u := hz.2.le
    rw [abs_of_pos (by linarith)]
    linarith

lemma tendsto_slope_of_hasDerivAt_eventually {f f' : ℝ → ℝ} {x₀ : ℝ}
    (hderiv : ∀ᶠ x in 𝓝 x₀, HasDerivAt f (f' x) x)
    (hf' : ContinuousAt f' x₀) :
    Tendsto (fun y => (f y - f x₀) / (y - x₀)) (𝓝[≠] x₀) (𝓝 (f' x₀)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rcases Metric.continuousAt_iff.mp hf' ε hε with ⟨δ₁, hδ₁, hδ₁prop⟩
  rw [Metric.eventually_nhds_iff] at hderiv
  rcases hderiv with ⟨δ₂, hδ₂, hδ₂prop⟩
  let c : ℝ := min δ₁ δ₂
  have hc : 0 < c := lt_min hδ₁ hδ₂
  refine ⟨c, hc, ?_⟩
  intro y hy_ne hdist
  have hne : y ≠ x₀ := hy_ne
  have hy_abs : |y - x₀| < c := by simpa [Real.dist_eq] using hdist
  have hderiv_on : ∀ x, |x - x₀| < c → HasDerivAt f (f' x) x := by
    intro x hx
    exact hδ₂prop (lt_of_lt_of_le hx (min_le_right _ _))
  rcases exists_slope_of_hasDerivAt_nhds hderiv_on hy_abs hne with ⟨z, hz_abs, hz_eq⟩
  have hz_close : dist (f' z) (f' x₀) < ε :=
    hδ₁prop (lt_of_lt_of_le hz_abs (min_le_left _ _))
  rw [← hz_eq]
  simpa [Real.dist_eq] using hz_close

lemma hasDerivAt_stieltjesI (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {v : ℝ} (hv : 0 < v) :
    HasDerivAt (stieltjesI H) (-stieltjesJ H v) v := by
  rcases hH with ⟨C, hC, hHae⟩
  let s : Set ℝ := Set.Ioo (v / 2) (2 * v)
  have hsv : s ∈ 𝓝 v := Ioo_mem_nhds (by linarith) (by linarith)
  let F : ℝ → ℝ → ℝ := fun x t => (1 + t * x)⁻¹
  let F' : ℝ → ℝ → ℝ := fun x t => -(t * ((1 + t * x) ^ 2)⁻¹)
  have hF_meas : ∀ᶠ x in 𝓝 v, AEStronglyMeasurable (F x) (H : Measure ℝ) := by
    apply Eventually.of_forall
    intro x
    have hm : Measurable (fun t : ℝ => (1 + t * x)⁻¹) :=
      (measurable_const.add (measurable_id.mul_const x)).inv
    exact hm.aestronglyMeasurable
  have hF_int : Integrable (F v) (H : Measure ℝ) :=
    integrable_stieltjesI_of_nonneg H ⟨C, hC, hHae⟩ hv.le
  have hF'_meas : AEStronglyMeasurable (F' v) (H : Measure ℝ) := by
    have h1 : Measurable (fun t : ℝ => 1 + t * v) :=
      measurable_const.add (measurable_id.mul_const v)
    have hm : Measurable (fun t : ℝ => -(t * ((1 + t * v) ^ 2)⁻¹)) :=
      (measurable_id.mul ((h1.pow_const 2).inv)).neg
    exact hm.aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂(H : Measure ℝ), ∀ x ∈ s, ‖F' x t‖ ≤ C := by
    filter_upwards [hHae] with t ht
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    have htv : 0 ≤ t * x := mul_nonneg ht.1 hxpos.le
    have hden : 0 < 1 + t * x := by linarith
    have hnorm : ‖F' x t‖ = t * ((1 + t * x) ^ 2)⁻¹ := by
      dsimp [F']
      rw [abs_neg]
      have hnonneg : 0 ≤ t * ((1 + t * x) ^ 2)⁻¹ := by
        exact mul_nonneg ht.1 (inv_nonneg.mpr (pow_pos hden 2).le)
      rw [abs_of_nonneg hnonneg]
    calc
      ‖F' x t‖ = t * ((1 + t * x) ^ 2)⁻¹ := hnorm
      _ ≤ t * 1 := by
        apply mul_le_mul_of_nonneg_left _ ht.1
        rw [inv_le_one₀ (pow_pos hden 2)]
        nlinarith [hden]
      _ = t := mul_one t
      _ ≤ C := ht.2
  have h_bound_int : Integrable (fun _ : ℝ => C) (H : Measure ℝ) := integrable_const C
  have h_diff : ∀ᵐ t ∂(H : Measure ℝ), ∀ x ∈ s,
      HasDerivAt (fun y : ℝ => F y t) (F' x t) x := by
    filter_upwards [hHae] with t ht
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    have htv : 0 ≤ t * x := mul_nonneg ht.1 hxpos.le
    have hden : 1 + t * x ≠ 0 := by linarith
    have hlin : HasDerivAt (fun y : ℝ => 1 + t * y) t x := by
      have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
      have h2 : HasDerivAt (fun y : ℝ => t * y) t x := by
        simpa using (hasDerivAt_id x).const_mul t
      convert h1.add h2 using 1 <;> simp
    have hinv := hlin.inv hden
    have hfun : (fun y : ℝ => F y t) = fun y => (1 + t * y)⁻¹ := rfl
    rw [hfun]
    convert hinv using 1
    dsimp [F']
    rw [div_eq_mul_inv, neg_mul]
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (H : Measure ℝ)) (F := F) (F' := F') (x₀ := v) (s := s)
    (bound := fun _ => C) hsv hF_meas hF_int hF'_meas h_bound h_bound_int h_diff
  have h_int_eq : (∫ t, F' v t ∂(H : Measure ℝ)) = -stieltjesJ H v := by
    dsimp [F', stieltjesJ]
    rw [integral_neg]
  have hfun_eq : (fun x : ℝ => ∫ t, F x t ∂(H : Measure ℝ)) = stieltjesI H := rfl
  rw [hfun_eq, h_int_eq] at hres
  exact hres.2

lemma silversteinG_eq_at_root (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ lam₀ : ℝ} (hγ : 0 < γ) (hlam₀ : 0 < lam₀)
    {lam : ℝ} (hlam : lam ≠ 0) :
    silversteinG H γ lam (vNeg H γ lam₀) =
      vNeg H γ lam₀ * (1 - lam₀ / lam) := by
  let v₀ := vNeg H γ lam₀
  have hfix := vNeg_eq_fixed H hH hγ hlam₀
  have hkey : (γ - 1) - γ * stieltjesI H v₀ = -lam₀ * v₀ := by
    have h := congrArg (fun x => lam₀ * x) hfix
    dsimp [v₀] at h ⊢
    field_simp [ne_of_gt hlam₀] at h
    linarith
  unfold silversteinG
  have hrewrite : v₀ - (γ / lam) * stieltjesI H v₀ + (γ - 1) / lam =
      v₀ + ((γ - 1) - γ * stieltjesI H v₀) / lam := by
    field_simp [hlam]
    ring
  rw [hrewrite, hkey]
  field_simp [hlam]
  ring

lemma vNeg_ne_of_ne (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ lam₀ lam : ℝ} (hγ : 0 < γ) (hlam₀ : 0 < lam₀) (hlam : 0 < lam)
    (hne : lam ≠ lam₀) : vNeg H γ lam ≠ vNeg H γ lam₀ := by
  intro heq
  let v₀ := vNeg H γ lam₀
  have hv₀ : 0 < v₀ := vNeg_pos H hH hγ hlam₀
  have hGlam : silversteinG H γ lam v₀ = 0 := by
    dsimp [v₀]
    rw [← heq]
    exact silversteinG_vNeg H hH hγ hlam
  have hrewrite := silversteinG_eq_at_root H hH hγ hlam₀ hlam.ne'
  rw [hrewrite] at hGlam
  have hzero : 1 - lam₀ / lam = 0 := by
    rcases mul_eq_zero.mp hGlam with h | h
    · exact absurd h hv₀.ne'
    · exact h
  field_simp [hlam.ne'] at hzero
  exact hne (by linarith)

lemma slope_vNeg_eq (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ lam₀ lam : ℝ} (hγ : 0 < γ) (hlam₀ : 0 < lam₀) (hlam : 0 < lam)
    (hne : lam ≠ lam₀) :
    (vNeg H γ lam - vNeg H γ lam₀) / (lam - lam₀) =
      - (vNeg H γ lam₀ / lam) /
        (1 - (γ / lam) *
          ((stieltjesI H (vNeg H γ lam) - stieltjesI H (vNeg H γ lam₀)) /
            (vNeg H γ lam - vNeg H γ lam₀))) := by
  let v := vNeg H γ lam
  let v₀ := vNeg H γ lam₀
  have hvv₀ : v ≠ v₀ := vNeg_ne_of_ne H hH hγ hlam₀ hlam hne
  have hΔv : v - v₀ ≠ 0 := sub_ne_zero.mpr hvv₀
  have hΔlam : lam - lam₀ ≠ 0 := sub_ne_zero.mpr hne
  have hv₀ne : v₀ ≠ 0 := (vNeg_pos H hH hγ hlam₀).ne'
  have h1 : silversteinG H γ lam v = 0 := silversteinG_vNeg H hH hγ hlam
  have h2 : silversteinG H γ lam v₀ = v₀ * (1 - lam₀ / lam) :=
    silversteinG_eq_at_root H hH hγ hlam₀ hlam.ne'
  have hdiff : (v - v₀) - (γ / lam) * (stieltjesI H v - stieltjesI H v₀) =
      -v₀ * (1 - lam₀ / lam) := by
    unfold silversteinG at h1 h2
    linarith
  have hdiff' : (v - v₀) - (γ / lam) * (stieltjesI H v - stieltjesI H v₀) =
      -(v₀ * (lam - lam₀) / lam) := by
    rw [hdiff]
    field_simp [hlam.ne']
    try ring
  have hB : 1 - (γ / lam) * ((stieltjesI H v - stieltjesI H v₀) / (v - v₀)) =
      ((v - v₀) - (γ / lam) * (stieltjesI H v - stieltjesI H v₀)) / (v - v₀) := by
    field_simp [hΔv]
    try ring
  rw [hB, hdiff']
  field_simp [hlam.ne', hΔv, hΔlam, hv₀ne]
  ring

lemma continuousAt_stieltjesJ (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {v : ℝ} (hv : 0 < v) : ContinuousAt (stieltjesJ H) v :=
  (continuousOn_stieltjesJ H hH).continuousAt (Ici_mem_nhds hv)

lemma tendsto_vNeg_punctured (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ lam₀ : ℝ} (hγ : 0 < γ) (hlam₀ : 0 < lam₀) :
    Tendsto (vNeg H γ) (𝓝[≠] lam₀) (𝓝[≠] (vNeg H γ lam₀)) := by
  have hcont : ContinuousAt (vNeg H γ) lam₀ :=
    (continuousOn_vNeg H hH hγ).continuousAt (Ioi_mem_nhds hlam₀)
  rw [tendsto_nhdsWithin_iff]
  refine ⟨hcont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlam₀), self_mem_nhdsWithin]
    with lam hlam hne
  exact vNeg_ne_of_ne H hH hγ hlam₀ hlam hne

lemma hasDerivAt_vNeg (H : ProbabilityMeasure ℝ) (hH : SupportedOnNonnegBounded H)
    {γ lam₀ : ℝ} (hγ : 0 < γ) (hlam₀ : 0 < lam₀) :
    HasDerivAt (fun lam => vNeg H γ lam) (-(vPrime H γ lam₀)) lam₀ := by
  let v₀ := vNeg H γ lam₀
  have hv₀ : 0 < v₀ := vNeg_pos H hH hγ hlam₀
  have hJcont : ContinuousAt (stieltjesJ H) v₀ := continuousAt_stieltjesJ H hH hv₀
  have hI_deriv : ∀ᶠ y in 𝓝 v₀, HasDerivAt (stieltjesI H) (-stieltjesJ H y) y := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < v₀ from hv₀)] with y hy
    exact hasDerivAt_stieltjesI H hH hy
  have hI_slope : Tendsto
      (fun y : ℝ => (stieltjesI H y - stieltjesI H v₀) / (y - v₀))
      (𝓝[≠] v₀) (𝓝 (-stieltjesJ H v₀)) :=
    tendsto_slope_of_hasDerivAt_eventually hI_deriv hJcont.neg
  have hv_punct : Tendsto (vNeg H γ) (𝓝[≠] lam₀) (𝓝[≠] v₀) :=
    tendsto_vNeg_punctured H hH hγ hlam₀
  have hq_comp : Tendsto
      (fun lam : ℝ =>
        (stieltjesI H (vNeg H γ lam) - stieltjesI H v₀) /
          (vNeg H γ lam - v₀))
      (𝓝[≠] lam₀) (𝓝 (-stieltjesJ H v₀)) := by
    simpa [Function.comp_def] using hI_slope.comp hv_punct
  have hlam_tend : Tendsto (fun lam : ℝ => lam) (𝓝[≠] lam₀) (𝓝 lam₀) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hγ_over : Tendsto (fun lam : ℝ => γ / lam) (𝓝[≠] lam₀) (𝓝 (γ / lam₀)) :=
    (continuousAt_const.div continuousAt_id hlam₀.ne').tendsto.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun lam : ℝ => -(v₀ / lam)) (𝓝[≠] lam₀) (𝓝 (-(v₀ / lam₀))) :=
    ((continuousAt_const.div continuousAt_id hlam₀.ne').neg).tendsto.mono_left
      nhdsWithin_le_nhds
  have hden : Tendsto
      (fun lam : ℝ =>
        1 - (γ / lam) *
          ((stieltjesI H (vNeg H γ lam) - stieltjesI H v₀) /
            (vNeg H γ lam - v₀)))
      (𝓝[≠] lam₀) (𝓝 (1 - (γ / lam₀) * (-stieltjesJ H v₀))) :=
    tendsto_const_nhds.sub (hγ_over.mul hq_comp)
  have hJnonneg : 0 ≤ stieltjesJ H v₀ := stieltjesJ_nonneg H hH hv₀.le
  have hprod_nonneg : 0 ≤ (γ / lam₀) * stieltjesJ H v₀ :=
    mul_nonneg (div_pos hγ hlam₀).le hJnonneg
  have hden_pos : 0 < 1 - (γ / lam₀) * (-stieltjesJ H v₀) := by
    have hrew : 1 - (γ / lam₀) * (-stieltjesJ H v₀) =
        1 + (γ / lam₀) * stieltjesJ H v₀ := by ring
    rw [hrew]
    linarith
  have hden_ne : 1 - (γ / lam₀) * (-stieltjesJ H v₀) ≠ 0 := hden_pos.ne'
  have hlim_rhs : Tendsto
      (fun lam : ℝ =>
        -(v₀ / lam) /
          (1 - (γ / lam) *
            ((stieltjesI H (vNeg H γ lam) - stieltjesI H v₀) /
              (vNeg H γ lam - v₀))))
      (𝓝[≠] lam₀) (𝓝 (-(v₀ / lam₀) / (1 - (γ / lam₀) * (-stieltjesJ H v₀)))) :=
    hnum.div hden hden_ne
  have hlim_eq : -(v₀ / lam₀) / (1 - (γ / lam₀) * (-stieltjesJ H v₀)) =
      -(vPrime H γ lam₀) := by
    dsimp [v₀, vPrime]
    have hJ : 0 ≤ stieltjesJ H (vNeg H γ lam₀) :=
      stieltjesJ_nonneg H hH (vNeg_pos H hH hγ hlam₀).le
    have hden0 : lam₀ + γ * stieltjesJ H (vNeg H γ lam₀) ≠ 0 := by
      have : 0 < lam₀ + γ * stieltjesJ H (vNeg H γ lam₀) := by
        nlinarith [mul_nonneg hγ.le hJ]
      exact this.ne'
    field_simp [hlam₀.ne', hden0]
    ring
  have hrhs_lim : Tendsto
      (fun lam : ℝ =>
        -(v₀ / lam) /
          (1 - (γ / lam) *
            ((stieltjesI H (vNeg H γ lam) - stieltjesI H v₀) /
              (vNeg H γ lam - v₀))))
      (𝓝[≠] lam₀) (𝓝 (-(vPrime H γ lam₀))) := by
    rw [← hlim_eq]
    exact hlim_rhs
  have hslope_ev : ∀ᶠ lam in 𝓝[≠] lam₀,
      slope (fun x : ℝ => vNeg H γ x) lam₀ lam =
        -(v₀ / lam) /
          (1 - (γ / lam) *
            ((stieltjesI H (vNeg H γ lam) - stieltjesI H v₀) /
              (vNeg H γ lam - v₀))) := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlam₀), self_mem_nhdsWithin]
      with lam hlam hne
    rw [slope_def_field]
    exact slope_vNeg_eq H hH hγ hlam₀ hlam hne
  have hslope_tend : Tendsto (slope (fun x : ℝ => vNeg H γ x) lam₀)
      (𝓝[≠] lam₀) (𝓝 (-(vPrime H γ lam₀))) :=
    Tendsto.congr' (hslope_ev.mono fun _ hx => hx.symm) hrhs_lim
  exact hasDerivAt_iff_tendsto_slope.mpr hslope_tend

end StieltjesDerivative

end StieltjesTransform

end RidgeRMT
