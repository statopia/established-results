import CLT

open MeasureTheory Measure ProbabilityTheory Filter
open scoped Topology BigOperators ENNReal NNReal

namespace LocalPolyDensity

noncomputable section

set_option maxHeartbeats 1000000

/-! ### Elementary closure properties of convergence in measure -/

lemma tendstoInMeasure_zero_of_pointwise_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ n ω, X n ω = 0) :
    TendstoInMeasure μ X atTop (fun _ => 0) := by
  intro ε hε
  have hset : ∀ n, {ω : Ω | ε ≤ edist (X n ω) (0 : ℝ)} = ∅ := by
    intro n
    ext ω
    simp [hX n ω, edist_self, hε.not_ge]
  simp_rw [hset]
  simp

lemma tendstoInMeasure_add_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : ℕ → Ω → ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ => 0))
    (hY : TendstoInMeasure μ Y atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => X n ω + Y n ω) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hX hY ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hsum := (hX (ε / 2) hε2).add (hY (ε / 2) hε2)
  rw [add_zero] at hsum
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) hsum
  have hsub : {ω | ε ≤ ‖(X n ω + Y n ω) - (0 : ℝ)‖} ⊆
      {ω | ε / 2 ≤ ‖X n ω - (0 : ℝ)‖} ∪ {ω | ε / 2 ≤ ‖Y n ω - (0 : ℝ)‖} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, sub_zero] at hω ⊢
    by_contra hnot
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hnot
    have hnorm : ‖X n ω + Y n ω‖ ≤ ‖X n ω‖ + ‖Y n ω‖ := norm_add_le _ _
    linarith [hnot.1, hnot.2]
  calc
    μ.real {ω | ε ≤ ‖(X n ω + Y n ω) - (0 : ℝ)‖}
        ≤ μ.real ({ω | ε / 2 ≤ ‖X n ω - (0 : ℝ)‖} ∪
            {ω | ε / 2 ≤ ‖Y n ω - (0 : ℝ)‖}) := measureReal_mono hsub
    _ ≤ μ.real {ω | ε / 2 ≤ ‖X n ω - (0 : ℝ)‖} +
          μ.real {ω | ε / 2 ≤ ‖Y n ω - (0 : ℝ)‖} := measureReal_union_le _ _

lemma tendstoInMeasure_const_mul_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (c : ℝ) {X : ℕ → Ω → ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => c * X n ω) atTop (fun _ => 0) := by
  by_cases hc : c = 0
  · subst c
    exact tendstoInMeasure_zero_of_pointwise_zero (fun _ _ => zero_mul _)
  · rw [tendstoInMeasure_iff_measureReal_norm] at hX ⊢
    intro ε hε
    have hcpos : 0 < |c| := abs_pos.mpr hc
    have hδpos : 0 < ε / |c| := div_pos hε hcpos
    have hXlim := hX (ε / |c|) hδpos
    refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) hXlim
    have hsub : {ω | ε ≤ ‖c * X n ω - (0 : ℝ)‖} ⊆
        {ω | ε / |c| ≤ ‖X n ω - (0 : ℝ)‖} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, sub_zero] at hω ⊢
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hω
      rw [Real.norm_eq_abs]
      rw [div_le_iff₀ hcpos]
      calc
        ε ≤ |c| * |X n ω| := hω
        _ = |X n ω| * |c| := mul_comm _ _
    exact measureReal_mono hsub

lemma tendstoInMeasure_neg_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => -X n ω) atTop (fun _ => 0) := by
  have h := tendstoInMeasure_const_mul_zero (-1) hX
  simpa using h

lemma tendstoInMeasure_sub_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : ℕ → Ω → ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ => 0))
    (hY : TendstoInMeasure μ Y atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => X n ω - Y n ω) atTop (fun _ => 0) := by
  have h := tendstoInMeasure_add_zero hX (tendstoInMeasure_neg_zero hY)
  simpa [sub_eq_add_neg] using h

lemma tendstoInMeasure_sum_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (s : Finset ι)
    {X : ι → ℕ → Ω → ℝ}
    (hX : ∀ i ∈ s, TendstoInMeasure μ (X i) atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => ∑ i ∈ s, X i n ω) atTop (fun _ => 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact tendstoInMeasure_zero_of_pointwise_zero (fun _ _ => by simp)
  | insert a s ha ih =>
      have haX : TendstoInMeasure μ (X a) atTop (fun _ => 0) :=
        hX a (Finset.mem_insert_self a s)
      have hsX : TendstoInMeasure μ (fun n ω => ∑ i ∈ s, X i n ω) atTop (fun _ => 0) :=
        ih (fun i hi => hX i (Finset.mem_insert_of_mem hi))
      have hadd := tendstoInMeasure_add_zero haX hsX
      simpa [Finset.sum_insert ha] using hadd

lemma tendstoInMeasure_of_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n _ => c n) atTop (fun _ => 0) := by
  refine tendstoInMeasure_of_tendsto_ae (μ := μ) ?_ ?_
  · intro n
    exact measurable_const.aestronglyMeasurable
  · filter_upwards with ω
    exact hc

lemma tendstoInMeasure_zero_mul_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {c : ℕ → ℝ} {C : ℝ}
    (hC0 : 0 ≤ C) (hX : TendstoInMeasure μ X atTop (fun _ => 0))
    (hc : ∀ᶠ n in atTop, |c n| ≤ C) :
    TendstoInMeasure μ (fun n ω => c n * X n ω) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hX ⊢
  intro ε hε
  by_cases hC : C = 0
  · subst C
    have hset_event : ∀ᶠ n in atTop,
        {ω : Ω | ε ≤ ‖c n * X n ω - (0 : ℝ)‖} = ∅ := by
      filter_upwards [hc] with n hn
      have hcn : c n = 0 := abs_eq_zero.mp (le_antisymm hn (abs_nonneg _))
      ext ω
      simp [hcn, hε.not_ge]
    have hfun : (fun n => μ.real {ω : Ω | ε ≤ ‖c n * X n ω - (0 : ℝ)‖}) =ᶠ[atTop]
        fun _ => (0 : ℝ) := by
      filter_upwards [hset_event] with n hn
      have hset_abs : {ω : Ω | ε ≤ |c n| * |X n ω|} = ∅ := by
        simpa [norm_mul, Real.norm_eq_abs] using hn
      simp [hset_abs]
    rw [tendsto_congr' hfun]
    exact tendsto_const_nhds
  · have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hC)
    have hδpos : 0 < ε / C := div_pos hε hCpos
    have hXlim := hX (ε / C) hδpos
    refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ hXlim
    filter_upwards [hc] with n hcn
    have hsub : {ω | ε ≤ ‖c n * X n ω - (0 : ℝ)‖} ⊆
        {ω | ε / C ≤ ‖X n ω - (0 : ℝ)‖} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, sub_zero] at hω ⊢
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hω
      rw [Real.norm_eq_abs]
      have hcn_le : |c n| ≤ C := hcn
      have hmul : |c n| * |X n ω| ≤ C * |X n ω| :=
        mul_le_mul_of_nonneg_right hcn_le (abs_nonneg _)
      rw [div_le_iff₀ hCpos]
      calc
        ε ≤ |c n| * |X n ω| := hω
        _ ≤ C * |X n ω| := hmul
        _ = |X n ω| * C := mul_comm _ _
    exact measureReal_mono hsub

lemma variance_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    variance g μ ≤ ∫ ω, (g ω) ^ 2 ∂μ := by
  rw [ProbabilityTheory.variance_eq_sub hg]
  exact sub_le_self _ (sq_nonneg _)

lemma tendstoInMeasure_zero_mul_of_L2_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : ℕ → Ω → ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ => 0))
    (hY2 : ∀ n, Integrable (fun ω => (Y n ω) ^ 2) μ)
    (hY : ∃ C ≥ 0, ∀ n, ∫ ω, (Y n ω) ^ 2 ∂μ ≤ C) :
    TendstoInMeasure μ (fun n ω => X n ω * Y n ω) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hX ⊢
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨C, hC0, hYC⟩ := hY
  let M : ℝ := Real.sqrt (4 * C / δ) + 1
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hCbound : C / M ^ 2 ≤ δ / 4 := by
    have hnonneg : 0 ≤ 4 * C / δ := div_nonneg (mul_nonneg (by norm_num) hC0) hδ.le
    have hsqrt_le : Real.sqrt (4 * C / δ) ≤ M := by dsimp [M]; linarith
    have hsq : 4 * C / δ ≤ M ^ 2 := by
      calc
        4 * C / δ = (Real.sqrt (4 * C / δ)) ^ 2 := (Real.sq_sqrt hnonneg).symm
        _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    have h4C_le : 4 * C ≤ δ * M ^ 2 := by
      rw [div_le_iff₀ hδ] at hsq
      simpa [mul_comm] using hsq
    rw [div_le_iff₀ (sq_pos_of_pos hMpos)]
    nlinarith
  have hXlim := hX (ε / (2 * M)) (by positivity)
  have hXev : ∀ᶠ n in atTop,
      μ.real {ω | ε / (2 * M) ≤ ‖X n ω - (0 : ℝ)‖} < δ / 4 :=
    hXlim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 4))
  filter_upwards [hXev] with n hXn
  have hmarkov : μ.real {ω | M ≤ |Y n ω|} ≤ δ / 4 := by
    have hnn : 0 ≤ᵐ[μ] fun ω => (Y n ω) ^ 2 := ae_of_all _ fun _ => sq_nonneg _
    have hm := mul_meas_ge_le_integral_of_nonneg hnn (hY2 n) (M ^ 2)
    have hset : {ω | M ≤ |Y n ω|} = {ω | M ^ 2 ≤ (Y n ω) ^ 2} := by
      ext ω
      rw [Set.mem_setOf_eq, Set.mem_setOf_eq]
      rw [sq_le_sq, abs_of_pos hMpos]
    rw [← hset] at hm
    have hle1 : μ.real {ω | M ≤ |Y n ω|} ≤
        (∫ ω, (Y n ω) ^ 2 ∂μ) / M ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hMpos)).2 (by rwa [mul_comm] at hm)
    exact hle1.trans (by
      calc
        (∫ ω, (Y n ω) ^ 2 ∂μ) / M ^ 2 ≤ C / M ^ 2 :=
          div_le_div_of_nonneg_right (hYC n) (sq_nonneg M)
        _ ≤ δ / 4 := hCbound)
  have hsubset : {ω | ε ≤ ‖X n ω * Y n ω - (0 : ℝ)‖} ⊆
      {ω | ε / (2 * M) ≤ ‖X n ω - (0 : ℝ)‖} ∪ {ω | M ≤ |Y n ω|} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, sub_zero] at hω ⊢
    by_contra hnot
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hnot
    have hxlt : ‖X n ω‖ < ε / (2 * M) := hnot.1
    have hylt : |Y n ω| < M := hnot.2
    have hnorm : ‖X n ω * Y n ω‖ = ‖X n ω‖ * ‖Y n ω‖ := norm_mul _ _
    have hy_norm : ‖Y n ω‖ = |Y n ω| := Real.norm_eq_abs _
    rw [hnorm, hy_norm] at hω
    have hprod : ‖X n ω‖ * |Y n ω| < (ε / (2 * M)) * M := by
      calc
        ‖X n ω‖ * |Y n ω| ≤ ‖X n ω‖ * M :=
          mul_le_mul_of_nonneg_left hylt.le (norm_nonneg _)
        _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hxlt hMpos
    have hMeq : (ε / (2 * M)) * M = ε / 2 := by
      field_simp [hMpos.ne']
    have : ‖X n ω‖ * |Y n ω| < ε / 2 := by rwa [hMeq] at hprod
    linarith
  have hmeas_le : μ.real {ω | ε ≤ ‖X n ω * Y n ω - (0 : ℝ)‖} ≤
      μ.real {ω | ε / (2 * M) ≤ ‖X n ω - (0 : ℝ)‖} + μ.real {ω | M ≤ |Y n ω|} :=
    (measureReal_mono hsubset).trans (measureReal_union_le _ _)
  have hlt : μ.real {ω | ε ≤ ‖X n ω * Y n ω - (0 : ℝ)‖} < δ := by
    calc
      _ ≤ μ.real {ω | ε / (2 * M) ≤ ‖X n ω - (0 : ℝ)‖} + μ.real {ω | M ≤ |Y n ω|} := hmeas_le
      _ ≤ μ.real {ω | ε / (2 * M) ≤ ‖X n ω - (0 : ℝ)‖} + δ / 4 :=
          add_le_add (le_refl _) hmarkov
      _ < δ / 4 + δ / 4 := by
          have hstep := add_lt_add_left hXn (δ / 4)
          linarith
      _ = δ / 2 := by ring
      _ < δ := by linarith
  have htarget_nonneg : 0 ≤ μ.real {ω | ε ≤ ‖X n ω * Y n ω - (0 : ℝ)‖} :=
    measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg htarget_nonneg]
  exact hlt

end

end LocalPolyDensity
