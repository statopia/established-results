import Model

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal

namespace LassoFDR
noncomputable section

/-- Truncate a nonnegative function above at `N`. -/
def truncNonneg (f : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  if f x ≤ (N : ℝ) then f x else 0

lemma measurable_truncNonneg {f : ℝ → ℝ} (hf : Measurable f) (N : ℕ) :
    Measurable (truncNonneg f N) := by
  unfold truncNonneg
  exact Measurable.ite (measurableSet_le hf measurable_const) hf measurable_const

lemma truncNonneg_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (N : ℕ) (x : ℝ) :
    0 ≤ truncNonneg f N x := by
  unfold truncNonneg
  split_ifs <;> simp [hf x]

lemma truncNonneg_le_self {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (N : ℕ) (x : ℝ) :
    truncNonneg f N x ≤ f x := by
  unfold truncNonneg
  split_ifs <;> simp [hf x]

lemma truncNonneg_le (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    truncNonneg f N x ≤ (N : ℝ) := by
  unfold truncNonneg
  split_ifs with h
  · exact h
  · exact Nat.cast_nonneg N

lemma abs_truncNonneg_le {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (N : ℕ) (x : ℝ) :
    |truncNonneg f N x| ≤ (N : ℝ) := by
  rw [abs_of_nonneg (truncNonneg_nonneg hf N x)]
  exact truncNonneg_le f N x

lemma integrable_truncNonneg_measure {f : ℝ → ℝ} {μ : Measure ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ) (N : ℕ) :
    Integrable (truncNonneg f N) μ := by
  refine hf_int.mono' (measurable_truncNonneg hf_meas N).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (truncNonneg_nonneg hf_nonneg N x)]
  exact truncNonneg_le_self hf_nonneg N x

lemma trunc_error_integrable {f : ℝ → ℝ} {μ : Measure ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ) (N : ℕ) :
    Integrable (fun x => f x - truncNonneg f N x) μ :=
  hf_int.sub (integrable_truncNonneg_measure hf_meas hf_nonneg hf_int N)

lemma trunc_error_nonneg {f : ℝ → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) (N : ℕ) (x : ℝ) :
    0 ≤ f x - truncNonneg f N x := by
  have := truncNonneg_le_self hf_nonneg N x
  linarith

lemma trunc_error_le_self {f : ℝ → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) (N : ℕ) (x : ℝ) :
    f x - truncNonneg f N x ≤ f x := by
  have := truncNonneg_nonneg hf_nonneg N x
  linarith

lemma tendsto_integral_trunc_error {f : ℝ → ℝ} {μ : Measure ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ) :
    Tendsto (fun N : ℕ => ∫ x, (f x - truncNonneg f N x) ∂μ) atTop (𝓝 0) := by
  have hdom := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun N x => f x - truncNonneg f N x)
    (f := fun _ => 0) (bound := f)
    (fun N => (trunc_error_integrable hf_meas hf_nonneg hf_int N).aestronglyMeasurable)
    hf_int
    (fun N => Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (trunc_error_nonneg hf_nonneg N x)]
      exact trunc_error_le_self hf_nonneg N x))
    (Eventually.of_forall (fun x => by
      have hlim : Tendsto (fun N : ℕ => f x - truncNonneg f N x) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N0, hN0⟩ : ∃ N : ℕ, f x ≤ (N : ℝ) := ⟨Nat.ceil (f x), Nat.le_ceil (f x)⟩
        refine ⟨N0, fun N hN => ?_⟩
        have hNle : f x ≤ (N : ℝ) := le_trans hN0 (by exact_mod_cast hN)
        have hzero : f x - truncNonneg f N x = 0 := by
          unfold truncNonneg
          rw [if_pos hNle]
          ring
        rw [hzero]
        simpa using hε
      exact hlim))
  simpa using hdom

/-- Weak law of large numbers for nonnegative integrable averages along finite product measures. -/
lemma wlln_pi_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f μ) :
    TendstoInProb (fun p : ℕ => Measure.pi (fun _ : Fin p => μ))
      (fun p (x : Fin p → ℝ) => (p : ℝ)⁻¹ * ∑ i : Fin p, f (x i))
      (∫ x, f x ∂μ) := by
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro η hη
  let δ : ℝ := min η 1
  have hδ_pos : 0 < δ := lt_min hη zero_lt_one
  have hδ_le_η : δ ≤ η := min_le_left _ _
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have htail := tendsto_integral_trunc_error (μ := μ) hf_meas hf_nonneg hf_int
  rw [Metric.tendsto_atTop] at htail
  obtain ⟨N, hN⟩ := htail (δ * ε / 8) (by positivity)
  let g : ℝ → ℝ := truncNonneg f N
  have hg_meas : Measurable g := measurable_truncNonneg hf_meas N
  have hg_nonneg : ∀ x, 0 ≤ g x := truncNonneg_nonneg hf_nonneg N
  have hg_le_N : ∀ x, g x ≤ (N : ℝ) := truncNonneg_le f N
  have hg_int : Integrable g μ := integrable_truncNonneg_measure hf_meas hf_nonneg hf_int N
  have he_int : Integrable (fun x => f x - g x) μ := trunc_error_integrable hf_meas hf_nonneg hf_int N
  let c : ℝ := ∫ x, f x ∂μ
  let cg : ℝ := ∫ x, g x ∂μ
  have hcg_dist : |cg - c| < δ * ε / 8 := by
    have h1 := hN N (le_refl N)
    rw [Real.dist_eq, sub_zero] at h1
    have hcg_eq : ∫ x, (f x - g x) ∂μ = c - cg := by
      simp only [c, cg, g]
      rw [integral_sub hf_int hg_int]
    rw [hcg_eq] at h1
    simpa [abs_sub_comm] using h1
  have hoffset : |cg - c| < ε / 4 := by
    have h1 : δ * ε / 8 ≤ ε / 8 := by nlinarith
    linarith
  let B : ℝ := max 1 (64 * (N : ℝ) ^ 2 / (ε ^ 2 * δ))
  obtain ⟨P, hP⟩ := exists_nat_gt B
  refine ⟨P + 1, fun p hp => ?_⟩
  have hp_pos : 0 < p := by omega
  have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  have hpR_gtB : (P : ℝ) < (p : ℝ) := by
    have hp_ge : P + 1 ≤ p := hp
    have : (P : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_ge
    have : (P : ℝ) < (P : ℝ) + 1 := by norm_num
    linarith
  have hpR_gtB0 : B < (p : ℝ) := lt_of_lt_of_le hP hpR_gtB.le
  let μp : Measure (Fin p → ℝ) := Measure.pi (fun _ : Fin p => μ)
  haveI : IsProbabilityMeasure μp := by
    dsimp [μp]
    infer_instance
  let X : Fin p → (Fin p → ℝ) → ℝ := fun i x => g (x i)
  let E : Fin p → (Fin p → ℝ) → ℝ := fun i x => f (x i) - g (x i)
  let avgF : (Fin p → ℝ) → ℝ := fun x => (p : ℝ)⁻¹ * ∑ i : Fin p, f (x i)
  let avgG : (Fin p → ℝ) → ℝ := fun x => (p : ℝ)⁻¹ * ∑ i : Fin p, X i x
  let avgE : (Fin p → ℝ) → ℝ := fun x => (p : ℝ)⁻¹ * ∑ i : Fin p, E i x
  have hX_meas : ∀ i, Measurable (X i) := fun i => hg_meas.comp (measurable_pi_apply i)
  have hE_meas : ∀ i, Measurable (E i) := fun i =>
    (hf_meas.sub hg_meas).comp (measurable_pi_apply i)
  have hX_ae : ∀ i, AEStronglyMeasurable (X i) μp := fun i => (hX_meas i).aestronglyMeasurable
  have hX_memLp : ∀ i, MemLp (X i) 2 μp := by
    intro i
    refine MemLp.of_bound (hX_ae i) (N : ℝ) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg (x i))]
    exact hg_le_N (x i)
  have hX_int : ∀ i, Integrable (X i) μp := by
    intro i
    have := MeasureTheory.integrable_comp_eval (μ := fun _ : Fin p => μ) (i := i) hg_int
    simpa [X] using this
  have hindep : iIndepFun X μp := by
    have := iIndepFun_pi (μ := fun _ : Fin p => μ)
      (X := fun _ (z : ℝ) => g z) (fun _ => hg_meas.aemeasurable)
    simpa [X] using this
  have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin p))) (fun i j => X i ⟂ᵢ[μp] X j) := by
    intro i _ j _ hij
    exact hindep.indepFun hij
  have hvar_sum := IndepFun.variance_sum (μ := μp) (s := Finset.univ) (X := X)
    (fun i _ => hX_memLp i) hpair
  have hvar_each : ∀ i : Fin p, variance (X i) μp = variance g μ := by
    intro i
    have h := (measurePreserving_eval (μ := fun _ : Fin p => μ) i).variance_fun_comp
      (f := g) (hg_meas.aemeasurable (μ := μ))
    simpa [X, μp] using h
  have hg_memLp : MemLp g 2 μ := by
    refine MemLp.of_bound hg_meas.aestronglyMeasurable (N : ℝ) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact abs_truncNonneg_le hf_nonneg N x
  have hvar_g_le : variance g μ ≤ (N : ℝ) ^ 2 := by
    have hvar_le := variance_le_expectation_sq (μ := μ) (X := g) hg_meas.aestronglyMeasurable
    have hsq_int : Integrable (fun x => g x ^ 2) μ :=
      (memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).mp hg_memLp
    have hconst : Integrable (fun _ : ℝ => (N : ℝ) ^ 2) μ := integrable_const _
    have hle : (fun x => g x ^ 2) ≤ᵐ[μ] fun _ => (N : ℝ) ^ 2 := by
      filter_upwards with x
      have hgx0 : 0 ≤ g x := hg_nonneg x
      have hgle : g x ≤ (N : ℝ) := hg_le_N x
      nlinarith
    have hmono : μ[fun x => g x ^ 2] ≤ μ[fun _ : ℝ => (N : ℝ) ^ 2] :=
      integral_mono_ae hsq_int hconst hle
    have hconst_eval : μ[fun _ : ℝ => (N : ℝ) ^ 2] = (N : ℝ) ^ 2 := by simp
    rw [hconst_eval] at hmono
    exact hvar_le.trans hmono
  have hvar_avg : variance avgG μp = (p : ℝ)⁻¹ ^ 2 * ((p : ℝ) * variance g μ) := by
    have h1 : avgG = fun x => ((p : ℝ)⁻¹) * (∑ i : Fin p, X i x) := rfl
    rw [h1, variance_const_mul]
    congr 1
    have hfun : (fun x : Fin p → ℝ => ∑ i : Fin p, X i x) = ∑ i : Fin p, X i := by
      funext x
      simp [Finset.sum_apply]
    rw [hfun, hvar_sum]
    simp [hvar_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvar_avg_le : variance avgG μp ≤ (N : ℝ) ^ 2 / (p : ℝ) := by
    rw [hvar_avg]
    calc
      (p : ℝ)⁻¹ ^ 2 * ((p : ℝ) * variance g μ)
          ≤ (p : ℝ)⁻¹ ^ 2 * ((p : ℝ) * (N : ℝ) ^ 2) := by
            gcongr
      _ = (N : ℝ) ^ 2 / (p : ℝ) := by
            field_simp [hpR_pos.ne']
  have hμ_avgG : μp[avgG] = cg := by
    dsimp [avgG]
    rw [integral_const_mul]
    rw [integral_finset_sum Finset.univ (fun i _ => hX_int i)]
    have h_int_each : ∀ i : Fin p, ∫ x : Fin p → ℝ, X i x ∂μp = cg := by
      intro i
      have h := MeasureTheory.integral_comp_eval (μ := fun _ : Fin p => μ) (i := i)
        (f := g) (hg_meas.aestronglyMeasurable (μ := μ))
      simpa [X, cg, μp] using h
    simp_rw [h_int_each]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hpR_pos.ne']
  have havgG_meas : Measurable avgG := by
    dsimp [avgG]
    fun_prop
  have hG_nonneg : ∀ x, 0 ≤ avgG x := by
    intro x
    dsimp [avgG]
    exact mul_nonneg (inv_nonneg.mpr hpR_pos.le)
      (Finset.sum_nonneg fun i _ => hg_nonneg (x i))
  have hG_bound : ∀ x, |avgG x| ≤ (N : ℝ) := by
    intro x
    rw [abs_of_nonneg (hG_nonneg x)]
    dsimp [avgG]
    have hsum_le : ∑ i : Fin p, X i x ≤ (p : ℝ) * (N : ℝ) := by
      calc
        ∑ i : Fin p, X i x ≤ ∑ _i : Fin p, (N : ℝ) := by
          gcongr with i
          exact hg_le_N (x i)
        _ = (p : ℝ) * (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      (p : ℝ)⁻¹ * ∑ i : Fin p, X i x
          ≤ (p : ℝ)⁻¹ * ((p : ℝ) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpR_pos.le)
      _ = (N : ℝ) := by field_simp [hpR_pos.ne']
  have hG_memLp : MemLp avgG 2 μp := by
    refine MemLp.of_bound havgG_meas.aestronglyMeasurable (N : ℝ) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hG_bound x
  have hcheb := meas_ge_le_variance_div_sq (μ := μp) hG_memLp (c := ε / 4) (by positivity)
  have hcheb_real :
      μp.real {x : Fin p → ℝ | ε / 4 ≤ |avgG x - cg|} ≤
        variance avgG μp / (ε / 4) ^ 2 := by
    rw [← hμ_avgG]
    calc
      μp.real {x : Fin p → ℝ | ε / 4 ≤ |avgG x - μp[avgG]|}
          = (μp {x : Fin p → ℝ | ε / 4 ≤ |avgG x - μp[avgG]|}).toReal := rfl
      _ ≤ (ENNReal.ofReal (variance avgG μp / (ε / 4) ^ 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = variance avgG μp / (ε / 4) ^ 2 := by
            rw [ENNReal.toReal_ofReal]
            exact div_nonneg (variance_nonneg avgG μp) (sq_nonneg _)
  have hcheb_prob : μp.real {x : Fin p → ℝ | ε / 4 ≤ |avgG x - cg|} < δ / 4 := by
    have h1 : μp.real {x : Fin p → ℝ | ε / 4 ≤ |avgG x - cg|} ≤
        ((N : ℝ) ^ 2 / (p : ℝ)) / (ε / 4) ^ 2 := by
      calc
        μp.real {x : Fin p → ℝ | ε / 4 ≤ |avgG x - cg|}
            ≤ variance avgG μp / (ε / 4) ^ 2 := hcheb_real
        _ ≤ ((N : ℝ) ^ 2 / (p : ℝ)) / (ε / 4) ^ 2 := by gcongr
    have hp_gt : 64 * (N : ℝ) ^ 2 / (ε ^ 2 * δ) < (p : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hpR_gtB0
    have hdenpos : 0 < ε ^ 2 * δ := by positivity
    have h64 : 64 * (N : ℝ) ^ 2 < (p : ℝ) * (ε ^ 2 * δ) := by
      have h := (div_lt_iff₀ hdenpos).mp hp_gt
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    have hbound : ((N : ℝ) ^ 2 / (p : ℝ)) / (ε / 4) ^ 2 < δ / 4 := by
      have hε4pos : 0 < ε / 4 := by positivity
      have hden : 0 < (ε / 4) ^ 2 := sq_pos_of_pos hε4pos
      rw [div_lt_iff₀ hden, div_lt_iff₀ hpR_pos]
      calc
        (N : ℝ) ^ 2 < (p : ℝ) * (ε ^ 2 * δ) / 64 := by linarith
        _ = (δ / 4 * (ε / 4) ^ 2) * (p : ℝ) := by ring
    exact lt_of_le_of_lt h1 hbound
  have hE_nonneg : ∀ i x, 0 ≤ E i x := fun i x =>
    trunc_error_nonneg hf_nonneg N (x i)
  have havgE_nonneg : ∀ x, 0 ≤ avgE x := by
    intro x
    dsimp [avgE]
    exact mul_nonneg (inv_nonneg.mpr hpR_pos.le)
      (Finset.sum_nonneg fun i _ => hE_nonneg i x)
  have hE_int_i : ∀ i, Integrable (E i) μp := by
    intro i
    have h := MeasureTheory.integrable_comp_eval (μ := fun _ : Fin p => μ) (i := i)
      (f := fun z => f z - g z) he_int
    simpa [E, μp] using h
  have havgE_int : Integrable avgE μp := by
    have hsum := integrable_finset_sum (μ := μp) (s := Finset.univ) (f := E)
      (fun i _ => hE_int_i i)
    have hsum' : Integrable (fun x : Fin p → ℝ => ∑ i : Fin p, E i x) μp := by
      simpa [Finset.sum_apply] using hsum
    dsimp [avgE]
    exact hsum'.const_mul (p : ℝ)⁻¹
  have hμ_avgE : μp[avgE] = c - cg := by
    have hE_int_each : ∀ i : Fin p, ∫ x : Fin p → ℝ, E i x ∂μp = c - cg := by
      intro i
      have h := MeasureTheory.integral_comp_eval (μ := fun _ : Fin p => μ) (i := i)
        (f := fun z => f z - g z) (hf_meas.sub hg_meas).aestronglyMeasurable
      have hc : ∫ z, (f z - g z) ∂μ = c - cg := by
        simp only [c, cg, g]
        rw [integral_sub hf_int hg_int]
      calc
        ∫ x : Fin p → ℝ, E i x ∂μp = ∫ z, (f z - g z) ∂μ := by simpa [E, μp] using h
        _ = c - cg := hc
    dsimp [avgE]
    rw [integral_const_mul]
    rw [integral_finset_sum Finset.univ (fun i _ => hE_int_i i)]
    simp_rw [hE_int_each]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hpR_pos.ne']
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μp)
    (f := avgE) (ae_of_all _ havgE_nonneg) havgE_int (ε / 4)
  have hmarkov' : (ε / 4) * μp.real {x : Fin p → ℝ | ε / 4 ≤ avgE x} ≤ c - cg := by
    simpa [hμ_avgE] using hmarkov
  have hcg_abs : |c - cg| < δ * ε / 8 := by simpa [abs_sub_comm] using hcg_dist
  have htail_lt : c - cg < δ * ε / 8 := lt_of_le_of_lt (le_abs_self (c - cg)) hcg_abs
  have hmarkov_prob : μp.real {x : Fin p → ℝ | ε / 4 ≤ avgE x} < δ / 2 := by
    have hε4pos : 0 < ε / 4 := by positivity
    have hprod : (ε / 4) * μp.real {x : Fin p → ℝ | ε / 4 ≤ avgE x} < δ * ε / 8 :=
      lt_of_le_of_lt hmarkov' htail_lt
    have h1 : μp.real {x : Fin p → ℝ | ε / 4 ≤ avgE x} < (δ * ε / 8) / (ε / 4) :=
      (lt_div_iff₀ hε4pos).2 (by simpa [mul_comm] using hprod)
    have h2 : (δ * ε / 8) / (ε / 4) = δ / 2 := by
      field_simp [hε.ne']
      ring
    linarith
  have hF_decomp : ∀ x, avgF x = avgG x + avgE x := by
    intro x
    dsimp [avgF, avgG, avgE, X, E]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsubset : {x : Fin p → ℝ | ε ≤ |avgF x - c|} ⊆
      {x : Fin p → ℝ | ε / 4 ≤ |avgG x - cg|} ∪
        {x : Fin p → ℝ | ε / 4 ≤ avgE x} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    by_contra hxnot
    rw [Set.mem_union, not_or] at hxnot
    have hGlt : |avgG x - cg| < ε / 4 := lt_of_not_ge hxnot.1
    have hElt : avgE x < ε / 4 := lt_of_not_ge hxnot.2
    have hEabs : |avgE x| = avgE x := abs_of_nonneg (havgE_nonneg x)
    have htri : |avgF x - c| ≤
        |avgG x - cg| + |avgE x| + |cg - c| := by
      rw [show avgF x - c = (avgG x - cg) + avgE x + (cg - c) by
        rw [hF_decomp x]; ring]
      calc
        |(avgG x - cg) + avgE x + (cg - c)|
            ≤ |(avgG x - cg) + avgE x| + |cg - c| := abs_add_le _ _
        _ ≤ |avgG x - cg| + |avgE x| + |cg - c| := by
            gcongr
            exact abs_add_le _ _
    rw [hEabs] at htri
    have hlt : |avgF x - c| < ε := by linarith
    linarith
  have hprob_union : μp.real {x : Fin p → ℝ | ε ≤ |avgF x - c|} ≤
      μp.real ({x : Fin p → ℝ | ε / 4 ≤ |avgG x - cg|} ∪
        {x : Fin p → ℝ | ε / 4 ≤ avgE x}) :=
    measureReal_mono hsubset (by finiteness)
  have hunion : μp.real ({x : Fin p → ℝ | ε / 4 ≤ |avgG x - cg|} ∪
      {x : Fin p → ℝ | ε / 4 ≤ avgE x}) ≤
      μp.real {x : Fin p → ℝ | ε / 4 ≤ |avgG x - cg|} +
        μp.real {x : Fin p → ℝ | ε / 4 ≤ avgE x} :=
    measureReal_union_le _ _
  have hfinal : μp.real {x : Fin p → ℝ | ε ≤ |avgF x - c|} < η := by
    have h1 := hprob_union.trans hunion
    have h2 := add_lt_add hcheb_prob hmarkov_prob
    have h3 : 3 * δ / 4 < η := by nlinarith
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  simpa [measureReal_def] using hfinal

end
end LassoFDR
