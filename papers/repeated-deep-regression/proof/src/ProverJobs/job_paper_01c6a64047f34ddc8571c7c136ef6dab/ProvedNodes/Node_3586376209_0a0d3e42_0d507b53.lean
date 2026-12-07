import Statlib.Nonparametric.Approximation.Metric
import Statlib.Nonparametric.Vocabulary.FunctionClasses
import Statlib.Nonparametric.Vocabulary.Risk
import Lean
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Vocabulary
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Base
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.ProvedNodes.Node_1095226092_2a41b8a4_a5ec3583
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.ProvedNodes.Node_1132324037_3204cfb6_5f1e9d5d

namespace PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open Statlib.Nonparametric.Vocabulary

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3586376209_0a0d3e42 : ∀ {Ωs : Type*} [MeasurableSpace Ωs]
    {Ωp : Type*} [MeasurableSpace Ωp]
    (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (Px : Measure Ωs) [IsProbabilityMeasure Px]
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (X : Ωp → Fin n → Fin m → Ωs)
    (hX_meas : ∀ i j, Measurable (fun ω => X ω i j))
    (hX_indep : iIndepFun (fun p : Fin n × Fin m => fun ω => X ω p.1 p.2) μ)
    (hX_law : ∀ p : Fin n × Fin m, μ.map (fun ω => X ω p.1 p.2) = Px)
    (𝓕 : FunctionClass Ωs)
    (f0 : Ωs → ℝ) (hf0_meas : Measurable f0)
    (b1 : ℝ) (hb1 : 0 < b1) (hf0_bound : ∀ x, |f0 x| ≤ b1)
    (h𝓕_meas : ∀ f ∈ 𝓕, Measurable f)
    (h𝓕_bound : ∀ f ∈ 𝓕, ∀ x, |f x| ≤ b1)
    (rstar : ℝ) (hrstar : 0 < rstar)
    (φ : ℝ → ℝ) (hφ : IsSubRootFrom φ rstar)
    (hfix : ∀ (ρ' : ℝ), b1 ^ 2 * rstar ≤ ρ' →
      ∀ (T : Finset (Ωs → ℝ)), T.Nonempty →
        (∀ g ∈ T, Measurable g) →
        (∀ g ∈ T, g ∈ 𝓕) →
        (∀ g ∈ T, integratedSquaredError Px g f0 ≤ ρ') →
        (∫ ω, ((Fintype.card (Fin n → Fin m → Bool) : ℝ)⁻¹ *
            ∑ σ : Fin n → Fin m → Bool,
              ⨆ g ∈ T, |((n : ℝ) * (m : ℝ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin m,
                  repeatedMeasuresRademacherSign (σ i j) * (g (X ω i j) - f0 (X ω i j))|) ∂μ)
          ≤ b1 * φ (ρ' / b1 ^ 2))
    (r : ℝ) (hr : b1 ^ 2 * rstar ≤ r)
    (S : Finset (Ωs → ℝ)) (hS_mem : ∀ f ∈ S, f ∈ 𝓕),
    (∫ ω, (⨆ f ∈ S,
          |((n : ℝ) * (m : ℝ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin m,
              (integratedSquaredError Px f f0 - (f (X ω i j) - f0 (X ω i j)) ^ 2) /
                (integratedSquaredError Px f f0 + r)|) ∂μ)
      ≤ 80 * b1 ^ 2 * φ (r / b1 ^ 2) / r := by
  /- @proof-region region.target-node.session.8eea6e98ab7e2c1c begin -/
  intro Ωs hΩs Ωp hΩp μ hμ Px hPx n m hn hm X hX_meas hX_indep hX_law
    𝓕 f0 hf0_meas b1 hb1 hf0_bound h𝓕_meas h𝓕_bound rstar hrstar φ hφ hfix r hr S hS_mem
  classical
  have hA_nonneg : ∀ f ∈ S, 0 ≤ integratedSquaredError Px f f0 :=
    fun f _ => Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_nonneg Px f f0
  have hA_le : ∀ f ∈ S, integratedSquaredError Px f f0 ≤ 4 * b1 ^ 2 := by
    intro f hf
    have hmeas_f : Measurable f := h𝓕_meas f (hS_mem f hf)
    have hb : ∀ x, |f x - f0 x| ≤ 2 * b1 := by
      intro x
      have h1 : |f x| ≤ b1 := h𝓕_bound f (hS_mem f hf) x
      have h2 : |f0 x| ≤ b1 := hf0_bound x
      have h3 : |f x + -f0 x| ≤ |f x| + |f0 x| := by
        simpa using abs_add_le (f x) (-f0 x)
      calc |f x - f0 x| = |f x + -f0 x| := by rw [sub_eq_add_neg]
        _ ≤ |f x| + |f0 x| := h3
        _ ≤ b1 + b1 := add_le_add h1 h2
        _ = 2 * b1 := by ring
    have := Statlib.Nonparametric.Approximation.Metric.integratedSquaredError_le_of_pointwise_bound
      Px f f0 hmeas_f hf0_meas (2 * b1) (by linarith) hb
    rw [measure_univ, ENNReal.toReal_one, one_mul] at this
    calc integratedSquaredError Px f f0 ≤ (2 * b1) ^ 2 := this
      _ = 4 * b1 ^ 2 := by ring
  have hdiff : ∀ f ∈ S, ∀ x, |f x - f0 x| ≤ 2 * b1 := by
    intro f hf x
    have h1 : |f x| ≤ b1 := h𝓕_bound f (hS_mem f hf) x
    have h2 : |f0 x| ≤ b1 := hf0_bound x
    have h3 : |f x + -f0 x| ≤ |f x| + |f0 x| := by simpa using abs_add_le (f x) (-f0 x)
    calc |f x - f0 x| = |f x + -f0 x| := by rw [sub_eq_add_neg]
      _ ≤ |f x| + |f0 x| := h3
      _ ≤ b1 + b1 := add_le_add h1 h2
      _ = 2 * b1 := by ring
  have hsq_bound : ∀ f ∈ S, ∀ x, (f x - f0 x)^2 ≤ 4 * b1^2 := by
    intro f hf x
    have h := hdiff f hf x
    nlinarith [sq_abs (f x - f0 x), abs_nonneg (f x - f0 x)]
  have hnm_pos : (0:ℝ) < (n:ℝ)*(m:ℝ) := by
    have hn1 : (0:ℝ) < (n:ℝ) := by
      have h : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      linarith
    have hm1 : (0:ℝ) < (m:ℝ) := by
      have h : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
      linarith
    positivity
  have hG_meas : ∀ f ∈ S,
      Measurable (fun ω => ((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j))^2) := by
    intro f hf
    have hfm : Measurable f := h𝓕_meas f (hS_mem f hf)
    have hsm : Measurable (fun ω => ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j))^2) := by
      apply Finset.measurable_sum
      intro i _
      apply Finset.measurable_sum
      intro j _
      have hsub : Measurable (fun ω => f (X ω i j) - f0 (X ω i j)) :=
        (hfm.comp (hX_meas i j)).sub (hf0_meas.comp (hX_meas i j))
      simpa only [pow_two] using hsub.mul hsub
    exact hsm.const_mul _
  have hG_bound : ∀ f ∈ S, ∀ ω,
      |((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j))^2| ≤ 4 * b1^2 := by
    intro f hf ω
    have hsum_bound : ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j))^2
        ≤ ((n:ℝ)*(m:ℝ)) * (4*b1^2) := by
      calc ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j))^2
          ≤ ∑ i : Fin n, ∑ j : Fin m, (4*b1^2) := by
              apply Finset.sum_le_sum; intro i _
              apply Finset.sum_le_sum; intro j _
              exact hsq_bound f hf (X ω i j)
        _ = ((n:ℝ)*(m:ℝ)) * (4*b1^2) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j))^2 := by
      apply Finset.sum_nonneg; intro i _
      apply Finset.sum_nonneg; intro j _
      positivity
    rw [abs_of_nonneg (mul_nonneg (inv_pos.mpr hnm_pos).le hsum_nonneg)]
    have hstep : ((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j))^2
        ≤ ((n:ℝ)*(m:ℝ))⁻¹ * (((n:ℝ)*(m:ℝ)) * (4*b1^2)) := by
      apply mul_le_mul_of_nonneg_left hsum_bound (inv_pos.mpr hnm_pos).le
    calc ((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j))^2
        ≤ ((n:ℝ)*(m:ℝ))⁻¹ * (((n:ℝ)*(m:ℝ)) * (4*b1^2)) := hstep
      _ = 4*b1^2 := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnm_pos), one_mul]
  have hterm_bound : ∀ f ∈ S, ∀ ω,
      |integratedSquaredError Px f f0 - ((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j))^2| ≤ 8 * b1^2 := by
    intro f hf ω
    have h1 : |integratedSquaredError Px f f0| ≤ 4*b1^2 := by
      rw [abs_of_nonneg (hA_nonneg f hf)]; exact hA_le f hf
    have h2 : |((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j))^2| ≤ 4*b1^2 :=
      hG_bound f hf ω
    have hstep := abs_add_le (integratedSquaredError Px f f0)
      (-(((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j))^2))
    simp only [abs_neg] at hstep
    rw [sub_eq_add_neg]
    calc |integratedSquaredError Px f f0 + -(((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j))^2)|
        ≤ |integratedSquaredError Px f f0| + |((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j))^2| := hstep
      _ ≤ 4*b1^2 + 4*b1^2 := add_le_add h1 h2
      _ = 8*b1^2 := by ring
  have hAr_nonneg : 0 ≤ r := le_trans (by positivity) hr
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have term_eq : ∀ (f : Ωs → ℝ) (ω : Ωp),
      ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        (integratedSquaredError Px f f0 - (f (X ω i j) - f0 (X ω i j)) ^ 2) /
          (integratedSquaredError Px f f0 + r)
      = (integratedSquaredError Px f f0 - ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          (f (X ω i j) - f0 (X ω i j)) ^ 2) / (integratedSquaredError Px f f0 + r) := by
    intro f ω
    have hnm_ne : ((n : ℝ) * (m : ℝ)) ≠ 0 := by
      have hn1 : (0:ℝ) < (n:ℝ) := by
        have : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
        linarith
      have hm1 : (0:ℝ) < (m:ℝ) := by
        have : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
        linarith
      positivity
    have hsum : ∑ i : Fin n, ∑ j : Fin m,
          (integratedSquaredError Px f f0 - (f (X ω i j) - f0 (X ω i j)) ^ 2)
        = ((n:ℝ)*(m:ℝ)) * integratedSquaredError Px f f0
          - ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    have hcancel : ((n:ℝ)*(m:ℝ))⁻¹ * (((n:ℝ)*(m:ℝ)) * integratedSquaredError Px f f0)
        = integratedSquaredError Px f f0 := by
      rw [← mul_assoc, inv_mul_cancel₀ hnm_ne, one_mul]
    calc ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            (integratedSquaredError Px f f0 - (f (X ω i j) - f0 (X ω i j)) ^ 2) /
              (integratedSquaredError Px f f0 + r)
        = ((n : ℝ) * (m : ℝ))⁻¹ * ((∑ i : Fin n, ∑ j : Fin m,
            (integratedSquaredError Px f f0 - (f (X ω i j) - f0 (X ω i j)) ^ 2)) /
              (integratedSquaredError Px f f0 + r)) := by
          simp only [Finset.sum_div]
      _ = (((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
            (integratedSquaredError Px f f0 - (f (X ω i j) - f0 (X ω i j)) ^ 2))) /
              (integratedSquaredError Px f f0 + r) := by
          rw [mul_div_assoc]
      _ = (integratedSquaredError Px f f0 - ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            (f (X ω i j) - f0 (X ω i j)) ^ 2) / (integratedSquaredError Px f f0 + r) := by
          rw [hsum, mul_sub, hcancel]
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ((4:ℝ)*b1^2 / r) (by norm_num : (1:ℝ) < 4)
  have hKbound : 4*b1^2 < (4:ℝ)^K * r := by
    have h := mul_lt_mul_of_pos_right hK hr_pos
    rwa [div_mul_cancel₀ _ (ne_of_gt hr_pos)] at h
  set Sk : ℕ → Finset (Ωs → ℝ) :=
    fun k => S.filter (fun f => integratedSquaredError Px f f0 ≤ (4:ℝ)^k * r) with hSk
  set M : ℕ → Ωp → ℝ := fun k ω =>
    ⨆ f ∈ Sk k, |integratedSquaredError Px f f0 - ((n:ℝ)*(m:ℝ))⁻¹ *
      ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2| with hM
  set Y : Ωp → ℝ := fun ω =>
    M 0 ω / r + ∑ k ∈ Finset.Icc 1 K, M k ω / ((4:ℝ)^(k-1) * r + r) with hY
  have hsup_eq : ∀ (T : Finset (Ωs → ℝ)) (x : (Ωs → ℝ) → ℝ), (∀ f, 0 ≤ x f) → (⨆ f ∈ T, x f) = finsetSupZero T x := by
    intro T x hx
    rcases T.eq_empty_or_nonempty with rfl | hne
    · rw [finsetSupZero, dif_neg (by simp)]
      simp
    · have h0 : 0 ≤ T.sup' hne x := by
        obtain ⟨f0, hf0⟩ := hne
        exact le_trans (hx f0) (Finset.le_sup' x hf0)
      rw [finsetSupZero, dif_pos hne]
      apply le_antisymm
      · exact Real.iSup_le (fun f => Real.iSup_le (fun hf => Finset.le_sup' x hf) h0) h0
      · apply (Finset.sup'_le_iff hne x).mpr
        intro b hb
        have hbdd : BddAbove (Set.range (fun f => ⨆ (_ : f ∈ T), x f)) := by
          refine ⟨T.sup' hne x, ?_⟩
          rintro _ ⟨f, rfl⟩
          exact Real.iSup_le (fun hf => Finset.le_sup' x hf) h0
        have hinner_le : (⨆ (_ : b ∈ T), x b) ≤ x b :=
          Real.iSup_le (fun _ => le_refl (x b)) (hx b)
        have hinner_ge : x b ≤ ⨆ (_ : b ∈ T), x b :=
          le_ciSup ⟨x b, by rintro _ ⟨_, rfl⟩; exact le_refl (x b)⟩ hb
        calc x b = ⨆ (_ : b ∈ T), x b := (le_antisymm hinner_le hinner_ge).symm
          _ ≤ ⨆ f, ⨆ (_ : f ∈ T), x f := le_ciSup hbdd b
  have hφnn : ∀ r', rstar ≤ r' → 0 ≤ φ r' := by
    intro r' hr'
    have h1 : 0 ≤ φ r' / Real.sqrt r' := hφ.1 r' hr'
    have h2 : 0 < Real.sqrt r' := Real.sqrt_pos.mpr (lt_of_lt_of_le hrstar hr')
    have h3 := mul_nonneg h1 h2.le
    rwa [div_mul_cancel₀ _ (ne_of_gt h2)] at h3
  have hshell : ∀ k : ℕ, (∫ ω, finsetSupZero (S.filter (fun f => integratedSquaredError Px f f0 ≤ (4:ℝ)^k * r)) (fun f => |integratedSquaredError Px f f0 - ((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2|) ∂μ) ≤ 16 * b1 ^ 2 * φ ((4:ℝ)^k * r / b1 ^ 2) := by
    intro k
    set T := S.filter (fun f => integratedSquaredError Px f f0 ≤ (4:ℝ)^k * r) with hT
    by_cases hTne : T.Nonempty
    · have hρ : b1 ^ 2 * rstar ≤ (4:ℝ)^k * r := by
        have h4 : (1:ℝ) ≤ (4:ℝ)^k := one_le_pow₀ (by norm_num)
        have hrr : r ≤ (4:ℝ)^k * r := by nlinarith [h4, hr_pos]
        linarith [hr, hrr]
      have hmeas : ∀ g ∈ T, Measurable g := fun g hg => h𝓕_meas g (hS_mem g (Finset.mem_of_mem_filter g hg))
      have hmem : ∀ g ∈ T, g ∈ 𝓕 := fun g hg => hS_mem g (Finset.mem_of_mem_filter g hg)
      have hbound : ∀ g ∈ T, ∀ x, |g x| ≤ b1 := fun g hg => h𝓕_bound g (hS_mem g (Finset.mem_of_mem_filter g hg))
      have herr : ∀ g ∈ T, integratedSquaredError Px g f0 ≤ (4:ℝ)^k * r := fun g hg => (Finset.mem_filter.mp hg).2
      have hprod := statopia_math_node_1095226092_2a41b8a4 μ Px n m hn hm X hX_meas hX_indep hX_law
        𝓕 f0 hf0_meas b1 hb1 hf0_bound rstar hrstar φ hφ hfix ((4:ℝ)^k * r) hρ T hmeas hmem hbound herr
      have heq : (∫ ω, finsetSupZero T (fun f => |integratedSquaredError Px f f0 - ((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2|) ∂μ)
          = ∫ ω, (⨆ f ∈ T, |integratedSquaredError Px f f0 - ((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2|) ∂μ := by
        congr 1
        funext ω
        exact (hsup_eq T (fun f => |integratedSquaredError Px f f0 - ((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2|) (fun f => abs_nonneg _)).symm
      rw [heq]
      exact hprod
    · have hzero : (fun ω => finsetSupZero T (fun f => |integratedSquaredError Px f f0 - ((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2|)) = (fun _ => (0:ℝ)) := by
        funext ω
        rw [finsetSupZero, dif_neg hTne]
      rw [hzero, integral_zero]
      have hb2pos : (0:ℝ) < b1^2 := by positivity
      have h1 : rstar ≤ r / b1^2 := (le_div_iff₀ hb2pos).mpr (by rw [mul_comm]; exact hr)
      have hrb : 0 ≤ r / b1^2 := le_trans hrstar.le h1
      have hmid : r / b1^2 ≤ (4:ℝ)^k * r / b1^2 := by
        have h4 : (1:ℝ) ≤ (4:ℝ)^k := one_le_pow₀ (by norm_num)
        rw [mul_div_assoc]
        calc r / b1^2 = 1 * (r/b1^2) := (one_mul _).symm
          _ ≤ (4:ℝ)^k * (r/b1^2) := mul_le_mul_of_nonneg_right h4 hrb
      have hφpos : 0 ≤ φ ((4:ℝ)^k * r / b1^2) := hφnn _ (le_trans h1 hmid)
      positivity
  have hchild := statopia_math_node_1132324037_3204cfb6 μ S (fun f => integratedSquaredError Px f f0)
      (fun f ω => ((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2)
      b1 r rstar φ hb1 hrstar hr hφ (fun f hf => ⟨hA_nonneg f hf, hA_le f hf⟩) hG_meas hterm_bound hshell
  have hbridge : (fun ω => (⨆ f ∈ S, |(integratedSquaredError Px f f0 - ((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2) / (integratedSquaredError Px f f0 + r)|))
      = (fun ω => finsetSupZero S (fun f => |(integratedSquaredError Px f f0 - ((n:ℝ)*(m:ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2) / (integratedSquaredError Px f f0 + r)|)) := by
    funext ω
    exact hsup_eq S _ (fun f => abs_nonneg _)
  simp_rw [term_eq]
  rw [hbridge]
  exact hchild.2.2.2.2.2.2.2.2.2.1
  /- @proof-region region.target-node.session.8eea6e98ab7e2c1c end -/

end
end Statlib.Imported

