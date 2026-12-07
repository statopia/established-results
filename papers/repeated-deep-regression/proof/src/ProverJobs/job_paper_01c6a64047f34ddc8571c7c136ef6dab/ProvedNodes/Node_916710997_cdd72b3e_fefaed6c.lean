import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Vocabulary
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Base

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
theorem statopia_math_node_916710997_cdd72b3e : ∀ {Ωs : Type*} [MeasurableSpace Ωs] {Ωp : Type*} [MeasurableSpace Ωp]
    (μ : Measure Ωp) (hμ : IsProbabilityMeasure μ)
    (Px : Measure Ωs) (hPx : IsProbabilityMeasure Px)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (X : Ωp → Fin n → Fin m → Ωs)
    (hX_meas : ∀ i j, Measurable (fun ω => X ω i j))
    (hX_indep : iIndepFun (fun p : Fin n × Fin m => fun ω => X ω p.1 p.2) μ)
    (hX_law : ∀ p : Fin n × Fin m, μ.map (fun ω => X ω p.1 p.2) = Px)
    (f0 : Ωs → ℝ) (hf0_meas : Measurable f0)
    (b1 : ℝ) (hb1 : 0 < b1) (hf0_bound : ∀ x, |f0 x| ≤ b1)
    (S : Finset (Ωs → ℝ)) (hS_meas : ∀ f ∈ S, Measurable f)
    (hS_bound : ∀ f ∈ S, ∀ x, |f x| ≤ b1),
    ∫ ω, (↑(S.sup fun f =>
      Real.nnabs ((∫ x, (f x - f0 x) ^ 2 ∂Px) -
        ((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            (f (X ω i j) - f0 (X ω i j)) ^ 2)) : ℝ) ∂μ
      ≤ ∫ ω, ∫ ω', (↑(S.sup fun f =>
        Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            ((f (X ω' i j) - f0 (X ω' i j)) ^ 2
              - (f (X ω i j) - f0 (X ω i j)) ^ 2))) : ℝ) ∂μ ∂μ := by
  /- @proof-region region.target-node.session.f0ab116d4b7fc03c begin -/
  intro Ωs instΩs Ωp instΩp μ hμ Px hPx n m hn hm X hX_meas hX_indep hX_law f0 hf0_meas b1 hb1
    hf0_bound S hS_meas hS_bound
  classical
  have hsum_meas : ∀ (g : Ωs → ℝ), Measurable g →
      Measurable (fun ω : Ωp => ∑ i : Fin n, ∑ j : Fin m, (g (X ω i j) - f0 (X ω i j)) ^ 2) := by
    intro g hg
    measurability
  have hsup_meas : (T : Finset (Ωs → ℝ)) → (Φ : (Ωs → ℝ) → Ωp × Ωp → ℝ) →
      (∀ g ∈ T, Measurable (Φ g)) → Measurable fun p : Ωp × Ωp => (T.sup fun g => Real.nnabs (Φ g p)) := by
    intro T
    induction T using Finset.induction with
    | empty =>
        intro Φ _
        have h0 : (fun p : Ωp × Ωp => ((∅ : Finset (Ωs → ℝ)).sup fun g => Real.nnabs (Φ g p))) =
            fun _ => 0 := by
          funext p
          simp
        rw [h0]
        exact measurable_const
    | insert b s hb ih =>
        intro Φ hΦ
        have hb' : Measurable fun p : Ωp × Ωp => Real.nnabs (Φ b p) := by
          have hbmeas : Measurable (Φ b) := hΦ b (Finset.mem_insert_self b s)
          have habs : Measurable fun p : Ωp × Ωp => |Φ b p| := continuous_abs.measurable.comp hbmeas
          have key : Measurable fun p : Ωp × Ωp => (⟨|Φ b p|, abs_nonneg (Φ b p)⟩ : ℝ≥0) :=
            Measurable.subtype_mk habs
          simpa [Real.nnabs] using key
        have hs' : Measurable fun p : Ωp × Ωp => (s.sup fun g => Real.nnabs (Φ g p)) :=
          ih Φ (fun g hg => hΦ g (Finset.mem_insert_of_mem hg))
        have hsup : (fun p : Ωp × Ωp => ((insert b s).sup fun g => Real.nnabs (Φ g p))) =
            fun p : Ωp × Ωp => (Real.nnabs (Φ b p) ⊔ (s.sup fun g => Real.nnabs (Φ g p))) := by
          funext p
          exact Finset.sup_insert
        rw [hsup]
        exact Measurable.sup hb' hs'
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm)
  have hNpos : (0 : ℝ) < ((n : ℝ) * (m : ℝ)) := mul_pos hnpos hmpos
  have hNne : ((n : ℝ) * (m : ℝ)) ≠ 0 := ne_of_gt hNpos
  have hdiff_bd : ∀ (g : Ωs → ℝ), (∀ x, |g x| ≤ b1) → ∀ x : Ωs, |g x - f0 x| ≤ 2 * b1 := by
    intro g hg x
    have h1 : |g x - f0 x| ≤ |g x| + |f0 x| := by
      simpa [sub_eq_add_neg] using abs_add_le (g x) (-(f0 x))
    have h2 : |g x| + |f0 x| ≤ b1 + b1 := add_le_add (hg x) (hf0_bound x)
    linarith
  have hsq_bd : ∀ (g : Ωs → ℝ), (∀ x, |g x| ≤ b1) → ∀ x : Ωs, |(g x - f0 x) ^ 2| ≤ (2 * b1) ^ 2 := by
    intro g hg x
    have h1 : |g x - f0 x| ≤ 2 * b1 := hdiff_bd g hg x
    have h0 : (0 : ℝ) ≤ |g x - f0 x| := abs_nonneg _
    have h2b : (0 : ℝ) ≤ 2 * b1 := by linarith
    have h3 : |g x - f0 x| ^ 2 ≤ (2 * b1) ^ 2 := by nlinarith
    calc |(g x - f0 x) ^ 2| = (g x - f0 x) ^ 2 := abs_of_nonneg (sq_nonneg _)
      _ = |g x - f0 x| ^ 2 := by rw [sq_abs]
      _ ≤ (2 * b1) ^ 2 := h3
  have hsq_meas : ∀ (g : Ωs → ℝ), Measurable g → Measurable fun x : Ωs => (g x - f0 x) ^ 2 := by
    intro g hg
    measurability
  have hterm_meas : ∀ (g : Ωs → ℝ), Measurable g → ∀ (i : Fin n) (j : Fin m),
      Measurable (fun ω : Ωp => (g (X ω i j) - f0 (X ω i j)) ^ 2) := by
    intro g hg i j
    measurability
  have hinner_meas : ∀ (g : Ωs → ℝ), Measurable g → ∀ i : Fin n,
      Measurable (fun ω : Ωp => ∑ j : Fin m, (g (X ω i j) - f0 (X ω i j)) ^ 2) := by
    intro g hg i
    measurability
  have hinner_bd : ∀ (g : Ωs → ℝ), (∀ x, |g x| ≤ b1) → ∀ (ω : Ωp) (i : Fin n),
      |∑ j : Fin m, (g (X ω i j) - f0 (X ω i j)) ^ 2| ≤ (m : ℝ) * (2 * b1) ^ 2 := by
    intro g hgbd ω i
    calc |∑ j : Fin m, (g (X ω i j) - f0 (X ω i j)) ^ 2|
        ≤ ∑ j : Fin m, |(g (X ω i j) - f0 (X ω i j)) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin m, (2 * b1) ^ 2 := Finset.sum_le_sum (fun j _ => hsq_bd g hgbd (X ω i j))
      _ = (m : ℝ) * (2 * b1) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hterm_int : ∀ (g : Ωs → ℝ), Measurable g → (∀ x, |g x| ≤ b1) → ∀ (i : Fin n) (j : Fin m),
      Integrable (fun ω : Ωp => (g (X ω i j) - f0 (X ω i j)) ^ 2) μ := by
    intro g hg hgbd i j
    refine Integrable.of_bound (hterm_meas g hg i j).aestronglyMeasurable ((2 * b1) ^ 2)
      (Filter.Eventually.of_forall (fun ω => ?_))
    simpa [Real.norm_eq_abs] using hsq_bd g hgbd (X ω i j)
  have hinner_int : ∀ (g : Ωs → ℝ), Measurable g → (∀ x, |g x| ≤ b1) → ∀ i : Fin n,
      Integrable (fun ω : Ωp => ∑ j : Fin m, (g (X ω i j) - f0 (X ω i j)) ^ 2) μ := by
    intro g hg hgbd i
    refine Integrable.of_bound (hinner_meas g hg i).aestronglyMeasurable ((m : ℝ) * (2 * b1) ^ 2)
      (Filter.Eventually.of_forall (fun ω => ?_))
    simpa [Real.norm_eq_abs] using hinner_bd g hgbd ω i
  have hsum_bd : ∀ (g : Ωs → ℝ), (∀ x, |g x| ≤ b1) → ∀ ω : Ωp,
      |∑ i : Fin n, ∑ j : Fin m, (g (X ω i j) - f0 (X ω i j)) ^ 2| ≤
        ((n : ℝ) * (m : ℝ)) * (2 * b1) ^ 2 := by
    intro g hgbd ω
    calc |∑ i : Fin n, ∑ j : Fin m, (g (X ω i j) - f0 (X ω i j)) ^ 2|
        ≤ ∑ i : Fin n, |∑ j : Fin m, (g (X ω i j) - f0 (X ω i j)) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (m : ℝ) * (2 * b1) ^ 2 := Finset.sum_le_sum (fun i _ => hinner_bd g hgbd ω i)
      _ = ((n : ℝ) * (m : ℝ)) * (2 * b1) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hsum_int : ∀ (g : Ωs → ℝ), Measurable g → (∀ x, |g x| ≤ b1) →
      Integrable (fun ω : Ωp => ∑ i : Fin n, ∑ j : Fin m, (g (X ω i j) - f0 (X ω i j)) ^ 2) μ := by
    intro g hg hgbd
    refine Integrable.of_bound (hsum_meas g hg).aestronglyMeasurable
      (((n : ℝ) * (m : ℝ)) * (2 * b1) ^ 2) (Filter.Eventually.of_forall (fun ω => ?_))
    simpa [Real.norm_eq_abs] using hsum_bd g hgbd ω
  have hG_meas : ∀ f ∈ S, Measurable (fun ω : Ωp =>
      ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2) := by
    intro f hf
    exact (hsum_meas f (hS_meas f hf)).const_mul _
  have hG_int : ∀ f ∈ S, Integrable (fun ω : Ωp =>
      ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2) μ := by
    intro f hf
    exact (hsum_int f (hS_meas f hf) (hS_bound f hf)).const_mul _
  have hG_bd : ∀ f ∈ S, ∀ ω : Ωp,
      |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2|
        ≤ (2 * b1) ^ 2 := by
    intro f hf ω
    have hs := hsum_bd f (hS_bound f hf) ω
    have hinv : (0 : ℝ) ≤ ((n : ℝ) * (m : ℝ))⁻¹ := inv_nonneg.mpr (le_of_lt hNpos)
    have h1 : |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2|
        = ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2| := by
      rw [abs_mul, abs_inv, abs_of_pos hNpos]
    rw [h1]
    calc ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2|
        ≤ ((n : ℝ) * (m : ℝ))⁻¹ * (((n : ℝ) * (m : ℝ)) * (2 * b1) ^ 2) :=
          mul_le_mul_of_nonneg_left hs hinv
      _ = (2 * b1) ^ 2 := by rw [inv_mul_cancel_left₀ hNne]
  have hcell : ∀ (g : Ωs → ℝ), Measurable g → ∀ (i : Fin n) (j : Fin m),
      ∫ ω : Ωp, (g (X ω i j) - f0 (X ω i j)) ^ 2 ∂μ = ∫ x : Ωs, (g x - f0 x) ^ 2 ∂Px := by
    intro g hg i j
    have hlaw : μ.map (fun ω => X ω i j) = Px := by simpa using hX_law (i, j)
    rw [← hlaw]
    exact (integral_map (φ := fun ω => X ω i j) (hX_meas i j).aemeasurable
      (hsq_meas g hg).aestronglyMeasurable).symm
  have hmean : ∀ (g : Ωs → ℝ), Measurable g → (∀ x, |g x| ≤ b1) →
      ∫ ω : Ωp, ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m, (g (X ω i j) - f0 (X ω i j)) ^ 2 ∂μ
        = ∫ x : Ωs, (g x - f0 x) ^ 2 ∂Px := by
    intro g hg hgbd
    rw [integral_const_mul]
    have h1 : (∫ ω : Ωp, ∑ i : Fin n, ∑ j : Fin m, (g (X ω i j) - f0 (X ω i j)) ^ 2 ∂μ)
        = ∑ i : Fin n, ∫ ω : Ωp, ∑ j : Fin m, (g (X ω i j) - f0 (X ω i j)) ^ 2 ∂μ :=
      integral_finset_sum (Finset.univ : Finset (Fin n)) (fun i _ => hinner_int g hg hgbd i)
    have h1' : ∑ i : Fin n, (∫ ω : Ωp, ∑ j : Fin m, (g (X ω i j) - f0 (X ω i j)) ^ 2 ∂μ)
        = ∑ i : Fin n, ∑ j : Fin m, ∫ ω : Ωp, (g (X ω i j) - f0 (X ω i j)) ^ 2 ∂μ :=
      Finset.sum_congr rfl (fun i _ =>
        integral_finset_sum (Finset.univ : Finset (Fin m)) (fun j _ => hterm_int g hg hgbd i j))
    rw [h1, h1']
    have h2 : ∑ i : Fin n, ∑ j : Fin m, ∫ ω : Ωp, (g (X ω i j) - f0 (X ω i j)) ^ 2 ∂μ
        = ∑ i : Fin n, ∑ j : Fin m, ∫ x : Ωs, (g x - f0 x) ^ 2 ∂Px :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hcell g hg i j))
    rw [h2]
    have h3 : ∑ i : Fin n, ∑ j : Fin m, (∫ x : Ωs, (g x - f0 x) ^ 2 ∂Px)
        = ((n : ℝ) * (m : ℝ)) * ∫ x : Ωs, (g x - f0 x) ^ 2 ∂Px := by
      calc ∑ i : Fin n, ∑ j : Fin m, (∫ x : Ωs, (g x - f0 x) ^ 2 ∂Px)
          = ∑ _i : Fin n, ((m : ℝ) * ∫ x : Ωs, (g x - f0 x) ^ 2 ∂Px) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ((n : ℝ) * (m : ℝ)) * ∫ x : Ωs, (g x - f0 x) ^ 2 ∂Px := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
    rw [h3, inv_mul_cancel_left₀ hNne]
  have hA_bd : ∀ (g : Ωs → ℝ), Measurable g → (∀ x, |g x| ≤ b1) →
      |∫ x : Ωs, (g x - f0 x) ^ 2 ∂Px| ≤ (2 * b1) ^ 2 := by
    intro g hg hgbd
    have hint : Integrable (fun x : Ωs => (g x - f0 x) ^ 2) Px :=
      Integrable.of_bound (hsq_meas g hg).aestronglyMeasurable ((2 * b1) ^ 2)
        (Filter.Eventually.of_forall (fun x => by
          simpa [Real.norm_eq_abs] using hsq_bd g hgbd x))
    have hc : Integrable (fun _ : Ωs => (2 * b1) ^ 2) Px := integrable_const _
    calc |∫ x : Ωs, (g x - f0 x) ^ 2 ∂Px| ≤ ∫ x : Ωs, |(g x - f0 x) ^ 2| ∂Px :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _x : Ωs, (2 * b1) ^ 2 ∂Px := integral_mono hint.abs hc (fun x => hsq_bd g hgbd x)
      _ = (2 * b1) ^ 2 := by
          rw [integral_const]
          simp [MeasureTheory.Measure.real, hPx.measure_univ]
  have hterm_diff_bd : ∀ f ∈ S, ∀ (ω ω' : Ωp) (i : Fin n) (j : Fin m),
      |(f (X ω' i j) - f0 (X ω' i j)) ^ 2 - (f (X ω i j) - f0 (X ω i j)) ^ 2| ≤ 2 * (2 * b1) ^ 2 := by
    intro f hf ω ω' i j
    have h1 := hsq_bd f (hS_bound f hf) (X ω' i j)
    have h2 := hsq_bd f (hS_bound f hf) (X ω i j)
    have htri : |(f (X ω' i j) - f0 (X ω' i j)) ^ 2 - (f (X ω i j) - f0 (X ω i j)) ^ 2|
        ≤ |(f (X ω' i j) - f0 (X ω' i j)) ^ 2| + |(f (X ω i j) - f0 (X ω i j)) ^ 2| := by
      have hraw := abs_add_le ((f (X ω' i j) - f0 (X ω' i j)) ^ 2) (-((f (X ω i j) - f0 (X ω i j)) ^ 2))
      simpa only [abs_neg] using hraw
    linarith
  have hsum_diff_bd : ∀ f ∈ S, ∀ (ω ω' : Ωp),
      |∑ i : Fin n, ∑ j : Fin m,
          ((f (X ω' i j) - f0 (X ω' i j)) ^ 2 - (f (X ω i j) - f0 (X ω i j)) ^ 2)|
        ≤ ((n : ℝ) * (m : ℝ)) * (2 * (2 * b1) ^ 2) := by
    intro f hf ω ω'
    have hinner : ∀ i : Fin n,
        |∑ j : Fin m, ((f (X ω' i j) - f0 (X ω' i j)) ^ 2 - (f (X ω i j) - f0 (X ω i j)) ^ 2)|
          ≤ (m : ℝ) * (2 * (2 * b1) ^ 2) := by
      intro i
      calc |∑ j : Fin m, ((f (X ω' i j) - f0 (X ω' i j)) ^ 2 - (f (X ω i j) - f0 (X ω i j)) ^ 2)|
          ≤ ∑ j : Fin m,
              |((f (X ω' i j) - f0 (X ω' i j)) ^ 2 - (f (X ω i j) - f0 (X ω i j)) ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin m, (2 * (2 * b1) ^ 2) :=
            Finset.sum_le_sum (fun j _ => hterm_diff_bd f hf ω ω' i j)
        _ = (m : ℝ) * (2 * (2 * b1) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc |∑ i : Fin n, ∑ j : Fin m,
            ((f (X ω' i j) - f0 (X ω' i j)) ^ 2 - (f (X ω i j) - f0 (X ω i j)) ^ 2)|
        ≤ ∑ i : Fin n, |∑ j : Fin m,
            ((f (X ω' i j) - f0 (X ω' i j)) ^ 2 - (f (X ω i j) - f0 (X ω i j)) ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (m : ℝ) * (2 * (2 * b1) ^ 2) :=
          Finset.sum_le_sum (fun i _ => hinner i)
      _ = ((n : ℝ) * (m : ℝ)) * (2 * (2 * b1) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hK_bd : ∀ (ω ω' : Ωp),
      |(↑(S.sup fun f => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        ((f (X ω' i j) - f0 (X ω' i j)) ^ 2 - (f (X ω i j) - f0 (X ω i j)) ^ 2))) : ℝ)|
        ≤ 2 * (2 * b1) ^ 2 := by
    intro ω ω'
    have hC : (0 : ℝ) ≤ 2 * (2 * b1) ^ 2 := by
      have h0 : (0 : ℝ) ≤ (2 * b1) ^ 2 := sq_nonneg _
      linarith
    have h1 : (S.sup fun f => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        ((f (X ω' i j) - f0 (X ω' i j)) ^ 2 - (f (X ω i j) - f0 (X ω i j)) ^ 2)))
        ≤ (⟨2 * (2 * b1) ^ 2, hC⟩ : ℝ≥0) := by
      refine Finset.sup_le (fun f hf => ?_)
      rw [← NNReal.coe_le_coe]
      have hs := hsum_diff_bd f hf ω ω'
      have hinv : (0 : ℝ) ≤ ((n : ℝ) * (m : ℝ))⁻¹ := inv_nonneg.mpr (le_of_lt hNpos)
      have hb : ((n : ℝ) * (m : ℝ))⁻¹ * (((n : ℝ) * (m : ℝ)) * (2 * (2 * b1) ^ 2)) =
          2 * (2 * b1) ^ 2 := inv_mul_cancel_left₀ hNne (2 * (2 * b1) ^ 2)
      have h2 : |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          ((f (X ω' i j) - f0 (X ω' i j)) ^ 2 - (f (X ω i j) - f0 (X ω i j)) ^ 2)| ≤ 2 * (2 * b1) ^ 2 := by
        have h1' : |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
            ((f (X ω' i j) - f0 (X ω' i j)) ^ 2 - (f (X ω i j) - f0 (X ω i j)) ^ 2)|
            = ((n : ℝ) * (m : ℝ))⁻¹ * |∑ i : Fin n, ∑ j : Fin m,
            ((f (X ω' i j) - f0 (X ω' i j)) ^ 2 - (f (X ω i j) - f0 (X ω i j)) ^ 2)| := by
          rw [abs_mul, abs_inv, abs_of_pos hNpos]
        rw [h1']
        exact le_trans (mul_le_mul_of_nonneg_left hs hinv) (le_of_eq hb)
      rw [Real.coe_nnabs]
      exact h2
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    exact NNReal.coe_le_coe.mpr h1
  have hΦ_meas : ∀ f ∈ S, Measurable (fun p : Ωp × Ωp => ((n : ℝ) * (m : ℝ))⁻¹ *
      ∑ i : Fin n, ∑ j : Fin m,
        ((f (X p.2 i j) - f0 (X p.2 i j)) ^ 2 - (f (X p.1 i j) - f0 (X p.1 i j)) ^ 2)) := by
    intro f hf
    have h2 : Measurable fun p : Ωp × Ωp =>
        ∑ i : Fin n, ∑ j : Fin m, (f (X p.2 i j) - f0 (X p.2 i j)) ^ 2 :=
      (hsum_meas f (hS_meas f hf)).comp measurable_snd
    have h1 : Measurable fun p : Ωp × Ωp =>
        ∑ i : Fin n, ∑ j : Fin m, (f (X p.1 i j) - f0 (X p.1 i j)) ^ 2 :=
      (hsum_meas f (hS_meas f hf)).comp measurable_fst
    have hsum_eq : ∀ p : Ωp × Ωp, (∑ i : Fin n, ∑ j : Fin m,
        ((f (X p.2 i j) - f0 (X p.2 i j)) ^ 2 - (f (X p.1 i j) - f0 (X p.1 i j)) ^ 2))
        = (∑ i : Fin n, ∑ j : Fin m, (f (X p.2 i j) - f0 (X p.2 i j)) ^ 2) -
          (∑ i : Fin n, ∑ j : Fin m, (f (X p.1 i j) - f0 (X p.1 i j)) ^ 2) := by
      intro p
      simp only [← Finset.sum_sub_distrib]
    have heq : (fun p : Ωp × Ωp => ((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        ((f (X p.2 i j) - f0 (X p.2 i j)) ^ 2 - (f (X p.1 i j) - f0 (X p.1 i j)) ^ 2))
        = fun p : Ωp × Ωp => ((n : ℝ) * (m : ℝ))⁻¹ *
          ((∑ i : Fin n, ∑ j : Fin m, (f (X p.2 i j) - f0 (X p.2 i j)) ^ 2) -
            (∑ i : Fin n, ∑ j : Fin m, (f (X p.1 i j) - f0 (X p.1 i j)) ^ 2)) := by
      funext p
      rw [hsum_eq p]
    rw [heq]
    exact (h2.sub h1).const_mul _
  have hjoint_meas : Measurable fun p : Ωp × Ωp => (S.sup fun f => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ *
      ∑ i : Fin n, ∑ j : Fin m,
        ((f (X p.2 i j) - f0 (X p.2 i j)) ^ 2 - (f (X p.1 i j) - f0 (X p.1 i j)) ^ 2))) :=
    hsup_meas S (fun f p => ((n : ℝ) * (m : ℝ))⁻¹ *
      ∑ i : Fin n, ∑ j : Fin m,
        ((f (X p.2 i j) - f0 (X p.2 i j)) ^ 2 - (f (X p.1 i j) - f0 (X p.1 i j)) ^ 2)) hΦ_meas
  have hjoint_measR : Measurable fun p : Ωp × Ωp => (↑(S.sup fun f => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ *
      ∑ i : Fin n, ∑ j : Fin m,
        ((f (X p.2 i j) - f0 (X p.2 i j)) ^ 2 - (f (X p.1 i j) - f0 (X p.1 i j)) ^ 2))) : ℝ) :=
    continuous_subtype_val.measurable.comp hjoint_meas
  set A : (Ωs → ℝ) → ℝ := fun f => ∫ x : Ωs, (f x - f0 x) ^ 2 ∂Px with hA
  set B : (Ωs → ℝ) → Ωp → ℝ :=
    fun f ω => ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2 with hB
  set D : (Ωs → ℝ) → Ωp → Ωp → ℝ := fun f ω ω' => ∑ i : Fin n, ∑ j : Fin m,
    ((f (X ω' i j) - f0 (X ω' i j)) ^ 2 - (f (X ω i j) - f0 (X ω i j)) ^ 2) with hD
  have hBD : ∀ (f : Ωs → ℝ) (ω ω' : Ωp), B f ω' - B f ω = D f ω ω' := by
    intro f ω ω'
    rw [show B f ω' = ∑ i : Fin n, ∑ j : Fin m, (f (X ω' i j) - f0 (X ω' i j)) ^ 2 from rfl,
      show B f ω = ∑ i : Fin n, ∑ j : Fin m, (f (X ω i j) - f0 (X ω i j)) ^ 2 from rfl,
      show D f ω ω' = ∑ i : Fin n, ∑ j : Fin m,
        ((f (X ω' i j) - f0 (X ω' i j)) ^ 2 - (f (X ω i j) - f0 (X ω i j)) ^ 2) from rfl]
    simp only [← Finset.sum_sub_distrib]
  have hB_meas : ∀ f ∈ S, Measurable (B f) := fun f hf => hsum_meas f (hS_meas f hf)
  have hB_int : ∀ f ∈ S, Integrable (B f) μ :=
    fun f hf => hsum_int f (hS_meas f hf) (hS_bound f hf)
  have hA_bd' : ∀ f ∈ S, |A f| ≤ (2 * b1) ^ 2 :=
    fun f hf => hA_bd f (hS_meas f hf) (hS_bound f hf)
  have hG_bd' : ∀ f ∈ S, ∀ ω : Ωp, |((n : ℝ) * (m : ℝ))⁻¹ * B f ω| ≤ (2 * b1) ^ 2 :=
    fun f hf ω => hG_bd f hf ω
  have hD_bd : ∀ f ∈ S, ∀ (ω ω' : Ωp),
      |D f ω ω'| ≤ ((n : ℝ) * (m : ℝ)) * (2 * (2 * b1) ^ 2) :=
    fun f hf ω ω' => hsum_diff_bd f hf ω ω'
  have hmean' : ∀ f ∈ S, ∫ ω : Ωp, ((n : ℝ) * (m : ℝ))⁻¹ * B f ω ∂μ = A f :=
    fun f hf => hmean f (hS_meas f hf) (hS_bound f hf)
  have hK_bd' : ∀ (ω ω' : Ωp),
      |(↑(S.sup fun f => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * D f ω ω')) : ℝ)|
        ≤ 2 * (2 * b1) ^ 2 := fun ω ω' => hK_bd ω ω'
  have hD_meas_joint : Measurable fun p : Ωp × Ωp =>
      (S.sup fun f => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * D f p.1 p.2)) := by
    have hDm : ∀ f ∈ S, Measurable (fun p : Ωp × Ωp => ((n : ℝ) * (m : ℝ))⁻¹ * D f p.1 p.2) :=
      fun f hf => hΦ_meas f hf
    exact hsup_meas S (fun f p => ((n : ℝ) * (m : ℝ))⁻¹ * D f p.1 p.2) hDm
  have hD_measR : Measurable fun p : Ωp × Ωp =>
      (↑(S.sup fun f => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * D f p.1 p.2)) : ℝ) :=
    continuous_subtype_val.measurable.comp hD_meas_joint
  have hKint : ∀ ω : Ωp, Integrable (fun ω' : Ωp =>
      (↑(S.sup fun f => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * D f ω ω')) : ℝ)) μ := by
    intro ω
    have hm : Measurable fun ω' : Ωp =>
        (↑(S.sup fun f => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * D f ω ω')) : ℝ) := by
      have hpair : Measurable fun ω' : Ωp => (ω, ω') := Measurable.prodMk measurable_const measurable_id
      have h := hD_measR.comp hpair
      exact h
    refine Integrable.of_bound hm.aestronglyMeasurable (2 * (2 * b1) ^ 2)
      (Filter.Eventually.of_forall (fun ω' => ?_))
    rw [Real.norm_eq_abs]
    exact hK_bd' ω ω'
  have hstep : ∀ ω : Ωp,
      (↑(S.sup fun f => Real.nnabs (A f - ((n : ℝ) * (m : ℝ))⁻¹ * B f ω)) : ℝ)
      ≤ ∫ ω' : Ωp, (↑(S.sup fun f => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * D f ω ω')) : ℝ) ∂μ := by
    intro ω
    have hkey : ∀ f ∈ S, |A f - ((n : ℝ) * (m : ℝ))⁻¹ * B f ω|
        ≤ ∫ ω' : Ωp, (↑(S.sup fun f => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * D f ω ω')) : ℝ) ∂μ := by
      intro f hf
      have hInt1 : Integrable (fun ω' : Ωp => ((n : ℝ) * (m : ℝ))⁻¹ * B f ω') μ :=
        (hB_int f hf).const_mul _
      have hInt2 : Integrable (fun _ : Ωp => ((n : ℝ) * (m : ℝ))⁻¹ * B f ω) μ := integrable_const _
      have hkey_eq : A f - ((n : ℝ) * (m : ℝ))⁻¹ * B f ω
          = ∫ ω' : Ωp, ((n : ℝ) * (m : ℝ))⁻¹ * B f ω' - ((n : ℝ) * (m : ℝ))⁻¹ * B f ω ∂μ := by
        rw [integral_sub hInt1 hInt2, hmean' f hf]
        simp [MeasureTheory.Measure.real, hμ.measure_univ]
      rw [hkey_eq]
      refine le_trans abs_integral_le_integral_abs ?_
      refine integral_mono (hInt1.sub hInt2).abs (hKint ω) (fun ω' => ?_)
      rw [← mul_sub, hBD f ω ω', ← Real.coe_nnabs]
      exact NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun g : Ωs → ℝ => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * D g ω ω')) hf)
    have hCnn : (0 : ℝ) ≤
        ∫ ω' : Ωp, (↑(S.sup fun f => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * D f ω ω')) : ℝ) ∂μ :=
      integral_nonneg (fun ω' => NNReal.coe_nonneg _)
    have h1 : (S.sup fun f => Real.nnabs (A f - ((n : ℝ) * (m : ℝ))⁻¹ * B f ω))
        ≤ (⟨∫ ω' : Ωp,
            (↑(S.sup fun f => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * D f ω ω')) : ℝ) ∂μ,
          hCnn⟩ : ℝ≥0) := by
      refine Finset.sup_le (fun f hf => ?_)
      rw [← NNReal.coe_le_coe, Real.coe_nnabs]
      exact hkey f hf
    exact NNReal.coe_le_coe.mpr h1
  have hL_meas : Measurable fun ω : Ωp =>
      (↑(S.sup fun f => Real.nnabs (A f - ((n : ℝ) * (m : ℝ))⁻¹ * B f ω)) : ℝ) := by
    have hBm : ∀ f ∈ S, Measurable (fun p : Ωp × Ωp => A f - ((n : ℝ) * (m : ℝ))⁻¹ * B f p.2) := by
      intro f hf
      exact measurable_const.sub (((hB_meas f hf).comp measurable_snd).const_mul _)
    have h1 : Measurable fun p : Ωp × Ωp =>
        (S.sup fun f => Real.nnabs (A f - ((n : ℝ) * (m : ℝ))⁻¹ * B f p.2)) :=
      hsup_meas S (fun f p => A f - ((n : ℝ) * (m : ℝ))⁻¹ * B f p.2) hBm
    have h2 : Measurable fun ω : Ωp =>
        (S.sup fun f => Real.nnabs (A f - ((n : ℝ) * (m : ℝ))⁻¹ * B f ω)) := by
      have h := h1.comp (Measurable.prodMk measurable_id measurable_id)
      simpa using h
    exact continuous_subtype_val.measurable.comp h2
  have hL_int : Integrable (fun ω : Ωp =>
      (↑(S.sup fun f => Real.nnabs (A f - ((n : ℝ) * (m : ℝ))⁻¹ * B f ω)) : ℝ)) μ := by
    refine Integrable.of_bound hL_meas.aestronglyMeasurable (2 * (2 * b1) ^ 2)
      (Filter.Eventually.of_forall (fun ω => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    have hC : (0 : ℝ) ≤ 2 * (2 * b1) ^ 2 := by
      have h0 : (0 : ℝ) ≤ (2 * b1) ^ 2 := sq_nonneg _
      linarith
    have h1 : (S.sup fun f => Real.nnabs (A f - ((n : ℝ) * (m : ℝ))⁻¹ * B f ω))
        ≤ (⟨2 * (2 * b1) ^ 2, hC⟩ : ℝ≥0) := by
      refine Finset.sup_le (fun f hf => ?_)
      rw [← NNReal.coe_le_coe, Real.coe_nnabs]
      show |A f - ((n : ℝ) * (m : ℝ))⁻¹ * B f ω| ≤ 2 * (2 * b1) ^ 2
      have hA' := hA_bd' f hf
      have hG' := hG_bd' f hf ω
      have htri : |A f - ((n : ℝ) * (m : ℝ))⁻¹ * B f ω|
          ≤ |A f| + |((n : ℝ) * (m : ℝ))⁻¹ * B f ω| := by
        have hraw := abs_add_le (A f) (-(((n : ℝ) * (m : ℝ))⁻¹ * B f ω))
        simpa only [abs_neg] using hraw
      linarith
    exact NNReal.coe_le_coe.mpr h1
  have hR_meas : Measurable fun ω : Ωp =>
      ∫ ω' : Ωp, (↑(S.sup fun f => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * D f ω ω')) : ℝ) ∂μ := by
    have h2 : StronglyMeasurable fun ω : Ωp =>
        ∫ ω' : Ωp, (↑(S.sup fun f => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * D f ω ω')) : ℝ) ∂μ :=
      StronglyMeasurable.integral_prod_right (ν := μ) hD_measR.stronglyMeasurable
    exact h2.measurable
  have hR_int : Integrable (fun ω : Ωp =>
      ∫ ω' : Ωp, (↑(S.sup fun f => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * D f ω ω')) : ℝ) ∂μ) μ := by
    refine Integrable.of_bound hR_meas.aestronglyMeasurable (2 * (2 * b1) ^ 2)
      (Filter.Eventually.of_forall (fun ω => ?_))
    rw [Real.norm_eq_abs]
    calc |∫ ω' : Ωp,
            (↑(S.sup fun f => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * D f ω ω')) : ℝ) ∂μ|
        ≤ ∫ ω' : Ωp,
            |(↑(S.sup fun f => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * D f ω ω')) : ℝ)| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ω' : Ωp, (2 * (2 * b1) ^ 2) ∂μ :=
          integral_mono (hKint ω).abs (integrable_const _) (fun ω' => hK_bd' ω ω')
      _ = 2 * (2 * b1) ^ 2 := by
          rw [integral_const]
          simp [MeasureTheory.Measure.real, hμ.measure_univ]
  have hgoal :
      ∫ ω : Ωp, (↑(S.sup fun f => Real.nnabs (A f - ((n : ℝ) * (m : ℝ))⁻¹ * B f ω)) : ℝ) ∂μ
      ≤ ∫ ω : Ωp, ∫ ω' : Ωp,
        (↑(S.sup fun f => Real.nnabs (((n : ℝ) * (m : ℝ))⁻¹ * D f ω ω')) : ℝ) ∂μ ∂μ :=
    integral_mono hL_int hR_int hstep
  exact hgoal
  /- @proof-region region.target-node.session.f0ab116d4b7fc03c end -/

end
end Statlib.Imported

