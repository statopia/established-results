import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_3312495973_f48562ff_2e933b3c
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_3869928564_dde785cd_f14f23cb

namespace PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8


open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem statopia_math_node_2676307579_33bd8b27 : ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [CompleteSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (mu : Measure Ω) [IsProbabilityMeasure mu]
    (X Y : Ω → H)
    (hXmeas : Measurable X) (hYmeas : Measurable Y)
    (hXint : Integrable X mu) (hYint : Integrable Y mu)
    (hXcenter : ∫ ω, X ω ∂mu = 0) (hYcenter : ∫ ω, Y ω ∂mu = 0)
    (hindep : X ⟂ᵢ[mu] Y),
    ∫ ω, inner ℝ (X ω) (Y ω) ∂mu = 0 := by
  /- @proof-region region.target-node.session.fcb10222efca5fec begin -/
  intro H _ _ _ _ _ Ω _ mu _ X Y hXmeas hYmeas hXint hYint hXcenter hYcenter hindep
  set Φ : ℕ → H → H := fun n x => if ‖x‖ ≤ (n : ℝ) then x else 0 with hΦ
  have hΦmeas : ∀ n, Measurable (Φ n) := by
    intro n
    have hs : MeasurableSet {x : H | ‖x‖ ≤ (n : ℝ)} :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    have h1 : Measurable fun x : H => if x ∈ {y : H | ‖y‖ ≤ (n : ℝ)} then x else 0 :=
      Measurable.ite hs measurable_id measurable_const
    simpa only [hΦ, Set.mem_setOf_eq] using h1
  set Xn : ℕ → Ω → H := fun n ω => Φ n (X ω) with hXn
  set Yn : ℕ → Ω → H := fun n ω => Φ n (Y ω) with hYn
  have hXnmeas : ∀ n, Measurable (Xn n) := fun n => (hΦmeas n).comp hXmeas
  have hYnmeas : ∀ n, Measurable (Yn n) := fun n => (hΦmeas n).comp hYmeas
  have hXnval : ∀ n ω, Xn n ω = if ‖X ω‖ ≤ (n : ℝ) then X ω else 0 := by
    intro n ω; simp only [hXn, hΦ]
  have hYnval : ∀ n ω, Yn n ω = if ‖Y ω‖ ≤ (n : ℝ) then Y ω else 0 := by
    intro n ω; simp only [hYn, hΦ]
  have hXnbdd : ∀ n ω, ‖Xn n ω‖ ≤ (n : ℝ) := by
    intro n ω
    rw [hXnval n ω]
    split_ifs with hc
    · exact hc
    · simpa using Nat.cast_nonneg n
  have hYnbdd : ∀ n ω, ‖Yn n ω‖ ≤ (n : ℝ) := by
    intro n ω
    rw [hYnval n ω]
    split_ifs with hc
    · exact hc
    · simpa using Nat.cast_nonneg n
  have hXnle : ∀ n ω, ‖Xn n ω‖ ≤ ‖X ω‖ := by
    intro n ω
    rw [hXnval n ω]
    split_ifs with hc
    · exact le_rfl
    · simp
  have hYnle : ∀ n ω, ‖Yn n ω‖ ≤ ‖Y ω‖ := by
    intro n ω
    rw [hYnval n ω]
    split_ifs with hc
    · exact le_rfl
    · simp
  -- (no global norm-mean constants needed)

  set cn : ℕ → H := fun n => ∫ ω, Xn n ω ∂mu with hcn
  set dn : ℕ → H := fun n => ∫ ω, Yn n ω ∂mu with hdn
  have hXcnmeas : ∀ n, Measurable fun ω => Xn n ω - cn n := fun n =>
    ((continuous_id.sub continuous_const : Continuous fun x : H => x - cn n).measurable).comp
      (hXnmeas n)
  have hYcnmeas : ∀ n, Measurable fun ω => Yn n ω - dn n := fun n =>
    ((continuous_id.sub continuous_const : Continuous fun x : H => x - dn n).measurable).comp
      (hYnmeas n)
  have hXcnbdd : ∀ n, ∃ C : ℝ, ∀ ω, ‖Xn n ω - cn n‖ ≤ C := by
    intro n
    exact ⟨(n : ℝ) + ‖cn n‖, fun ω => by
      calc ‖Xn n ω - cn n‖ ≤ ‖Xn n ω‖ + ‖cn n‖ := norm_sub_le _ _
        _ ≤ (n : ℝ) + ‖cn n‖ := add_le_add (hXnbdd n ω) le_rfl⟩
  have hYcnbdd : ∀ n, ∃ C : ℝ, ∀ ω, ‖Yn n ω - dn n‖ ≤ C := by
    intro n
    exact ⟨(n : ℝ) + ‖dn n‖, fun ω => by
      calc ‖Yn n ω - dn n‖ ≤ ‖Yn n ω‖ + ‖dn n‖ := norm_sub_le _ _
        _ ≤ (n : ℝ) + ‖dn n‖ := add_le_add (hYnbdd n ω) le_rfl⟩

  have hSetXn : ∀ n, MeasurableSet {ω : Ω | ‖X ω‖ ≤ (n : ℝ)} := fun n =>
    hXmeas ((isClosed_le continuous_norm continuous_const).measurableSet)
  have hSetYn : ∀ n, MeasurableSet {ω : Ω | ‖Y ω‖ ≤ (n : ℝ)} := fun n =>
    hYmeas ((isClosed_le continuous_norm continuous_const).measurableSet)
  have hXnind : ∀ n, Xn n = {ω : Ω | ‖X ω‖ ≤ (n : ℝ)}.indicator X := by
    intro n
    funext ω
    rw [hXnval n ω, Set.indicator_apply]
    simp only [Set.mem_setOf_eq]
  have hYnind : ∀ n, Yn n = {ω : Ω | ‖Y ω‖ ≤ (n : ℝ)}.indicator Y := by
    intro n
    funext ω
    rw [hYnval n ω, Set.indicator_apply]
    simp only [Set.mem_setOf_eq]
  have hXnint : ∀ n, Integrable (Xn n) mu := fun n => by
    rw [hXnind n]
    exact hXint.indicator (hSetXn n)
  have hYnint : ∀ n, Integrable (Yn n) mu := fun n => by
    rw [hYnind n]
    exact hYint.indicator (hSetYn n)
  have hXcnint : ∀ n, Integrable (fun ω => Xn n ω - cn n) mu := by
    intro n
    have h := (MeasureTheory.integrable_add_const_iff (μ := mu) (f := Xn n)
      (c := -cn n)).mpr (hXnint n)
    simpa only [sub_eq_add_neg] using h
  have hYcnint : ∀ n, Integrable (fun ω => Yn n ω - dn n) mu := by
    intro n
    have h := (MeasureTheory.integrable_add_const_iff (μ := mu) (f := Yn n)
      (c := -dn n)).mpr (hYnint n)
    simpa only [sub_eq_add_neg] using h
  have hconstR : ∀ r : ℝ, ∫ _ : Ω, r ∂mu = r := by
    intro r
    rw [MeasureTheory.integral_const]
    simp
  have hscalar : ∀ (Z : Ω → H), Measurable Z → Integrable Z mu → ∀ a : H,
      ∫ ω, inner ℝ a (Z ω) ∂mu = inner ℝ a (∫ ω, Z ω ∂mu) := by
    intro Z hZmeas hZint a
    exact statopia_math_node_3312495973_f48562ff mu Z hZmeas hZint a
  have hXcncenter : ∀ n, ∫ ω, (Xn n ω - cn n) ∂mu = 0 := by
    intro n
    set m : H := ∫ ω, (Xn n ω - cn n) ∂mu with hm
    have hzero : inner ℝ m m = 0 := by
      have hmm : inner ℝ m m = ∫ ω, inner ℝ m (Xn n ω - cn n) ∂mu := by
        have h := hscalar (fun ω => Xn n ω - cn n) (hXcnmeas n) (hXcnint n) m
        rw [← hm] at h
        exact h.symm
      rw [hmm]
      have hmit : Integrable (fun ω => inner ℝ m (Xn n ω)) mu := by
        refine MeasureTheory.Integrable.of_bound ?_ (‖m‖ * (n : ℝ)) (Filter.Eventually.of_forall ?_)
        · exact MeasureTheory.AEStronglyMeasurable.const_inner (hXnint n).aestronglyMeasurable
        · intro ω
          exact (norm_inner_le_norm m (Xn n ω)).trans
            (mul_le_mul (le_refl ‖m‖) (hXnbdd n ω) (norm_nonneg _) (by positivity))
      have hcit : Integrable (fun _ : Ω => inner ℝ m (cn n)) mu := MeasureTheory.integrable_const _
      have hsplit : ∫ ω, inner ℝ m (Xn n ω - cn n) ∂mu
          = ∫ ω, inner ℝ m (Xn n ω) ∂mu - ∫ _ : Ω, inner ℝ m (cn n) ∂mu := by
        rw [← MeasureTheory.integral_sub hmit hcit]
        congr 1 with ω
        rw [inner_sub_right]
      rw [hsplit]
      have h1 : ∫ ω, inner ℝ m (Xn n ω) ∂mu = inner ℝ m (cn n) := by
        have h := hscalar (Xn n) (hXnmeas n) (hXnint n) m
        rw [hcn] at ⊢
        exact h
      have h2 : ∫ _ : Ω, inner ℝ m (cn n) ∂mu = inner ℝ m (cn n) := hconstR _
      rw [h1, h2, sub_self]
    exact inner_self_eq_zero.mp hzero
  have hYcncenter : ∀ n, ∫ ω, (Yn n ω - dn n) ∂mu = 0 := by
    intro n
    set m : H := ∫ ω, (Yn n ω - dn n) ∂mu with hm
    have hzero : inner ℝ m m = 0 := by
      have hmm : inner ℝ m m = ∫ ω, inner ℝ m (Yn n ω - dn n) ∂mu := by
        have h := hscalar (fun ω => Yn n ω - dn n) (hYcnmeas n) (hYcnint n) m
        rw [← hm] at h
        exact h.symm
      rw [hmm]
      have hmit : Integrable (fun ω => inner ℝ m (Yn n ω)) mu := by
        refine MeasureTheory.Integrable.of_bound ?_ (‖m‖ * (n : ℝ)) (Filter.Eventually.of_forall ?_)
        · exact MeasureTheory.AEStronglyMeasurable.const_inner (hYnint n).aestronglyMeasurable
        · intro ω
          exact (norm_inner_le_norm m (Yn n ω)).trans
            (mul_le_mul (le_refl ‖m‖) (hYnbdd n ω) (norm_nonneg _) (by positivity))
      have hcit : Integrable (fun _ : Ω => inner ℝ m (dn n)) mu := MeasureTheory.integrable_const _
      have hsplit : ∫ ω, inner ℝ m (Yn n ω - dn n) ∂mu
          = ∫ ω, inner ℝ m (Yn n ω) ∂mu - ∫ _ : Ω, inner ℝ m (dn n) ∂mu := by
        rw [← MeasureTheory.integral_sub hmit hcit]
        congr 1 with ω
        rw [inner_sub_right]
      rw [hsplit]
      have h1 : ∫ ω, inner ℝ m (Yn n ω) ∂mu = inner ℝ m (dn n) := by
        have h := hscalar (Yn n) (hYnmeas n) (hYnint n) m
        rw [hdn] at ⊢
        exact h
      have h2 : ∫ _ : Ω, inner ℝ m (dn n) ∂mu = inner ℝ m (dn n) := hconstR _
      rw [h1, h2, sub_self]
    exact inner_self_eq_zero.mp hzero

  have hXcnYnindep : ∀ n, IndepFun (fun ω => Xn n ω - cn n) (fun ω => Yn n ω - dn n) mu := by
    intro n
    have hφ : Measurable fun x : H => Φ n x - cn n :=
      ((continuous_id.sub continuous_const : Continuous fun y : H => y - cn n)).measurable.comp
        (hΦmeas n)
    have hψ : Measurable fun x : H => Φ n x - dn n :=
      ((continuous_id.sub continuous_const : Continuous fun y : H => y - dn n)).measurable.comp
        (hΦmeas n)
    have h := hindep.comp (φ := fun x : H => Φ n x - cn n) (ψ := fun x : H => Φ n x - dn n) hφ hψ
    simpa only [hXn, hYn, Function.comp_apply] using h

  have hchild : ∀ n, ∫ ω, inner ℝ (Xn n ω - cn n) (Yn n ω - dn n) ∂mu = 0 := by
    intro n
    exact statopia_math_node_3869928564_dde785cd mu (fun ω => Xn n ω - cn n)
      (fun ω => Yn n ω - dn n) (hXcnmeas n) (hYcnmeas n) (hXcnint n) (hYcnint n)
      (hXcnbdd n) (hYcnbdd n) (hXcncenter n) (hYcncenter n) (hXcnYnindep n)



  have hbXc : ∀ n ω, ‖Xn n ω - cn n‖ ≤ (n : ℝ) + ‖cn n‖ := fun n ω => by
    calc ‖Xn n ω - cn n‖ ≤ ‖Xn n ω‖ + ‖cn n‖ := norm_sub_le _ _
      _ ≤ (n : ℝ) + ‖cn n‖ := add_le_add (hXnbdd n ω) le_rfl
  have hbYc : ∀ n ω, ‖Yn n ω - dn n‖ ≤ (n : ℝ) + ‖dn n‖ := fun n ω => by
    calc ‖Yn n ω - dn n‖ ≤ ‖Yn n ω‖ + ‖dn n‖ := norm_sub_le _ _
      _ ≤ (n : ℝ) + ‖dn n‖ := add_le_add (hYnbdd n ω) le_rfl
  have hiXcYc : ∀ n, Integrable (fun ω => inner ℝ (Xn n ω - cn n) (Yn n ω - dn n)) mu := by
    intro n
    refine MeasureTheory.Integrable.of_bound ?_ (((n : ℝ) + ‖cn n‖) * ((n : ℝ) + ‖dn n‖))
      (Filter.Eventually.of_forall ?_)
    · exact MeasureTheory.AEStronglyMeasurable.inner (hXcnint n).aestronglyMeasurable
        (hYcnint n).aestronglyMeasurable
    · intro ω
      exact (norm_inner_le_norm (Xn n ω - cn n) (Yn n ω - dn n)).trans
        (mul_le_mul (hbXc n ω) (hbYc n ω) (norm_nonneg _) (by positivity))
  have hiXcYn : ∀ n, Integrable (fun ω => inner ℝ (Xn n ω - cn n) (Yn n ω)) mu := by
    intro n
    refine MeasureTheory.Integrable.of_bound ?_ (((n : ℝ) + ‖cn n‖) * (n : ℝ))
      (Filter.Eventually.of_forall ?_)
    · exact MeasureTheory.AEStronglyMeasurable.inner (hXcnint n).aestronglyMeasurable
        (hYnint n).aestronglyMeasurable
    · intro ω
      exact (norm_inner_le_norm (Xn n ω - cn n) (Yn n ω)).trans
        (mul_le_mul (hbXc n ω) (hYnbdd n ω) (norm_nonneg _) (by positivity))
  have hicnYn : ∀ n, Integrable (fun ω => inner ℝ (cn n) (Yn n ω)) mu := by
    intro n
    refine MeasureTheory.Integrable.of_bound ?_ (‖cn n‖ * (n : ℝ)) (Filter.Eventually.of_forall ?_)
    · exact MeasureTheory.AEStronglyMeasurable.const_inner (hYnint n).aestronglyMeasurable
    · intro ω
      exact (norm_inner_le_norm (cn n) (Yn n ω)).trans
        (mul_le_mul (le_refl ‖cn n‖) (hYnbdd n ω) (norm_nonneg _) (norm_nonneg _))
  have hidnXc : ∀ n, Integrable (fun ω => inner ℝ (dn n) (Xn n ω - cn n)) mu := by
    intro n
    refine MeasureTheory.Integrable.of_bound ?_ (‖dn n‖ * ((n : ℝ) + ‖cn n‖))
      (Filter.Eventually.of_forall ?_)
    · exact MeasureTheory.AEStronglyMeasurable.const_inner (hXcnint n).aestronglyMeasurable
    · intro ω
      exact (norm_inner_le_norm (dn n) (Xn n ω - cn n)).trans
        (mul_le_mul (le_refl ‖dn n‖) (hbXc n ω) (norm_nonneg _) (norm_nonneg _))
  have hval : ∀ n, ∫ ω, inner ℝ (Xn n ω) (Yn n ω) ∂mu = inner ℝ (cn n) (dn n) := by
    intro n
    have hdnXc : ∫ ω, inner ℝ (dn n) (Xn n ω - cn n) ∂mu = 0 := by
      have h := hscalar (fun ω => Xn n ω - cn n) (hXcnmeas n) (hXcnint n) (dn n)
      rw [hXcncenter n] at h
      simpa using h
    have hcnYn : ∫ ω, inner ℝ (cn n) (Yn n ω) ∂mu = inner ℝ (cn n) (dn n) := by
      have h := hscalar (Yn n) (hYnmeas n) (hYnint n) (cn n)
      rw [hdn] at ⊢
      exact h



    have hs1 : ∫ ω, inner ℝ (Xn n ω) (Yn n ω) ∂mu
        = ∫ ω, inner ℝ (Xn n ω - cn n) (Yn n ω) ∂mu
          + ∫ ω, inner ℝ (cn n) (Yn n ω) ∂mu := by
      rw [← MeasureTheory.integral_add (hiXcYn n) (hicnYn n)]
      simp only [inner_sub_left, sub_add_cancel]
    have hs2 : ∫ ω, inner ℝ (Xn n ω - cn n) (Yn n ω) ∂mu
        = ∫ ω, inner ℝ (Xn n ω - cn n) (Yn n ω - dn n) ∂mu
          + ∫ ω, inner ℝ (dn n) (Xn n ω - cn n) ∂mu := by
      rw [← MeasureTheory.integral_add (hiXcYc n) (hidnXc n)]
      congr 1 with ω
      rw [inner_sub_right, real_inner_comm (dn n) (Xn n ω - cn n), sub_add_cancel]
    calc ∫ ω, inner ℝ (Xn n ω) (Yn n ω) ∂mu
        = ∫ ω, inner ℝ (Xn n ω - cn n) (Yn n ω) ∂mu
          + ∫ ω, inner ℝ (cn n) (Yn n ω) ∂mu := hs1
      _ = (∫ ω, inner ℝ (Xn n ω - cn n) (Yn n ω - dn n) ∂mu
            + ∫ ω, inner ℝ (dn n) (Xn n ω - cn n) ∂mu)
          + ∫ ω, inner ℝ (cn n) (Yn n ω) ∂mu := by rw [hs2]
      _ = inner ℝ (cn n) (dn n) := by
            rw [hchild n, hdnXc, hcnYn]
            simp
  have hXnintN : Integrable (fun ω => ‖X ω‖) mu :=
    (MeasureTheory.integrable_norm_iff hXint.aestronglyMeasurable).mpr hXint
  have hYnintN : Integrable (fun ω => ‖Y ω‖) mu :=
    (MeasureTheory.integrable_norm_iff hYint.aestronglyMeasurable).mpr hYint
  have hprodint : Integrable (fun ω => ‖X ω‖ * ‖Y ω‖) mu :=
    ProbabilityTheory.IndepFun.integrable_mul (hindep.comp measurable_norm measurable_norm)
      hXnintN hYnintN
  have hXnTend : ∀ ω : Ω, Tendsto (fun n : ℕ => Xn n ω) atTop (nhds (X ω)) := by
    intro ω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_ge ‖X ω‖
    refine ⟨N, fun n hn => ?_⟩
    have heq : Xn n ω = X ω := by
      rw [hXnval n ω, if_pos]
      exact hN.trans (by exact_mod_cast hn)
    rw [dist_eq_norm, heq, sub_self, norm_zero]
    exact hε
  have hYnTend : ∀ ω : Ω, Tendsto (fun n : ℕ => Yn n ω) atTop (nhds (Y ω)) := by
    intro ω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_ge ‖Y ω‖
    refine ⟨N, fun n hn => ?_⟩
    have heq : Yn n ω = Y ω := by
      rw [hYnval n ω, if_pos]
      exact hN.trans (by exact_mod_cast hn)
    rw [dist_eq_norm, heq, sub_self, norm_zero]
    exact hε
  have hcn0 : Tendsto (fun n : ℕ => cn n) atTop (nhds 0) := by
    have h := MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := mu) (F := Xn) (f := X) (bound := fun ω => ‖X ω‖)
      (fun n => (hXnint n).aestronglyMeasurable) hXnintN
      (fun n => Filter.Eventually.of_forall (fun ω => hXnle n ω))
      (Filter.Eventually.of_forall hXnTend)
    rw [hXcenter] at h
    simpa only [hcn] using h
  have hdn0 : Tendsto (fun n : ℕ => dn n) atTop (nhds 0) := by
    have h := MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := mu) (F := Yn) (f := Y) (bound := fun ω => ‖Y ω‖)
      (fun n => (hYnint n).aestronglyMeasurable) hYnintN
      (fun n => Filter.Eventually.of_forall (fun ω => hYnle n ω))
      (Filter.Eventually.of_forall hYnTend)
    rw [hYcenter] at h
    simpa only [hdn] using h
  have hcontInner : Continuous fun z : H × H => inner ℝ z.1 z.2 := continuous_inner
  have hpairLim : Tendsto (fun n : ℕ => inner ℝ (cn n) (dn n)) atTop (nhds 0) := by
    have hp : Tendsto (fun n : ℕ => (cn n, dn n)) atTop (nhds ((0 : H), (0 : H))) :=
      hcn0.prodMk_nhds hdn0
    have h2 : Tendsto (fun z : H × H => inner ℝ z.1 z.2) (nhds ((0 : H), (0 : H)))
        (nhds (inner ℝ (0 : H) (0 : H))) := hcontInner.tendsto ((0 : H), (0 : H))
    have h3 : Tendsto (fun n : ℕ => inner ℝ (cn n) (dn n)) atTop
        (nhds (inner ℝ (0 : H) (0 : H))) := h2.comp hp
    simpa using h3
  have hlimXnYn : Tendsto (fun n : ℕ => ∫ ω, inner ℝ (Xn n ω) (Yn n ω) ∂mu) atTop
      (nhds (∫ ω, inner ℝ (X ω) (Y ω) ∂mu)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := mu) (F := fun n ω => inner ℝ (Xn n ω) (Yn n ω))
      (f := fun ω => inner ℝ (X ω) (Y ω)) (bound := fun ω => ‖X ω‖ * ‖Y ω‖) ?_ hprodint ?_ ?_
    · intro n
      exact MeasureTheory.AEStronglyMeasurable.inner (hXnint n).aestronglyMeasurable
        (hYnint n).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall (fun ω => ?_)
      exact (norm_inner_le_norm (Xn n ω) (Yn n ω)).trans
        (mul_le_mul (hXnle n ω) (hYnle n ω) (norm_nonneg _) (norm_nonneg _))
    · refine Filter.Eventually.of_forall (fun ω => ?_)
      have h2 : Tendsto (fun z : H × H => inner ℝ z.1 z.2) (nhds ((X ω), (Y ω)))
          (nhds (inner ℝ (X ω) (Y ω))) := hcontInner.tendsto ((X ω), (Y ω))
      exact h2.comp ((hXnTend ω).prodMk_nhds (hYnTend ω))

  have hlimVal : Tendsto (fun n : ℕ => ∫ ω, inner ℝ (Xn n ω) (Yn n ω) ∂mu) atTop (nhds 0) := by
    have heq : (fun n : ℕ => ∫ ω, inner ℝ (Xn n ω) (Yn n ω) ∂mu)
        = fun n => inner ℝ (cn n) (dn n) := funext hval
    rw [heq]
    exact hpairLim
  exact tendsto_nhds_unique hlimXnYn hlimVal



  /- @proof-region region.target-node.session.fcb10222efca5fec end -/

end Statlib.Imported
end

