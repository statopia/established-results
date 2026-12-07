import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base

namespace PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_508169132_0126fbb9 : ∀ {ι : Type*} [Fintype ι]
    {J : Type*} [Fintype J] [Nonempty J]
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (a : Ω → ι → ℝ) (c : Ω → ι → J → ℝ)
    (ha0 : ∀ p : ι, Measurable (fun ω => a ω p))
    (ha3 : ∀ p : ι, ∫ ω, a ω p ∂P = 0)
    (ha4 : ∀ p : ι, ∀ ω, |a ω p| ≤ M)
    (ha5 : ∀ p : ι, ∀ j : J, Measurable (fun ω => c ω p j))
    (ha6 : ∀ p : ι, ∀ j : J, ∀ ω, |c ω p j| ≤ K),
    ∫ ω, (∫ ω'', (⨆ j : J, |∑ p : ι, a ω p * c ω'' p j|) ∂P) ∂P
      ≤ ∫ ω'', (∫ ω, (∫ ω', (⨆ j : J, |∑ p : ι, (a ω p - a ω' p) * c ω'' p j|) ∂P) ∂P) ∂P := by
  /- @proof-region region.target-node.session.ea2ae6e9721b706a begin -/
  intro ι _ J _ _ Ω _ P _ M K hM hK a c ha0 ha3 ha4 ha5 ha6
  classical
  have hpt : ∀ (ω ω'' : Ω), (⨆ j : J, |∑ p : ι, a ω p * c ω'' p j|)
      ≤ ∫ ω' : Ω, (⨆ j : J, |∑ p : ι, (a ω p - a ω' p) * c ω'' p j|) ∂P := by
    intro ω ω''
    have hInta : ∀ p : ι, Integrable (fun ω' : Ω => a ω' p) P := by
      intro p
      refine Integrable.of_bound (ha0 p).aestronglyMeasurable M (ae_of_all _ ?_)
      intro ω'
      rw [Real.norm_eq_abs]; exact ha4 p ω'
    have hconst : ∀ p : ι, (∫ ω' : Ω, (a ω p - a ω' p) ∂P) = a ω p := by
      intro p
      have h1 : (∫ ω' : Ω, a ω p ∂P) = a ω p := by
        rw [integral_const, probReal_univ, one_smul]
      have h2 : (∫ ω' : Ω, a ω' p ∂P) = 0 := ha3 p
      rw [integral_sub (integrable_const (a ω p)) (hInta p), h1, h2, sub_zero]
    have hId : ∀ j : J, (∑ p : ι, a ω p * c ω'' p j)
        = ∫ ω' : Ω, ∑ p : ι, (a ω p - a ω' p) * c ω'' p j ∂P := by
      intro j
      have hterm : ∀ p : ι, a ω p * c ω'' p j
          = ∫ ω' : Ω, (a ω p - a ω' p) * c ω'' p j ∂P := by
        intro p
        calc a ω p * c ω'' p j
            = (∫ ω' : Ω, (a ω p - a ω' p) ∂P) * c ω'' p j := by rw [hconst p]
          _ = ∫ ω' : Ω, (a ω p - a ω' p) * c ω'' p j ∂P := by rw [integral_mul_const]
      rw [Finset.sum_congr rfl (fun p _ => hterm p)]
      exact (integral_finset_sum Finset.univ
        (fun p _ => (Integrable.sub (integrable_const (a ω p)) (hInta p)).mul_const (c ω'' p j))).symm
    have m_abs : ∀ j : J, Measurable (fun ω' : Ω =>
        |∑ p : ι, (a ω p - a ω' p) * c ω'' p j|) := by
      intro j
      apply Measurable.abs
      exact Finset.measurable_sum Finset.univ
        (fun p _ => (measurable_const.sub (ha0 p)).mul_const (c ω'' p j))
    have m_sup : Measurable (fun ω' : Ω =>
        ⨆ j : J, |∑ p : ι, (a ω p - a ω' p) * c ω'' p j|) := by
      have h : Measurable (Finset.univ.sup' Finset.univ_nonempty
          (fun j : J => fun x : Ω => |∑ p : ι, (a ω p - a x p) * c ω'' p j|)) := by
        apply Finset.measurable_sup'
        intro j _
        exact m_abs j
      have h2 : Measurable (fun x : Ω =>
          Finset.univ.sup' Finset.univ_nonempty
            (fun j : J => |∑ p : ι, (a ω p - a x p) * c ω'' p j|)) := by
        have e : (fun x : Ω => Finset.univ.sup' Finset.univ_nonempty
              (fun j : J => |∑ p : ι, (a ω p - a x p) * c ω'' p j|))
            = (Finset.univ.sup' Finset.univ_nonempty
              (fun j : J => fun x : Ω => |∑ p : ι, (a ω p - a x p) * c ω'' p j|)) := by
          funext x
          simp only [Finset.sup'_apply]
        rw [e]
        exact h
      simpa only [← Finset.sup'_univ_eq_ciSup] using h2
    have hRbound : ∀ (x : Ω) (j : J),
        |∑ p : ι, (a ω p - a x p) * c ω'' p j| ≤ (Fintype.card ι : ℝ) * (2 * M) * K := by
      intro x j
      calc |∑ p : ι, (a ω p - a x p) * c ω'' p j|
          ≤ ∑ p : ι, |(a ω p - a x p) * c ω'' p j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ p : ι, |a ω p - a x p| * |c ω'' p j| := by simp [abs_mul]
        _ ≤ ∑ p : ι, (2 * M) * K := by
            apply Finset.sum_le_sum
            intro p _
            have hb : |a ω p - a x p| ≤ 2 * M := by
              have h1 : |a ω p - a x p| ≤ |a ω p| + |a x p| := by
                rw [sub_eq_add_neg]
                calc |a ω p + -(a x p)| ≤ |a ω p| + |-(a x p)| := abs_add_le _ _
                  _ = |a ω p| + |a x p| := by rw [abs_neg]
              linarith [h1, ha4 p ω, ha4 p x]
            exact mul_le_mul hb (ha6 p j ω'') (abs_nonneg _) (by linarith)
        _ = (Fintype.card ι : ℝ) * (2 * M) * K := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have int_abs : ∀ j : J, Integrable (fun ω' : Ω =>
        |∑ p : ι, (a ω p - a ω' p) * c ω'' p j|) P := by
      intro j
      refine Integrable.of_bound (m_abs j).aestronglyMeasurable
        ((Fintype.card ι : ℝ) * (2 * M) * K) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_abs]
      exact hRbound x j
    have int_sup : Integrable (fun ω' : Ω =>
        ⨆ j : J, |∑ p : ι, (a ω p - a ω' p) * c ω'' p j|) P := by
      refine Integrable.of_bound m_sup.aestronglyMeasurable
        ((Fintype.card ι : ℝ) * (2 * M) * K) ?_
      filter_upwards with x
      have hnonneg : 0 ≤ (⨆ j : J, |∑ p : ι, (a ω p - a x p) * c ω'' p j|) :=
        le_trans (abs_nonneg _)
          (le_ciSup (Finite.bddAbove_range
            (fun j : J => |∑ p : ι, (a ω p - a x p) * c ω'' p j|)) (Classical.arbitrary J))
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact ciSup_le (fun j => hRbound x j)
    apply ciSup_le
    intro j
    calc |∑ p : ι, a ω p * c ω'' p j|
        = |∫ ω' : Ω, ∑ p : ι, (a ω p - a ω' p) * c ω'' p j ∂P| := by rw [hId j]
      _ ≤ ∫ ω' : Ω, |∑ p : ι, (a ω p - a ω' p) * c ω'' p j| ∂P := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (fun ω' : Ω =>
              ∑ p : ι, (a ω p - a ω' p) * c ω'' p j))
      _ ≤ ∫ ω' : Ω, (⨆ j : J, |∑ p : ι, (a ω p - a ω' p) * c ω'' p j|) ∂P := by
          apply integral_mono (int_abs j) int_sup
          intro x
          exact le_ciSup (Finite.bddAbove_range
            (fun j : J => |∑ p : ι, (a ω p - a x p) * c ω'' p j|)) j
  have m_sup_ω'' : ∀ (ω : Ω),
      Measurable (fun ω'' : Ω => ⨆ j : J, |∑ p : ι, a ω p * c ω'' p j|) := by
    intro ω
    have h : Measurable (Finset.univ.sup' Finset.univ_nonempty
        (fun j : J => fun x : Ω => |∑ p : ι, a ω p * c x p j|)) := by
      apply Finset.measurable_sup'
      intro j _
      exact (Finset.measurable_sum Finset.univ (fun p _ => (ha5 p j).const_mul (a ω p))).abs
    have h2 : Measurable (fun x : Ω =>
        Finset.univ.sup' Finset.univ_nonempty (fun j : J => |∑ p : ι, a ω p * c x p j|)) := by
      have e : (fun x : Ω => Finset.univ.sup' Finset.univ_nonempty
            (fun j : J => |∑ p : ι, a ω p * c x p j|))
          = (Finset.univ.sup' Finset.univ_nonempty
            (fun j : J => fun x : Ω => |∑ p : ι, a ω p * c x p j|)) := by
        funext x
        simp only [Finset.sup'_apply]
      rw [e]
      exact h
    simpa only [← Finset.sup'_univ_eq_ciSup] using h2
  have h_int_L : ∀ ω : Ω,
      Integrable (fun ω'' : Ω => (⨆ j : J, |∑ p : ι, a ω p * c ω'' p j|)) P := by
    intro ω
    refine Integrable.of_bound ((m_sup_ω'' ω).aestronglyMeasurable) ((Fintype.card ι : ℝ) * M * K) ?_
    filter_upwards with ω''
    have hbound : ∀ j : J, |∑ p : ι, a ω p * c ω'' p j| ≤ (Fintype.card ι : ℝ) * M * K := by
      intro j
      calc |∑ p : ι, a ω p * c ω'' p j| ≤ ∑ p : ι, |a ω p * c ω'' p j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ p : ι, |a ω p| * |c ω'' p j| := by simp [abs_mul]
        _ ≤ ∑ p : ι, M * K := by
            apply Finset.sum_le_sum
            intro p _
            exact mul_le_mul (ha4 p ω) (ha6 p j ω'') (abs_nonneg _) hM
        _ = (Fintype.card ι : ℝ) * M * K := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hnonneg : 0 ≤ (⨆ j : J, |∑ p : ι, a ω p * c ω'' p j|) :=
      le_trans (abs_nonneg _)
        (le_ciSup (Finite.bddAbove_range (fun j : J => |∑ p : ι, a ω p * c ω'' p j|))
          (Classical.arbitrary J))
    have hle : (⨆ j : J, |∑ p : ι, a ω p * c ω'' p j|) ≤ (Fintype.card ι : ℝ) * M * K :=
      ciSup_le hbound
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact hle
  have hL_bound : ∀ (ω ω'' : Ω),
      (⨆ j : J, |∑ p : ι, a ω p * c ω'' p j|) ≤ (Fintype.card ι : ℝ) * M * K := by
    intro ω ω''
    apply ciSup_le
    intro j
    calc |∑ p : ι, a ω p * c ω'' p j| ≤ ∑ p : ι, |a ω p * c ω'' p j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p : ι, |a ω p| * |c ω'' p j| := by simp [abs_mul]
      _ ≤ ∑ p : ι, M * K := by
          apply Finset.sum_le_sum
          intro p _
          exact mul_le_mul (ha4 p ω) (ha6 p j ω'') (abs_nonneg _) hM
      _ = (Fintype.card ι : ℝ) * M * K := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hL_nonneg : ∀ (ω ω'' : Ω), 0 ≤ (⨆ j : J, |∑ p : ι, a ω p * c ω'' p j|) := by
    intro ω ω''
    exact le_trans (abs_nonneg _)
      (le_ciSup (Finite.bddAbove_range (fun j : J => |∑ p : ι, a ω p * c ω'' p j|))
        (Classical.arbitrary J))
  have hR_bound : ∀ (ω x y : Ω) (j : J),
      |∑ p : ι, (a ω p - a x p) * c y p j| ≤ (Fintype.card ι : ℝ) * (2 * M) * K := by
    intro ω x y j
    calc |∑ p : ι, (a ω p - a x p) * c y p j|
        ≤ ∑ p : ι, |(a ω p - a x p) * c y p j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p : ι, |a ω p - a x p| * |c y p j| := by simp [abs_mul]
      _ ≤ ∑ p : ι, (2 * M) * K := by
          apply Finset.sum_le_sum
          intro p _
          have hb : |a ω p - a x p| ≤ 2 * M := by
            have h1 : |a ω p - a x p| ≤ |a ω p| + |a x p| := by
              rw [sub_eq_add_neg]
              calc |a ω p + -(a x p)| ≤ |a ω p| + |-(a x p)| := abs_add_le _ _
                _ = |a ω p| + |a x p| := by rw [abs_neg]
            linarith [h1, ha4 p ω, ha4 p x]
          exact mul_le_mul hb (ha6 p j y) (abs_nonneg _) (by linarith)
      _ = (Fintype.card ι : ℝ) * (2 * M) * K := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hR_sup_le : ∀ (ω x y : Ω),
      (⨆ j : J, |∑ p : ι, (a ω p - a x p) * c y p j|) ≤ (Fintype.card ι : ℝ) * (2 * M) * K := by
    intro ω x y
    exact ciSup_le (fun j => hR_bound ω x y j)
  have hR_nonneg : ∀ (ω x y : Ω), 0 ≤ (⨆ j : J, |∑ p : ι, (a ω p - a x p) * c y p j|) := by
    intro ω x y
    exact le_trans (abs_nonneg _)
      (le_ciSup (Finite.bddAbove_range (fun j : J => |∑ p : ι, (a ω p - a x p) * c y p j|))
        (Classical.arbitrary J))
  have mR_abs : ∀ (ω y : Ω) (j : J),
      Measurable (fun x' : Ω => |∑ p : ι, (a ω p - a x' p) * c y p j|) := by
    intro ω y j
    apply Measurable.abs
    exact Finset.measurable_sum Finset.univ
      (fun p _ => (measurable_const.sub (ha0 p)).mul_const (c y p j))
  have mR_sup : ∀ (ω y : Ω),
      Measurable (fun x' : Ω => ⨆ j : J, |∑ p : ι, (a ω p - a x' p) * c y p j|) := by
    intro ω y
    have h : Measurable (Finset.univ.sup' Finset.univ_nonempty
        (fun j : J => fun x' : Ω => |∑ p : ι, (a ω p - a x' p) * c y p j|)) := by
      apply Finset.measurable_sup'
      intro j _
      exact mR_abs ω y j
    have h2 : Measurable (fun x' : Ω => Finset.univ.sup' Finset.univ_nonempty
        (fun j : J => |∑ p : ι, (a ω p - a x' p) * c y p j|)) := by
      have e : (fun x' : Ω => Finset.univ.sup' Finset.univ_nonempty
            (fun j : J => |∑ p : ι, (a ω p - a x' p) * c y p j|))
          = (Finset.univ.sup' Finset.univ_nonempty
            (fun j : J => fun x' : Ω => |∑ p : ι, (a ω p - a x' p) * c y p j|)) := by
        funext x'; simp only [Finset.sup'_apply]
      rw [e]; exact h
    simpa only [← Finset.sup'_univ_eq_ciSup] using h2
  have int_R : ∀ (ω y : Ω), Integrable (fun x' : Ω =>
      ⨆ j : J, |∑ p : ι, (a ω p - a x' p) * c y p j|) P := by
    intro ω y
    refine Integrable.of_bound (mR_sup ω y).aestronglyMeasurable
      ((Fintype.card ι : ℝ) * (2 * M) * K) ?_
    filter_upwards with x'
    rw [Real.norm_eq_abs, abs_of_nonneg (hR_nonneg ω x' y)]
    exact hR_sup_le ω x' y
  have hG_le : ∀ (ω y : Ω),
      (∫ x' : Ω, (⨆ j : J, |∑ p : ι, (a ω p - a x' p) * c y p j|) ∂P)
        ≤ (Fintype.card ι : ℝ) * (2 * M) * K := by
    intro ω y
    calc (∫ x' : Ω, (⨆ j : J, |∑ p : ι, (a ω p - a x' p) * c y p j|) ∂P)
        ≤ ∫ _x' : Ω, ((Fintype.card ι : ℝ) * (2 * M) * K) ∂P :=
            integral_mono (int_R ω y) (integrable_const _) (fun x' => hR_sup_le ω x' y)
      _ = (Fintype.card ι : ℝ) * (2 * M) * K := by
          rw [integral_const, probReal_univ, one_smul]
  have hG_nonneg : ∀ (ω y : Ω),
      0 ≤ (∫ x' : Ω, (⨆ j : J, |∑ p : ι, (a ω p - a x' p) * c y p j|) ∂P) := by
    intro ω y
    exact integral_nonneg (fun x' => hR_nonneg ω x' y)
  have mL_joint : Measurable (fun q : Ω × Ω =>
      ⨆ j : J, |∑ p : ι, a q.1 p * c q.2 p j|) := by
    have hterm : ∀ j : J, Measurable (fun q : Ω × Ω => ∑ p : ι, a q.1 p * c q.2 p j) := by
      intro j
      exact Finset.measurable_sum Finset.univ
        (fun p _ => ((ha0 p).comp measurable_fst).mul ((ha5 p j).comp measurable_snd))
    have h : Measurable (Finset.univ.sup' Finset.univ_nonempty
        (fun j : J => fun q : Ω × Ω => |∑ p : ι, a q.1 p * c q.2 p j|)) := by
      apply Finset.measurable_sup'
      intro j _
      exact (hterm j).abs
    have h2 : Measurable (fun q : Ω × Ω => Finset.univ.sup' Finset.univ_nonempty
        (fun j : J => |∑ p : ι, a q.1 p * c q.2 p j|)) := by
      have e : (fun q : Ω × Ω => Finset.univ.sup' Finset.univ_nonempty
            (fun j : J => |∑ p : ι, a q.1 p * c q.2 p j|))
          = (Finset.univ.sup' Finset.univ_nonempty
            (fun j : J => fun q : Ω × Ω => |∑ p : ι, a q.1 p * c q.2 p j|)) := by
        funext q; simp only [Finset.sup'_apply]
      rw [e]; exact h
    simpa only [← Finset.sup'_univ_eq_ciSup] using h2
  have mR_fix_joint : ∀ (ω : Ω), Measurable (fun q : Ω × Ω =>
      ⨆ j : J, |∑ p : ι, (a ω p - a q.2 p) * c q.1 p j|) := by
    intro ω
    have hterm : ∀ j : J, Measurable (fun q : Ω × Ω => ∑ p : ι, (a ω p - a q.2 p) * c q.1 p j) := by
      intro j
      exact Finset.measurable_sum Finset.univ
        (fun p _ => (measurable_const.sub ((ha0 p).comp measurable_snd)).mul
          ((ha5 p j).comp measurable_fst))
    have h : Measurable (Finset.univ.sup' Finset.univ_nonempty
        (fun j : J => fun q : Ω × Ω => |∑ p : ι, (a ω p - a q.2 p) * c q.1 p j|)) := by
      apply Finset.measurable_sup'
      intro j _
      exact (hterm j).abs
    have h2 : Measurable (fun q : Ω × Ω => Finset.univ.sup' Finset.univ_nonempty
        (fun j : J => |∑ p : ι, (a ω p - a q.2 p) * c q.1 p j|)) := by
      have e : (fun q : Ω × Ω => Finset.univ.sup' Finset.univ_nonempty
            (fun j : J => |∑ p : ι, (a ω p - a q.2 p) * c q.1 p j|))
          = (Finset.univ.sup' Finset.univ_nonempty
            (fun j : J => fun q : Ω × Ω => |∑ p : ι, (a ω p - a q.2 p) * c q.1 p j|)) := by
        funext q; simp only [Finset.sup'_apply]
      rw [e]; exact h
    simpa only [← Finset.sup'_univ_eq_ciSup] using h2
  have mR3 : Measurable (fun q : (Ω × Ω) × Ω =>
      ⨆ j : J, |∑ p : ι, (a q.1.1 p - a q.2 p) * c q.1.2 p j|) := by
    have hterm : ∀ j : J,
        Measurable (fun q : (Ω × Ω) × Ω => ∑ p : ι, (a q.1.1 p - a q.2 p) * c q.1.2 p j) := by
      intro j
      exact Finset.measurable_sum Finset.univ
        (fun p _ => (((ha0 p).comp (measurable_fst.comp measurable_fst)).sub
          ((ha0 p).comp measurable_snd)).mul
          ((ha5 p j).comp (measurable_snd.comp measurable_fst)))
    have h : Measurable (Finset.univ.sup' Finset.univ_nonempty
        (fun j : J => fun q : (Ω × Ω) × Ω =>
          |∑ p : ι, (a q.1.1 p - a q.2 p) * c q.1.2 p j|)) := by
      apply Finset.measurable_sup'
      intro j _
      exact (hterm j).abs
    have h2 : Measurable (fun q : (Ω × Ω) × Ω => Finset.univ.sup' Finset.univ_nonempty
        (fun j : J => |∑ p : ι, (a q.1.1 p - a q.2 p) * c q.1.2 p j|)) := by
      have e : (fun q : (Ω × Ω) × Ω => Finset.univ.sup' Finset.univ_nonempty
            (fun j : J => |∑ p : ι, (a q.1.1 p - a q.2 p) * c q.1.2 p j|))
          = (Finset.univ.sup' Finset.univ_nonempty
            (fun j : J => fun q : (Ω × Ω) × Ω =>
              |∑ p : ι, (a q.1.1 p - a q.2 p) * c q.1.2 p j|)) := by
        funext q; simp only [Finset.sup'_apply]
      rw [e]; exact h
    simpa only [← Finset.sup'_univ_eq_ciSup] using h2
  have hG_joint : StronglyMeasurable (fun p : Ω × Ω => ∫ x' : Ω,
      (⨆ j : J, |∑ p_ : ι, (a p.1 p_ - a x' p_) * c p.2 p_ j|) ∂P) :=
    mR3.stronglyMeasurable.integral_prod_right'

  have h_int_G : ∀ ω : Ω,
      Integrable (fun ω'' : Ω => ∫ ω' : Ω,
        (⨆ j : J, |∑ p : ι, (a ω p - a ω' p) * c ω'' p j|) ∂P) P := by
    intro ω
    have hsm : StronglyMeasurable (fun ω'' : Ω => ∫ ω' : Ω,
        (⨆ j : J, |∑ p : ι, (a ω p - a ω' p) * c ω'' p j|) ∂P) :=
      (mR_fix_joint ω).stronglyMeasurable.integral_prod_right
    refine Integrable.of_bound hsm.aestronglyMeasurable
      ((Fintype.card ι : ℝ) * (2 * M) * K) ?_
    filter_upwards with ω''
    rw [Real.norm_eq_abs, abs_of_nonneg (hG_nonneg ω ω'')]
    exact hG_le ω ω''
  have h_int_Louter : Integrable (fun ω : Ω => ∫ ω'' : Ω,
      (⨆ j : J, |∑ p : ι, a ω p * c ω'' p j|) ∂P) P := by
    have hsm : StronglyMeasurable (fun ω : Ω => ∫ ω'' : Ω,
        (⨆ j : J, |∑ p : ι, a ω p * c ω'' p j|) ∂P) :=
      mL_joint.stronglyMeasurable.integral_prod_right
    refine Integrable.of_bound hsm.aestronglyMeasurable
      ((Fintype.card ι : ℝ) * M * K) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    have hle : (∫ ω'' : Ω, (⨆ j : J, |∑ p : ι, a ω p * c ω'' p j|) ∂P)
        ≤ (Fintype.card ι : ℝ) * M * K := by
      calc (∫ ω'' : Ω, (⨆ j : J, |∑ p : ι, a ω p * c ω'' p j|) ∂P)
          ≤ ∫ _ω'' : Ω, ((Fintype.card ι : ℝ) * M * K) ∂P :=
              integral_mono (h_int_L ω) (integrable_const _) (fun ω'' => hL_bound ω ω'')
        _ = (Fintype.card ι : ℝ) * M * K := by rw [integral_const, probReal_univ, one_smul]
    have hge : 0 ≤ (∫ ω'' : Ω, (⨆ j : J, |∑ p : ι, a ω p * c ω'' p j|) ∂P) :=
      integral_nonneg (fun ω'' => hL_nonneg ω ω'')
    rw [abs_of_nonneg hge]
    exact hle
  have h_int_Gouter : Integrable (fun ω : Ω => ∫ ω'' : Ω, ∫ ω' : Ω,
      (⨆ j : J, |∑ p : ι, (a ω p - a ω' p) * c ω'' p j|) ∂P ∂P) P := by
    have hsm : StronglyMeasurable (fun ω : Ω => ∫ ω'' : Ω, ∫ ω' : Ω,
        (⨆ j : J, |∑ p : ι, (a ω p - a ω' p) * c ω'' p j|) ∂P ∂P) :=
      hG_joint.integral_prod_right'
    refine Integrable.of_bound hsm.aestronglyMeasurable
      ((Fintype.card ι : ℝ) * (2 * M) * K) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    have hle : (∫ ω'' : Ω, (∫ ω' : Ω,
          (⨆ j : J, |∑ p : ι, (a ω p - a ω' p) * c ω'' p j|) ∂P) ∂P)
        ≤ (Fintype.card ι : ℝ) * (2 * M) * K := by
      calc (∫ ω'' : Ω, (∫ ω' : Ω,
            (⨆ j : J, |∑ p : ι, (a ω p - a ω' p) * c ω'' p j|) ∂P) ∂P)
          ≤ ∫ _ω'' : Ω, ((Fintype.card ι : ℝ) * (2 * M) * K) ∂P :=
              integral_mono (h_int_G ω) (integrable_const _) (fun ω'' => hG_le ω ω'')
        _ = (Fintype.card ι : ℝ) * (2 * M) * K := by rw [integral_const, probReal_univ, one_smul]
    have hge : 0 ≤ (∫ ω'' : Ω, (∫ ω' : Ω,
          (⨆ j : J, |∑ p : ι, (a ω p - a ω' p) * c ω'' p j|) ∂P) ∂P) :=
      integral_nonneg (fun ω'' => hG_nonneg ω ω'')
    rw [abs_of_nonneg hge]
    exact hle
  have h_swap : Integrable (Function.uncurry (fun (ω ω'' : Ω) => ∫ ω' : Ω,
      (⨆ j : J, |∑ p : ι, (a ω p - a ω' p) * c ω'' p j|) ∂P)) (P.prod P) := by
    refine Integrable.of_bound hG_joint.aestronglyMeasurable
      ((Fintype.card ι : ℝ) * (2 * M) * K) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs]
    simp only [Function.uncurry]
    rw [abs_of_nonneg (hG_nonneg p.1 p.2)]
    exact hG_le p.1 p.2
  calc ∫ ω : Ω, ∫ ω'' : Ω, (⨆ j : J, |∑ p : ι, a ω p * c ω'' p j|) ∂P ∂P
      ≤ ∫ ω : Ω, ∫ ω'' : Ω, (∫ ω' : Ω,
          (⨆ j : J, |∑ p : ι, (a ω p - a ω' p) * c ω'' p j|) ∂P) ∂P ∂P := by
          apply integral_mono h_int_Louter h_int_Gouter
          intro ω
          apply integral_mono (h_int_L ω) (h_int_G ω)
          exact hpt ω
    _ = ∫ ω'' : Ω, ∫ ω : Ω, ∫ ω' : Ω,
          (⨆ j : J, |∑ p : ι, (a ω p - a ω' p) * c ω'' p j|) ∂P ∂P ∂P := by
          exact integral_integral_swap (μ := P) (ν := P)
            (f := fun (ω ω'' : Ω) => ∫ ω' : Ω,
              (⨆ j : J, |∑ p : ι, (a ω p - a ω' p) * c ω'' p j|) ∂P) h_swap
  /- @proof-region region.target-node.session.ea2ae6e9721b706a end -/

end
end Statlib.Imported

