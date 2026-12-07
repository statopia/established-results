import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Vocabulary
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Base
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.ProvedNodes.Node_3259048506_01911e13_1f8fcfcc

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
theorem statopia_math_node_2067302113_50cc03ce : ∀ {Ωs : Type*} [MeasurableSpace Ωs]
    {Ωp : Type*} [MeasurableSpace Ωp]
    (μ : Measure Ωp) (hμ : IsProbabilityMeasure μ)
    (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (X : Ωp → Fin n → Fin m → Ωs)
    (hX_meas : ∀ (i : Fin n) (j : Fin m), Measurable (fun ω => X ω i j))
    (f0 : Ωs → ℝ) (hf0_meas : Measurable f0)
    (b1 : ℝ) (hb1 : 0 < b1) (hf0_bound : ∀ x, |f0 x| ≤ b1)
    (S : Finset (Ωs → ℝ)) (hS_meas : ∀ f ∈ S, Measurable f)
    (hS_bound : ∀ f ∈ S, ∀ x, |f x| ≤ b1)
    (σ : Fin n → Fin m → Bool),
    let G : ((Fin n × Fin m) → Ωs × Ωs) → ℝ :=
      fun y => finsetSupZero S (fun f =>
        |((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 -
              (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)|)
    let R : (Fin n → Fin m → Ωs) → ℝ :=
      fun a => finsetSupZero S (fun f =>
        |((n : ℝ) * (m : ℝ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (f (a i j) - f0 (a i j)) ^ 2|)
    let Φ : Ωp × Ωp → (Fin n × Fin m) → Ωs × Ωs :=
      fun p q => if σ q.1 q.2 then (X p.1 q.1 q.2, X p.2 q.1 q.2)
        else (X p.2 q.1 q.2, X p.1 q.1 q.2)
    let arr : Ωp → Fin n → Fin m → Ωs := fun ω => X ω
    Integrable (fun ω => R (arr ω)) μ ∧
      ∫ ω, ∫ ω', G (Φ (ω, ω')) ∂μ ∂μ ≤ 2 * ∫ ω, R (arr ω) ∂μ := by
  /- @proof-region region.target-node.session.729bd54d42446260 begin -/
  classical
  intro Ωs _ Ωp _ μ hμ n m hn hm X hX_meas f0 hf0_meas b1 hb1 hf0_bound S hS_meas hS_bound σ G R Φ arr
  have harr : ∀ ω : Ωp, arr ω = X ω := fun ω => rfl
  have hRr : ∀ a : Fin n → Fin m → Ωs, R a = finsetSupZero S (fun f =>
      |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (σ i j) * (f (a i j) - f0 (a i j)) ^ 2|) := fun a => rfl
  have hGr : ∀ y : (Fin n × Fin m) → Ωs × Ωs, G y = finsetSupZero S (fun f =>
      |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 -
          (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)|) := fun y => rfl
  have hPr : ∀ (p : Ωp × Ωp) (q : Fin n × Fin m),
      Φ p q = if σ q.1 q.2 then (X p.1 q.1 q.2, X p.2 q.1 q.2)
        else (X p.2 q.1 q.2, X p.1 q.1 q.2) := fun p q => rfl
  have sup_empty : ∀ (F : (Ωs → ℝ) → ℝ), finsetSupZero (∅ : Finset (Ωs → ℝ)) F = 0 := by
    intro F
    simp [finsetSupZero]
  have sup_singleton : ∀ (a : Ωs → ℝ) (F : (Ωs → ℝ) → ℝ), finsetSupZero {a} F = F a := by
    intro a F
    have hne : ({a} : Finset (Ωs → ℝ)).Nonempty := ⟨a, Finset.mem_singleton_self a⟩
    have h1 : ({a} : Finset (Ωs → ℝ)).sup' hne F ≤ F a :=
      (Finset.sup'_le_iff hne F).2 (fun b hb => by rw [Finset.mem_singleton.1 hb])
    have h2 : F a ≤ ({a} : Finset (Ωs → ℝ)).sup' hne F :=
      Finset.le_sup' F (Finset.mem_singleton_self a)
    simpa only [finsetSupZero, dif_pos hne] using le_antisymm h1 h2
  have sup_zero : ∀ (I : Finset (Ωs → ℝ)) (F : (Ωs → ℝ) → ℝ),
      (∀ f ∈ I, 0 ≤ F f) → 0 ≤ finsetSupZero I F := by
    intro I F h
    by_cases hne : I.Nonempty
    · obtain ⟨a, ha⟩ := hne
      have hne' : I.Nonempty := ⟨a, ha⟩
      have h1 : F a ≤ finsetSupZero I F := by
        simpa only [finsetSupZero, dif_pos hne'] using Finset.le_sup' F ha
      exact le_trans (h a ha) h1
    · simpa only [finsetSupZero, dif_neg hne] using le_refl (0 : ℝ)
  have sup_le : ∀ (I : Finset (Ωs → ℝ)) (F : (Ωs → ℝ) → ℝ) (c : ℝ),
      (∀ f ∈ I, F f ≤ c) → 0 ≤ c → finsetSupZero I F ≤ c := by
    intro I F c hF hc
    by_cases hne : I.Nonempty
    · have h1 : I.sup' hne F ≤ c := (Finset.sup'_le_iff hne F).2 hF
      simpa only [finsetSupZero, dif_pos hne] using h1
    · simpa only [finsetSupZero, dif_neg hne] using hc
  have le_sup : ∀ (I : Finset (Ωs → ℝ)) (F : (Ωs → ℝ) → ℝ) (f : Ωs → ℝ), f ∈ I →
      F f ≤ finsetSupZero I F := by
    intro I F f hf
    have hne : I.Nonempty := ⟨f, hf⟩
    simpa only [finsetSupZero, dif_pos hne] using Finset.le_sup' F hf
  have sup_insert : ∀ (a : Ωs → ℝ) (s : Finset (Ωs → ℝ)) (F : (Ωs → ℝ) → ℝ),
      (∀ i ∈ s, 0 ≤ F i) → 0 ≤ F a →
      finsetSupZero (insert a s) F = max (F a) (finsetSupZero s F) := by
    intro a s F hs ha0
    rcases s.eq_empty_or_nonempty with hse | hne
    · rw [hse, Finset.insert_empty, sup_singleton a F, sup_empty F, max_eq_left ha0]
    · refine le_antisymm ?_ ?_
      · refine sup_le (insert a s) F (max (F a) (finsetSupZero s F)) (fun f hf => ?_)
          (le_trans ha0 (le_max_left _ _))
        rcases Finset.mem_insert.1 hf with rfl | hf'
        · exact le_max_left _ _
        · exact le_trans (le_sup s F f hf') (le_max_right _ _)
      · refine max_le (le_sup (insert a s) F a (Finset.mem_insert_self a s)) ?_
        refine sup_le s F (finsetSupZero (insert a s) F)
          (fun f hf => le_sup (insert a s) F f (Finset.mem_insert_of_mem hf)) ?_
        exact sup_zero (insert a s) F (fun f hf => by
          rcases Finset.mem_insert.1 hf with rfl | hf'
          · exact ha0
          · exact hs f hf')
  have hNpos : (0 : ℝ) < (n : ℝ) * (m : ℝ) := by
    have h1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h2 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity
  have hNne : ((n : ℝ) * (m : ℝ)) ≠ 0 := ne_of_gt hNpos
  have hNinv : (0 : ℝ) ≤ ((n : ℝ) * (m : ℝ))⁻¹ := le_of_lt (inv_pos.2 hNpos)
  have habs_scale : ∀ T : ℝ, |((n : ℝ) * (m : ℝ))⁻¹ * T| = ((n : ℝ) * (m : ℝ))⁻¹ * |T| := by
    intro T
    rw [abs_mul, abs_of_nonneg hNinv]
  have hfinish : ∀ T : ℝ, |T| ≤ ((n : ℝ) * (m : ℝ)) * (4 * b1 ^ 2) →
      |((n : ℝ) * (m : ℝ))⁻¹ * T| ≤ 4 * b1 ^ 2 := by
    intro T hT
    rw [habs_scale T]
    calc ((n : ℝ) * (m : ℝ))⁻¹ * |T|
        ≤ ((n : ℝ) * (m : ℝ))⁻¹ * (((n : ℝ) * (m : ℝ)) * (4 * b1 ^ 2)) :=
          mul_le_mul_of_nonneg_left hT hNinv
      _ = 4 * b1 ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hNne, one_mul]
  have hdiff : ∀ f ∈ S, ∀ x : Ωs, |f x - f0 x| ≤ 2 * b1 := by
    intro f hf x
    have h1 : |f x| ≤ b1 := hS_bound f hf x
    have h2 : |f0 x| ≤ b1 := hf0_bound x
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hsq : ∀ f ∈ S, ∀ x : Ωs, (f x - f0 x) ^ 2 ≤ 4 * b1 ^ 2 := by
    intro f hf x
    have h := hdiff f hf x
    have h3 : |f x - f0 x| ^ 2 ≤ (2 * b1) ^ 2 := by
      nlinarith [abs_nonneg (f x - f0 x)]
    have h4 : (f x - f0 x) ^ 2 ≤ (2 * b1) ^ 2 := by
      rwa [sq_abs] at h3
    nlinarith [h4]
  have hcard : ∀ (k : ℕ) (c : ℝ), (∑ _ : Fin k, c) = (k : ℝ) * c := by
    intro k c
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsm : |repeatedMeasuresRademacherSign true| = 1 := by
    simp [repeatedMeasuresRademacherSign]
  have hsigned_sum : ∀ f ∈ S, ∀ a : Fin n → Fin m → Ωs,
      |∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (σ i j) * (f (a i j) - f0 (a i j)) ^ 2|
        ≤ ((n : ℝ) * (m : ℝ)) * (4 * b1 ^ 2) := by
    intro f hf a
    have hterm : ∀ i : Fin n, ∀ j : Fin m,
        |repeatedMeasuresRademacherSign (σ i j) * (f (a i j) - f0 (a i j)) ^ 2| ≤ 4 * b1 ^ 2 := by
      intro i j
      have hs : |repeatedMeasuresRademacherSign (σ i j)| = 1 := by
        cases hb : σ i j <;> simp [repeatedMeasuresRademacherSign]
      rw [abs_mul, hs, one_mul, abs_of_nonneg (sq_nonneg (f (a i j) - f0 (a i j)))]
      exact hsq f hf (a i j)
    calc |∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (σ i j) * (f (a i j) - f0 (a i j)) ^ 2|
        ≤ ∑ i : Fin n, |∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (f (a i j) - f0 (a i j)) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin m,
            |repeatedMeasuresRademacherSign (σ i j) * (f (a i j) - f0 (a i j)) ^ 2| :=
          Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin n, ∑ j : Fin m, (4 * b1 ^ 2) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
      _ = ((n : ℝ) * (m : ℝ)) * (4 * b1 ^ 2) := by
          rw [hcard, hcard]
          ring
  have hdiffsum : ∀ f ∈ S, ∀ y : (Fin n × Fin m) → Ωs × Ωs,
      |∑ i : Fin n, ∑ j : Fin m,
        ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 -
          (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)|
        ≤ ((n : ℝ) * (m : ℝ)) * (4 * b1 ^ 2) := by
    intro f hf y
    have hterm : ∀ i : Fin n, ∀ j : Fin m,
        |((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 -
          (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)| ≤ 4 * b1 ^ 2 := by
      intro i j
      have hu := hsq f hf ((y (i, j)).2)
      have hv := hsq f hf ((y (i, j)).1)
      have hu0 : (0 : ℝ) ≤ (f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 := sq_nonneg _
      have hv0 : (0 : ℝ) ≤ (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2 := sq_nonneg _
      rw [abs_le]
      constructor <;> linarith
    calc |∑ i : Fin n, ∑ j : Fin m,
          ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 -
            (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)|
        ≤ ∑ i : Fin n, |∑ j : Fin m,
            ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 -
              (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin m,
            |((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 -
              (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)| :=
          Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin n, ∑ j : Fin m, (4 * b1 ^ 2) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
      _ = ((n : ℝ) * (m : ℝ)) * (4 * b1 ^ 2) := by
          rw [hcard, hcard]
          ring
  have hR_part : ∀ f ∈ S, ∀ a : Fin n → Fin m → Ωs,
      |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (σ i j) * (f (a i j) - f0 (a i j)) ^ 2| ≤ 4 * b1 ^ 2 := by
    intro f hf a
    exact hfinish _ (hsigned_sum f hf a)
  have hG_part : ∀ f ∈ S, ∀ y : (Fin n × Fin m) → Ωs × Ωs,
      |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 -
          (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)| ≤ 4 * b1 ^ 2 := by
    intro f hf y
    exact hfinish _ (hdiffsum f hf y)
  have habs_sub_le : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := by
    intro a b
    have h := abs_add_le a (-b)
    simpa [sub_eq_add_neg] using h
  have hR_bound : ∀ a : Fin n → Fin m → Ωs, |R a| ≤ 4 * b1 ^ 2 := by
    intro a
    rw [hRr a]
    have h2 : finsetSupZero S (fun f =>
        |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (σ i j) * (f (a i j) - f0 (a i j)) ^ 2|) ≤ 4 * b1 ^ 2 :=
      sup_le S _ (4 * b1 ^ 2) (fun f hf => hR_part f hf a) (by positivity)
    have h3 : (0 : ℝ) ≤ finsetSupZero S (fun f =>
        |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (σ i j) * (f (a i j) - f0 (a i j)) ^ 2|) :=
      sup_zero S _ (fun f _ => abs_nonneg _)
    exact abs_le.2 ⟨by linarith, h2⟩
  have hG_bound : ∀ y : (Fin n × Fin m) → Ωs × Ωs, |G y| ≤ 4 * b1 ^ 2 := by
    intro y
    rw [hGr y]
    have h2 : finsetSupZero S (fun f =>
        |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 -
            (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)|) ≤ 4 * b1 ^ 2 :=
      sup_le S _ (4 * b1 ^ 2) (fun f hf => hG_part f hf y) (by positivity)
    have h3 : (0 : ℝ) ≤ finsetSupZero S (fun f =>
        |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 -
            (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)|) :=
      sup_zero S _ (fun f _ => abs_nonneg _)
    exact abs_le.2 ⟨by linarith, h2⟩
  have hcell : ∀ (ω ω' : Ωp) (f : Ωs → ℝ), f ∈ S → ∀ (i : Fin n) (j : Fin m),
      ((f ((Φ (ω, ω') (i, j)).2) - f0 ((Φ (ω, ω') (i, j)).2)) ^ 2 -
        (f ((Φ (ω, ω') (i, j)).1) - f0 ((Φ (ω, ω') (i, j)).1)) ^ 2)
        = repeatedMeasuresRademacherSign (σ i j) *
          ((f (arr ω' i j) - f0 (arr ω' i j)) ^ 2 - (f (arr ω i j) - f0 (arr ω i j)) ^ 2) := by
    intro ω ω' f hf i j
    cases hb : σ i j
    · simp [hPr, hb, harr, repeatedMeasuresRademacherSign]
    · simp [hPr, hb, harr, repeatedMeasuresRademacherSign]
  have hsum_eq : ∀ (ω ω' : Ωp) (f : Ωs → ℝ), f ∈ S →
      (∑ i : Fin n, ∑ j : Fin m,
        ((f ((Φ (ω, ω') (i, j)).2) - f0 ((Φ (ω, ω') (i, j)).2)) ^ 2 -
          (f ((Φ (ω, ω') (i, j)).1) - f0 ((Φ (ω, ω') (i, j)).1)) ^ 2))
        = (∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (f (arr ω' i j) - f0 (arr ω' i j)) ^ 2)
          - (∑ i : Fin n, ∑ j : Fin m,
            repeatedMeasuresRademacherSign (σ i j) * (f (arr ω i j) - f0 (arr ω i j)) ^ 2) := by
    intro ω ω' f hf
    have hstep : ∀ i : Fin n,
        (∑ j : Fin m,
          ((f ((Φ (ω, ω') (i, j)).2) - f0 ((Φ (ω, ω') (i, j)).2)) ^ 2 -
            (f ((Φ (ω, ω') (i, j)).1) - f0 ((Φ (ω, ω') (i, j)).1)) ^ 2))
          = (∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f (arr ω' i j) - f0 (arr ω' i j)) ^ 2)
            - (∑ j : Fin m,
              repeatedMeasuresRademacherSign (σ i j) * (f (arr ω i j) - f0 (arr ω i j)) ^ 2) := by
      intro i
      have h2 : ∀ j : Fin m,
          ((f ((Φ (ω, ω') (i, j)).2) - f0 ((Φ (ω, ω') (i, j)).2)) ^ 2 -
            (f ((Φ (ω, ω') (i, j)).1) - f0 ((Φ (ω, ω') (i, j)).1)) ^ 2)
            = repeatedMeasuresRademacherSign (σ i j) * (f (arr ω' i j) - f0 (arr ω' i j)) ^ 2
              - repeatedMeasuresRademacherSign (σ i j) * (f (arr ω i j) - f0 (arr ω i j)) ^ 2 := by
        intro j
        rw [hcell ω ω' f hf i j]
        ring
      simp only [h2, Finset.sum_sub_distrib]
    simp only [hstep, Finset.sum_sub_distrib]
  have hdom : ∀ (ω ω' : Ωp), G (Φ (ω, ω')) ≤ R (arr ω') + R (arr ω) := by
    intro ω ω'
    have hb0 : (0 : ℝ) ≤ R (arr ω') + R (arr ω) := by
      have h1 : (0 : ℝ) ≤ R (arr ω') := by
        rw [hRr (arr ω')]
        exact sup_zero S _ (fun f _ => abs_nonneg _)
      have h2 : (0 : ℝ) ≤ R (arr ω) := by
        rw [hRr (arr ω)]
        exact sup_zero S _ (fun f _ => abs_nonneg _)
      linarith
    rw [hGr (Φ (ω, ω'))]
    refine sup_le S _ (R (arr ω') + R (arr ω)) (fun f hf => ?_) hb0
    have hE := hsum_eq ω ω' f hf
    have hA : |((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (σ i j) * (f (arr ω' i j) - f0 (arr ω' i j)) ^ 2)|
        ≤ R (arr ω') :=
      le_sup S (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (σ i j) * (f (arr ω' i j) - f0 (arr ω' i j)) ^ 2|) f hf
    have hB : |((n : ℝ) * (m : ℝ))⁻¹ * (∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (σ i j) * (f (arr ω i j) - f0 (arr ω i j)) ^ 2)|
        ≤ R (arr ω) :=
      le_sup S (fun f => |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (σ i j) * (f (arr ω i j) - f0 (arr ω i j)) ^ 2|) f hf
    rw [hE, mul_sub]
    exact le_trans (habs_sub_le _ _) (add_le_add hA hB)
  have hterm_meas : ∀ f ∈ S, ∀ (i : Fin n) (j : Fin m),
      Measurable (fun ω : Ωp =>
        repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j)) ^ 2) := by
    intro f hf i j
    have hsqm : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
    have h1 : Measurable (fun ω : Ωp => f (X ω i j) - f0 (X ω i j)) :=
      ((hS_meas f hf).comp (hX_meas i j)).sub (hf0_meas.comp (hX_meas i j))
    exact measurable_const.mul (hsqm.comp h1)
  have hA_meas : ∀ f ∈ S, Measurable (fun ω : Ωp =>
      |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j)) ^ 2|) := by
    intro f hf
    have hsum : Measurable (fun ω : Ωp => ∑ i : Fin n, ∑ j : Fin m,
        repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j)) ^ 2) :=
      Finset.measurable_sum _
        (fun i _ => Finset.measurable_sum _ (fun j _ => hterm_meas f hf i j))
    exact (measurable_const.mul hsum).abs
  have sup_meas_p : ∀ (T : Finset (Ωs → ℝ)) (F : (Ωs → ℝ) → Ωp → ℝ),
      (∀ f ∈ T, Measurable (fun ω : Ωp => |F f ω|)) →
      Measurable (fun ω : Ωp => finsetSupZero T (fun f => |F f ω|)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro F _
        have h0 : (fun ω : Ωp => finsetSupZero (∅ : Finset (Ωs → ℝ)) (fun f => |F f ω|)) =
            fun _ => (0 : ℝ) := by
          funext ω
          exact sup_empty _
        rw [h0]
        exact measurable_const
    | insert a s ha ih =>
        intro F hF
        have h0 : (fun ω : Ωp => finsetSupZero (insert a s) (fun f => |F f ω|)) =
            fun ω => max (|F a ω|) (finsetSupZero s (fun f => |F f ω|)) := by
          funext ω
          exact sup_insert a s (fun f => |F f ω|) (fun f _ => abs_nonneg _) (abs_nonneg _)
        rw [h0]
        exact (hF a (Finset.mem_insert_self a s)).max
          (ih F (fun f hf => hF f (Finset.mem_insert_of_mem hf)))
  have sup_meas_y : ∀ (T : Finset (Ωs → ℝ)) (F : (Ωs → ℝ) → ((Fin n × Fin m) → Ωs × Ωs) → ℝ),
      (∀ f ∈ T, Measurable (fun y : (Fin n × Fin m) → Ωs × Ωs => |F f y|)) →
      Measurable (fun y : (Fin n × Fin m) → Ωs × Ωs => finsetSupZero T (fun f => |F f y|)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro F _
        have h0 : (fun y : (Fin n × Fin m) → Ωs × Ωs =>
            finsetSupZero (∅ : Finset (Ωs → ℝ)) (fun f => |F f y|)) = fun _ => (0 : ℝ) := by
          funext y
          exact sup_empty _
        rw [h0]
        exact measurable_const
    | insert a s ha ih =>
        intro F hF
        have h0 : (fun y : (Fin n × Fin m) → Ωs × Ωs => finsetSupZero (insert a s) (fun f => |F f y|)) =
            fun y => max (|F a y|) (finsetSupZero s (fun f => |F f y|)) := by
          funext y
          exact sup_insert a s (fun f => |F f y|) (fun f _ => abs_nonneg _) (abs_nonneg _)
        rw [h0]
        exact (hF a (Finset.mem_insert_self a s)).max
          (ih F (fun f hf => hF f (Finset.mem_insert_of_mem hf)))
  have hR_meas : Measurable (fun ω : Ωp => R (arr ω)) := by
    have h0 : (fun ω : Ωp => R (arr ω)) = fun ω => finsetSupZero S (fun f =>
        |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          repeatedMeasuresRademacherSign (σ i j) * (f (X ω i j) - f0 (X ω i j)) ^ 2|) := by
      funext ω
      rw [hRr]
    rw [h0]
    exact sup_meas_p S _ hA_meas
  have hTg_meas : ∀ f ∈ S, Measurable (fun y : (Fin n × Fin m) → Ωs × Ωs =>
      |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 -
          (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)|) := by
    intro f hf
    have hcellm : ∀ (i : Fin n) (j : Fin m),
        Measurable (fun y : (Fin n × Fin m) → Ωs × Ωs =>
          ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 -
            (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)) := by
      intro i j
      have hy : Measurable (fun y : (Fin n × Fin m) → Ωs × Ωs => y (i, j)) := measurable_pi_apply (i, j)
      have hy1 : Measurable (fun y : (Fin n × Fin m) → Ωs × Ωs => (y (i, j)).1) :=
        measurable_fst.comp hy
      have hy2 : Measurable (fun y : (Fin n × Fin m) → Ωs × Ωs => (y (i, j)).2) :=
        measurable_snd.comp hy
      have hsqm : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
      have h1 : Measurable (fun y : (Fin n × Fin m) → Ωs × Ωs =>
          (f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2) :=
        hsqm.comp (((hS_meas f hf).comp hy2).sub (hf0_meas.comp hy2))
      have h2 : Measurable (fun y : (Fin n × Fin m) → Ωs × Ωs =>
          (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2) :=
        hsqm.comp (((hS_meas f hf).comp hy1).sub (hf0_meas.comp hy1))
      exact h1.sub h2
    have hsum : Measurable (fun y : (Fin n × Fin m) → Ωs × Ωs => ∑ i : Fin n, ∑ j : Fin m,
        ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 -
          (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)) :=
      Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hcellm i j))
    exact (measurable_const.mul hsum).abs
  have hG_meas : Measurable G := by
    have h0 : G = fun y : (Fin n × Fin m) → Ωs × Ωs => finsetSupZero S (fun f =>
        |((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
          ((f ((y (i, j)).2) - f0 ((y (i, j)).2)) ^ 2 -
            (f ((y (i, j)).1) - f0 ((y (i, j)).1)) ^ 2)|) := by
      funext y
      exact hGr y
    rw [h0]
    exact sup_meas_y S _ hTg_meas
  have hΦ_meas : Measurable Φ := by
    refine measurable_pi_iff.2 (fun q => ?_)
    have h1 : Measurable (fun p : Ωp × Ωp => X p.1 q.1 q.2) := (hX_meas q.1 q.2).comp measurable_fst
    have h2 : Measurable (fun p : Ωp × Ωp => X p.2 q.1 q.2) := (hX_meas q.1 q.2).comp measurable_snd
    have hq : (fun p : Ωp × Ωp => Φ p q) =
        fun p => if σ q.1 q.2 then (X p.1 q.1 q.2, X p.2 q.1 q.2)
          else (X p.2 q.1 q.2, X p.1 q.1 q.2) := by
      funext p
      exact hPr p q
    by_cases hb : σ q.1 q.2 = true
    · have hfun : (fun p : Ωp × Ωp => Φ p q) = fun p => (X p.1 q.1 q.2, X p.2 q.1 q.2) := by
        funext p
        rw [hPr p q, if_pos hb]
      rw [hfun]
      exact h1.prodMk h2
    · have hfun : (fun p : Ωp × Ωp => Φ p q) = fun p => (X p.2 q.1 q.2, X p.1 q.1 q.2) := by
        funext p
        rw [hPr p q, if_neg hb]
      rw [hfun]
      exact h2.prodMk h1
  have hjoint_meas : Measurable (fun p : Ωp × Ωp => G (Φ p)) := hG_meas.comp hΦ_meas
  have hsec_meas : ∀ ω : Ωp, Measurable (fun ω' : Ωp => G (Φ (ω, ω'))) := by
    intro ω
    have hp : Measurable (fun ω' : Ωp => ((ω, ω') : Ωp × Ωp)) :=
      Measurable.prodMk measurable_const measurable_id
    exact hjoint_meas.comp hp
  haveI : IsProbabilityMeasure μ := hμ
  have hconst_int : ∀ c : ℝ, ∫ x : Ωp, c ∂μ = c := by
    intro c
    rw [integral_const]
    simp [Measure.real, hμ.measure_univ]
  have hR_int : Integrable (fun ω : Ωp => R (arr ω)) μ := by
    refine Integrable.of_bound hR_meas.aestronglyMeasurable (4 * b1 ^ 2) ?_
    filter_upwards with ω
    simpa only [Real.norm_eq_abs] using hR_bound (arr ω)
  have hsec_int : ∀ ω : Ωp, Integrable (fun ω' : Ωp => G (Φ (ω, ω'))) μ := by
    intro ω
    refine Integrable.of_bound (hsec_meas ω).aestronglyMeasurable (4 * b1 ^ 2) ?_
    filter_upwards with ω'
    simpa only [Real.norm_eq_abs] using hG_bound (Φ (ω, ω'))
  have hsec_abs_int : ∀ ω : Ωp, Integrable (fun ω' : Ωp => |G (Φ (ω, ω'))|) μ := by
    intro ω
    refine Integrable.of_bound ((hsec_meas ω).abs).aestronglyMeasurable (4 * b1 ^ 2) ?_
    filter_upwards with ω'
    simpa only [Real.norm_eq_abs, abs_abs] using hG_bound (Φ (ω, ω'))
  have hinner_eq : ∀ ω : Ωp,
      ∫ ω', (R (arr ω') + R (arr ω)) ∂μ = (∫ ω', R (arr ω') ∂μ) + R (arr ω) := by
    intro ω
    rw [integral_add hR_int (integrable_const (R (arr ω))), hconst_int]
  have hinner_le : ∀ ω : Ωp,
      ∫ ω', G (Φ (ω, ω')) ∂μ ≤ (∫ ω', R (arr ω') ∂μ) + R (arr ω) := by
    intro ω
    refine le_trans ?_ (le_of_eq (hinner_eq ω))
    exact integral_mono (hsec_int ω) (hR_int.add (integrable_const (R (arr ω))))
      (fun ω' => hdom ω ω')
  have hsec_bound : ∀ ω : Ωp, |∫ ω', G (Φ (ω, ω')) ∂μ| ≤ 4 * b1 ^ 2 := by
    intro ω
    have h1 : |∫ ω', G (Φ (ω, ω')) ∂μ| ≤ ∫ ω', |G (Φ (ω, ω'))| ∂μ := by
      have h := norm_integral_le_integral_norm (μ := μ) (fun ω' : Ωp => G (Φ (ω, ω')))
      simpa only [Real.norm_eq_abs] using h
    have h2 : ∫ ω', |G (Φ (ω, ω'))| ∂μ ≤ ∫ ω', (4 * b1 ^ 2) ∂μ :=
      integral_mono (hsec_abs_int ω) (integrable_const _) (fun ω' => hG_bound (Φ (ω, ω')))
    have h3 : ∫ ω', (4 * b1 ^ 2) ∂μ = 4 * b1 ^ 2 := hconst_int _
    linarith
  have houter_int : Integrable (fun ω : Ωp => ∫ ω', G (Φ (ω, ω')) ∂μ) μ := by
    refine Integrable.of_bound ?_ (4 * b1 ^ 2) ?_
    · exact (MeasureTheory.StronglyMeasurable.integral_prod_right'
        (ν := μ) (f := fun p : Ωp × Ωp => G (Φ p)) hjoint_meas.stronglyMeasurable).aestronglyMeasurable
    · filter_upwards with ω
      simpa only [Real.norm_eq_abs] using hsec_bound ω
  have houter_le : ∫ ω, ∫ ω', G (Φ (ω, ω')) ∂μ ∂μ ≤
      ∫ ω, ((∫ ω', R (arr ω') ∂μ) + R (arr ω)) ∂μ := by
    refine integral_mono houter_int ?_ ?_
    · exact (integrable_const _).add hR_int
    · intro ω
      exact hinner_le ω
  have houter_eq : ∫ ω, ((∫ ω', R (arr ω') ∂μ) + R (arr ω)) ∂μ =
      2 * ∫ ω, R (arr ω) ∂μ := by
    rw [integral_add (integrable_const _) hR_int, hconst_int]
    ring
  exact ⟨hR_int, le_trans houter_le (le_of_eq houter_eq)⟩
  /- @proof-region region.target-node.session.729bd54d42446260 end -/

end
end Statlib.Imported

