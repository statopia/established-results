import Lean
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Vocabulary
import ProverJobs.job_paper_cd7938f839ae494199850301b3ec64a7.Base

namespace PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_cd7938f839ae494199850301b3ec64a7.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem averaged_selected_beta_moments_14fe860b : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (X Y : Fin n → Ω → Fin d → ℝ)
    (hX : ∀ i : Fin n, Measurable (X i))
    (hY : ∀ i : Fin n, Measurable (Y i))
    (π : Fin n → Fin n → Ω → Equiv.Perm (Fin n))
    (hπ_meas : ∀ (r i : Fin n) (τ : Equiv.Perm (Fin n)),
      MeasurableSet {ω : Ω | π r i ω = τ})
    (hπ_unif : ∀ (r i : Fin n) (τ : Equiv.Perm (Fin n)),
      μ {ω : Ω | π r i ω = τ} =
        if τ r = i then (1 : ℝ≥0∞) / (Nat.factorial (n - 1) : ℝ≥0∞) else 0)
    (hπ_indep : ∀ (r i : Fin n) (τ : Equiv.Perm (Fin n))
      (B : Set (Fin n → (Fin d → ℝ) × (Fin d → ℝ))),
      MeasurableSet B →
        μ ({ω : Ω | π r i ω = τ} ∩
            {ω : Ω | (fun s : Fin n => (X s ω, Y s ω)) ∈ B}) =
          μ {ω : Ω | π r i ω = τ} *
            μ {ω : Ω | (fun s : Fin n => (X s ω, Y s ω)) ∈ B})
    (k : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (hMom : ∀ i : Fin n,
      Integrable (fun ω : Ω =>
        lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
          lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ)) μ)
    (p : ℝ≥0∞) (hp : 1 ≤ p),
    (∀ (a : ℕ), a ≤ k → ∀ (i j r : Fin n),
      Measurable (fun ω : Ω =>
        lpNorm 2 (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ a *
          lpNorm p (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ γ) ∧
      Measurable (fun ω : Ω =>
        lpNorm 2 (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ a *
          lpNorm p (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ γ) ∧
      Integrable (fun ω : Ω =>
        lpNorm 2 (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ a *
          lpNorm p (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ γ) μ ∧
      Integrable (fun ω : Ω =>
        lpNorm 2 (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ a *
          lpNorm p (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ γ) μ) ∧
    (∀ (a : ℕ), a ≤ k → ∀ (i j : Fin n), i ≠ j →
      ((1 / (n : ℝ)) * ∑ r : Fin n,
        (1 / Real.sqrt (Nat.factorial a : ℝ)) *
          (∫ ω : Ω,
            lpNorm 2 (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ a *
              lpNorm p (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ γ ∂μ)) =
            betaI X Y μ p a γ i / 2 ∧
      ((1 / (n : ℝ)) * ∑ r : Fin n,
        (1 / Real.sqrt (Nat.factorial a : ℝ)) *
          (∫ ω : Ω,
            lpNorm 2 (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ a *
              lpNorm p (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ γ ∂μ)) =
            betaI X Y μ p a γ j / 2 ∧
      ((1 / (n : ℝ)) * ∑ r : Fin n,
        (1 / Real.sqrt (Nat.factorial a : ℝ)) *
          (∫ ω : Ω,
            (lpNorm 2 (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ a *
                lpNorm p (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ γ +
              lpNorm 2 (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ a *
                lpNorm p (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ γ) ∂μ)) =
        (betaI X Y μ p a γ i + betaI X Y μ p a γ j) / 2) ∧
    (∀ (r i : Fin n), ∀ᵐ ω ∂μ,
      (π r i ω) r = i ∧
        (if ((π r i ω).symm i) < r then X i ω else Y i ω) = Y i ω) := by
  /- @proof-region region.target-node.session.7a5e6d7c67488c8d begin -/
  intro Ω _ μ _ n d hn hd X Y hX hY π hπ_meas hπ_unif hπ_indep k γ hγ hMom p hp
  have hlp_meas : ∀ q : ℝ≥0∞, 1 ≤ q → Measurable (fun x : Fin d → ℝ => lpNorm q x) := by
    intro q hq
    unfold lpNorm
    split_ifs with hqt
    · have h : Measurable (fun x : Fin d → ℝ => ⨆ j : Fin d, |x j|) := by
        apply Measurable.iSup
        intro j
        exact (measurable_pi_apply j).abs
      simpa [sSup_range] using h
    · measurability
  have hw_meas : ∀ (a : ℕ), Measurable (fun z : Fin d → ℝ =>
      lpNorm 2 z ^ a * lpNorm p z ^ γ) := by
    intro a
    have h2 : Measurable (fun z : Fin d → ℝ => lpNorm 2 z ^ a) :=
      (hlp_meas 2 (by norm_num)).pow_const a
    have hp' : Measurable (fun z : Fin d → ℝ => lpNorm p z ^ γ) :=
      (hlp_meas p hp).pow_const γ
    exact h2.mul hp'
  have hlp_nonneg : ∀ (q : ℝ≥0∞) (z : Fin d → ℝ), 0 ≤ lpNorm q z := by
    intro q z
    unfold lpNorm
    split_ifs with hqt
    · have hdpos : 0 < d := by omega
      let j0 : Fin d := ⟨0, hdpos⟩
      have hbdd : BddAbove (Set.range (fun j : Fin d => |z j|)) := by
        refine ⟨∑ k : Fin d, |z k|, ?_⟩
        rintro y ⟨j, rfl⟩
        exact Finset.single_le_sum (fun k _ => abs_nonneg (z k)) (Finset.mem_univ j)
      exact (abs_nonneg (z j0)).trans (le_csSup hbdd ⟨j0, rfl⟩)
    · apply Real.rpow_nonneg
      exact Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg (z j)) _)
  have hlp_le : ∀ (q : ℝ≥0∞), 1 ≤ q → ∀ z : Fin d → ℝ,
      lpNorm q z ≤ (d : ℝ) * lpNorm 2 z := by
    intro q hq z
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_nonneg : 0 ≤ (d : ℝ) := le_trans zero_le_one hd1
    have hr2_nonneg : 0 ≤ lpNorm 2 z := hlp_nonneg 2 z
    have hcoord : ∀ j : Fin d, |z j| ≤ lpNorm 2 z := by
      intro j
      have hlp2 : lpNorm 2 z = Real.sqrt (∑ k : Fin d, |z k| ^ (2 : ℕ)) := by
        simp [lpNorm, Real.sqrt_eq_rpow]
      have hterm : |z j| ^ (2 : ℕ) ≤ ∑ k : Fin d, |z k| ^ (2 : ℕ) := by
        exact Finset.single_le_sum (fun k _ => pow_nonneg (abs_nonneg (z k)) 2)
          (Finset.mem_univ j)
      rw [hlp2]
      calc |z j| = Real.sqrt (|z j| ^ (2 : ℕ)) := by
              rw [Real.sqrt_sq (abs_nonneg (z j))]
        _ ≤ Real.sqrt (∑ k : Fin d, |z k| ^ (2 : ℕ)) := Real.sqrt_le_sqrt hterm
    by_cases hqt : q = ⊤
    · have hdpos : 0 < d := by omega
      let j0 : Fin d := ⟨0, hdpos⟩
      have hne : (Set.range (fun j : Fin d => |z j|)).Nonempty := ⟨|z j0|, j0, rfl⟩
      have hsup_le : sSup (Set.range (fun j : Fin d => |z j|)) ≤ lpNorm 2 z := by
        apply csSup_le hne
        rintro y ⟨j, rfl⟩
        exact hcoord j
      rw [hqt]
      change sSup (Set.range (fun j : Fin d => |z j|)) ≤ (d : ℝ) * lpNorm 2 z
      refine le_trans hsup_le ?_
      nlinarith [hr2_nonneg, hd1]
    · have hq0 : q ≠ 0 := by
        intro h0
        subst h0
        simp at hq
      have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
      have hqge1 : 1 ≤ q.toReal := by
        simpa using ENNReal.toReal_mono hqt hq
      have hinv_nonneg : 0 ≤ 1 / q.toReal := by positivity
      have hinv_le1 : 1 / q.toReal ≤ 1 := by
        rw [div_le_iff₀ hqpos]
        nlinarith
      have hsum_nonneg : 0 ≤ ∑ j : Fin d, |z j| ^ q.toReal := by
        exact Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg (z j)) _)
      have hsum_le : ∑ j : Fin d, |z j| ^ q.toReal ≤
          (d : ℝ) * (lpNorm 2 z) ^ q.toReal := by
        calc ∑ j : Fin d, |z j| ^ q.toReal
            ≤ ∑ _j : Fin d, (lpNorm 2 z) ^ q.toReal := by
              exact Finset.sum_le_sum (fun j _ =>
                Real.rpow_le_rpow (abs_nonneg (z j)) (hcoord j) (le_of_lt hqpos))
          _ = (d : ℝ) * (lpNorm 2 z) ^ q.toReal := by simp
      have hlpq : lpNorm q z =
          (∑ j : Fin d, |z j| ^ q.toReal) ^ (1 / q.toReal) := by
        simp [lpNorm, hqt]
      rw [hlpq]
      calc (∑ j : Fin d, |z j| ^ q.toReal) ^ (1 / q.toReal)
          ≤ ((d : ℝ) * (lpNorm 2 z) ^ q.toReal) ^ (1 / q.toReal) :=
            Real.rpow_le_rpow hsum_nonneg hsum_le hinv_nonneg
        _ = (d : ℝ) ^ (1 / q.toReal) *
              ((lpNorm 2 z) ^ q.toReal) ^ (1 / q.toReal) := by
            rw [Real.mul_rpow hd_nonneg (Real.rpow_nonneg hr2_nonneg _)]
        _ = (d : ℝ) ^ (1 / q.toReal) * lpNorm 2 z := by
            congr 1
            rw [← Real.rpow_mul hr2_nonneg]
            have hmul : q.toReal * (1 / q.toReal) = 1 := by
              field_simp [ne_of_gt hqpos]
            rw [hmul, Real.rpow_one]
        _ ≤ (d : ℝ) * lpNorm 2 z := by
            have hdpow : (d : ℝ) ^ (1 / q.toReal) ≤ (d : ℝ) := by
              simpa using Real.rpow_le_rpow_of_exponent_le hd1 hinv_le1
            exact mul_le_mul_of_nonneg_right hdpow hr2_nonneg
  have hweight_le_majorant : ∀ (a : ℕ), a ≤ k → ∀ z : Fin d → ℝ,
      lpNorm 2 z ^ a * lpNorm p z ^ γ ≤
        (d : ℝ) ^ γ * (1 + lpNorm 2 z ^ ((k : ℝ) + γ)) := by
    intro a ha z
    have hr_nonneg : 0 ≤ lpNorm 2 z := hlp_nonneg 2 z
    have hd_nonneg : 0 ≤ (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact le_trans zero_le_one this
    have hlpz_bound : lpNorm p z ≤ (d : ℝ) * lpNorm 2 z := hlp_le p hp z
    have hlpz_rpow : lpNorm p z ^ γ ≤ ((d : ℝ) * lpNorm 2 z) ^ γ := by
      exact Real.rpow_le_rpow (hlp_nonneg p z) hlpz_bound (le_of_lt hγ)
    have hstep : lpNorm 2 z ^ a * lpNorm p z ^ γ ≤
        (d : ℝ) ^ γ * (lpNorm 2 z ^ a * lpNorm 2 z ^ γ) := by
      calc lpNorm 2 z ^ a * lpNorm p z ^ γ
          ≤ lpNorm 2 z ^ a * ((d : ℝ) * lpNorm 2 z) ^ γ :=
            mul_le_mul_of_nonneg_left hlpz_rpow (pow_nonneg hr_nonneg a)
        _ = lpNorm 2 z ^ a * ((d : ℝ) ^ γ * lpNorm 2 z ^ γ) := by
            rw [Real.mul_rpow hd_nonneg hr_nonneg]
        _ = (d : ℝ) ^ γ * (lpNorm 2 z ^ a * lpNorm 2 z ^ γ) := by ring
    have hprod : lpNorm 2 z ^ a * lpNorm 2 z ^ γ ≤
        1 + lpNorm 2 z ^ ((k : ℝ) + γ) := by
      by_cases hle : lpNorm 2 z ≤ 1
      · have hpa : lpNorm 2 z ^ a ≤ 1 := pow_le_one₀ hr_nonneg hle
        have hpg : lpNorm 2 z ^ γ ≤ 1 :=
          Real.rpow_le_one hr_nonneg hle (le_of_lt hγ)
        have hprod_le : lpNorm 2 z ^ a * lpNorm 2 z ^ γ ≤ 1 := by
          simpa using mul_le_mul hpa hpg (Real.rpow_nonneg hr_nonneg γ) zero_le_one
        have hnonneg : 0 ≤ lpNorm 2 z ^ ((k : ℝ) + γ) :=
          Real.rpow_nonneg hr_nonneg _
        linarith
      · have hgt : 1 < lpNorm 2 z := lt_of_not_ge hle
        have hpos : 0 < lpNorm 2 z := lt_trans zero_lt_one hgt
        have hexp : (a : ℝ) + γ ≤ (k : ℝ) + γ := by
          have : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast ha
          linarith
        have hprod_eq : lpNorm 2 z ^ a * lpNorm 2 z ^ γ =
            lpNorm 2 z ^ ((a : ℝ) + γ) := by
          rw [← Real.rpow_natCast (lpNorm 2 z) a, ← Real.rpow_add hpos]
        rw [hprod_eq]
        have hmono : lpNorm 2 z ^ ((a : ℝ) + γ) ≤
            lpNorm 2 z ^ ((k : ℝ) + γ) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt hgt) hexp
        have hnonneg : 0 ≤ lpNorm 2 z ^ ((k : ℝ) + γ) :=
          Real.rpow_nonneg hr_nonneg _
        linarith
    calc lpNorm 2 z ^ a * lpNorm p z ^ γ
        ≤ (d : ℝ) ^ γ * (lpNorm 2 z ^ a * lpNorm 2 z ^ γ) := hstep
      _ ≤ (d : ℝ) ^ γ * (1 + lpNorm 2 z ^ ((k : ℝ) + γ)) := by
          exact mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hd_nonneg γ)
  have hdγ_nonneg : 0 ≤ (d : ℝ) ^ γ := by
    have hd_nonneg : 0 ≤ (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact le_trans zero_le_one this
    exact Real.rpow_nonneg hd_nonneg γ
  have hXint : ∀ (a : ℕ), a ≤ k → ∀ (i : Fin n),
      Integrable (fun ω : Ω =>
        lpNorm 2 (X i ω) ^ a * lpNorm p (X i ω) ^ γ) μ := by
    intro a ha i
    have hbound : ∀ᵐ ω ∂μ,
        ‖lpNorm 2 (X i ω) ^ a * lpNorm p (X i ω) ^ γ‖ ≤
          (d : ℝ) ^ γ *
            (1 + (lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
              lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ))) := by
      refine Filter.Eventually.of_forall ?_
      intro ω
      have hw_nonneg : 0 ≤ lpNorm 2 (X i ω) ^ a * lpNorm p (X i ω) ^ γ :=
        mul_nonneg (pow_nonneg (hlp_nonneg 2 (X i ω)) a)
          (Real.rpow_nonneg (hlp_nonneg p (X i ω)) γ)
      rw [Real.norm_eq_abs, abs_of_nonneg hw_nonneg]
      have hY_nonneg : 0 ≤ lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ) :=
        Real.rpow_nonneg (hlp_nonneg 2 (Y i ω)) _
      calc lpNorm 2 (X i ω) ^ a * lpNorm p (X i ω) ^ γ
          ≤ (d : ℝ) ^ γ * (1 + lpNorm 2 (X i ω) ^ ((k : ℝ) + γ)) :=
            hweight_le_majorant a ha (X i ω)
        _ ≤ (d : ℝ) ^ γ *
              (1 + (lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
                lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ))) := by
            apply mul_le_mul_of_nonneg_left
            · linarith
            · exact hdγ_nonneg
    have hmaj : Integrable (fun ω : Ω =>
        1 + (lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
          lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ))) μ :=
      (MeasureTheory.integrable_const (1 : ℝ)).add (hMom i)
    have hdom : Integrable (fun ω : Ω =>
        (d : ℝ) ^ γ *
          (1 + (lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
            lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ)))) μ :=
      hmaj.const_mul ((d : ℝ) ^ γ)
    exact hdom.mono' ((hw_meas a).comp (hX i)).aestronglyMeasurable hbound
  have hYint : ∀ (a : ℕ), a ≤ k → ∀ (i : Fin n),
      Integrable (fun ω : Ω =>
        lpNorm 2 (Y i ω) ^ a * lpNorm p (Y i ω) ^ γ) μ := by
    intro a ha i
    have hbound : ∀ᵐ ω ∂μ,
        ‖lpNorm 2 (Y i ω) ^ a * lpNorm p (Y i ω) ^ γ‖ ≤
          (d : ℝ) ^ γ *
            (1 + (lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
              lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ))) := by
      refine Filter.Eventually.of_forall ?_
      intro ω
      have hw_nonneg : 0 ≤ lpNorm 2 (Y i ω) ^ a * lpNorm p (Y i ω) ^ γ :=
        mul_nonneg (pow_nonneg (hlp_nonneg 2 (Y i ω)) a)
          (Real.rpow_nonneg (hlp_nonneg p (Y i ω)) γ)
      rw [Real.norm_eq_abs, abs_of_nonneg hw_nonneg]
      have hX_nonneg : 0 ≤ lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) :=
        Real.rpow_nonneg (hlp_nonneg 2 (X i ω)) _
      calc lpNorm 2 (Y i ω) ^ a * lpNorm p (Y i ω) ^ γ
          ≤ (d : ℝ) ^ γ * (1 + lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ)) :=
            hweight_le_majorant a ha (Y i ω)
        _ ≤ (d : ℝ) ^ γ *
              (1 + (lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
                lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ))) := by
            apply mul_le_mul_of_nonneg_left
            · linarith
            · exact hdγ_nonneg
    have hmaj : Integrable (fun ω : Ω =>
        1 + (lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
          lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ))) μ :=
      (MeasureTheory.integrable_const (1 : ℝ)).add (hMom i)
    have hdom : Integrable (fun ω : Ω =>
        (d : ℝ) ^ γ *
          (1 + (lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
            lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ)))) μ :=
      hmaj.const_mul ((d : ℝ) ^ γ)
    exact hdom.mono' ((hw_meas a).comp (hY i)).aestronglyMeasurable hbound
  refine ⟨?_, ?_, ?_⟩
  · intro a ha i j r
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hA : MeasurableSet {ω : Ω | ((π r i ω).symm j) < r} := by
        have hset : {ω : Ω | ((π r i ω).symm j) < r} =
            ⋃ τ : Equiv.Perm (Fin n),
              if τ.symm j < r then {ω : Ω | π r i ω = τ} else ∅ := by
          ext ω
          simp
        rw [hset]
        exact MeasurableSet.iUnion (fun τ => by
          split_ifs
          · exact hπ_meas r i τ
          · exact MeasurableSet.empty)
      have hUvec : Measurable (fun ω : Ω =>
          if ((π r i ω).symm j) < r then X i ω else Y i ω) :=
        Measurable.piecewise hA (hX i) (hY i)
      exact (hw_meas a).comp hUvec
    · have hA : MeasurableSet {ω : Ω | ((π r i ω).symm j) < r} := by
        have hset : {ω : Ω | ((π r i ω).symm j) < r} =
            ⋃ τ : Equiv.Perm (Fin n),
              if τ.symm j < r then {ω : Ω | π r i ω = τ} else ∅ := by
          ext ω
          simp
        rw [hset]
        exact MeasurableSet.iUnion (fun τ => by
          split_ifs
          · exact hπ_meas r i τ
          · exact MeasurableSet.empty)
      have hVvec : Measurable (fun ω : Ω =>
          if ((π r i ω).symm j) < r then X j ω else Y j ω) :=
        Measurable.piecewise hA (hX j) (hY j)
      exact (hw_meas a).comp hVvec
    · have hA : MeasurableSet {ω : Ω | ((π r i ω).symm j) < r} := by
        have hset : {ω : Ω | ((π r i ω).symm j) < r} =
            ⋃ τ : Equiv.Perm (Fin n),
              if τ.symm j < r then {ω : Ω | π r i ω = τ} else ∅ := by
          ext ω
          simp
        rw [hset]
        exact MeasurableSet.iUnion (fun τ => by
          split_ifs
          · exact hπ_meas r i τ
          · exact MeasurableSet.empty)
      have hUvec : Measurable (fun ω : Ω =>
          if ((π r i ω).symm j) < r then X i ω else Y i ω) :=
        Measurable.piecewise hA (hX i) (hY i)
      have hUmeas : Measurable (fun ω : Ω =>
          lpNorm 2 (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ a *
            lpNorm p (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ γ) :=
        (hw_meas a).comp hUvec
      have hC_nonneg : 0 ≤ (d : ℝ) ^ γ := by
        have hd_nonneg : 0 ≤ (d : ℝ) := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          exact le_trans zero_le_one this
        exact Real.rpow_nonneg hd_nonneg γ
      have hX_nonneg : ∀ ω : Ω,
          0 ≤ lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) := fun ω =>
        Real.rpow_nonneg (hlp_nonneg 2 (X i ω)) _
      have hY_nonneg : ∀ ω : Ω,
          0 ≤ lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ) := fun ω =>
        Real.rpow_nonneg (hlp_nonneg 2 (Y i ω)) _
      have hbound : ∀ᵐ ω ∂μ,
          ‖lpNorm 2 (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ a *
              lpNorm p (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ γ‖ ≤
            (d : ℝ) ^ γ *
              (1 + (lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
                lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ))) := by
        refine Filter.Eventually.of_forall ?_
        intro ω
        have hw_nonneg : 0 ≤
            lpNorm 2 (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ a *
              lpNorm p (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ γ :=
          mul_nonneg (pow_nonneg (hlp_nonneg 2 _) a)
            (Real.rpow_nonneg (hlp_nonneg p _) γ)
        rw [Real.norm_eq_abs, abs_of_nonneg hw_nonneg]
        split_ifs with hcond
        · have hb := hweight_le_majorant a ha (X i ω)
          calc lpNorm 2 (X i ω) ^ a * lpNorm p (X i ω) ^ γ
              ≤ (d : ℝ) ^ γ * (1 + lpNorm 2 (X i ω) ^ ((k : ℝ) + γ)) := hb
            _ ≤ (d : ℝ) ^ γ *
                  (1 + (lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
                    lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ))) := by
                apply mul_le_mul_of_nonneg_left
                · linarith [hY_nonneg ω]
                · exact hC_nonneg
        · have hb := hweight_le_majorant a ha (Y i ω)
          calc lpNorm 2 (Y i ω) ^ a * lpNorm p (Y i ω) ^ γ
              ≤ (d : ℝ) ^ γ * (1 + lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ)) := hb
            _ ≤ (d : ℝ) ^ γ *
                  (1 + (lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
                    lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ))) := by
                apply mul_le_mul_of_nonneg_left
                · linarith [hX_nonneg ω]
                · exact hC_nonneg
      have hmaj : Integrable (fun ω : Ω =>
          1 + (lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
            lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ))) μ :=
        (MeasureTheory.integrable_const (1 : ℝ)).add (hMom i)
      have hdom : Integrable (fun ω : Ω =>
          (d : ℝ) ^ γ *
            (1 + (lpNorm 2 (X i ω) ^ ((k : ℝ) + γ) +
              lpNorm 2 (Y i ω) ^ ((k : ℝ) + γ)))) μ :=
        hmaj.const_mul ((d : ℝ) ^ γ)
      exact hdom.mono' hUmeas.aestronglyMeasurable hbound
    · have hA : MeasurableSet {ω : Ω | ((π r i ω).symm j) < r} := by
        have hset : {ω : Ω | ((π r i ω).symm j) < r} =
            ⋃ τ : Equiv.Perm (Fin n),
              if τ.symm j < r then {ω : Ω | π r i ω = τ} else ∅ := by
          ext ω
          simp
        rw [hset]
        exact MeasurableSet.iUnion (fun τ => by
          split_ifs
          · exact hπ_meas r i τ
          · exact MeasurableSet.empty)
      have hVvec : Measurable (fun ω : Ω =>
          if ((π r i ω).symm j) < r then X j ω else Y j ω) :=
        Measurable.piecewise hA (hX j) (hY j)
      have hVmeas : Measurable (fun ω : Ω =>
          lpNorm 2 (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ a *
            lpNorm p (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ γ) :=
        (hw_meas a).comp hVvec
      have hC_nonneg : 0 ≤ (d : ℝ) ^ γ := by
        have hd_nonneg : 0 ≤ (d : ℝ) := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          exact le_trans zero_le_one this
        exact Real.rpow_nonneg hd_nonneg γ
      have hX_nonneg : ∀ ω : Ω,
          0 ≤ lpNorm 2 (X j ω) ^ ((k : ℝ) + γ) := fun ω =>
        Real.rpow_nonneg (hlp_nonneg 2 (X j ω)) _
      have hY_nonneg : ∀ ω : Ω,
          0 ≤ lpNorm 2 (Y j ω) ^ ((k : ℝ) + γ) := fun ω =>
        Real.rpow_nonneg (hlp_nonneg 2 (Y j ω)) _
      have hbound : ∀ᵐ ω ∂μ,
          ‖lpNorm 2 (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ a *
              lpNorm p (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ γ‖ ≤
            (d : ℝ) ^ γ *
              (1 + (lpNorm 2 (X j ω) ^ ((k : ℝ) + γ) +
                lpNorm 2 (Y j ω) ^ ((k : ℝ) + γ))) := by
        refine Filter.Eventually.of_forall ?_
        intro ω
        have hw_nonneg : 0 ≤
            lpNorm 2 (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ a *
              lpNorm p (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ γ :=
          mul_nonneg (pow_nonneg (hlp_nonneg 2 _) a)
            (Real.rpow_nonneg (hlp_nonneg p _) γ)
        rw [Real.norm_eq_abs, abs_of_nonneg hw_nonneg]
        split_ifs with hcond
        · have hb := hweight_le_majorant a ha (X j ω)
          calc lpNorm 2 (X j ω) ^ a * lpNorm p (X j ω) ^ γ
              ≤ (d : ℝ) ^ γ * (1 + lpNorm 2 (X j ω) ^ ((k : ℝ) + γ)) := hb
            _ ≤ (d : ℝ) ^ γ *
                  (1 + (lpNorm 2 (X j ω) ^ ((k : ℝ) + γ) +
                    lpNorm 2 (Y j ω) ^ ((k : ℝ) + γ))) := by
                apply mul_le_mul_of_nonneg_left
                · linarith [hY_nonneg ω]
                · exact hC_nonneg
        · have hb := hweight_le_majorant a ha (Y j ω)
          calc lpNorm 2 (Y j ω) ^ a * lpNorm p (Y j ω) ^ γ
              ≤ (d : ℝ) ^ γ * (1 + lpNorm 2 (Y j ω) ^ ((k : ℝ) + γ)) := hb
            _ ≤ (d : ℝ) ^ γ *
                  (1 + (lpNorm 2 (X j ω) ^ ((k : ℝ) + γ) +
                    lpNorm 2 (Y j ω) ^ ((k : ℝ) + γ))) := by
                apply mul_le_mul_of_nonneg_left
                · linarith [hX_nonneg ω]
                · exact hC_nonneg
      have hmaj : Integrable (fun ω : Ω =>
          1 + (lpNorm 2 (X j ω) ^ ((k : ℝ) + γ) +
            lpNorm 2 (Y j ω) ^ ((k : ℝ) + γ))) μ :=
        (MeasureTheory.integrable_const (1 : ℝ)).add (hMom j)
      have hdom : Integrable (fun ω : Ω =>
          (d : ℝ) ^ γ *
            (1 + (lpNorm 2 (X j ω) ^ ((k : ℝ) + γ) +
              lpNorm 2 (Y j ω) ^ ((k : ℝ) + γ)))) μ :=
        hmaj.const_mul ((d : ℝ) ^ γ)
      exact hdom.mono' hVmeas.aestronglyMeasurable hbound
  · intro a ha i j hij
    let Φ : Ω → (Fin n → (Fin d → ℝ) × (Fin d → ℝ)) := fun ω s => (X s ω, Y s ω)
    have hΦ_meas : Measurable Φ := by
      refine measurable_pi_iff.mpr ?_
      intro s
      measurability
    have hFiberIntegral : ∀ (r : Fin n) (τ : Equiv.Perm (Fin n))
        (g : (Fin n → (Fin d → ℝ) × (Fin d → ℝ)) → ℝ), Measurable g →
        ∫ ω in {ω : Ω | π r i ω = τ}, g (Φ ω) ∂μ =
          (μ {ω : Ω | π r i ω = τ}).toReal * ∫ ω, g (Φ ω) ∂μ := by
      intro r τ g hg
      let F : Set Ω := {ω : Ω | π r i ω = τ}
      have hmap : Measure.map Φ (μ.restrict F) = μ F • Measure.map Φ μ := by
        apply Measure.ext
        intro B hB
        simp only [Measure.map_apply hΦ_meas hB, Measure.restrict_apply (hΦ_meas hB),
          Measure.smul_apply, smul_eq_mul]
        rw [Set.inter_comm]
        exact hπ_indep r i τ B hB
      calc ∫ ω in F, g (Φ ω) ∂μ
          = ∫ y, g y ∂Measure.map Φ (μ.restrict F) := by
            rw [MeasureTheory.integral_map hΦ_meas.aemeasurable hg.aestronglyMeasurable]
        _ = ∫ y, g y ∂(μ F • Measure.map Φ μ) := by rw [hmap]
        _ = (μ F).toReal * ∫ y, g y ∂Measure.map Φ μ := by
            rw [MeasureTheory.integral_smul_measure]
            simp [smul_eq_mul]
        _ = (μ F).toReal * ∫ ω, g (Φ ω) ∂μ := by
            rw [MeasureTheory.integral_map hΦ_meas.aemeasurable hg.aestronglyMeasurable]
    have hgX : ∀ s : Fin n, Measurable (fun v : Fin n → (Fin d → ℝ) × (Fin d → ℝ) =>
        lpNorm 2 (v s).1 ^ a * lpNorm p (v s).1 ^ γ) := by
      intro s
      have hproj : Measurable (fun v : Fin n → (Fin d → ℝ) × (Fin d → ℝ) => (v s).1) :=
        measurable_fst.comp (measurable_pi_apply s)
      exact (hw_meas a).comp hproj
    have hgY : ∀ s : Fin n, Measurable (fun v : Fin n → (Fin d → ℝ) × (Fin d → ℝ) =>
        lpNorm 2 (v s).2 ^ a * lpNorm p (v s).2 ^ γ) := by
      intro s
      have hproj : Measurable (fun v : Fin n → (Fin d → ℝ) × (Fin d → ℝ) => (v s).2) :=
        measurable_snd.comp (measurable_pi_apply s)
      exact (hw_meas a).comp hproj
    have htotalFiber : ∀ r : Fin n,
        ∑ τ : Equiv.Perm (Fin n),
            (μ {ω : Ω | π r i ω = τ}).toReal = 1 := by
      intro r
      let f : Equiv.Perm (Fin n) → Set Ω := fun τ => {ω : Ω | π r i ω = τ}
      have hdisj : ((Finset.univ : Finset (Equiv.Perm (Fin n))) :
          Set (Equiv.Perm (Fin n))).PairwiseDisjoint f := by
        intro τ _ σ _ hne
        exact Set.disjoint_left.mpr (fun ω hτ hσ => hne (hτ.symm.trans hσ))
      have hmeas : ∀ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          MeasurableSet (f τ) := by
        intro τ _
        exact hπ_meas r i τ
      have hunion : (⋃ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), f τ) =
          Set.univ := by
        ext ω
        simp [f]
      have hsumENN : ∑ τ : Equiv.Perm (Fin n), μ (f τ) = 1 := by
        have h := measure_biUnion_finset (μ := μ) hdisj hmeas
        rw [hunion, measure_univ] at h
        exact h.symm
      have hto : (∑ τ : Equiv.Perm (Fin n), μ (f τ)).toReal =
          ∑ τ : Equiv.Perm (Fin n), (μ (f τ)).toReal := by
        simpa using ENNReal.toReal_sum (s := Finset.univ)
          (f := fun τ : Equiv.Perm (Fin n) => μ (f τ))
          (fun τ _ => measure_ne_top μ (f τ))
      rw [← hto, hsumENN]
      simp
    have hA_meas : ∀ r : Fin n,
        MeasurableSet {ω : Ω | ((π r i ω).symm j) < r} := by
      intro r
      have hset : {ω : Ω | ((π r i ω).symm j) < r} =
          ⋃ τ : Equiv.Perm (Fin n),
            if τ.symm j < r then {ω : Ω | π r i ω = τ} else ∅ := by
        ext ω
        simp
      rw [hset]
      exact MeasurableSet.iUnion (fun τ => by
        split_ifs
        · exact hπ_meas r i τ
        · exact MeasurableSet.empty)
    let selProb : Fin n → ℝ := fun r => ∑ τ : Equiv.Perm (Fin n),
      if τ.symm j < r then (μ {ω : Ω | π r i ω = τ}).toReal else 0
    have hSelectedIntegral : ∀ (r s : Fin n),
        ∫ ω : Ω,
          lpNorm 2 (if ((π r i ω).symm j) < r then X s ω else Y s ω) ^ a *
            lpNorm p (if ((π r i ω).symm j) < r then X s ω else Y s ω) ^ γ ∂μ =
          selProb r * (∫ ω : Ω, lpNorm 2 (X s ω) ^ a * lpNorm p (X s ω) ^ γ ∂μ) +
            (1 - selProb r) *
              (∫ ω : Ω, lpNorm 2 (Y s ω) ^ a * lpNorm p (Y s ω) ^ γ ∂μ) := by
      intro r s
      let A : Set Ω := {ω : Ω | ((π r i ω).symm j) < r}
      let fX : Ω → ℝ := fun ω => lpNorm 2 (X s ω) ^ a * lpNorm p (X s ω) ^ γ
      let fY : Ω → ℝ := fun ω => lpNorm 2 (Y s ω) ^ a * lpNorm p (Y s ω) ^ γ
      let IX : ℝ := ∫ ω : Ω, fX ω ∂μ
      let IY : ℝ := ∫ ω : Ω, fY ω ∂μ
      have hfun : (fun ω : Ω =>
          lpNorm 2 (if ((π r i ω).symm j) < r then X s ω else Y s ω) ^ a *
            lpNorm p (if ((π r i ω).symm j) < r then X s ω else Y s ω) ^ γ) =
          A.piecewise fX fY := by
        funext ω
        by_cases h : ((π r i ω).symm j) < r <;> simp [A, fX, fY, h]
      let sA : Equiv.Perm (Fin n) → Set Ω := fun τ =>
        if τ.symm j < r then {ω : Ω | π r i ω = τ} else ∅
      have hsA_meas : ∀ τ, MeasurableSet (sA τ) := by
        intro τ
        dsimp [sA]
        split_ifs
        · exact hπ_meas r i τ
        · exact MeasurableSet.empty
      have hsA_disj : Pairwise (Function.onFun Disjoint sA) := by
        intro τ σ hne
        change Disjoint (sA τ) (sA σ)
        dsimp [sA]
        by_cases hτ : τ.symm j < r
        · by_cases hσ : σ.symm j < r
          · simpa [hτ, hσ] using
              (Set.disjoint_left.mpr (fun ω h1 h2 => hne (h1.symm.trans h2)) :
                Disjoint {ω : Ω | π r i ω = τ} {ω : Ω | π r i ω = σ})
          · simp [hτ, hσ]
        · simp [hτ]
      have hsA_union : (⋃ τ, sA τ) = A := by
        ext ω
        constructor
        · intro hω
          rw [Set.mem_iUnion] at hω
          rcases hω with ⟨τ, hτ⟩
          dsimp [sA] at hτ
          split_ifs at hτ with hc
          · dsimp [A]
            rw [hτ]
            exact hc
          · simp at hτ
        · intro hω
          dsimp [A] at hω
          refine Set.mem_iUnion.mpr ⟨π r i ω, ?_⟩
          dsimp [sA]
          rw [if_pos hω]
          rfl
      have hsA_int : ∀ τ, IntegrableOn fX (sA τ) μ := by
        intro τ
        exact (hXint a ha s).integrableOn
      have hEachA : ∀ τ : Equiv.Perm (Fin n),
          ∫ ω in sA τ, fX ω ∂μ =
            if τ.symm j < r then
              (μ {ω : Ω | π r i ω = τ}).toReal * IX
            else 0 := by
        intro τ
        by_cases hc : τ.symm j < r
        · simp only [sA, hc, if_true]
          have hfib := hFiberIntegral r τ
            (fun v : Fin n → (Fin d → ℝ) × (Fin d → ℝ) =>
              lpNorm 2 (v s).1 ^ a * lpNorm p (v s).1 ^ γ) (hgX s)
          simpa [IX, fX, Φ] using hfib
        · simp [sA, hc]
      have hSumA : ∑ τ : Equiv.Perm (Fin n), ∫ ω in sA τ, fX ω ∂μ =
          selProb r * IX := by
        calc ∑ τ, ∫ ω in sA τ, fX ω ∂μ
            = ∑ τ, (if τ.symm j < r then
                (μ {ω : Ω | π r i ω = τ}).toReal * IX else 0) := by
              exact Finset.sum_congr rfl (fun τ _ => hEachA τ)
          _ = (∑ τ, if τ.symm j < r then
                (μ {ω : Ω | π r i ω = τ}).toReal else 0) * IX := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro τ _
              split_ifs <;> ring
          _ = selProb r * IX := rfl
      have hIntA : ∫ ω in A, fX ω ∂μ = selProb r * IX := by
        rw [← hsA_union]
        rw [integral_iUnion_fintype hsA_meas hsA_disj hsA_int]
        exact hSumA
      have hIntAc : ∫ ω in Aᶜ, fY ω ∂μ = (1 - selProb r) * IY := by
        let sB : Equiv.Perm (Fin n) → Set Ω := fun τ =>
          if τ.symm j < r then ∅ else {ω : Ω | π r i ω = τ}
        have hsB_meas : ∀ τ, MeasurableSet (sB τ) := by
          intro τ
          dsimp [sB]
          split_ifs
          · exact MeasurableSet.empty
          · exact hπ_meas r i τ
        have hsB_disj : Pairwise (Function.onFun Disjoint sB) := by
          intro τ σ hne
          change Disjoint (sB τ) (sB σ)
          dsimp [sB]
          by_cases hτ : τ.symm j < r
          · simp [hτ]
          · by_cases hσ : σ.symm j < r
            · simp [hτ, hσ]
            · simpa [hτ, hσ] using
                (Set.disjoint_left.mpr (fun ω h1 h2 => hne (h1.symm.trans h2)) :
                  Disjoint {ω : Ω | π r i ω = τ} {ω : Ω | π r i ω = σ})
        have hsB_union : (⋃ τ, sB τ) = Aᶜ := by
          ext ω
          constructor
          · intro hω
            rw [Set.mem_iUnion] at hω
            rcases hω with ⟨τ, hτ⟩
            dsimp [sB] at hτ
            split_ifs at hτ with hc
            · simp at hτ
            · have hnot : ¬ ((π r i ω).symm j < r) := by
                rw [hτ]
                exact hc
              simpa [A] using hnot
          · intro hω
            have hnot : ¬ ((π r i ω).symm j < r) := by
              simpa [A] using hω
            refine Set.mem_iUnion.mpr ⟨π r i ω, ?_⟩
            dsimp [sB]
            rw [if_neg hnot]
            rfl
        have hsB_int : ∀ τ, IntegrableOn fY (sB τ) μ := by
          intro τ
          exact (hYint a ha s).integrableOn
        have hEachB : ∀ τ : Equiv.Perm (Fin n),
            ∫ ω in sB τ, fY ω ∂μ =
              if τ.symm j < r then 0
              else (μ {ω : Ω | π r i ω = τ}).toReal * IY := by
          intro τ
          by_cases hc : τ.symm j < r
          · simp [sB, hc]
          · have hfib := hFiberIntegral r τ
              (fun v : Fin n → (Fin d → ℝ) × (Fin d → ℝ) =>
                lpNorm 2 (v s).2 ^ a * lpNorm p (v s).2 ^ γ) (hgY s)
            simpa [sB, hc, IY, fY, Φ] using hfib
        have hnoncond : (∑ τ : Equiv.Perm (Fin n),
            if τ.symm j < r then (0 : ℝ)
            else (μ {ω : Ω | π r i ω = τ}).toReal) = 1 - selProb r := by
          have hsplit : selProb r +
              (∑ τ : Equiv.Perm (Fin n),
                if τ.symm j < r then (0 : ℝ)
                else (μ {ω : Ω | π r i ω = τ}).toReal) =
              ∑ τ : Equiv.Perm (Fin n),
                (μ {ω : Ω | π r i ω = τ}).toReal := by
            dsimp [selProb]
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro τ _
            split_ifs <;> ring
          rw [htotalFiber r] at hsplit
          linarith
        have hSumB : ∑ τ : Equiv.Perm (Fin n), ∫ ω in sB τ, fY ω ∂μ =
            (1 - selProb r) * IY := by
          calc ∑ τ, ∫ ω in sB τ, fY ω ∂μ
              = ∑ τ, (if τ.symm j < r then (0 : ℝ)
                  else (μ {ω : Ω | π r i ω = τ}).toReal * IY) := by
                exact Finset.sum_congr rfl (fun τ _ => hEachB τ)
            _ = (∑ τ, if τ.symm j < r then (0 : ℝ)
                  else (μ {ω : Ω | π r i ω = τ}).toReal) * IY := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro τ _
                split_ifs <;> ring
            _ = (1 - selProb r) * IY := by rw [hnoncond]
        rw [← hsB_union]
        rw [integral_iUnion_fintype hsB_meas hsB_disj hsB_int]
        exact hSumB
      calc ∫ ω : Ω,
            lpNorm 2 (if ((π r i ω).symm j) < r then X s ω else Y s ω) ^ a *
              lpNorm p (if ((π r i ω).symm j) < r then X s ω else Y s ω) ^ γ ∂μ
          = ∫ x : Ω, A.piecewise fX fY x ∂μ := by rw [hfun]
        _ = ∫ ω in A, fX ω ∂μ + ∫ ω in Aᶜ, fY ω ∂μ :=
            MeasureTheory.integral_piecewise (hA_meas r)
              (hXint a ha s).integrableOn (hYint a ha s).integrableOn
        _ = selProb r * IX + (1 - selProb r) * IY := by
            rw [hIntA, hIntAc]
        _ = selProb r * (∫ ω : Ω, lpNorm 2 (X s ω) ^ a * lpNorm p (X s ω) ^ γ ∂μ) +
              (1 - selProb r) *
                (∫ ω : Ω, lpNorm 2 (Y s ω) ^ a * lpNorm p (Y s ω) ^ γ ∂μ) := by
            rfl
    have hselProb_sum : (∑ r : Fin n, selProb r) = (n : ℝ) / 2 := by
      let c : ℝ := ENNReal.toReal (1 / (Nat.factorial (n - 1) : ℝ≥0∞))
      have hinner : ∀ τ : Equiv.Perm (Fin n),
          (∑ r : Fin n,
            if τ.symm j < r then (μ {ω : Ω | π r i ω = τ}).toReal else 0) =
          if τ.symm j < τ.symm i then c else 0 := by
        intro τ
        let r0 : Fin n := τ.symm i
        have hzero : ∀ r : Fin n, r ≠ r0 →
            (if τ.symm j < r then (μ {ω : Ω | π r i ω = τ}).toReal else 0) = 0 := by
          intro r hr
          have hτr : ¬ τ r = i := by
            intro h
            have : r = r0 := by
              calc r = τ.symm (τ r) := (Equiv.symm_apply_apply τ r).symm
                _ = τ.symm i := by rw [h]
            exact hr this
          rw [hπ_unif]
          simp [hτr]
        rw [Finset.sum_eq_single r0]
        · dsimp [r0, c]
          have hτr0 : τ (τ.symm i) = i := Equiv.apply_symm_apply τ i
          rw [hπ_unif]
          simp [hτr0]
        · intro r _ hr
          exact hzero r hr
        · intro h
          exact absurd (Finset.mem_univ r0) h
      let pτ : Equiv.Perm (Fin n) → Prop := fun τ => τ.symm j < τ.symm i
      let sw : Equiv.Perm (Fin n) := Equiv.swap i j
      let e : {τ : Equiv.Perm (Fin n) // pτ τ} ≃
          {τ : Equiv.Perm (Fin n) // ¬ pτ τ} :=
        { toFun := fun τ => by
            refine ⟨τ.1.trans sw, ?_⟩
            have hi : (τ.1.trans sw).symm i = τ.1.symm j := by
              rw [Equiv.symm_apply_eq]
              change i = sw (τ.1 (τ.1.symm j))
              rw [Equiv.apply_symm_apply]
              exact (Equiv.swap_apply_right i j).symm
            have hj : (τ.1.trans sw).symm j = τ.1.symm i := by
              rw [Equiv.symm_apply_eq]
              change j = sw (τ.1 (τ.1.symm i))
              rw [Equiv.apply_symm_apply]
              exact (Equiv.swap_apply_left i j).symm
            change ¬ (τ.1.trans sw).symm j < (τ.1.trans sw).symm i
            rw [hj, hi]
            exact not_lt.mpr (le_of_lt (τ.2 : τ.1.symm j < τ.1.symm i))
          invFun := fun τ => by
            refine ⟨τ.1.trans sw, ?_⟩
            have hi : (τ.1.trans sw).symm i = τ.1.symm j := by
              rw [Equiv.symm_apply_eq]
              change i = sw (τ.1 (τ.1.symm j))
              rw [Equiv.apply_symm_apply]
              exact (Equiv.swap_apply_right i j).symm
            have hj : (τ.1.trans sw).symm j = τ.1.symm i := by
              rw [Equiv.symm_apply_eq]
              change j = sw (τ.1 (τ.1.symm i))
              rw [Equiv.apply_symm_apply]
              exact (Equiv.swap_apply_left i j).symm
            have hle : τ.1.symm i ≤ τ.1.symm j :=
              le_of_not_gt (τ.2 : ¬ τ.1.symm j < τ.1.symm i)
            have hne : τ.1.symm i ≠ τ.1.symm j :=
              fun h => hij (τ.1.symm.injective h)
            change (τ.1.trans sw).symm j < (τ.1.trans sw).symm i
            rw [hj, hi]
            exact lt_of_le_of_ne hle hne
          left_inv := fun τ => by
            apply Subtype.ext
            change (τ.1.trans sw).trans sw = τ.1
            calc (τ.1.trans sw).trans sw = τ.1.trans (sw.trans sw) :=
                  Equiv.trans_assoc _ _ _
              _ = τ.1.trans (Equiv.refl (Fin n)) := by rw [Equiv.swap_swap]
              _ = τ.1 := Equiv.trans_refl τ.1
          right_inv := fun τ => by
            apply Subtype.ext
            change (τ.1.trans sw).trans sw = τ.1
            calc (τ.1.trans sw).trans sw = τ.1.trans (sw.trans sw) :=
                  Equiv.trans_assoc _ _ _
              _ = τ.1.trans (Equiv.refl (Fin n)) := by rw [Equiv.swap_swap]
              _ = τ.1 := Equiv.trans_refl τ.1 }
      have hcards : Fintype.card {τ : Equiv.Perm (Fin n) // pτ τ} =
          Fintype.card {τ : Equiv.Perm (Fin n) // ¬ pτ τ} :=
        Fintype.card_congr e
      have hcompl := Fintype.card_subtype_compl pτ
      have hle : Fintype.card {τ : Equiv.Perm (Fin n) // pτ τ} ≤
          Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_subtype_le pτ
      have htotcard : Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
        rw [Fintype.card_perm, Fintype.card_fin]
      have htwice : 2 * Fintype.card {τ : Equiv.Perm (Fin n) // pτ τ} =
          Nat.factorial n := by
        omega
      have hcard_real : (Fintype.card {τ : Equiv.Perm (Fin n) // pτ τ} : ℝ) =
          (Nat.factorial n : ℝ) / 2 := by
        have h2 : (2 : ℝ) * (Fintype.card {τ : Equiv.Perm (Fin n) // pτ τ} : ℝ) =
            (Nat.factorial n : ℝ) := by exact_mod_cast htwice
        linarith
      have hsum_cond : (∑ τ : Equiv.Perm (Fin n), if pτ τ then c else 0) =
          (Fintype.card {τ : Equiv.Perm (Fin n) // pτ τ} : ℝ) * c := by
        have hnat_sum : (∑ τ : Equiv.Perm (Fin n),
            (if pτ τ then (1 : ℕ) else 0)) =
            Fintype.card {τ : Equiv.Perm (Fin n) // pτ τ} := by
          rw [← Finset.card_filter pτ (Finset.univ : Finset (Equiv.Perm (Fin n)))]
          rw [Fintype.card_subtype pτ]
        have hbool : (∑ τ : Equiv.Perm (Fin n), if pτ τ then (1 : ℝ) else 0) =
            (Fintype.card {τ : Equiv.Perm (Fin n) // pτ τ} : ℝ) := by
          have := congrArg (fun k : ℕ => (k : ℝ)) hnat_sum
          simpa using this
        calc (∑ τ : Equiv.Perm (Fin n), if pτ τ then c else 0)
            = ∑ τ : Equiv.Perm (Fin n),
                ((if pτ τ then (1 : ℝ) else 0) * c) := by
              apply Finset.sum_congr rfl
              intro τ _
              split_ifs <;> ring
          _ = (∑ τ : Equiv.Perm (Fin n),
                (if pτ τ then (1 : ℝ) else 0)) * c := by
              rw [Finset.sum_mul]
          _ = (Fintype.card {τ : Equiv.Perm (Fin n) // pτ τ} : ℝ) * c := by
              rw [hbool]
      have hfacnat : Nat.factorial n = n * Nat.factorial (n - 1) := by
        simpa [Nat.sub_add_cancel hn] using Nat.factorial_succ (n - 1)
      have hfac_real : (Nat.factorial n : ℝ) =
          (n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by
        exact_mod_cast hfacnat
      have hc : c = 1 / (Nat.factorial (n - 1) : ℝ) := by
        dsimp [c]
        rw [ENNReal.toReal_div]
        simp
      have hfac_ne : (Nat.factorial (n - 1) : ℝ) ≠ 0 := by positivity
      have hfac_mul : (Nat.factorial n : ℝ) * c = (n : ℝ) := by
        rw [hfac_real, hc]
        field_simp [hfac_ne]
      have hsum_terms : (∑ τ : Equiv.Perm (Fin n), if pτ τ then c else 0) =
          (n : ℝ) / 2 := by
        rw [hsum_cond, hcard_real]
        calc ((Nat.factorial n : ℝ) / 2) * c
            = ((Nat.factorial n : ℝ) * c) / 2 := by ring
          _ = (n : ℝ) / 2 := by rw [hfac_mul]
      calc ∑ r : Fin n, selProb r
          = ∑ r : Fin n, ∑ τ : Equiv.Perm (Fin n),
              (if τ.symm j < r then (μ {ω : Ω | π r i ω = τ}).toReal else 0) := by
            dsimp [selProb]
        _ = ∑ τ : Equiv.Perm (Fin n), ∑ r : Fin n,
              (if τ.symm j < r then (μ {ω : Ω | π r i ω = τ}).toReal else 0) := by
            rw [Finset.sum_comm]
        _ = ∑ τ : Equiv.Perm (Fin n),
              (if τ.symm j < τ.symm i then c else 0) := by
            apply Finset.sum_congr rfl
            intro τ _
            exact hinner τ
        _ = ∑ τ : Equiv.Perm (Fin n), if pτ τ then c else 0 := rfl
        _ = (n : ℝ) / 2 := hsum_terms
    have hAvgSelected : ∀ s : Fin n,
        (1 / (n : ℝ)) * ∑ r : Fin n,
          (1 / Real.sqrt (Nat.factorial a : ℝ)) *
            (∫ ω : Ω,
              lpNorm 2 (if ((π r i ω).symm j) < r then X s ω else Y s ω) ^ a *
                lpNorm p (if ((π r i ω).symm j) < r then X s ω else Y s ω) ^ γ ∂μ) =
          betaI X Y μ p a γ s / 2 := by
      intro s
      let IX : ℝ := ∫ ω : Ω, lpNorm 2 (X s ω) ^ a * lpNorm p (X s ω) ^ γ ∂μ
      let IY : ℝ := ∫ ω : Ω, lpNorm 2 (Y s ω) ^ a * lpNorm p (Y s ω) ^ γ ∂μ
      have hsumComp : ∑ r : Fin n, (1 - selProb r) = (n : ℝ) / 2 := by
        have hone : (∑ r : Fin n, (1 : ℝ)) = (n : ℝ) := by simp
        calc ∑ r : Fin n, (1 - selProb r)
            = (∑ r : Fin n, (1 : ℝ)) - ∑ r : Fin n, selProb r := by
              rw [Finset.sum_sub_distrib]
          _ = (n : ℝ) - (n : ℝ) / 2 := by rw [hone, hselProb_sum]
          _ = (n : ℝ) / 2 := by ring
      have hIntSum : (∑ r : Fin n,
          ∫ ω : Ω,
            lpNorm 2 (if ((π r i ω).symm j) < r then X s ω else Y s ω) ^ a *
              lpNorm p (if ((π r i ω).symm j) < r then X s ω else Y s ω) ^ γ ∂μ) =
          (n : ℝ) / 2 * IX + (n : ℝ) / 2 * IY := by
        calc ∑ r : Fin n,
              ∫ ω : Ω,
                lpNorm 2 (if ((π r i ω).symm j) < r then X s ω else Y s ω) ^ a *
                  lpNorm p (if ((π r i ω).symm j) < r then X s ω else Y s ω) ^ γ ∂μ
            = ∑ r : Fin n, (selProb r * IX + (1 - selProb r) * IY) := by
              apply Finset.sum_congr rfl
              intro r _
              exact hSelectedIntegral r s
          _ = (∑ r : Fin n, selProb r) * IX +
                (∑ r : Fin n, (1 - selProb r)) * IY := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          _ = (n : ℝ) / 2 * IX + (n : ℝ) / 2 * IY := by
              rw [hselProb_sum, hsumComp]
      have hnR : (n : ℝ) ≠ 0 := by
        have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
        exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnpos)
      have hIadd : (∫ ω : Ω,
          (lpNorm 2 (X s ω) ^ a * lpNorm p (X s ω) ^ γ +
            lpNorm 2 (Y s ω) ^ a * lpNorm p (Y s ω) ^ γ) ∂μ) = IX + IY := by
        exact MeasureTheory.integral_add (hXint a ha s) (hYint a ha s)
      have hpull : (∑ r : Fin n,
          (1 / Real.sqrt (Nat.factorial a : ℝ)) *
            (∫ ω : Ω,
              lpNorm 2 (if ((π r i ω).symm j) < r then X s ω else Y s ω) ^ a *
                lpNorm p (if ((π r i ω).symm j) < r then X s ω else Y s ω) ^ γ ∂μ)) =
          (1 / Real.sqrt (Nat.factorial a : ℝ)) *
            (∑ r : Fin n,
              ∫ ω : Ω,
                lpNorm 2 (if ((π r i ω).symm j) < r then X s ω else Y s ω) ^ a *
                  lpNorm p (if ((π r i ω).symm j) < r then X s ω else Y s ω) ^ γ ∂μ) := by
        rw [Finset.mul_sum]
      calc (1 / (n : ℝ)) * ∑ r : Fin n,
            (1 / Real.sqrt (Nat.factorial a : ℝ)) *
              (∫ ω : Ω,
                lpNorm 2 (if ((π r i ω).symm j) < r then X s ω else Y s ω) ^ a *
                  lpNorm p (if ((π r i ω).symm j) < r then X s ω else Y s ω) ^ γ ∂μ)
          = (1 / (n : ℝ)) * ((1 / Real.sqrt (Nat.factorial a : ℝ)) *
              ((n : ℝ) / 2 * IX + (n : ℝ) / 2 * IY)) := by
            rw [hpull, hIntSum]
        _ = (1 / 2) * ((1 / Real.sqrt (Nat.factorial a : ℝ)) * (IX + IY)) := by
            field_simp [hnR]
        _ = betaI X Y μ p a γ s / 2 := by
            unfold betaI
            rw [hIadd]
            ring
    refine ⟨hAvgSelected i, hAvgSelected j, ?_⟩
    · have hUint : ∀ r : Fin n,
          Integrable (fun ω : Ω =>
            lpNorm 2 (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ a *
              lpNorm p (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ γ) μ := by
        intro r
        let A : Set Ω := {ω : Ω | ((π r i ω).symm j) < r}
        let fX : Ω → ℝ := fun ω => lpNorm 2 (X i ω) ^ a * lpNorm p (X i ω) ^ γ
        let fY : Ω → ℝ := fun ω => lpNorm 2 (Y i ω) ^ a * lpNorm p (Y i ω) ^ γ
        have hfun : (fun ω : Ω =>
            lpNorm 2 (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ a *
              lpNorm p (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ γ) =
            A.piecewise fX fY := by
          funext ω
          by_cases h : ((π r i ω).symm j) < r <;> simp [A, fX, fY, h]
        rw [hfun]
        exact MeasureTheory.Integrable.piecewise (hA_meas r)
          (hXint a ha i).integrableOn (hYint a ha i).integrableOn
      have hVint : ∀ r : Fin n,
          Integrable (fun ω : Ω =>
            lpNorm 2 (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ a *
              lpNorm p (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ γ) μ := by
        intro r
        let A : Set Ω := {ω : Ω | ((π r i ω).symm j) < r}
        let fX : Ω → ℝ := fun ω => lpNorm 2 (X j ω) ^ a * lpNorm p (X j ω) ^ γ
        let fY : Ω → ℝ := fun ω => lpNorm 2 (Y j ω) ^ a * lpNorm p (Y j ω) ^ γ
        have hfun : (fun ω : Ω =>
            lpNorm 2 (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ a *
              lpNorm p (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ γ) =
            A.piecewise fX fY := by
          funext ω
          by_cases h : ((π r i ω).symm j) < r <;> simp [A, fX, fY, h]
        rw [hfun]
        exact MeasureTheory.Integrable.piecewise (hA_meas r)
          (hXint a ha j).integrableOn (hYint a ha j).integrableOn
      have hsumCombined : (∑ r : Fin n,
          (1 / Real.sqrt (Nat.factorial a : ℝ)) *
            (∫ ω : Ω,
              (lpNorm 2 (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ a *
                  lpNorm p (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ γ +
                lpNorm 2 (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ a *
                  lpNorm p (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ γ) ∂μ)) =
          ∑ r : Fin n,
            ((1 / Real.sqrt (Nat.factorial a : ℝ)) *
                (∫ ω : Ω,
                  lpNorm 2 (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ a *
                    lpNorm p (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ γ ∂μ) +
              (1 / Real.sqrt (Nat.factorial a : ℝ)) *
                (∫ ω : Ω,
                  lpNorm 2 (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ a *
                    lpNorm p (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ γ ∂μ)) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [MeasureTheory.integral_add (hUint r) (hVint r), mul_add]
      calc (1 / (n : ℝ)) * ∑ r : Fin n,
            (1 / Real.sqrt (Nat.factorial a : ℝ)) *
              (∫ ω : Ω,
                (lpNorm 2 (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ a *
                    lpNorm p (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ γ +
                  lpNorm 2 (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ a *
                    lpNorm p (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ γ) ∂μ)
          = (1 / (n : ℝ)) *
              ((∑ r : Fin n,
                (1 / Real.sqrt (Nat.factorial a : ℝ)) *
                  (∫ ω : Ω,
                    lpNorm 2 (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ a *
                      lpNorm p (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ γ ∂μ)) +
                (∑ r : Fin n,
                (1 / Real.sqrt (Nat.factorial a : ℝ)) *
                  (∫ ω : Ω,
                    lpNorm 2 (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ a *
                      lpNorm p (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ γ ∂μ))) := by
            rw [hsumCombined, Finset.sum_add_distrib]
        _ = ((1 / (n : ℝ)) * ∑ r : Fin n,
                (1 / Real.sqrt (Nat.factorial a : ℝ)) *
                  (∫ ω : Ω,
                    lpNorm 2 (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ a *
                      lpNorm p (if ((π r i ω).symm j) < r then X i ω else Y i ω) ^ γ ∂μ)) +
              ((1 / (n : ℝ)) * ∑ r : Fin n,
                (1 / Real.sqrt (Nat.factorial a : ℝ)) *
                  (∫ ω : Ω,
                    lpNorm 2 (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ a *
                      lpNorm p (if ((π r i ω).symm j) < r then X j ω else Y j ω) ^ γ ∂μ)) := by
            rw [mul_add]
        _ = betaI X Y μ p a γ i / 2 + betaI X Y μ p a γ j / 2 := by
            rw [hAvgSelected i, hAvgSelected j]
        _ = (betaI X Y μ p a γ i + betaI X Y μ p a γ j) / 2 := by ring
  · intro r i
    have hbad : μ {ω : Ω | ¬ (π r i ω) r = i} = 0 := by
      have hset : {ω : Ω | ¬ (π r i ω) r = i} =
          ⋃ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => τ r ≠ i),
            {ω : Ω | π r i ω = τ} := by
        ext ω
        simp
      rw [hset]
      rw [measure_biUnion_finset]
      · apply Finset.sum_eq_zero
        intro τ hτ
        rw [hπ_unif]
        simp at hτ
        simp [hτ]
      · intro τ _ σ _ hne
        refine Set.disjoint_left.mpr ?_
        intro ω hωτ hωσ
        exact hne (hωτ.symm.trans hωσ)
      · intro τ _
        exact hπ_meas r i τ
    have h1 : ∀ᵐ ω ∂μ, (π r i ω) r = i := by
      rw [ae_iff]
      exact hbad
    have h2 : ∀ᵐ ω ∂μ,
        (if ((π r i ω).symm i) < r then X i ω else Y i ω) = Y i ω := by
      refine h1.mono ?_
      intro ω hω
      have hsymm : (π r i ω).symm i = r := by
        exact (Equiv.symm_apply_eq (π r i ω) (x := i) (y := r)).2 hω.symm
      simp [hsymm]
    exact h1.and h2
  /- @proof-region region.target-node.session.7a5e6d7c67488c8d end -/

end Statlib.Imported

