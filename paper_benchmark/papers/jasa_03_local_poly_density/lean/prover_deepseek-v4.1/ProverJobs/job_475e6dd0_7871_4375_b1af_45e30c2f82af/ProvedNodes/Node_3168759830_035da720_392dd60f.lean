import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem scaled_support_eventually_interval_035da720 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (x : ℝ) (hx_support : x ∈ MeasureTheory.Measure.support ν)
    (h_support_convex : ∃ δ : ℝ, 0 < δ ∧
      Set.OrdConnected
        (MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ)))
    (hF_cont : Continuous (Statlib.StatFoundation.Convergence.populationCDF ν))
    (hf_pos : 0 < densityAt ν x)
    (h : ℕ → ℝ)
    (hh_pos : ∀ n : ℕ, 0 < h n)
    (hh_zero : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ))),
    ∃ n0 : ℕ, ∃ I : Set ℝ,
      (I = Set.Icc (-1 : ℝ) 1 ∨
        I = Set.Icc (-1 : ℝ) (0 : ℝ) ∨
        I = Set.Icc (0 : ℝ) (1 : ℝ)) ∧
      ∀ n : ℕ, n0 ≤ n → ∀ u : ℝ, u ∈ Set.Icc (-1 : ℝ) 1 →
        (x + h n * u ∈ MeasureTheory.Measure.support ν ↔ u ∈ I) := by
  /- @proof-region region.target-node.session.88bd2e14c636e9af begin -/
  intro ν _ x hx_support h_support_convex hF_cont hf_pos h hh_pos hh_zero
  rcases h_support_convex with ⟨δ, hδ_pos, hconv⟩
  have hx_local : ∀ ε : ℝ, 0 < ε → ∃ y : ℝ,
      y ∈ MeasureTheory.Measure.support ν ∧ y ≠ x ∧ |y - x| < ε := by
    by_contra hni
    push_neg at hni
    obtain ⟨ε, hεpos, hno⟩ := hni
    let F := Statlib.StatFoundation.Convergence.populationCDF ν
    have hEq : F =ᶠ[nhdsWithin x (MeasureTheory.Measure.support ν)] (fun _ => F x) := by
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds x hεpos] with y hyball hyS
      have hdist : |y - x| < ε := by
        simpa [Real.dist_eq] using hyball
      have hyx : y = x := by
        by_contra hyne
        exact (not_lt_of_ge (hno y hyS hyne)) hdist
      simp [hyx]
    have hzero : iteratedDerivWithin 1 F (MeasureTheory.Measure.support ν) x = 0 := by
      rw [hEq.iteratedDerivWithin_eq (by rfl)]
      simp [iteratedDerivWithin_one]
    rw [densityAt] at hf_pos
    exact (lt_irrefl (0 : ℝ)) (hzero ▸ hf_pos)
  have hside :
      (∃ a : ℝ, a ∈ MeasureTheory.Measure.support ν ∧
        x - δ < a ∧ a < x) ∨
      (∃ b : ℝ, b ∈ MeasureTheory.Measure.support ν ∧
        x < b ∧ b < x + δ) := by
    obtain ⟨y, hyS, hyne, hyδ⟩ := hx_local δ hδ_pos
    rcases lt_or_gt_of_ne hyne with hyx | hxy
    · left
      refine ⟨y, hyS, ?_, hyx⟩
      have := (abs_lt.mp hyδ).1
      linarith
    · right
      refine ⟨y, hyS, hxy, ?_⟩
      have := (abs_lt.mp hyδ).2
      linarith
  have hexists_small : ∀ ρ : ℝ, 0 < ρ → ∃ n0 : ℕ, ∀ n ≥ n0, h n < ρ := by
    intro ρ hρ
    have hev : ∀ᶠ n in Filter.atTop, h n < ρ := by
      filter_upwards [hh_zero.eventually (Metric.ball_mem_nhds (0 : ℝ) hρ)] with n hn
      have hdist : |h n| < ρ := by simpa [Real.dist_eq] using hn
      linarith [le_abs_self (h n)]
    exact Filter.eventually_atTop.mp hev
  by_cases hL : ∃ a : ℝ, a ∈ MeasureTheory.Measure.support ν ∧ x - δ < a ∧ a < x
  · by_cases hR : ∃ b : ℝ, b ∈ MeasureTheory.Measure.support ν ∧ x < b ∧ b < x + δ
    · rcases hL with ⟨a, haS, haδ, hax⟩
      rcases hR with ⟨b, hbS, hxb, hbδ⟩
      have haN : a ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ) := by
        refine ⟨haS, haδ, ?_⟩
        linarith
      have hbN : b ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ) := by
        refine ⟨hbS, ?_, hbδ⟩
        linarith
      have hIab : Set.Icc a b ⊆ MeasureTheory.Measure.support ν :=
        fun y hy => (hconv.out haN hbN hy).1
      let ρ := min (x - a) (b - x)
      have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
      obtain ⟨n0, hn0⟩ := hexists_small (min ρ δ) (lt_min hρ hδ_pos)
      refine ⟨n0, Set.Icc (-1 : ℝ) 1, Or.inl rfl, ?_⟩
      intro n hn u hu
      have hsmall : h n < min ρ δ := hn0 n hn
      have hsmallρ : h n < ρ := (lt_min_iff.mp hsmall).1
      have hlt_a : h n < x - a := (lt_min_iff.mp hsmallρ).1
      have hlt_b : h n < b - x := (lt_min_iff.mp hsmallρ).2
      have hlowmul : -(h n) ≤ h n * u := by
        have hm := mul_le_mul_of_nonneg_left hu.1 (le_of_lt (hh_pos n))
        nlinarith
      have huprmul : h n * u ≤ h n := by
        have hm := mul_le_mul_of_nonneg_left hu.2 (le_of_lt (hh_pos n))
        nlinarith
      have hmemS : x + h n * u ∈ MeasureTheory.Measure.support ν := by
        apply hIab
        exact ⟨by linarith, by linarith⟩
      exact ⟨fun _ => hu, fun _ => hmemS⟩
    · rcases hL with ⟨a, haS, haδ, hax⟩
      have haN : a ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ) := by
        refine ⟨haS, haδ, ?_⟩
        linarith
      have hxN : x ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ) := by
        refine ⟨hx_support, ?_, ?_⟩ <;> linarith
      have hIax : Set.Icc a x ⊆ MeasureTheory.Measure.support ν :=
        fun y hy => (hconv.out haN hxN hy).1
      let ρ := x - a
      have hρ : 0 < ρ := by dsimp [ρ]; linarith
      obtain ⟨n0, hn0⟩ := hexists_small (min ρ δ) (lt_min hρ hδ_pos)
      refine ⟨n0, Set.Icc (-1 : ℝ) 0, Or.inr (Or.inl rfl), ?_⟩
      intro n hn u hu
      have hsmall : h n < min ρ δ := hn0 n hn
      have hsmallρ : h n < ρ := (lt_min_iff.mp hsmall).1
      have hsmallδ : h n < δ := (lt_min_iff.mp hsmall).2
      constructor
      · intro hmemS
        refine ⟨hu.1, ?_⟩
        by_contra hnot
        have hupos : 0 < u := lt_of_not_ge hnot
        have hmulpos : 0 < h n * u := mul_pos (hh_pos n) hupos
        have hmul_le : h n * u ≤ h n := by
          have hm := mul_le_mul_of_nonneg_left hu.2 (le_of_lt (hh_pos n))
          nlinarith
        exact hR ⟨x + h n * u, hmemS, by linarith, by linarith⟩
      · intro huI
        have hule0 : h n * u ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hh_pos n)) huI.2
        have hlowmul : -(h n) ≤ h n * u := by
          have hm := mul_le_mul_of_nonneg_left hu.1 (le_of_lt (hh_pos n))
          nlinarith
        have hlt_a : h n < x - a := by simpa [ρ] using hsmallρ
        apply hIax
        exact ⟨by linarith, by linarith⟩
  · rcases hside.resolve_left hL with ⟨b, hbS, hxb, hbδ⟩
    have hxN : x ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ) := by
      refine ⟨hx_support, ?_, ?_⟩ <;> linarith
    have hbN : b ∈ MeasureTheory.Measure.support ν ∩ Set.Ioo (x - δ) (x + δ) := by
      refine ⟨hbS, ?_, hbδ⟩
      linarith
    have hIxb : Set.Icc x b ⊆ MeasureTheory.Measure.support ν :=
      fun y hy => (hconv.out hxN hbN hy).1
    let ρ := b - x
    have hρ : 0 < ρ := by dsimp [ρ]; linarith
    obtain ⟨n0, hn0⟩ := hexists_small (min ρ δ) (lt_min hρ hδ_pos)
    refine ⟨n0, Set.Icc (0 : ℝ) 1, Or.inr (Or.inr rfl), ?_⟩
    intro n hn u hu
    have hsmall : h n < min ρ δ := hn0 n hn
    have hsmallρ : h n < ρ := (lt_min_iff.mp hsmall).1
    have hsmallδ : h n < δ := (lt_min_iff.mp hsmall).2
    constructor
    · intro hmemS
      refine ⟨?_, hu.2⟩
      by_contra hnot
      have huneg : u < 0 := lt_of_not_ge hnot
      have hmulneg : h n * u < 0 := mul_neg_of_pos_of_neg (hh_pos n) huneg
      have hlowmul : -(h n) ≤ h n * u := by
        have hm := mul_le_mul_of_nonneg_left hu.1 (le_of_lt (hh_pos n))
        nlinarith
      exact hL ⟨x + h n * u, hmemS, by linarith, by linarith⟩
    · intro huI
      have hnonneg : 0 ≤ h n * u :=
        mul_nonneg (le_of_lt (hh_pos n)) huI.1
      have hmul_le : h n * u ≤ h n := by
        have hm := mul_le_mul_of_nonneg_left hu.2 (le_of_lt (hh_pos n))
        nlinarith
      have hlt_b : h n < b - x := by simpa [ρ] using hsmallρ
      apply hIxb
      exact ⟨by linarith, by linarith⟩
  /- @proof-region region.target-node.session.88bd2e14c636e9af end -/

end Statlib.Imported

