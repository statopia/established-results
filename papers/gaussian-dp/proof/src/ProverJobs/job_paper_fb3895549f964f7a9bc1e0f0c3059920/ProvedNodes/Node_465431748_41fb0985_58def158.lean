import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_1077057913_152a1f03_d075377b
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_3940127164_9247f4e7_74da43e3
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_542001613_45662528_fb5d76b4

namespace PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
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
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

set_option autoImplicit false in
theorem tradeoff_characterization_41fb0985 : ∀ {Ω : Type*} {Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P Q : Measure Ω) (R S : Measure Ω')
    (hP : IsProbabilityMeasure P) (hQ : IsProbabilityMeasure Q)
    (hR : IsProbabilityMeasure R) (hS : IsProbabilityMeasure S)
    (Q_s : Measure Ω) (L : Ω → ℝ≥0∞)
    (S_s : Measure Ω') (L' : Ω' → ℝ≥0∞)
    (hL_meas : Measurable L) (hL'_meas : Measurable L')
    (hQ_decomp : Q = Q_s + P.withDensity L)
    (hS_decomp : S = S_s + R.withDensity L')
    (hQ_sing : MeasureTheory.Measure.MutuallySingular Q_s P)
    (hS_sing : MeasureTheory.Measure.MutuallySingular S_s R)
    (hL_fin : P {x : Ω | L x = ⊤} = 0)
    (hL'_fin : R {y : Ω' | L' y = ⊤} = 0),
    (∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
        tradeOff P Q α = tradeOff R S α) ↔
      (Q_s Set.univ = S_s Set.univ ∧
        Measure.map L P = Measure.map L' R) := by
  /- @proof-region region.target-node.session.5fb1923c7c84c1b8 begin -/
  intro Ω Ω' _ _ P Q R S hP hQ hR hS Q_s L S_s L' hL_meas hL'_meas
    hQ_decomp hS_decomp hQ_sing hS_sing hL_fin hL'_fin
  have hLP_le_one : (P.withDensity L) Set.univ ≤ 1 := by
    have hle : (P.withDensity L) Set.univ ≤ Q Set.univ := by
      rw [hQ_decomp, Measure.add_apply]
      simpa using add_le_add_right (zero_le (Q_s Set.univ)) ((P.withDensity L) Set.univ)
    simpa using hle
  have hL_int : ∫⁻ x, L x ∂P < ⊤ := by
    have hlt : (P.withDensity L) Set.univ < ⊤ :=
      lt_of_le_of_lt hLP_le_one ENNReal.one_lt_top
    rw [MeasureTheory.withDensity_apply L MeasurableSet.univ] at hlt
    simpa using hlt
  have hRP_le_one : (R.withDensity L') Set.univ ≤ 1 := by
    have hle : (R.withDensity L') Set.univ ≤ S Set.univ := by
      rw [hS_decomp, Measure.add_apply]
      simpa using add_le_add_right (zero_le (S_s Set.univ)) ((R.withDensity L') Set.univ)
    simpa using hle
  have hL'_int : MeasureTheory.lintegral R (fun y : Ω' => L' y) < ⊤ := by
    have hlt : (R.withDensity L') Set.univ < ⊤ :=
      lt_of_le_of_lt hRP_le_one ENNReal.one_lt_top
    rw [MeasureTheory.withDensity_apply L' MeasurableSet.univ] at hlt
    simpa using hlt
  obtain ⟨hQs_le, hredQ, hQs0, _⟩ :=
    tradeoff_singular_reduction_9247f4e7 P Q Q_s hP hQ L hL_meas hL_fin hQ_sing hQ_decomp
  obtain ⟨hSs_le, hredR, hSs0, _⟩ :=
    tradeoff_singular_reduction_9247f4e7 R S S_s hR hS L' hL'_meas hL'_fin hS_sing hS_decomp
  obtain ⟨_, hdualBoundP, hdualP⟩ :=
    tradeoff_threshold_duality_45662528 P L hL_meas hL_fin hL_int
  obtain ⟨_, hdualBoundR, hdualR⟩ :=
    tradeoff_threshold_duality_45662528 R L' hL'_meas hL'_fin hL'_int
  let HP : ℝ → ℝ := fun α =>
    sSup {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧ (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
      (∫ ω, φ ω ∂P) ≤ α ∧ y = ∫ ω, φ ω ∂(P.withDensity L)}
  let HR : ℝ → ℝ := fun α =>
    sSup {y : ℝ | ∃ φ : Ω' → ℝ, Measurable φ ∧ (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
      (∫ ω, φ ω ∂ R) ≤ α ∧ y = ∫ ω, φ ω ∂ (R.withDensity L')}
  let FP : ℝ → ℝ := fun t =>
    (∫⁻ x : Ω, max (L x - ENNReal.ofReal t) (0 : ℝ≥0∞) ∂P).toReal
  let FR : ℝ → ℝ := fun t =>
    (∫⁻ y : Ω', max (L' y - ENNReal.ofReal t) (0 : ℝ≥0∞) ∂ R).toReal
  have hredQ' : ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
      tradeOff P Q α = 1 - (Q_s Set.univ).toReal - HP α := by
    intro α hα
    simpa [HP] using (hredQ α hα).2.2
  have hredR' : ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
      tradeOff R S α = 1 - (S_s Set.univ).toReal - HR α := by
    intro α hα
    simpa [HR] using (hredR α hα).2.2
  have hdualP' : ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → ∀ t : ℝ, 0 ≤ t →
      HP α = sInf {y : ℝ | ∃ s : ℝ, 0 ≤ s ∧ y = FP s + s * α} ∧
      FP t = sSup {y : ℝ | ∃ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ y = HP a - t * a} := by
    intro α hα t ht
    simpa [HP, FP] using hdualP α hα t ht
  have hdualR' : ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → ∀ t : ℝ, 0 ≤ t →
      HR α = sInf {y : ℝ | ∃ s : ℝ, 0 ≤ s ∧ y = FR s + s * α} ∧
      FR t = sSup {y : ℝ | ∃ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ y = HR a - t * a} := by
    intro α hα t ht
    simpa [HR, FR] using hdualR α hα t ht
  constructor
  · intro h
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have h0eq : tradeOff P Q 0 = tradeOff R S 0 := h 0 h0
    have hsmass : Q_s Set.univ = S_s Set.univ := by
      have hreal : (Q_s Set.univ).toReal = (S_s Set.univ).toReal := by
        linarith
      exact (ENNReal.toReal_eq_toReal_iff' (ne_of_lt (lt_of_le_of_lt hQs_le ENNReal.one_lt_top))
        (ne_of_lt (lt_of_le_of_lt hSs_le ENNReal.one_lt_top))).mp hreal
    constructor
    · exact hsmass
    · have hHP_eq : ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → HP α = HR α := by
        intro α hα
        have hq := hredQ' α hα
        have hr := hredR' α hα
        have hh := h α hα
        have hsreal : (Q_s Set.univ).toReal = (S_s Set.univ).toReal := by rw [hsmass]
        linarith
      have hFP_eq : ∀ t : ℝ, 0 ≤ t → FP t = FR t := by
        intro t ht
        have hset : {y : ℝ | ∃ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ y = HP a - t * a}
            = {y : ℝ | ∃ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ y = HR a - t * a} := by
          ext y
          constructor
          · rintro ⟨a, ha, rfl⟩
            exact ⟨a, ha, by rw [hHP_eq a ha]⟩
          · rintro ⟨a, ha, rfl⟩
            exact ⟨a, ha, by rw [hHP_eq a ha]⟩
        have hp := (hdualP' 0 h0 t ht).2
        have hr := (hdualR' 0 h0 t ht).2
        rw [hp, hr, hset]
      have hInt_eq : ∀ t : ℝ, 0 ≤ t →
          (∫⁻ x : Ω, max (L x - ENNReal.ofReal t) (0 : ℝ≥0∞) ∂P) =
          (∫⁻ y : Ω', max (L' y - ENNReal.ofReal t) (0 : ℝ≥0∞) ∂ R) := by
        intro t ht
        have hreal : FP t = FR t := hFP_eq t ht
        have hfp_fin := hdualBoundP t ht
        have hfr_fin := hdualBoundR t ht
        have hreal' : (∫⁻ x : Ω, max (L x - ENNReal.ofReal t) (0 : ℝ≥0∞) ∂P).toReal
            = (∫⁻ y : Ω', max (L' y - ENNReal.ofReal t) (0 : ℝ≥0∞) ∂ R).toReal := by
          simpa [FP, FR] using hreal
        exact (ENNReal.toReal_eq_toReal_iff' (ne_of_lt hfp_fin) (ne_of_lt hfr_fin)).mp hreal'
      exact (threshold_integral_determines_pushforward_law_152a1f03 P R L L'
        hL_meas hL'_meas hL_fin hL'_fin hL_int hL'_int).mp hInt_eq
  · rintro ⟨hs, hmap⟩
    have hInt_eq : ∀ t : ℝ, 0 ≤ t →
        (∫⁻ x : Ω, max (L x - ENNReal.ofReal t) (0 : ℝ≥0∞) ∂P) =
        (∫⁻ y : Ω', max (L' y - ENNReal.ofReal t) (0 : ℝ≥0∞) ∂ R) :=
      (threshold_integral_determines_pushforward_law_152a1f03 P R L L'
        hL_meas hL'_meas hL_fin hL'_fin hL_int hL'_int).mpr hmap
    have hFP_eq : ∀ t : ℝ, 0 ≤ t → FP t = FR t := by
      intro t ht
      have h := congrArg ENNReal.toReal (hInt_eq t ht)
      simpa [FP, FR] using h
    have hHP_eq : ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → HP α = HR α := by
      intro α hα
      have hset : {y : ℝ | ∃ s : ℝ, 0 ≤ s ∧ y = FP s + s * α}
          = {y : ℝ | ∃ s : ℝ, 0 ≤ s ∧ y = FR s + s * α} := by
        ext y
        constructor
        · rintro ⟨s, hs0, rfl⟩
          exact ⟨s, hs0, by rw [hFP_eq s hs0]⟩
        · rintro ⟨s, hs0, rfl⟩
          exact ⟨s, hs0, by rw [hFP_eq s hs0]⟩
      have hp := (hdualP' α hα 0 (le_refl (0 : ℝ))).1
      have hr := (hdualR' α hα 0 (le_refl (0 : ℝ))).1
      rw [hp, hr, hset]
    intro α hα
    have hq := hredQ' α hα
    have hr := hredR' α hα
    have hmassreal : (Q_s Set.univ).toReal = (S_s Set.univ).toReal := by rw [hs]
    have hh := hHP_eq α hα
    linarith
  /- @proof-region region.target-node.session.5fb1923c7c84c1b8 end -/

end Statlib.Imported

