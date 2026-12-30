import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base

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
theorem tradeoff_singular_reduction_9247f4e7 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (P Q Q_s : Measure Ω)
    (hP : IsProbabilityMeasure P)
    (hQ : IsProbabilityMeasure Q)
    (L : Ω → ℝ≥0∞) (hL : Measurable L)
    (hL_top : P {ω | L ω = ⊤} = 0)
    (hQs_sing : MeasureTheory.Measure.MutuallySingular Q_s P)
    (hdecomp : Q = Q_s + P.withDensity L),
    let S : ℝ → Set ℝ := fun α =>
      {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧
        (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
        (∫ ω, φ ω ∂P) ≤ α ∧
        y = ∫ ω, φ ω ∂(P.withDensity L)};
    (Q_s Set.univ ≤ 1) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      (S α).Nonempty ∧ BddAbove (S α) ∧
      tradeOff P Q α = 1 - (Q_s Set.univ).toReal - sSup (S α)) ∧
    tradeOff P Q 0 = 1 - (Q_s Set.univ).toReal ∧
    sSup (S 0) = 0 := by
  /- @proof-region region.target-node.session.a6b886bae25a93da begin -/
  intro Ω _ P Q Q_s hP hQ L hL hL_top hQs_sing hdecomp
  classical
  dsimp only
  have hsum : Q_s Set.univ + (P.withDensity L) Set.univ = 1 := by
    have h := congrArg (fun μ : Measure Ω => μ Set.univ) hdecomp
    simpa [Measure.add_apply] using h.symm
  have hQs_univ_le : Q_s Set.univ ≤ 1 := by
    rw [← hsum]
    exact le_add_of_nonneg_right (zero_le _)
  have hμ_univ_le : (P.withDensity L) Set.univ ≤ 1 := by
    rw [← hsum]
    exact le_add_of_nonneg_left (zero_le _)
  haveI hQsFin : IsFiniteMeasure Q_s :=
    ⟨lt_of_le_of_lt hQs_univ_le ENNReal.one_lt_top⟩
  haveI hμFin : IsFiniteMeasure (P.withDensity L) :=
    ⟨lt_of_le_of_lt hμ_univ_le ENNReal.one_lt_top⟩
  let A : Set Ω := hQs_sing.nullSetᶜ
  have hA : MeasurableSet A := hQs_sing.measurableSet_nullSet.compl
  have hPA : P A = 0 := hQs_sing.measure_compl_nullSet
  have hQsAc : Q_s Aᶜ = 0 := by
    simpa [A] using hQs_sing.measure_nullSet
  have hμA : (P.withDensity L) A = 0 :=
    (MeasureTheory.withDensity_absolutelyContinuous P L) hPA
  have integrable_bound : ∀ {ν : Measure Ω} [IsFiniteMeasure ν] {f : Ω → ℝ},
      Measurable f → (∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) → Integrable f ν := by
    intro ν _ f hf h01
    refine Integrable.of_bound hf.aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    calc
      ‖f x‖ = |f x| := Real.norm_eq_abs _
      _ = f x := abs_of_nonneg (h01 x).1
      _ ≤ 1 := (h01 x).2
  let S : ℝ → Set ℝ := fun α =>
    {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧
      (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
      (∫ ω, φ ω ∂P) ≤ α ∧
      y = ∫ ω, φ ω ∂(P.withDensity L)}
  haveI hPprob : IsProbabilityMeasure P := hP
  haveI hQprob : IsProbabilityMeasure Q := hQ
  have hPae_notA : ∀ᵐ ω ∂P, ω ∉ A := by
    rw [MeasureTheory.ae_iff]
    simpa using hPA
  have hμae_notA : ∀ᵐ ω ∂(P.withDensity L), ω ∉ A := by
    rw [MeasureTheory.ae_iff]
    simpa using hμA
  have hQsae_memA : ∀ᵐ ω ∂Q_s, ω ∈ A := by
    rw [MeasureTheory.ae_iff]
    simpa using hQsAc
  have key : ∀ (φ : Ω → ℝ), Measurable φ → (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) →
      ∃ ψ : Ω → ℝ, Measurable ψ ∧ (∀ ω, 0 ≤ ψ ω ∧ ψ ω ≤ 1) ∧
        (∫ ω, ψ ω ∂P = ∫ ω, φ ω ∂P) ∧
        (∫ ω, ψ ω ∂Q =
          (Q_s Set.univ).toReal + ∫ ω, φ ω ∂(P.withDensity L)) ∧
        (∫ ω, φ ω ∂Q ≤ ∫ ω, ψ ω ∂Q) := by
    intro φ hφm hφ01
    let ψ : Ω → ℝ := fun ω => if ω ∈ A then 1 else φ ω
    have hψm : Measurable ψ := by
      dsimp [ψ]
      exact Measurable.ite hA measurable_const hφm
    have hψ01 : ∀ ω, 0 ≤ ψ ω ∧ ψ ω ≤ 1 := by
      intro ω
      by_cases hω : ω ∈ A
      · simp [ψ, hω]
      · simpa [ψ, hω] using hφ01 ω
    have hPae_eq : ψ =ᵐ[P] φ := by
      filter_upwards [hPae_notA] with ω hω
      simp [ψ, hω]
    have hμae_eq : ψ =ᵐ[P.withDensity L] φ := by
      filter_upwards [hμae_notA] with ω hω
      simp [ψ, hω]
    have hQsae_eq : ψ =ᵐ[Q_s] (fun _ : Ω => (1 : ℝ)) := by
      filter_upwards [hQsae_memA] with ω hω
      simp [ψ, hω]
    have hPint : ∫ ω, ψ ω ∂P = ∫ ω, φ ω ∂P := integral_congr_ae hPae_eq
    have hμint : ∫ ω, ψ ω ∂(P.withDensity L) =
        ∫ ω, φ ω ∂(P.withDensity L) := integral_congr_ae hμae_eq
    have hQsint : ∫ ω, ψ ω ∂Q_s = (Q_s Set.univ).toReal := by
      calc
        ∫ ω, ψ ω ∂Q_s = ∫ ω, (1 : ℝ) ∂Q_s := integral_congr_ae hQsae_eq
        _ = (Q_s Set.univ).toReal := by simp [Measure.real]
    have hQint : ∫ ω, ψ ω ∂Q =
        (Q_s Set.univ).toReal + ∫ ω, φ ω ∂(P.withDensity L) := by
      calc
        ∫ ω, ψ ω ∂Q = ∫ ω, ψ ω ∂Q_s + ∫ ω, ψ ω ∂(P.withDensity L) := by
          rw [hdecomp]
          exact integral_add_measure
            (integrable_bound (ν := Q_s) hψm hψ01)
            (integrable_bound (ν := P.withDensity L) hψm hψ01)
        _ = (Q_s Set.univ).toReal + ∫ ω, φ ω ∂(P.withDensity L) := by
          rw [hQsint, hμint]
    have hφQ_le : ∫ ω, φ ω ∂Q ≤ ∫ ω, ψ ω ∂Q := by
      apply integral_mono
      · exact integrable_bound (ν := Q) hφm hφ01
      · exact integrable_bound (ν := Q) hψm hψ01
      · intro ω
        by_cases hω : ω ∈ A
        · simpa [ψ, hω] using (hφ01 ω).2
        · simp [ψ, hω]
    exact ⟨ψ, hψm, hψ01, hPint, hQint, hφQ_le⟩
  have hmain : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (S α).Nonempty ∧ BddAbove (S α) ∧
      tradeOff P Q α = 1 - (Q_s Set.univ).toReal - sSup (S α) := by
      intro α hα
      have hSne : (S α).Nonempty := by
        refine ⟨0, ?_⟩
        refine ⟨fun _ => 0, measurable_const, ?_, ?_, ?_⟩
        · intro ω
          simp
        · simpa using hα.1
        · simp
      have hSbdd : BddAbove (S α) := by
        refine ⟨1, ?_⟩
        rintro y ⟨φ, hφm, hφ01, hφα, rfl⟩
        have hIntφ : Integrable φ (P.withDensity L) :=
          integrable_bound hφm hφ01
        have hInt1 : Integrable (fun _ : Ω => (1 : ℝ)) (P.withDensity L) :=
          integrable_bound measurable_const (by intro ω; simp)
        have hmono : ∫ ω, φ ω ∂(P.withDensity L) ≤
            ∫ ω, (1 : ℝ) ∂(P.withDensity L) := by
          apply integral_mono hIntφ hInt1
          exact fun ω => (hφ01 ω).2
        have hreal_le : (P.withDensity L).real Set.univ ≤ 1 := by
          rw [Measure.real]
          have h := ENNReal.toReal_mono ENNReal.one_ne_top hμ_univ_le
          simpa using h
        calc
          ∫ ω, φ ω ∂(P.withDensity L)
              ≤ ∫ ω, (1 : ℝ) ∂(P.withDensity L) := hmono
          _ = (P.withDensity L).real Set.univ := by simp
          _ ≤ 1 := hreal_le
      refine ⟨hSne, hSbdd, ?_⟩
      let T : Set ℝ :=
        {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧
          (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
          (∫ ω, φ ω ∂P) ≤ α ∧
          y = 1 - ∫ ω, φ ω ∂Q}
      have hTdef : tradeOff P Q α = sInf T := rfl
      have hTne : T.Nonempty := by
        refine ⟨1 - ∫ ω, (fun _ : Ω => (0 : ℝ)) ω ∂Q, ?_⟩
        refine ⟨fun _ => 0, measurable_const, ?_, ?_, ?_⟩
        · intro ω
          simp
        · simpa using hα.1
        · simp
      have hTbdd : BddBelow T := by
        refine ⟨0, ?_⟩
        rintro y ⟨φ, hφm, hφ01, hφα, rfl⟩
        have hle : ∫ ω, φ ω ∂Q ≤ 1 := by
          calc
            ∫ ω, φ ω ∂Q ≤ ∫ ω, (1 : ℝ) ∂Q := by
              apply integral_mono
              · exact integrable_bound (ν := Q) hφm hφ01
              · exact integrable_bound (ν := Q) measurable_const
                  (by intro ω; simp)
              · exact fun ω => (hφ01 ω).2
            _ = 1 := by simp [Measure.real]
        linarith
      have hLower : 1 - (Q_s Set.univ).toReal - sSup (S α) ≤ sInf T := by
        apply le_csInf hTne
        intro y hy
        rcases hy with ⟨φ, hφm, hφ01, hφα, rfl⟩
        rcases key φ hφm hφ01 with
          ⟨ψ, _hψm, _hψ01, _hψP, hψQ, hφQ_le⟩
        have hzmem : ∫ ω, φ ω ∂(P.withDensity L) ∈ S α :=
          ⟨φ, hφm, hφ01, hφα, rfl⟩
        have hzle : ∫ ω, φ ω ∂(P.withDensity L) ≤ sSup (S α) :=
          le_csSup hSbdd hzmem
        have hineq : ∫ ω, φ ω ∂Q ≤
            (Q_s Set.univ).toReal + sSup (S α) := by
          calc
            ∫ ω, φ ω ∂Q ≤ ∫ ω, ψ ω ∂Q := hφQ_le
            _ = (Q_s Set.univ).toReal + ∫ ω, φ ω ∂(P.withDensity L) := hψQ
            _ ≤ (Q_s Set.univ).toReal + sSup (S α) := by linarith
        linarith
      have hUpper : sInf T ≤ 1 - (Q_s Set.univ).toReal - sSup (S α) := by
        by_contra hnot
        have hlt : 1 - (Q_s Set.univ).toReal - sSup (S α) < sInf T :=
          not_le.mp hnot
        have harg : sSup (S α) -
            (sInf T - (1 - (Q_s Set.univ).toReal - sSup (S α))) <
            sSup (S α) := by linarith
        obtain ⟨z, hzS, hzgt⟩ := exists_lt_of_lt_csSup hSne harg
        rcases hzS with ⟨φ, hφm, hφ01, hφα, hzeq⟩
        rcases key φ hφm hφ01 with
          ⟨ψ, hψm, hψ01, hψP, hψQ, _hφQ_le⟩
        have hψP_le : ∫ ω, ψ ω ∂P ≤ α := by
          rw [hψP]
          exact hφα
        have hyT : 1 - ∫ ω, ψ ω ∂Q ∈ T :=
          ⟨ψ, hψm, hψ01, hψP_le, rfl⟩
        have hψQ' : ∫ ω, ψ ω ∂Q =
            (Q_s Set.univ).toReal + z := by
          rw [hψQ, hzeq]
        have hylt : 1 - ∫ ω, ψ ω ∂Q < sInf T := by
          rw [hψQ']
          linarith
        have hcontra := csInf_le hTbdd hyT
        linarith
      rw [hTdef]
      exact le_antisymm hUpper hLower
  constructor
  · exact hQs_univ_le
  · constructor
    · exact hmain
    · have h0triple := hmain 0 (by norm_num)
      have hS0ne : (S 0).Nonempty := h0triple.1
      have hS0bdd : BddAbove (S 0) := h0triple.2.1
      have hS0zero : ∀ y ∈ S 0, y = 0 := by
        intro y hy
        rcases hy with ⟨φ, hφm, hφ01, hφP, rfl⟩
        have hIntφP : Integrable φ P :=
          integrable_bound (ν := P) hφm hφ01
        have hInt0P : Integrable (fun _ : Ω => (0 : ℝ)) P :=
          integrable_bound (ν := P) measurable_const (by intro ω; simp)
        have hInt_nonneg : 0 ≤ ∫ ω, φ ω ∂P := by
          have h := integral_mono hInt0P hIntφP
            (fun ω => (hφ01 ω).1)
          simpa using h
        have hPint_zero : ∫ ω, φ ω ∂P = 0 := by linarith
        have hφae : φ =ᵐ[P] (fun _ : Ω => (0 : ℝ)) :=
          (MeasureTheory.integral_eq_zero_iff_of_nonneg
            (fun ω => (hφ01 ω).1) hIntφP).mp hPint_zero
        have hφaeμ : φ =ᵐ[P.withDensity L] (fun _ : Ω => (0 : ℝ)) :=
          (MeasureTheory.withDensity_absolutelyContinuous P L).ae_eq hφae
        calc
          ∫ ω, φ ω ∂(P.withDensity L)
              = ∫ ω, (0 : ℝ) ∂(P.withDensity L) :=
                integral_congr_ae hφaeμ
          _ = 0 := by simp
      have hsup_le : sSup (S 0) ≤ 0 := by
        apply csSup_le hS0ne
        intro y hy
        have hy0 := hS0zero y hy
        rw [hy0]
      have hzero_mem : (0 : ℝ) ∈ S 0 := by
        refine ⟨fun _ => 0, measurable_const, ?_, ?_, ?_⟩
        · intro ω
          simp
        · simp
        · simp
      have hzero_le : 0 ≤ sSup (S 0) := le_csSup hS0bdd hzero_mem
      have hsup0 : sSup (S 0) = 0 := le_antisymm hsup_le hzero_le
      constructor
      · have htrade0 := h0triple.2.2
        rw [htrade0, hsup0]
        ring
      · exact hsup0

  /- @proof-region region.target-node.session.a6b886bae25a93da end -/

end Statlib.Imported

