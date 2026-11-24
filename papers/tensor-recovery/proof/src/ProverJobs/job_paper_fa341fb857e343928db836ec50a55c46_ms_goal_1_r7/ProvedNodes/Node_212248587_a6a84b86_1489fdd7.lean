import Statlib.StatFoundation.Vocabulary.OrliczNorm
import Lean
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Vocabulary
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Base

namespace PaperProofTasks.job_paper_fa341fb857e343928db836ec50a55c46

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fa341fb857e343928db836ec50a55c46.Statlib.Imported
open MeasureTheory ProbabilityTheory

universe u_3 u_4
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem statopia_math_node_212248587_a6a84b86 : ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (D : HetDesign d) (F : SourceTensorFrame k E)
    (X : HetIdx D → Ω → E) (y : HetIdx D → Ω → ℝ) (KF : ℝ)
    (hU : ∀ j ∈ Jidx D, AEStronglyMeasurable (fun ω => ‖centeredScore D X y P j ω‖) P),
    0 ≤ KF →
      (∀ j ∈ Jidx D,
          psiOne (fun ω => ‖centeredScore D X y P j ω‖) P ≤ ENNReal.ofReal KF) →
        0 < sigmaF D F.toTensorFrame X y P → 0 < KF := by
  /- @proof-region region.target-node.session.900b92c8479fc365 begin -/
  intro k d E _ _ _ _ _ Ω _ P _ D F X y KF hU hKF hψ hσ
  have hpsi : ∀ (g : Ω → ℝ), psiOne g P = Statlib.StatFoundation.Vocabulary.orliczNorm 1 g P :=
    fun g => rfl
  have hpsiOne : ∀ x : ℝ, Statlib.StatFoundation.Vocabulary.psiOrlicz 1 x = Real.exp x - 1 := by
    intro x
    unfold Statlib.StatFoundation.Vocabulary.psiOrlicz
    rw [Real.rpow_one]
  have key : ∀ (f : Ω → ℝ), (∀ ω, 0 ≤ f ω) → AEStronglyMeasurable f P →
      Statlib.StatFoundation.Vocabulary.orliczNorm 1 f P ≤ 0 → f =ᵐ[P] 0 := by
    intro f hfnn hfm hf0
    have hS : Statlib.StatFoundation.Vocabulary.orliczNorm 1 f P
        = sInf {t : ENNReal | 0 < t ∧
            ∫⁻ (ω : Ω), ENNReal.ofReal
              (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|f ω| / t.toReal)) ∂P ≤ 1} :=
      rfl
    set S : Set ENNReal := {t : ENNReal | 0 < t ∧
        ∫⁻ (ω : Ω), ENNReal.ofReal
          (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|f ω| / t.toReal)) ∂P ≤ 1} with hSdef
    by_contra hne
    have hfmae : AEMeasurable f P := hfm.aemeasurable
    have hme : AEMeasurable (fun ω => ENNReal.ofReal (f ω)) P :=
      ENNReal.measurable_ofReal.comp_aemeasurable hfmae
    have hIpos : 0 < ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
      refine lt_of_le_of_ne (zero_le _) ?_
      intro hz
      have hae : (fun ω => ENNReal.ofReal (f ω)) =ᵐ[P] (0 : Ω → ENNReal) :=
        (MeasureTheory.lintegral_eq_zero_iff' hme).mp hz.symm
      refine hne ?_
      filter_upwards [hae] with ω hω
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp (by simpa using hω)) (hfnn ω)
    have hS0 : sInf S = 0 := by
      refine le_antisymm ?_ (zero_le _)
      rw [hSdef, ← hS]
      exact hf0
    have hle : (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) ≤ sInf S := by
      apply le_sInf
      intro t ht
      rw [hSdef] at ht
      simp only [Set.mem_setOf_eq] at ht
      obtain ⟨ht0, htF⟩ := ht
      by_cases httop : t = ⊤
      · rw [httop]
        exact le_top
      · have htpos : 0 < t.toReal := ENNReal.toReal_pos ht0.ne' httop
        have hpt : ∀ ω : Ω, ENNReal.ofReal (f ω) ≤
            t * ENNReal.ofReal
              (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|f ω| / t.toReal)) := by
          intro ω
          have habs : |f ω| = f ω := abs_of_nonneg (hfnn ω)
          rw [habs, hpsiOne]
          have hexp : f ω / t.toReal ≤ Real.exp (f ω / t.toReal) - 1 := by
            have h1 := Real.add_one_le_exp (f ω / t.toReal)
            linarith
          have hmuleq : t.toReal * (f ω / t.toReal) = f ω := by
            field_simp
          calc ENNReal.ofReal (f ω)
              = ENNReal.ofReal (t.toReal * (f ω / t.toReal)) := by rw [hmuleq]
            _ ≤ ENNReal.ofReal (t.toReal * (Real.exp (f ω / t.toReal) - 1)) := by
                apply ENNReal.ofReal_le_ofReal
                exact mul_le_mul_of_nonneg_left hexp htpos.le
            _ = t * ENNReal.ofReal (Real.exp (f ω / t.toReal) - 1) := by
                rw [ENNReal.ofReal_mul htpos.le, ENNReal.ofReal_toReal httop]
        have hmono : (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) ≤
            ∫⁻ ω, t * ENNReal.ofReal
              (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|f ω| / t.toReal)) ∂P :=
          MeasureTheory.lintegral_mono hpt
        have hmul : (∫⁻ ω, t * ENNReal.ofReal
              (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|f ω| / t.toReal)) ∂P)
            = t * ∫⁻ ω, ENNReal.ofReal
              (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|f ω| / t.toReal)) ∂P :=
          MeasureTheory.lintegral_const_mul' t _ httop
        calc (∫⁻ ω, ENNReal.ofReal (f ω) ∂P)
            ≤ t * ∫⁻ ω, ENNReal.ofReal
              (Statlib.StatFoundation.Vocabulary.psiOrlicz 1 (|f ω| / t.toReal)) ∂P := by
              rw [← hmul]
              exact hmono
          _ ≤ t * 1 := mul_le_mul_left' htF t
          _ = t := mul_one t
    rw [hS0] at hle
    exact absurd hle (not_le.mpr hIpos)
  by_contra hpos
  push_neg at hpos
  have hKF0 : KF = 0 := le_antisymm hpos hKF
  have hzero : ∀ j ∈ Jidx D, (fun ω => ‖centeredScore D X y P j ω‖) =ᵐ[P] 0 := by
    intro j hj
    refine key (fun ω => ‖centeredScore D X y P j ω‖) (fun ω => norm_nonneg _) (hU j hj) ?_
    rw [← hpsi (fun ω => ‖centeredScore D X y P j ω‖)]
    simpa [hKF0] using hψ j hj
  have hIntZero : ∀ j ∈ Jidx D, ∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P = 0 := by
    intro j hj
    have h2 : (fun ω => ‖centeredScore D X y P j ω‖ ^ 2) =ᵐ[P] (0 : Ω → ℝ) := by
      filter_upwards [hzero j hj] with ω hω
      simp [hω]
    calc ∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P
        = ∫ ω, (0 : Ω → ℝ) ω ∂P := MeasureTheory.integral_congr_ae h2
      _ = 0 := by simp
  have hσ0 : sigmaF D F.toTensorFrame X y P = 0 := by
    have hsig : sigmaF D F.toTensorFrame X y P
        = Real.sqrt (⨆ j ∈ Jidx D, ∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P) := rfl
    rw [hsig]
    have hsup : (⨆ j ∈ Jidx D, ∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P) ≤ 0 := by
      have hterm : ∀ j : HetIdx D, (⨆ (_ : j ∈ Jidx D),
          ∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P) ≤ 0 := by
        intro j
        by_cases hj : j ∈ Jidx D
        · haveI : Nonempty (j ∈ Jidx D) := ⟨hj⟩
          exact ciSup_le (fun _ => le_of_eq (hIntZero j hj))
        · haveI : IsEmpty (j ∈ Jidx D) := ⟨fun h => hj h⟩
          first
            | simp
            | exact le_of_eq (by simp)
      by_cases hJ : (Jidx D).Nonempty
      · obtain ⟨j₀, _⟩ := hJ
        haveI : Nonempty (HetIdx D) := ⟨j₀⟩
        exact ciSup_le hterm
      · have h0 : Jidx D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
        rw [h0]
        first
          | simp
          | exact le_of_eq (by simp)
    exact Real.sqrt_eq_zero_of_nonpos hsup
  rw [hσ0] at hσ
  exact absurd hσ (lt_irrefl 0)
  /- @proof-region region.target-node.session.900b92c8479fc365 end -/

end Statlib.Imported

