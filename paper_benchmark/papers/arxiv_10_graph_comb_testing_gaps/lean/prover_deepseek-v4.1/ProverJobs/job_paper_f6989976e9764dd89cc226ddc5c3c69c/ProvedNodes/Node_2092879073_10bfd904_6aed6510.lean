import Lean
import ProverJobs.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Vocabulary
import ProverJobs.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Base

namespace PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem finite_sum_conditional_gaussian_law_10bfd904 : ∀ (m : ℕ) (μ : ℝ) (s F : Finset (Edge m)) (hF : F.Nonempty),
    Measure.map (fun y : Edge m → ℝ => ∑ e ∈ F, y e) (conditionalMeasure m μ s) =
      gaussianReal (μ * ((F ∩ s).card : ℝ)) ((F.card : ℕ) : NNReal) := by
  /- @proof-region region.target-node.session.ad07744ad5b71226 begin -/
  classical
  intro m μ s F
  induction F using Finset.induction_on with
  | empty =>
      intro hF
      exact (hF.ne_empty rfl).elim
  | insert e F he ih =>
      intro hF
      have h_eval_raw :
          Measure.map (fun y : Edge m → ℝ => y e) (conditionalMeasure m μ s) =
            (if e ∈ s then gaussianReal μ (1 : NNReal) else gaussianReal 0 (1 : NNReal)) := by
        simpa [conditionalMeasure] using
          (MeasureTheory.measurePreserving_eval
            (fun d : Edge m =>
              if d ∈ s then gaussianReal μ (1 : NNReal) else gaussianReal 0 (1 : NNReal))
            e).map_eq
      have h_eval :
          Measure.map (fun y : Edge m → ℝ => y e) (conditionalMeasure m μ s) =
            gaussianReal (if e ∈ s then μ else 0) (1 : NNReal) := by
        rw [h_eval_raw]
        split_ifs <;> rfl
      by_cases hFne : F.Nonempty
      · have hsum_fun :
            (fun y : Edge m → ℝ => ∑ d ∈ F, y d) ⟂ᵢ[conditionalMeasure m μ s]
              (fun y : Edge m → ℝ => y e) := by
          have hind_coord :
              iIndepFun (fun d (y : Edge m → ℝ) => y d) (conditionalMeasure m μ s) := by
            rw [conditionalMeasure]
            exact ProbabilityTheory.iIndepFun_pi
              (μ := fun d : Edge m =>
                if d ∈ s then gaussianReal μ (1 : NNReal) else gaussianReal 0 (1 : NNReal))
              (X := fun (_ : Edge m) => id)
              (by intro d; exact aemeasurable_id)
          have hraw :=
            hind_coord.indepFun_finset_sum_of_notMem
              (fun d => measurable_pi_apply d) he
          have hsum_eq :
              (∑ d ∈ F, (fun y : Edge m → ℝ => y d)) =
                (fun y : Edge m → ℝ => ∑ d ∈ F, y d) := by
            funext y
            rw [Finset.sum_apply]
          rw [hsum_eq] at hraw
          exact hraw
        have hFmap := ih hFne
        have hfun :
            (fun y : Edge m → ℝ => ∑ d ∈ insert e F, y d) =
              (fun y : Edge m → ℝ => ∑ d ∈ F, y d) + (fun y : Edge m → ℝ => y e) := by
          funext y
          simp only [Pi.add_apply, Finset.sum_insert he]
          exact add_comm _ _
        have hmean :
            μ * ((F ∩ s).card : ℝ) + (if e ∈ s then μ else 0) =
              μ * (((insert e F) ∩ s).card : ℝ) := by
          by_cases hes : e ∈ s
          · have hinter : insert e F ∩ s = insert e (F ∩ s) := by
              ext x
              simp [hes]
            rw [hinter, Finset.card_insert_of_notMem]
            · rw [if_pos hes]
              push_cast
              ring
            · intro hmem
              exact he (Finset.mem_inter.mp hmem).1
          · have hinter : insert e F ∩ s = F ∩ s := by
              ext x
              simp [hes]
            rw [hinter, if_neg hes]
            ring
        have hvar :
            ((F.card : ℕ) : NNReal) + 1 = (((insert e F).card : ℕ) : NNReal) := by
          rw [Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
        calc
          Measure.map (fun y : Edge m → ℝ => ∑ d ∈ insert e F, y d)
              (conditionalMeasure m μ s)
              = Measure.map
                  ((fun y : Edge m → ℝ => ∑ d ∈ F, y d) + (fun y : Edge m → ℝ => y e))
                  (conditionalMeasure m μ s) := by rw [hfun]
          _ = gaussianReal
                (μ * ((F ∩ s).card : ℝ) + (if e ∈ s then μ else 0))
                (((F.card : ℕ) : NNReal) + 1) :=
              gaussianReal_add_gaussianReal_of_indepFun hsum_fun hFmap h_eval
          _ = gaussianReal (μ * (((insert e F) ∩ s).card : ℝ))
                (((insert e F).card : ℕ) : NNReal) := by
              rw [hmean, hvar]
      · have hF_eq : F = ∅ := by
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hx
          exact hFne ⟨x, hx⟩
        subst F
        have hsum_fun :
            (fun y : Edge m → ℝ => ∑ d ∈ insert e ∅, y d) = fun y => y e := by
          funext y
          simp
        rw [hsum_fun, h_eval]
        by_cases hes : e ∈ s <;> simp [hes]
  /- @proof-region region.target-node.session.ad07744ad5b71226 end -/

end Statlib.Imported

