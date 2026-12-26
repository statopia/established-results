import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem product_measure_integral_difference_bound_638f5b34 : ∀ (d n : ℕ) (hn : 1 ≤ n)
    (P Q : Measure (Vec d))
    (hP : IsProbabilityMeasure P) (hQ : IsProbabilityMeasure Q)
    (eta : ℝ) (heta : 0 < eta)
    (h_one : ∀ g : Vec d → ℝ, Measurable g →
      (∀ x : Vec d, |g x| ≤ 1) →
      |∫ x : Vec d, g x ∂P - ∫ x : Vec d, g x ∂Q| < eta),
    ∀ f : (Fin n → Vec d) → ℝ, Measurable f →
      (∀ x : Fin n → Vec d, |f x| ≤ 1) →
      |∫ x : Fin n → Vec d, f x ∂(Measure.pi (fun _ : Fin n => P)) -
        ∫ x : Fin n → Vec d, f x ∂(Measure.pi (fun _ : Fin n => Q))|
        < (n : ℝ) * eta := by
  /- @proof-region region.target-node.session.4d289d6f0bddd92a begin -/
  intro d n hn P Q hP hQ eta heta h_one f hf hf_bound
  haveI : IsProbabilityMeasure P := hP
  haveI : IsProbabilityMeasure Q := hQ
  have key : ∀ m : ℕ,
      (∀ f : (Fin m → Vec d) → ℝ, Measurable f →
        (∀ x : Fin m → Vec d, |f x| ≤ 1) →
        |∫ x : Fin m → Vec d, f x ∂(Measure.pi (fun _ : Fin m => P)) -
          ∫ x : Fin m → Vec d, f x ∂(Measure.pi (fun _ : Fin m => Q))|
          ≤ (m : ℝ) * eta) ∧
      (1 ≤ m → ∀ f : (Fin m → Vec d) → ℝ, Measurable f →
        (∀ x : Fin m → Vec d, |f x| ≤ 1) →
        |∫ x : Fin m → Vec d, f x ∂(Measure.pi (fun _ : Fin m => P)) -
          ∫ x : Fin m → Vec d, f x ∂(Measure.pi (fun _ : Fin m => Q))|
          < (m : ℝ) * eta) := by
    intro m
    induction m with
    | zero =>
        constructor
        · intro f hf hf_bound
          have hμ : Measure.pi (fun _ : Fin 0 => P) =
              Measure.pi (fun _ : Fin 0 => Q) := by
            congr 1
            funext i
            exact Fin.elim0 i
          rw [hμ]
          simp
        · intro hm
          omega
    | succ n ih =>
        have strict : ∀ f : (Fin (n + 1) → Vec d) → ℝ, Measurable f →
            (∀ x : Fin (n + 1) → Vec d, |f x| ≤ 1) →
            |∫ x : Fin (n + 1) → Vec d, f x
                ∂(Measure.pi (fun _ : Fin (n + 1) => P)) -
              ∫ x : Fin (n + 1) → Vec d, f x
                ∂(Measure.pi (fun _ : Fin (n + 1) => Q))|
              < ((n + 1 : ℕ) : ℝ) * eta := by
          intro f hf hf_bound
          let e : ((Fin (n + 1) → Vec d) ≃ᵐ
              Vec d × (Fin n → Vec d)) :=
            MeasurableEquiv.piFinSuccAbove
              (fun _ : Fin (n + 1) => Vec d) (0 : Fin (n + 1))
          let F : Vec d × (Fin n → Vec d) → ℝ := fun z => f (e.symm z)
          have hF : Measurable F := hf.comp e.symm.measurable
          have hF_bound : ∀ z : Vec d × (Fin n → Vec d), |F z| ≤ 1 :=
            fun z => hf_bound (e.symm z)
          have hF_intP : Integrable F
              (P.prod (Measure.pi (fun _ : Fin n => P))) :=
            Integrable.of_bound hF.aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun z => by
                simpa using hF_bound z)
          have hF_intQ : Integrable F
              (Q.prod (Measure.pi (fun _ : Fin n => Q))) :=
            Integrable.of_bound hF.aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun z => by
                simpa using hF_bound z)
          have hpP : MeasurePreserving e
              (Measure.pi (fun _ : Fin (n + 1) => P))
              (P.prod (Measure.pi (fun _ : Fin n => P))) := by
            dsimp [e]
            simpa using measurePreserving_piFinSuccAbove
              (fun _ : Fin (n + 1) => P) (0 : Fin (n + 1))
          have hpQ : MeasurePreserving e
              (Measure.pi (fun _ : Fin (n + 1) => Q))
              (Q.prod (Measure.pi (fun _ : Fin n => Q))) := by
            dsimp [e]
            simpa using measurePreserving_piFinSuccAbove
              (fun _ : Fin (n + 1) => Q) (0 : Fin (n + 1))
          have hIP :
              ∫ x : Fin (n + 1) → Vec d, f x
                  ∂(Measure.pi (fun _ : Fin (n + 1) => P)) =
                ∫ z : Vec d × (Fin n → Vec d), F z
                  ∂(P.prod (Measure.pi (fun _ : Fin n => P))) := by
            simpa [F] using
              (MeasurePreserving.integral_comp hpP e.measurableEmbedding F)
          have hIQ :
              ∫ x : Fin (n + 1) → Vec d, f x
                  ∂(Measure.pi (fun _ : Fin (n + 1) => Q)) =
                ∫ z : Vec d × (Fin n → Vec d), F z
                  ∂(Q.prod (Measure.pi (fun _ : Fin n => Q))) := by
            simpa [F] using
              (MeasurePreserving.integral_comp hpQ e.measurableEmbedding F)
          let gP : Vec d → ℝ := fun z =>
            ∫ y : Fin n → Vec d, F (z, y)
              ∂(Measure.pi (fun _ : Fin n => P))
          let gQ : Vec d → ℝ := fun z =>
            ∫ y : Fin n → Vec d, F (z, y)
              ∂(Measure.pi (fun _ : Fin n => Q))
          have hgP_meas : Measurable gP := by
            dsimp [gP]
            exact (hF.stronglyMeasurable.integral_prod_right).measurable
          have hgQ_meas : Measurable gQ := by
            dsimp [gQ]
            exact (hF.stronglyMeasurable.integral_prod_right).measurable
          have hgP_bound : ∀ z : Vec d, |gP z| ≤ 1 := by
            intro z
            have hb := norm_integral_le_of_norm_le_const
              (μ := Measure.pi (fun _ : Fin n => P))
              (f := fun y : Fin n → Vec d => F (z, y)) (C := 1)
              (Filter.Eventually.of_forall fun y => by
                simpa using hF_bound (z, y))
            have hprob : (Measure.pi (fun _ : Fin n => P)).real Set.univ = 1 := by
              simp [MeasureTheory.measureReal_def]
            simpa [hprob] using hb
          have hgQ_bound : ∀ z : Vec d, |gQ z| ≤ 1 := by
            intro z
            have hb := norm_integral_le_of_norm_le_const
              (μ := Measure.pi (fun _ : Fin n => Q))
              (f := fun y : Fin n → Vec d => F (z, y)) (C := 1)
              (Filter.Eventually.of_forall fun y => by
                simpa using hF_bound (z, y))
            have hprob : (Measure.pi (fun _ : Fin n => Q)).real Set.univ = 1 := by
              simp [MeasureTheory.measureReal_def]
            simpa [hprob] using hb
          have hg_diff : ∀ z : Vec d, |gP z - gQ z| ≤ (n : ℝ) * eta := by
            intro z
            have hpair : Measurable (fun y : Fin n → Vec d => (z, y)) :=
              measurable_const.prodMk measurable_id
            have hfz_meas : Measurable (fun y : Fin n → Vec d => F (z, y)) :=
              hF.comp hpair
            have hfz_bound : ∀ y : Fin n → Vec d, |F (z, y)| ≤ 1 :=
              fun y => hF_bound (z, y)
            have hwb := ih.1 (fun y : Fin n → Vec d => F (z, y))
              hfz_meas hfz_bound
            simpa [gP, gQ] using hwb
          have hgP_intQ : Integrable gP Q :=
            Integrable.of_bound hgP_meas.aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun z => by
                simpa using hgP_bound z)
          have hgQ_intQ : Integrable gQ Q :=
            Integrable.of_bound hgQ_meas.aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun z => by
                simpa using hgQ_bound z)
          have hfirst :
              |∫ z : Vec d, gP z ∂P - ∫ z : Vec d, gP z ∂Q| < eta :=
            h_one gP hgP_meas hgP_bound
          have hsecond :
              |∫ z : Vec d, gP z ∂Q - ∫ z : Vec d, gQ z ∂Q|
                ≤ (n : ℝ) * eta := by
            have hsub :
                ∫ z : Vec d, gP z ∂Q - ∫ z : Vec d, gQ z ∂Q =
                  ∫ z : Vec d, (gP z - gQ z) ∂Q :=
              (integral_sub hgP_intQ hgQ_intQ).symm
            rw [hsub]
            have hb := norm_integral_le_of_norm_le_const
              (μ := Q) (f := fun z : Vec d => gP z - gQ z)
              (C := (n : ℝ) * eta)
              (Filter.Eventually.of_forall fun z => by
                simpa [Real.norm_eq_abs] using hg_diff z)
            have hprob : Q.real Set.univ = 1 := by
              simp [MeasureTheory.measureReal_def]
            simpa [hprob, Real.norm_eq_abs] using hb
          have htri :
              |∫ z : Vec d, gP z ∂P - ∫ z : Vec d, gQ z ∂Q|
                ≤ |∫ z : Vec d, gP z ∂P - ∫ z : Vec d, gP z ∂Q| +
                  |∫ z : Vec d, gP z ∂Q - ∫ z : Vec d, gQ z ∂Q| := by
            calc
              |∫ z : Vec d, gP z ∂P - ∫ z : Vec d, gQ z ∂Q|
                  = |(∫ z : Vec d, gP z ∂P - ∫ z : Vec d, gP z ∂Q) +
                      (∫ z : Vec d, gP z ∂Q - ∫ z : Vec d, gQ z ∂Q)| := by
                    congr 1
                    ring
              _ ≤ |∫ z : Vec d, gP z ∂P - ∫ z : Vec d, gP z ∂Q| +
                    |∫ z : Vec d, gP z ∂Q - ∫ z : Vec d, gQ z ∂Q| :=
                  abs_add_le _ _
          have hcast : (((n + 1 : ℕ) : ℝ) * eta) =
              eta + (n : ℝ) * eta := by
            push_cast
            ring
          have hstrict :
              |∫ z : Vec d, gP z ∂P - ∫ z : Vec d, gQ z ∂Q|
                < ((n + 1 : ℕ) : ℝ) * eta := by
            rw [hcast]
            linarith
          rw [hIP, hIQ, integral_prod F hF_intP, integral_prod F hF_intQ]
          change |∫ z : Vec d, gP z ∂P - ∫ z : Vec d, gQ z ∂Q| <
            ((n + 1 : ℕ) : ℝ) * eta
          exact hstrict
        constructor
        · intro f hf hf_bound
          exact (strict f hf hf_bound).le
        · intro hm f hf hf_bound
          exact strict f hf hf_bound
  exact (key n).2 hn f hf hf_bound
  /- @proof-region region.target-node.session.4d289d6f0bddd92a end -/

end Statlib.Imported

