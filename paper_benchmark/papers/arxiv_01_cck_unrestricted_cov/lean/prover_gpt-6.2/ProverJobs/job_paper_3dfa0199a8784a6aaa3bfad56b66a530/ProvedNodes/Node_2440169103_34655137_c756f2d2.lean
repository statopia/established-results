import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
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
universe u v

set_option autoImplicit false in
theorem i_indep_fun_marked_pairs_34655137 : ∀ {S : Type*} {K : Type*} {E : Type*} {F : Type*}
    [MeasurableSpace S] [Fintype K] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure S) [IsProbabilityMeasure P]
    (X : K → S → E) (Y : K → S → F)
    (hX_meas : ∀ i : K, Measurable (X i))
    (hY_meas : ∀ i : K, Measurable (Y i))
    (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y P)
    (hTuples : IndepFun (fun (s : S) (i : K) => X i s)
      (fun (s : S) (i : K) => Y i s) P),
    iIndepFun (fun (i : K) (s : S) => (X i s, Y i s)) P := by
  /- @proof-region region.target-node.session.9322889ee8ec5244 begin -/
  intro S K E F _ _ _ _ P _ X Y hX_meas hY_meas hX_indep hY_indep hTuples
  classical
  have hX := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX_meas i).aemeasurable)).mp hX_indep
  have hY := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hY_meas i).aemeasurable)).mp hY_indep
  have hXY : ∀ i, Measurable (fun s => (X i s, Y i s)) :=
    fun i => (hX_meas i).prodMk (hY_meas i)
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hXY i).aemeasurable)).mpr
  have hmX : Measurable (fun (s : S) (i : K) => X i s) :=
    measurable_pi_lambda _ hX_meas
  have hmY : Measurable (fun (s : S) (i : K) => Y i s) :=
    measurable_pi_lambda _ hY_meas
  have hJoint := (indepFun_iff_map_prod_eq_prod_map_map hmX.aemeasurable
    hmY.aemeasurable).mp hTuples
  have hMarg (i : K) : Measure.map (fun s => (X i s, Y i s)) P =
      (Measure.map (X i) P).prod (Measure.map (Y i) P) := by
    apply (indepFun_iff_map_prod_eq_prod_map_map (hX_meas i).aemeasurable
      (hY_meas i).aemeasurable).mp
    exact hTuples.comp (measurable_pi_apply i) (measurable_pi_apply i)
  letI (i : K) : IsProbabilityMeasure (Measure.map (X i) P) :=
    Measure.isProbabilityMeasure_map (hX_meas i).aemeasurable
  letI (i : K) : IsProbabilityMeasure (Measure.map (Y i) P) :=
    Measure.isProbabilityMeasure_map (hY_meas i).aemeasurable
  let e := MeasurableEquiv.arrowProdEquivProdArrow E F K
  have he := measurePreserving_arrowProdEquivProdArrow E F K
    (fun i => Measure.map (X i) P) (fun i => Measure.map (Y i) P)
  rw [show (fun i => Measure.map (fun s => (X i s, Y i s)) P) =
    (fun i => (Measure.map (X i) P).prod (Measure.map (Y i) P)) from funext hMarg]
  calc
    Measure.map (fun s i => (X i s, Y i s)) P =
        Measure.map e.symm (Measure.map (fun s => ((fun i => X i s), (fun i => Y i s))) P) := by
      rw [Measure.map_map e.symm.measurable (hmX.prodMk hmY)]
      rfl
    _ = Measure.pi (fun i => (Measure.map (X i) P).prod (Measure.map (Y i) P)) := by
      rw [hJoint, hX, hY]
      exact (MeasurePreserving.symm e he).map_eq
  /- @proof-region region.target-node.session.9322889ee8ec5244 end -/

end Statlib.Imported

