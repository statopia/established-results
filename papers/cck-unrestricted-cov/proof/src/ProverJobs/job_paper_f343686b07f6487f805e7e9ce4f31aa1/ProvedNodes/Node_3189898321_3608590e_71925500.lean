import Lean
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Vocabulary
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Base

namespace PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported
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
theorem independent_pair_array_swap_law_3608590e : ∀ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (hn : 0 < n)
    (X : Fin n → Ω → E) (hX : ∀ i : Fin n, Measurable (X i))
    (hIndep : iIndepFun X P),
    let μ : Fin n → Measure E := fun i => Measure.map (X i) P
    (∀ t : Fin n → Bool,
      Measure.map
        (fun (w : Ω × Ω) (i : Fin n) =>
          if t i then (X i w.1, X i w.2) else (X i w.2, X i w.1))
        (P.prod P) = Measure.pi (fun i : Fin n => (μ i).prod (μ i))) ∧
      iIndepFun (fun (i : Fin n) (w : Ω × Ω) => (X i w.1, X i w.2)) (P.prod P) := by
  /- @proof-region region.target-node.session.cbe8105766ad7eee begin -/
  intro Ω E _ _ P _ n hn X hX hIndep μ
  let F : Ω → Fin n → E := fun w i => X i w
  have hF : Measurable F := measurable_pi_iff.mpr hX
  have hFmap : Measure.map F P = Measure.pi μ :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable)).mp hIndep
  letI (i : Fin n) : IsProbabilityMeasure (μ i) :=
    Measure.isProbabilityMeasure_map (hX i).aemeasurable
  let U : Ω × Ω → Fin n → E × E := fun w i => (X i w.1, X i w.2)
  let e := MeasurableEquiv.arrowProdEquivProdArrow E E (Fin n)
  have hUdef : U = e.symm ∘ Prod.map F F := rfl
  have hU : Measurable U := hUdef ▸ e.symm.measurable.comp (hF.prodMap hF)
  have hUmap : Measure.map U (P.prod P) = Measure.pi (fun i => (μ i).prod (μ i)) := by
    have he := (measurePreserving_arrowProdEquivProdArrow E E (Fin n) μ μ).symm e
    rw [hUdef, ← Measure.map_map e.symm.measurable (hF.prodMap hF),
      ← Measure.map_prod_map P P hF hF, hFmap]
    exact he.map_eq
  constructor
  · intro t
    let S : Fin n → E × E → E × E := fun i z => if t i then z else z.swap
    have hS (i : Fin n) : Measurable (S i) := by
      cases h : t i
      · simpa [S, h] using (measurable_swap : Measurable (Prod.swap : E × E → E × E))
      · simpa [S, h] using (measurable_id : Measurable (id : E × E → E × E))
    have hSmap (i : Fin n) : Measure.map (S i) ((μ i).prod (μ i)) = (μ i).prod (μ i) := by
      cases h : t i
      · simpa [S, h] using (Measure.measurePreserving_swap (μ := μ i) (ν := μ i)).map_eq
      · simp [S, h]
    letI (i : Fin n) : SigmaFinite (Measure.map (S i) ((μ i).prod (μ i))) := by
      rw [hSmap]
      infer_instance
    let T : (Fin n → E × E) → Fin n → E × E := fun z i => S i (z i)
    have hT : Measurable T :=
      measurable_pi_iff.mpr (fun i => (hS i).comp (measurable_pi_apply i))
    have hdef : (fun (w : Ω × Ω) (i : Fin n) =>
        if t i then (X i w.1, X i w.2) else (X i w.2, X i w.1)) = T ∘ U := by
      funext w i
      cases h : t i <;> simp [T, S, U, Function.comp_def, h, Prod.swap]
    rw [hdef, ← Measure.map_map hT hU, hUmap]
    change Measure.map (fun (z : Fin n → E × E) i => S i (z i)) _ = _
    rw [Measure.pi_map_pi (fun i => (hS i).aemeasurable)]
    simp only [hSmap]
  · have hpair (i : Fin n) : Measurable (fun w : Ω × Ω => (X i w.1, X i w.2)) :=
      (hX i).prodMap (hX i)
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hpair i).aemeasurable)).mpr
    change Measure.map U (P.prod P) = _
    rw [hUmap]
    congr 1
    funext i
    exact Measure.map_prod_map P P (hX i) (hX i)
  /- @proof-region region.target-node.session.cbe8105766ad7eee end -/

end Statlib.Imported

