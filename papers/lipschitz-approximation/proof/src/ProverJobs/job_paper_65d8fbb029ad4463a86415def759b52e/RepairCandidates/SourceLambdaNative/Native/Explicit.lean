import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option autoImplicit false in
theorem native_source_lambda_passiveLambdaComponent_explicit : (∀ (m J : ℕ) (a : (Fin m→ℝ)→ℝ)
    (lam : passiveLambda m J) (z : Fin m→ℝ),
passiveLambdaComponent m J a lam z=
      passiveEndpointProduct m J lam z*
        ∑b:passiveCells m J lam,passiveTensorCoefficient m J a (passiveAssemble m J lam b)*
          passiveDetailProduct m J lam b z) := by
  /- @proof-region region.native.SourceLambda.Explicit begin -/
  classical
  have native_source_lambda_hierarchicalAssemble_mode : ∀ (J : ℕ) (t : Fin 2 ⊕ Fin J) (b : hierarchicalCell J t),
    hierarchicalMode J (hierarchicalAssemble J t b)=t := by
    intro J t b
    cases t <;> rfl
  have native_source_lambda_hierarchicalAssemble_injective : ∀ (J : ℕ) (t : Fin 2 ⊕ Fin J),
    Function.Injective (hierarchicalAssemble J t) := by
    intro J t
    cases t with
    | inl e=>intro b c h;exact Subsingleton.elim b c
    | inr l=>
      intro b c h
      apply Fin.ext
      have hv := congrArg (fun u:hierarchicalIndex J=>match u with | Sum.inl _=>0 | Sum.inr lp=>(lp.2:ℕ)) h
      exact hv
  have native_source_lambda_hierarchicalAssemble_surjective : ∀ (J : ℕ) (t : Fin 2 ⊕ Fin J) (u : hierarchicalIndex J)
        (hu : hierarchicalMode J u=t),
    ∃b:hierarchicalCell J t,hierarchicalAssemble J t b=u := by
    intro J t u hu
    cases u with
    | inl e=>
      change Sum.inl e=t at hu
      subst t
      exact ⟨0,rfl⟩
    | inr lp=>
      change Sum.inr lp.1=t at hu
      subst t
      exact ⟨lp.2,rfl⟩
  have native_source_lambda_passiveLambdaComponent_cells : ∀ (m J : ℕ) (a : (Fin m→ℝ)→ℝ)
        (lam : passiveLambda m J) (z : Fin m→ℝ),
    passiveLambdaComponent m J a lam z=
          ∑b:passiveCells m J lam,passiveTensorCoefficient m J a (passiveAssemble m J lam b)*
            ∏j,hierarchicalBasis J (passiveAssemble m J lam b j) (z j) := by
    intro m J a lam z
    classical
    unfold passiveLambdaComponent
    symm
    apply Finset.sum_bij (fun b _=>passiveAssemble m J lam b)
    · intro b hb
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      funext j
      exact native_source_lambda_hierarchicalAssemble_mode J (lam j) (b j)
    · intro b hb c hc heq
      funext j
      exact native_source_lambda_hierarchicalAssemble_injective J (lam j) (congrFun heq j)
    · intro u hu
      have hm : (fun j=>hierarchicalMode J (u j))=lam := (Finset.mem_filter.mp hu).2
      have hone (j : Fin m) : ∃b:hierarchicalCell J (lam j),hierarchicalAssemble J (lam j) b=u j :=
        native_source_lambda_hierarchicalAssemble_surjective J (lam j) (u j) (congrFun hm j)
      choose b hb using hone
      exact ⟨b,Finset.mem_univ _,funext hb⟩
    · intro b hb
      rfl
  have native_source_lambda_passiveBasis_factor : ∀ (m J : ℕ) (lam : passiveLambda m J)
        (b : passiveCells m J lam) (z : Fin m→ℝ),
    (∏j,hierarchicalBasis J (passiveAssemble m J lam b j) (z j))=
          passiveEndpointProduct m J lam z*passiveDetailProduct m J lam b z := by
    intro m J lam b z
    classical
    unfold passiveEndpointProduct passiveDetailProduct
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    unfold passiveAssemble
    have hp (t : Fin 2 ⊕ Fin J) (bb : hierarchicalCell J t) :
        hierarchicalBasis J (hierarchicalAssemble J t bb) (z j)=
          hierarchicalEndpointBasis J t (z j)*hierarchicalDetailBasis J t bb (z j) := by
      cases t <;> simp [hierarchicalAssemble,hierarchicalBasis,hierarchicalEndpointBasis,hierarchicalDetailBasis]
    exact hp (lam j) (b j)
  intro m J a lam z
  rw [native_source_lambda_passiveLambdaComponent_cells,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [native_source_lambda_passiveBasis_factor]
  ring
  /- @proof-region region.native.SourceLambda.Explicit end -/
end
end Statlib.Imported

