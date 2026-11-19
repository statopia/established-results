import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SourceLambdaNative.Native.NodalKernel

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
theorem native_source_lambda_partition : ((∀ (m J : ℕ),
Fintype.card (passiveLambda m J)=(J+2)^m) ∧ (∀ (m J : ℕ) (a : (Fin m→ℝ)→ℝ) (z : Fin m→ℝ),
(∑b:Fin m→Fin (2^J+1),(∏j,psi (((2:ℝ)^J)*max 0 (min 1 (z j))-((b j:ℕ):ℝ)))*
      a (fun j=>((b j:ℕ):ℝ)/((2:ℝ)^J)))=
    ∑lam:passiveLambda m J,passiveLambdaComponent m J a lam z)) := by
  /- @proof-region region.native.SourceLambda.Partition begin -/
  classical
  have native_source_lambda_tensor_functional_expansion : ∀ {I F H V : Type} [Fintype I] [Fintype F]
        [Fintype H] [Fintype V] [DecidableEq I] [DecidableEq F] [DecidableEq H] [DecidableEq V]
        (C : H→F→ℝ) (B : I→H→ℝ) (w : H→V→ℝ) (N : H→V→F) (a : (I→F)→ℝ)
        (hC : ∀h f,C h f=∑v:V,w h v*(if f=N h v then 1 else 0)),
    (∑f:I→F,(∏i,∑h:H,C h (f i)*B i h)*a f)=
          ∑h:I→H,(∑v:I→V,(∏i,w (h i) (v i))*a (fun i=>N (h i) (v i)))*(∏i,B i (h i)) := by
    intro I F H V _ _ _ _ _ _ _ _ C B w N a hC
    classical
    have hcoeff (h : I→H) :
        (∑f:I→F,(∏i,C (h i) (f i))*a f)=
        ∑v:I→V,(∏i,w (h i) (v i))*a (fun i=>N (h i) (v i)) := by
      have hprod (f : I→F) : (∏i,C (h i) (f i))=
          ∑v:I→V,(∏i,w (h i) (v i))*(if f=(fun i=>N (h i) (v i)) then 1 else 0) := by
        simp_rw [hC]
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.prod_mul_distrib]
        congr 1
        by_cases heq : f=(fun i=>N (h i) (v i))
        · subst f
          simp
        · rw [if_neg heq]
          obtain ⟨i,hi⟩ : ∃i,f i≠N (h i) (v i) := by
            by_contra hn
            apply heq
            funext i
            by_contra hn'
            exact hn ⟨i,hn'⟩
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi])
      simp_rw [hprod,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      simp
    calc
      _ = ∑f:I→F,∑h:I→H,((∏i,C (h i) (f i))*a f)*(∏i,B i (h i)) := by
        apply Finset.sum_congr rfl
        intro f _
        rw [Fintype.prod_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro h _
        rw [Finset.prod_mul_distrib]
        ring
      _ = ∑h:I→H,(∑f:I→F,(∏i,C (h i) (f i))*a f)*(∏i,B i (h i)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro h _
        rw [Finset.sum_mul]
      _ = _ := by simp_rw [hcoeff]
  have native_source_lambda_passive_hierarchical_coefficients : ∀ (m J : ℕ) (a : (Fin m→ℝ)→ℝ) (z : Fin m→ℝ),
    (∑b:Fin m→Fin (2^J+1),(∏j,psi (((2:ℝ)^J)*max 0 (min 1 (z j))-((b j:ℕ):ℝ)))*
          a (fun j=>((b j:ℕ):ℝ)/((2:ℝ)^J)))=
        ∑u:Fin m→hierarchicalIndex J,
          (∑v:Fin m→Fin 3,(∏j,hierarchicalWeight J (u j) (v j))*
            a (fun j=>((hierarchicalNode J (u j) (v j):ℕ):ℝ)/((2:ℝ)^J)))*
          (∏j,hierarchicalBasis J (u j) (z j)) := by
    intro m J a z
    classical
    let C : hierarchicalIndex J→Fin (2^J+1)→ℝ := fun u b=>
      ∑v:Fin 3,hierarchicalWeight J u v*(if b=hierarchicalNode J u v then 1 else 0)
    have hker (j : Fin m) (b : Fin (2^J+1)) :
        psi (((2:ℝ)^J)*max 0 (min 1 (z j))-((b:ℕ):ℝ))=
        ∑u:hierarchicalIndex J,C u b*hierarchicalBasis J u (z j) :=
      native_source_lambda_hierarchical_nodal_kernel J b (z j)
    simp_rw [hker]
    exact native_source_lambda_tensor_functional_expansion C
      (fun j u=>hierarchicalBasis J u (z j)) (hierarchicalWeight J) (hierarchicalNode J)
      (fun b:Fin m→Fin (2^J+1)=>a (fun j=>((b j:ℕ):ℝ)/((2:ℝ)^J))) (fun _ _=>rfl)
  have lambdaCardLocal : ∀ (m J : ℕ),
    Fintype.card (passiveLambda m J)=(J+2)^m := by
    intro m J
    simp [Fintype.card_fun,add_comm]
  have lambdaDecompositionLocal : ∀ (m J : ℕ) (a : (Fin m→ℝ)→ℝ) (z : Fin m→ℝ),
    (∑b:Fin m→Fin (2^J+1),(∏j,psi (((2:ℝ)^J)*max 0 (min 1 (z j))-((b j:ℕ):ℝ)))*
          a (fun j=>((b j:ℕ):ℝ)/((2:ℝ)^J)))=
        ∑lam:passiveLambda m J,passiveLambdaComponent m J a lam z := by
    intro m J a z
    classical
    rw [native_source_lambda_passive_hierarchical_coefficients]
    change (∑u:Fin m→hierarchicalIndex J,passiveTensorCoefficient m J a u*(∏j,hierarchicalBasis J (u j) (z j)))=_
    unfold passiveLambdaComponent
    exact (Finset.sum_fiberwise (Finset.univ:Finset (Fin m→hierarchicalIndex J))
      (fun u=>fun j=>hierarchicalMode J (u j))
      (fun u=>passiveTensorCoefficient m J a u*(∏j,hierarchicalBasis J (u j) (z j)))).symm
  exact ⟨lambdaCardLocal,lambdaDecompositionLocal⟩
  /- @proof-region region.native.SourceLambda.Partition end -/
end
end Statlib.Imported

