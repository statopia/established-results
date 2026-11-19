import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))

local notation "CrossNet" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
local notation "crossSubNorm" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
local notation "crossFactor" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
local notation "crossRho" => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
theorem native_max_preprocessing : ∀ (W q:ℕ) (p:Fin q→Fin W) (B:Fin q→ℝ),
    ∃ (T:CrossNet) (hdepth:T.depth=1) (hin:T.dim 0=W) (hout:T.dim (T.depth+1)=W+2*q)
      (E:Fin (W+2*q) ≃ Fin W⊕(Fin q⊕Fin q)),
      (∀j,j ≤ T.depth+1→T.dim j ≤ W+2*q) ∧
      crossRho T ≤ ((W+2*q:ℕ):ℝ)^2 ∧
      ∀(x:Fin W→ℝ),(∀j,0 ≤ x j)→∀i:Fin (W+2*q),
        T.eval (fun j=>x (Fin.cast hin j)) (Fin.cast hout.symm i)=
          match E i with
          | Sum.inl a=>x a
          | Sum.inr (Sum.inl a)=>B a-x (p a)
          | Sum.inr (Sum.inr a)=>max (B a-x (p a)) (x (p a)) := by
  have matrix_entries_unit_norm (m n:Type) [Fintype m] [Fintype n] [DecidableEq n] (M:Matrix m n ℝ)
      (hM:∀i j,|M i j| ≤ 1) :
      ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ ≤ max (Fintype.card m:ℝ) (Fintype.card n:ℝ) := by
    classical
    let C:ℝ:=max (Fintype.card m:ℝ) (Fintype.card n:ℝ)
    have hC:0 ≤ C:=le_trans (Nat.cast_nonneg (Fintype.card m)) (le_max_left _ _)
    apply (Matrix.toEuclideanLin M).toContinuousLinearMap.opNorm_le_bound hC
    intro v
    change ‖(Matrix.toEuclideanLin M) v‖ ≤ C*‖v‖
    rw[EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    simp only[Matrix.ofLp_toEuclideanLin_apply,Real.norm_eq_abs,sq_abs]
    have hrow (i:m) : ∑j:n,(M i j)^2 ≤ (Fintype.card n:ℝ) := by
      calc
        _ ≤ ∑j:n,(1:ℝ):=Finset.sum_le_sum (fun j _=>by exact (sq_le_one_iff_abs_le_one (M i j)).mpr (hM i j))
        _=_:=by simp
    have hV:0 ≤ ∑j:n,(v.ofLp j)^2:=Finset.sum_nonneg (fun j _=>sq_nonneg _)
    have hstep:∀i:m,(∑j:n,M i j*v.ofLp j)^2 ≤ (Fintype.card n:ℝ)*∑j:n,(v.ofLp j)^2 := by
      intro i
      exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) v.ofLp).trans
        (mul_le_mul_of_nonneg_right (hrow i) hV)
    have hmn:(Fintype.card m:ℝ)*(Fintype.card n:ℝ) ≤ C^2 := by
      have hm:(Fintype.card m:ℝ) ≤ C:=le_max_left _ _
      have hn:(Fintype.card n:ℝ) ≤ C:=le_max_right _ _
      exact (mul_le_mul hm hn (Nat.cast_nonneg _) hC).trans_eq (pow_two C).symm
    have hs : (∑i:m,(∑j:n,M i j*v.ofLp j)^2) ≤ C^2*(∑j:n,(v.ofLp j)^2) := by
      calc
        _ ≤ ∑i:m,(Fintype.card n:ℝ)*∑j:n,(v.ofLp j)^2:=Finset.sum_le_sum (fun i _=>hstep i)
        _=((Fintype.card m:ℝ)*(Fintype.card n:ℝ))*(∑j:n,(v.ofLp j)^2):=by simp;ring
        _ ≤ _:=mul_le_mul_of_nonneg_right hmn hV
    calc
      _ ≤ Real.sqrt (C^2*(∑j:n,(v.ofLp j)^2)):=Real.sqrt_le_sqrt hs
      _=C*Real.sqrt (∑j:n,(v.ofLp j)^2):=by rw[Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq hC]
  
  let maxPrepEquiv (W q:ℕ) :
      Fin (W+2*q) ≃ Fin W⊕(Fin q⊕Fin q) :=
    (finCongr (by omega:W+2*q=W+(q+q))).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))
  
  let maxPrepFirst (W q:ℕ) (p:Fin q→Fin W) :
      Matrix (Fin (W+2*q)) (Fin W) ℝ := fun i j=>
    match maxPrepEquiv W q i with
    | Sum.inl a=>if j=a then 1 else 0
    | Sum.inr (Sum.inl a)=>if j=p a then 1 else 0
    | Sum.inr (Sum.inr a)=>if j=p a then -1 else 0
  let maxPrepBiasFirst (W q:ℕ) (B:Fin q→ℝ) : Fin (W+2*q)→ℝ := fun i=>
    match maxPrepEquiv W q i with
    | Sum.inl _=>0
    | Sum.inr (Sum.inl a)=>-B a/2
    | Sum.inr (Sum.inr a)=>B a/2
  let maxPrepLast (W q:ℕ) (p:Fin q→Fin W) :
      Matrix (Fin (W+2*q)) (Fin (W+2*q)) ℝ := fun i j=>
    match maxPrepEquiv W q i with
    | Sum.inl a=>if maxPrepEquiv W q j=Sum.inl a then 1 else 0
    | Sum.inr (Sum.inl a)=>if maxPrepEquiv W q j=Sum.inl (p a) then -1 else 0
    | Sum.inr (Sum.inr a)=>
      if maxPrepEquiv W q j=Sum.inr (Sum.inl a) ∨ maxPrepEquiv W q j=Sum.inr (Sum.inr a) then 1 else 0
  let maxPrepBiasLast (W q:ℕ) (B:Fin q→ℝ) : Fin (W+2*q)→ℝ := fun i=>
    match maxPrepEquiv W q i with
    | Sum.inl _=>0
    | Sum.inr (Sum.inl a)=>B a
    | Sum.inr (Sum.inr a)=>B a/2
  let maxPrepNet (W q:ℕ) (p:Fin q→Fin W) (B:Fin q→ℝ) : CrossNet := {
    depth:=1
    dim:=fun j=>match j with | 0=>W | _=>W+2*q
    weight:=fun j=>match j with | 0=>maxPrepFirst W q p | 1=>maxPrepLast W q p | _=>0
    bias:=fun j=>match j with | 0=>maxPrepBiasFirst W q B | 1=>maxPrepBiasLast W q B | _=>0 }
  
  have maxPrepFirst_apply (W q:ℕ) (p:Fin q→Fin W) (B:Fin q→ℝ) (x:Fin W→ℝ) (i:Fin (W+2*q)) :
      (maxPrepFirst W q p).mulVec x i+maxPrepBiasFirst W q B i=
        match maxPrepEquiv W q i with
        | Sum.inl a=>x a
        | Sum.inr (Sum.inl a)=>x (p a)-B a/2
        | Sum.inr (Sum.inr a)=>B a/2-x (p a) := by
    classical
    unfold Matrix.mulVec dotProduct
    cases he:maxPrepEquiv W q i with
    | inl a=>simp[maxPrepFirst,maxPrepBiasFirst,he]
    | inr t=>cases t with
      | inl a=>simp[maxPrepFirst,maxPrepBiasFirst,he,sub_eq_add_neg] <;> ring
      | inr a=>simp[maxPrepFirst,maxPrepBiasFirst,he];ring
  
  have maxPrepLast_apply (W q:ℕ) (p:Fin q→Fin W) (B:Fin q→ℝ)
      (v:Fin (W+2*q)→ℝ) (i:Fin (W+2*q)) :
      (maxPrepLast W q p).mulVec v i+maxPrepBiasLast W q B i=
        match maxPrepEquiv W q i with
        | Sum.inl a=>v ((maxPrepEquiv W q).symm (Sum.inl a))
        | Sum.inr (Sum.inl a)=>B a-v ((maxPrepEquiv W q).symm (Sum.inl (p a)))
        | Sum.inr (Sum.inr a)=>B a/2+
          v ((maxPrepEquiv W q).symm (Sum.inr (Sum.inl a)))+
          v ((maxPrepEquiv W q).symm (Sum.inr (Sum.inr a))) := by
    classical
    unfold Matrix.mulVec dotProduct
    have hsum : (∑j:Fin (W+2*q),maxPrepLast W q p i j*v j)=
        ∑j:Fin W⊕(Fin q⊕Fin q),maxPrepLast W q p i ((maxPrepEquiv W q).symm j)*v ((maxPrepEquiv W q).symm j) :=
      (Fintype.sum_equiv (maxPrepEquiv W q).symm _ _ (fun j=>rfl)).symm
    rw[hsum,Fintype.sum_sum_type,Fintype.sum_sum_type]
    cases he:maxPrepEquiv W q i with
    | inl a=>simp[maxPrepLast,maxPrepBiasLast,he]
    | inr t=>cases t with
      | inl a=>simp[maxPrepLast,maxPrepBiasLast,he];ring
      | inr a=>simp[maxPrepLast,maxPrepBiasLast,he];ring
  
  have maxPrep_eval (W q:ℕ) (p:Fin q→Fin W) (B:Fin q→ℝ) (x:Fin W→ℝ)
      (hx:∀j,0 ≤ x j) (i:Fin (W+2*q)) :
      (maxPrepNet W q p B).eval x i=
        match maxPrepEquiv W q i with
        | Sum.inl a=>x a
        | Sum.inr (Sum.inl a)=>B a-x (p a)
        | Sum.inr (Sum.inr a)=>max (B a-x (p a)) (x (p a)) := by
    classical
    have habs (t b:ℝ) : b/2+max (t-b/2) 0+max (b/2-t) 0=max (b-t) t := by
      by_cases h:t ≤ b/2
      · rw[max_eq_right (by linarith),max_eq_left (by linarith),max_eq_left (by linarith)]
        ring
      · rw[max_eq_left (by linarith),max_eq_right (by linarith),max_eq_right (by linarith)]
        ring
    let v:Fin (W+2*q)→ℝ:=fun j=>max ((maxPrepFirst W q p).mulVec x j+maxPrepBiasFirst W q B j) 0
    have hev:(maxPrepNet W q p B).eval x i=(maxPrepLast W q p).mulVec v i+maxPrepBiasLast W q B i := by
      simp only[PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.eval,
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux,maxPrepNet]
      rfl
    rw[hev,maxPrepLast_apply]
    have hv:∀j:Fin W⊕(Fin q⊕Fin q),v ((maxPrepEquiv W q).symm j)=
        match j with
        | Sum.inl a=>x a
        | Sum.inr (Sum.inl a)=>max (x (p a)-B a/2) 0
        | Sum.inr (Sum.inr a)=>max (B a/2-x (p a)) 0 := by
      intro j
      dsimp only[v]
      rw[maxPrepFirst_apply,Equiv.apply_symm_apply]
      cases j with
      | inl a=>exact max_eq_left (hx a)
      | inr t=>cases t <;> rfl
    cases he:maxPrepEquiv W q i with
    | inl a=>exact hv (Sum.inl a)
    | inr t=>cases t with
      | inl a=>simpa only[hv]
      | inr a=>simpa only[hv] using habs (x (p a)) (B a)
  
  have maxPrep_matrix_entries (W q:ℕ) (p:Fin q→Fin W) :
      (∀i j,|maxPrepFirst W q p i j| ≤ 1) ∧ (∀i j,|maxPrepLast W q p i j| ≤ 1) := by
    constructor
    · intro i j
      unfold maxPrepFirst
      split <;> split_ifs <;> norm_num
    · intro i j
      unfold maxPrepLast
      split <;> split_ifs <;> norm_num
  
  have submatrix_entries_unit_bound (m n:ℕ) (M:Matrix (Fin m) (Fin n) ℝ)
      (hM:∀i j,|M i j| ≤ 1) (I:Finset (Fin m)) (J:Finset (Fin n)) :
      crossSubNorm M I J ≤ max (m:ℝ) (n:ℝ) := by
    classical
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
    split_ifs
    · have h:=matrix_entries_unit_norm I J (M.submatrix (fun i:I=>(i:Fin m)) (fun j:J=>(j:Fin n))) (fun i j=>hM i j)
      apply h.trans
      apply max_le_max
      · exact_mod_cast (show Fintype.card I ≤ m from by simpa using I.card_le_univ)
      · exact_mod_cast (show Fintype.card J ≤ n from by simpa using J.card_le_univ)
    · exact le_trans (Nat.cast_nonneg m) (le_max_left _ _)
  
  have maxPrep_norm (W q:ℕ) (p:Fin q→Fin W) (B:Fin q→ℝ) :
      crossRho (maxPrepNet W q p B) ≤ ((W+2*q:ℕ):ℝ)^2 := by
    classical
    let T:=maxPrepNet W q p B
    let N:ℝ:=(W+2*q:ℕ)
    have hN:0 ≤ N:=Nat.cast_nonneg _
    have hfirst:= (maxPrep_matrix_entries W q p).1
    have hlast:= (maxPrep_matrix_entries W q p).2
    have hfac : ∀j:ℕ,j ≤ 1→crossFactor T j ≤ N := by
      intro j hj
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      apply Real.sSup_le _ hN
      rintro t ⟨I,J,hI,hJ,rfl⟩
      rcases (by omega:j=0 ∨ j=1) with rfl|rfl
      · have h:=submatrix_entries_unit_bound (W+2*q) W (maxPrepFirst W q p) hfirst I J
        exact h.trans (max_le le_rfl (by dsimp[N];exact_mod_cast (show W ≤ W+2*q by omega)))
      · exact submatrix_entries_unit_bound (W+2*q) (W+2*q) (maxPrepLast W q p) hlast I J |>.trans_eq (max_self _)
    have hnonneg:0 ≤ crossFactor T 1 := by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
      apply Real.sSup_nonneg
      rintro t ⟨I,J,hI,hJ,rfl⟩
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    have heq:crossRho T=crossFactor T 0*crossFactor T 1 := by
      simp[PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct,T,maxPrepNet,Finset.prod_range_succ]
    change crossRho T ≤ N^2
    rw[heq,pow_two]
    exact mul_le_mul (hfac 0 (by omega)) (hfac 1 le_rfl) hnonneg hN
  intro W q p B
  refine ⟨maxPrepNet W q p B,rfl,rfl,rfl,maxPrepEquiv W q,?_,maxPrep_norm W q p B,?_⟩
  · intro j hj
    cases j with
    | zero=>exact Nat.le_add_right _ _
    | succ j=>exact le_rfl
  · intro x hx i
    exact maxPrep_eval W q p B x hx i

end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.native_max_preprocessing

