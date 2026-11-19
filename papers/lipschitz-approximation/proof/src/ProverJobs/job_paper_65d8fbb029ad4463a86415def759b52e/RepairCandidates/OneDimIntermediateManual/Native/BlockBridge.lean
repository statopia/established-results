import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.MaxBlock
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix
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
theorem inter_one_dyadic_max_block_ssnp : ∀ (j k : ℕ) (hk : k < Statlib.Imported.OneDimIntermediateManual.Kj j) (a : ℝ),
    ∃ (p : ℕ → ℕ) (Θ : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation 2 p) (h0 : p 0=4) (hout : p 3=4),
      PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.width 2 p ≤ 10 ∧ PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.rho Θ ≤ Real.sqrt (1+a^2) ∧
      ∀ Ibar P N x : ℝ, 0≤P → 0≤N → 0≤Ibar → x∈Set.Icc (0:ℝ) 1 →
        (fun i : Fin 4 => PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun Θ
          (fun i => Statlib.Imported.OneDimIntermediateManual.vec4 Ibar P N x (Fin.cast h0 i)) (Fin.cast hout.symm i)) =
          Statlib.Imported.OneDimIntermediateManual.vec4 Ibar (max P (Statlib.Imported.OneDimIntermediateManual.qplus j k a x)) (max N (Statlib.Imported.OneDimIntermediateManual.qminus j k a x)) x := by
  /- @proof-region region.native.InterOne.BlockBridge begin -/
  classical
  have univariate_matrix_reindex_le : ∀ {α β α' β' : Type}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    (er : α' ≃ α) (ec : β' ≃ β) (A : Matrix α β ℝ),
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.submatrix er ec))‖ ≤
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ := by
    intro α β α' β' _ _ _ _ _ _ _ _ er ec A
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    let y : EuclideanSpace ℝ β := WithLp.toLp 2 (fun j => x.ofLp (ec.symm j))
    have hy : ‖y‖ = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      change (∑ j : β, ‖x.ofLp (ec.symm j)‖ ^ 2) = ∑ j : β', ‖x.ofLp j‖ ^ 2
      exact ec.symm.sum_comp (fun j : β' => ‖x.ofLp j‖ ^ 2)
    have hout : ‖(Matrix.toEuclideanLin (A.submatrix er ec)) x‖ =
        ‖(Matrix.toEuclideanLin A) y‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp only [Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      change (∑ i : α', ‖∑ j : β', A (er i) (ec j) * x.ofLp j‖ ^ 2) =
        ∑ i : α, ‖∑ j : β, A i j * x.ofLp (ec.symm j)‖ ^ 2
      calc
        _ = ∑ i : α', ‖∑ j : β, A (er i) j * x.ofLp (ec.symm j)‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          congr 2
          simpa only [Equiv.symm_apply_apply] using
            (ec.sum_comp (fun j : β => A (er i) j * x.ofLp (ec.symm j)))
        _ = _ := er.sum_comp (fun i : α => ‖∑ j : β, A i j * x.ofLp (ec.symm j)‖ ^ 2)
    change ‖(Matrix.toEuclideanLin (A.submatrix er ec)) x‖ ≤ _
    rw [hout, ← hy]
    exact ContinuousLinearMap.le_opNorm (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) y
  have univariate_matrix_reindex : ∀ {α β α' β' : Type}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    (er : α' ≃ α) (ec : β' ≃ β) (A : Matrix α β ℝ),
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.submatrix er ec))‖ =
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ := by
    intro α β α' β' _ _ _ _ _ _ _ _ er ec A
    apply le_antisymm (univariate_matrix_reindex_le er ec A)
    have h := univariate_matrix_reindex_le er.symm ec.symm (A.submatrix er ec)
    simpa only [Matrix.submatrix_submatrix, Function.comp_def, Equiv.apply_symm_apply,
      Matrix.submatrix_id_id] using h
  have split_nonneg : ∀ {m n : ℕ} (Is : Finset (Finset (Fin m)))
    (Js : Finset (Finset (Fin n))) (W : Matrix (Fin m) (Fin n) ℝ),
    0 ≤ Statlib.Imported.OneDimIntermediateManual.splitNorm Is Js W := by
    intro m n Is Js W
    classical
    unfold Statlib.Imported.OneDimIntermediateManual.splitNorm
    have hmem := Finset.max_mem_insert_bot_image_coe
      ((Is.product Js).image (fun p => Statlib.Imported.OneDimIntermediateManual.matOpNorm (W.submatrix
        (fun i : {i // i ∈ p.1} => (i : Fin m)) (fun j : {j // j ∈ p.2} => (j : Fin n)))))
    rcases Finset.mem_insert.mp hmem with hbot | himg
    · rw [hbot]; exact le_refl 0
    · obtain ⟨x,hxmem,hx⟩ := Finset.mem_image.mp himg
      rw [← hx]
      obtain ⟨ij,hij,rfl⟩ := Finset.mem_image.mp hxmem
      exact norm_nonneg _
  have split_factor_le : ∀ {m n : ℕ} (Is : Finset (Finset (Fin m)))
    (Js : Finset (Finset (Fin n))) (W : Matrix (Fin m) (Fin n) ℝ),
    sSup {v : ℝ | ∃ I∈Is, ∃ J∈Js, v = Statlib.HighDim.MatrixAnalysis.opNorm
      (W.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))} ≤ Statlib.Imported.OneDimIntermediateManual.splitNorm Is Js W := by
    intro m n Is Js W
    classical
    apply Real.sSup_le _ (split_nonneg Is Js W)
    rintro v ⟨I,hI,J,hJ,rfl⟩
    have heq : Statlib.HighDim.MatrixAnalysis.opNorm
        (W.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)) =
        Statlib.Imported.OneDimIntermediateManual.matOpNorm (W.submatrix (fun i : I => (i:Fin m)) (fun j : J => (j:Fin n))) := by
      let A : Matrix I J ℝ := fun i j => W i j
      have h := univariate_matrix_reindex (I.orderIsoOfFin rfl).toEquiv
        (J.orderIsoOfFin rfl).toEquiv A
      simpa only [Statlib.HighDim.MatrixAnalysis.opNorm,Statlib.Imported.OneDimIntermediateManual.matOpNorm,A,
        Matrix.submatrix_apply, Finset.coe_orderIsoOfFin_apply] using h
    rw [heq]
    unfold Statlib.Imported.OneDimIntermediateManual.splitNorm
    let S := (Is.product Js).image (fun p => Statlib.Imported.OneDimIntermediateManual.matOpNorm (W.submatrix
        (fun i : {i // i ∈ p.1} => (i : Fin m)) (fun j : {j // j ∈ p.2} => (j : Fin n))))
    change _ ≤ S.max.getD 0
    have hmem : Statlib.Imported.OneDimIntermediateManual.matOpNorm (W.submatrix (fun i : I => (i:Fin m)) (fun j : J => (j:Fin n))) ∈ S := by
      apply Finset.mem_image.mpr
      exact ⟨(I,J),Finset.mem_product.mpr ⟨hI,hJ⟩,rfl⟩
    have hle := Finset.le_max hmem
    have hmax := Finset.max_mem_insert_bot_image_coe S
    rcases Finset.mem_insert.mp hmax with hbot | himg
    · rw [hbot] at hle
      simp at hle
    · obtain ⟨x,hx,hxEq⟩ := Finset.mem_image.mp himg
      rw [←hxEq] at hle ⊢
      simpa using hle
  
  
  intro j k hk a
  obtain ⟨V1,b1,R1,c1,V2,b2,W2,b3,hbudget,hfun⟩ :=
    inter_one_zero_univariate_max_block j k hk a
  let p : ℕ → ℕ := fun l => if l=0 then 4 else if l=1 then 5 else if l=2 then 10 else 4
  let Θ : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation 2 p :=
    { W := Fin.cases V1 (Fin.cases (V2*R1) (Fin.cases W2 (fun i => Fin.elim0 i)))
      b := Fin.cases b1 (Fin.cases (V2.mulVec c1+b2) (Fin.cases b3 (fun i => Fin.elim0 i))) }
  have hfac0 : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp Θ 0 ≤ Statlib.Imported.OneDimIntermediateManual.splitNorm (Statlib.Imported.OneDimIntermediateManual.admissibleSet V1 b1) (Statlib.Imported.OneDimIntermediateManual.startSet 4) V1 := by
    exact split_factor_le (Statlib.Imported.OneDimIntermediateManual.admissibleSet V1 b1) (Statlib.Imported.OneDimIntermediateManual.startSet 4) V1
  have hfac1 : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp Θ 1 ≤
      Statlib.Imported.OneDimIntermediateManual.splitNorm (Statlib.Imported.OneDimIntermediateManual.admissibleSet (V2*R1) (V2.mulVec c1+b2)) (Statlib.Imported.OneDimIntermediateManual.admissibleSet V1 b1) (V2*R1) := by
    exact split_factor_le (Statlib.Imported.OneDimIntermediateManual.admissibleSet (V2*R1) (V2.mulVec c1+b2)) (Statlib.Imported.OneDimIntermediateManual.admissibleSet V1 b1) (V2*R1)
  have hfac2 : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp Θ 2 ≤
      Statlib.Imported.OneDimIntermediateManual.splitNorm (Statlib.Imported.OneDimIntermediateManual.endSet 4) (Statlib.Imported.OneDimIntermediateManual.admissibleSet (V2*R1) (V2.mulVec c1+b2)) W2 := by
    exact split_factor_le (Statlib.Imported.OneDimIntermediateManual.endSet 4) (Statlib.Imported.OneDimIntermediateManual.admissibleSet (V2*R1) (V2.mulVec c1+b2)) W2
  have hnn : ∀ l, 0≤ PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp Θ l := by
    intro l
    apply Real.sSup_nonneg
    rintro v ⟨I,_,J,_,rfl⟩
    exact norm_nonneg _
  refine ⟨p,Θ,rfl,rfl,?_,?_,?_⟩
  · apply Finset.sup_le
    intro l hl
    dsimp only [p]
    split_ifs <;> norm_num
  · apply le_trans ?_ hbudget
    change (∏ l : Fin 3, PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp Θ l) ≤ _
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp only [Fin.prod_univ_zero, mul_one,Fin.succ_zero_eq_one,Fin.val_zero]
    change PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp Θ 0*(PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp Θ 1*PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp Θ 2) ≤ _
    dsimp only [Statlib.Imported.OneDimIntermediateManual.blockRho]
    have h12 := mul_le_mul hfac1 hfac2 (hnn 2)
      (split_nonneg (Statlib.Imported.OneDimIntermediateManual.admissibleSet (V2*R1) (V2.mulVec c1+b2)) (Statlib.Imported.OneDimIntermediateManual.admissibleSet V1 b1) (V2*R1))
    have h012 := mul_le_mul hfac0 h12 (mul_nonneg (hnn 1) (hnn 2))
      (split_nonneg (Statlib.Imported.OneDimIntermediateManual.admissibleSet V1 b1) (Statlib.Imported.OneDimIntermediateManual.startSet 4) V1)
    simpa only [mul_assoc] using h012
  · intro Ibar P N x hP hN hI hx
    have h := hfun Ibar P N x hP hN hI hx
    funext i
    have hv := congrFun h i
    change PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun Θ (Statlib.Imported.OneDimIntermediateManual.vec4 Ibar P N x) i = _
    dsimp only [PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFun,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.netFunAux,Θ,p]
    simp only [Fin.induction.go,Fin.induction]
    change (W2.mulVec (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.reluVec
      (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap (V2*R1) (V2.mulVec c1+b2)
        (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.reluVec (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap V1 b1 (Statlib.Imported.OneDimIntermediateManual.vec4 Ibar P N x))))) i + b3 i) = _
    dsimp only [Statlib.Imported.OneDimIntermediateManual.blockMap] at hv
    rw [←hv]
    congr 2
    funext t
    simp only [PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.reluVec,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.relu,PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.affineMap,Statlib.Imported.OneDimIntermediateManual.reluVec,Statlib.Imported.OneDimIntermediateManual.relu,
      Matrix.mulVec_add,Matrix.mulVec_mulVec, Pi.add_apply, add_assoc]
    rfl
  /- @proof-region region.native.InterOne.BlockBridge end -/
end
end Statlib.Imported

