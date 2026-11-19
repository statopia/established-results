import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3846820891_2285537d_a06646ea
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207


open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroUnivariate then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroUnivariate))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroUnivariate
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3023446305_6d4c945c : (∀ (j k : ℕ) (hk : k < Kj j) (a : ℝ),
∃ (p : ℕ → ℕ) (Θ : SSNP.Representation 2 p) (h0 : p 0=4) (hout : p 3=4),
      SSNP.width 2 p ≤ 10 ∧ SSNP.rho Θ ≤ Real.sqrt (1+a^2) ∧
      ∀ Ibar P N x : ℝ, 0≤P → 0≤N → 0≤Ibar → x∈Set.Icc (0:ℝ) 1 →
        (fun i : Fin 4 => SSNP.netFun Θ
          (fun i => vec4 Ibar P N x (Fin.cast h0 i)) (Fin.cast hout.symm i)) =
          vec4 Ibar (max P (qplus j k a x)) (max N (qminus j k a x)) x) ∧
(∀ (delta : ℝ),
∃ Theta : SSNP.Representation 0 (fun _=>4),
      SSNP.rho Theta ≤ Real.sqrt (1+2*delta^2) ∧
      ∀ v : Fin 4 → ℝ, SSNP.netFun Theta v =
        vec4 (v 0+delta*v 1-delta*v 2) 0 0 (v 3)) ∧
(∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : ℝ) (hc : 0≤c)
    (hA : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖≤c),
∃ (p : ℕ→ℕ) (Theta : SSNP.Representation 0 p) (hin : p 0=n) (hout : p 1=m),
      SSNP.width 0 p ≤ max m n ∧ SSNP.rho Theta ≤ c ∧
      ∀ x : Fin n→ℝ,
        (fun i : Fin m=>SSNP.netFun Theta (fun j=>x (Fin.cast hin j)) (Fin.cast hout.symm i)) =
          A.mulVec x+b) ∧
(∀ (a b : ℝ),
∃ (p : ℕ→ℕ) (Theta : SSNP.Representation 0 p) (hin : p 0=1) (hout : p 1=4),
      SSNP.width 0 p ≤ 4 ∧ SSNP.rho Theta ≤ Real.sqrt (1+a^2) ∧
      ∀ x : Fin 1→ℝ,
        (fun i : Fin 4=>SSNP.netFun Theta (fun j=>x (Fin.cast hin j)) (Fin.cast hout.symm i)) =
          vec4 (a*x 0+b) 0 0 (x 0)) ∧
(∀ (b : ℝ),
∃ (p : ℕ→ℕ) (Theta : SSNP.Representation 0 p) (hin : p 0=4) (hout : p 1=1),
      SSNP.width 0 p ≤ 4 ∧ SSNP.rho Theta ≤ 1 ∧
      ∀ x : Fin 4→ℝ,
        (fun i : Fin 1=>SSNP.netFun Theta (fun j=>x (Fin.cast hin j)) (Fin.cast hout.symm i)) =
          fun _=>x 0-b) := by
  /- @proof-region region.target-node.session.503e36bdabb2eb5e begin -/
    let ssnpFixedEval {D : ℕ} {p : ℕ→ℕ} (T : SSNP.Representation D p)
        {m n : ℕ} (hi : p 0=m) (ho : p (D+1)=n) (x : Fin m→ℝ) : Fin n→ℝ :=
      fun i=>SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm i)
    have zero_univariate_max_block : ∀ (j k : ℕ) (hk : k < Kj j) (a : ℝ),
      ∃ (V1 : Matrix (Fin 5) (Fin 4) ℝ) (b1 : Fin 5 → ℝ)
        (R1 : Matrix (Fin 6) (Fin 5) ℝ) (c1 : Fin 6 → ℝ)
        (V2 : Matrix (Fin 10) (Fin 6) ℝ) (b2 : Fin 10 → ℝ)
        (W2 : Matrix (Fin 4) (Fin 10) ℝ) (b3 : Fin 4 → ℝ),
        blockRho V1 b1 R1 c1 V2 b2 W2 ≤ Real.sqrt (1 + a ^ 2) ∧
          ∀ (Ibar P N x : ℝ), 0 ≤ P → 0 ≤ N → 0 ≤ Ibar → x ∈ Set.Icc (0 : ℝ) 1 →
            blockMap V1 b1 R1 c1 V2 b2 W2 b3 (vec4 Ibar P N x) =
              vec4 Ibar (max P (qplus j k a x)) (max N (qminus j k a x)) x := statopia_math_node_3846820891_2285537d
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
  0 ≤ splitNorm Is Js W := by
      intro m n Is Js W
      classical
      unfold splitNorm
      have hmem := Finset.max_mem_insert_bot_image_coe
        ((Is.product Js).image (fun p => matOpNorm (W.submatrix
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
        (W.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl))} ≤ splitNorm Is Js W := by
      intro m n Is Js W
      classical
      apply Real.sSup_le _ (split_nonneg Is Js W)
      rintro v ⟨I,hI,J,hJ,rfl⟩
      have heq : Statlib.HighDim.MatrixAnalysis.opNorm
          (W.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)) =
          matOpNorm (W.submatrix (fun i : I => (i:Fin m)) (fun j : J => (j:Fin n))) := by
        let A : Matrix I J ℝ := fun i j => W i j
        have h := univariate_matrix_reindex (I.orderIsoOfFin rfl).toEquiv
          (J.orderIsoOfFin rfl).toEquiv A
        simpa only [Statlib.HighDim.MatrixAnalysis.opNorm,matOpNorm,A,
          Matrix.submatrix_apply, Finset.coe_orderIsoOfFin_apply] using h
      rw [heq]
      unfold splitNorm
      let S := (Is.product Js).image (fun p => matOpNorm (W.submatrix
          (fun i : {i // i ∈ p.1} => (i : Fin m)) (fun j : {j // j ∈ p.2} => (j : Fin n))))
      change _ ≤ S.max.getD 0
      have hmem : matOpNorm (W.submatrix (fun i : I => (i:Fin m)) (fun j : J => (j:Fin n))) ∈ S := by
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
    have dyadic_max_block_ssnp : ∀ (j k : ℕ) (hk : k < Kj j) (a : ℝ),
  ∃ (p : ℕ → ℕ) (Θ : SSNP.Representation 2 p) (h0 : p 0=4) (hout : p 3=4),
        SSNP.width 2 p ≤ 10 ∧ SSNP.rho Θ ≤ Real.sqrt (1+a^2) ∧
        ∀ Ibar P N x : ℝ, 0≤P → 0≤N → 0≤Ibar → x∈Set.Icc (0:ℝ) 1 →
          (fun i : Fin 4 => SSNP.netFun Θ
            (fun i => vec4 Ibar P N x (Fin.cast h0 i)) (Fin.cast hout.symm i)) =
            vec4 Ibar (max P (qplus j k a x)) (max N (qminus j k a x)) x := by
      intro j k hk a
      obtain ⟨V1,b1,R1,c1,V2,b2,W2,b3,hbudget,hfun⟩ :=
        zero_univariate_max_block j k hk a
      let p : ℕ → ℕ := fun l => if l=0 then 4 else if l=1 then 5 else if l=2 then 10 else 4
      let Θ : SSNP.Representation 2 p :=
        { W := Fin.cases V1 (Fin.cases (V2*R1) (Fin.cases W2 (fun i => Fin.elim0 i)))
          b := Fin.cases b1 (Fin.cases (V2.mulVec c1+b2) (Fin.cases b3 (fun i => Fin.elim0 i))) }
      have hfac0 : SSNP.ssnp Θ 0 ≤ splitNorm (admissibleSet V1 b1) (startSet 4) V1 := by
        exact split_factor_le (admissibleSet V1 b1) (startSet 4) V1
      have hfac1 : SSNP.ssnp Θ 1 ≤
          splitNorm (admissibleSet (V2*R1) (V2.mulVec c1+b2)) (admissibleSet V1 b1) (V2*R1) := by
        exact split_factor_le (admissibleSet (V2*R1) (V2.mulVec c1+b2)) (admissibleSet V1 b1) (V2*R1)
      have hfac2 : SSNP.ssnp Θ 2 ≤
          splitNorm (endSet 4) (admissibleSet (V2*R1) (V2.mulVec c1+b2)) W2 := by
        exact split_factor_le (endSet 4) (admissibleSet (V2*R1) (V2.mulVec c1+b2)) W2
      have hnn : ∀ l, 0≤ SSNP.ssnp Θ l := by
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
        change (∏ l : Fin 3, SSNP.ssnp Θ l) ≤ _
        rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ]
        simp only [Fin.prod_univ_zero, mul_one,Fin.succ_zero_eq_one,Fin.val_zero]
        change SSNP.ssnp Θ 0*(SSNP.ssnp Θ 1*SSNP.ssnp Θ 2) ≤ _
        dsimp only [blockRho]
        have h12 := mul_le_mul hfac1 hfac2 (hnn 2)
          (split_nonneg (admissibleSet (V2*R1) (V2.mulVec c1+b2)) (admissibleSet V1 b1) (V2*R1))
        have h012 := mul_le_mul hfac0 h12 (mul_nonneg (hnn 1) (hnn 2))
          (split_nonneg (admissibleSet V1 b1) (startSet 4) V1)
        simpa only [mul_assoc] using h012
      · intro Ibar P N x hP hN hI hx
        have h := hfun Ibar P N x hP hN hI hx
        funext i
        have hv := congrFun h i
        change SSNP.netFun Θ (vec4 Ibar P N x) i = _
        dsimp only [SSNP.netFun,SSNP.netFunAux,Θ,p]
        simp only [Fin.induction.go,Fin.induction]
        change (W2.mulVec (SSNP.reluVec
          (SSNP.affineMap (V2*R1) (V2.mulVec c1+b2)
            (SSNP.reluVec (SSNP.affineMap V1 b1 (vec4 Ibar P N x))))) i + b3 i) = _
        dsimp only [blockMap] at hv
        rw [←hv]
        congr 2
        funext t
        simp only [SSNP.reluVec,SSNP.relu,SSNP.affineMap,reluVec,relu,
          Matrix.mulVec_add,Matrix.mulVec_mulVec, Pi.add_apply, add_assoc]
        rfl
    have dyadicResetMatrix_bound : ∀ (delta : ℝ),
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (dyadicResetMatrix delta))‖ ≤
        Real.sqrt (1+2*delta^2) := by
      intro delta
      apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
      intro x
      have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
        (![1,delta,-delta] : Fin 3 → ℝ) (![x.ofLp 0,x.ofLp 1,x.ofLp 2] : Fin 3 → ℝ)
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
        Matrix.cons_val_succ,one_mul,neg_mul,neg_sq,add_zero,one_pow] at hc
      have hin : ‖x‖^2 = (x.ofLp 0)^2+(x.ofLp 1)^2+(x.ofLp 2)^2+(x.ofLp 3)^2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_succ,add_assoc]
      have hout : ‖(Matrix.toEuclideanLin (dyadicResetMatrix delta)) x‖^2 =
          (x.ofLp 0+delta*x.ofLp 1-delta*x.ofLp 2)^2+(x.ofLp 3)^2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Matrix.ofLp_toEuclideanLin_apply,dyadicResetMatrix,Matrix.mulVec,dotProduct,
          Fin.sum_univ_succ,sub_eq_add_neg,add_assoc]
      have hs := Real.sq_sqrt (by positivity : (0:ℝ)≤1+2*delta^2)
      have hsq : ‖(Matrix.toEuclideanLin (dyadicResetMatrix delta)) x‖^2 ≤
          (Real.sqrt (1+2*delta^2)*‖x‖)^2 := by
        rw [mul_pow,hs,hin,hout]
        nlinarith [sq_nonneg (delta*x.ofLp 3)]
      have hb := abs_le_of_sq_le_sq hsq (by positivity : (0:ℝ)≤Real.sqrt (1+2*delta^2)*‖x‖)
      simpa only [abs_of_nonneg (norm_nonneg _)] using hb
    have ssnp_affine_rho_le : ∀ {p : ℕ → ℕ} (Theta : SSNP.Representation 0 p)
      (c : ℝ) (hc : 0≤c)
      (hA : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Theta.W 0))‖≤c),
  SSNP.rho Theta ≤ c := by
      intro p Theta c hc hA
      classical
      change (∏ j : Fin 1, SSNP.ssnp Theta j) ≤ c
      rw [Fin.prod_univ_one]
      unfold SSNP.ssnp
      apply Real.sSup_le _ hc
      rintro v ⟨I,hI,J,hJ,rfl⟩
      change I ∈ ({Finset.univ} : Finset (Finset (Fin (p 1)))) at hI
      change J ∈ ({Finset.univ} : Finset (Finset (Fin (p 0)))) at hJ
      simp only [Finset.mem_singleton] at hI hJ
      subst I; subst J
      let er := (Finset.univ.orderIsoOfFin (rfl : (Finset.univ : Finset (Fin (p 1))).card = _)).toEquiv
      let ec := (Finset.univ.orderIsoOfFin (rfl : (Finset.univ : Finset (Fin (p 0))).card = _)).toEquiv
      let er' : Fin (Finset.univ : Finset (Fin (p 1))).card ≃ Fin (p 1) :=
        er.trans ⟨Subtype.val,fun i=>⟨i,Finset.mem_univ i⟩,by intro i; rfl,by intro i; rfl⟩
      let ec' : Fin (Finset.univ : Finset (Fin (p 0))).card ≃ Fin (p 0) :=
        ec.trans ⟨Subtype.val,fun i=>⟨i,Finset.mem_univ i⟩,by intro i; rfl,by intro i; rfl⟩
      have h := univariate_matrix_reindex_le er' ec' (Theta.W 0)
      exact le_trans (by simpa [Statlib.HighDim.MatrixAnalysis.opNorm,er',ec',er,ec,
        Matrix.submatrix_apply,Finset.coe_orderIsoOfFin_apply] using h) hA
    have dyadic_reset_ssnp : ∀ (delta : ℝ),
  ∃ Theta : SSNP.Representation 0 (fun _=>4),
        SSNP.rho Theta ≤ Real.sqrt (1+2*delta^2) ∧
        ∀ v : Fin 4 → ℝ, SSNP.netFun Theta v =
          vec4 (v 0+delta*v 1-delta*v 2) 0 0 (v 3) := by
      intro delta
      let Theta : SSNP.Representation 0 (fun _=>4) :=
        {W:=fun _=>dyadicResetMatrix delta,b:=fun _=>0}
      refine ⟨Theta,?_,?_⟩
      · exact ssnp_affine_rho_le Theta _ (Real.sqrt_nonneg _)
          (dyadicResetMatrix_bound delta)
      · intro v
        funext i
        fin_cases i <;> simp [Theta,SSNP.netFun,SSNP.netFunAux,SSNP.affineMap,
          Fin.induction,Fin.induction.go,dyadicResetMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,vec4,
          sub_eq_add_neg,add_assoc]
    have univariate_affine_ssnp : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
      (b : Fin m → ℝ) (c : ℝ) (hc : 0≤c)
      (hA : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖≤c),
  ∃ (p : ℕ→ℕ) (Theta : SSNP.Representation 0 p) (hin : p 0=n) (hout : p 1=m),
        SSNP.width 0 p ≤ max m n ∧ SSNP.rho Theta ≤ c ∧
        ∀ x : Fin n→ℝ,
          (fun i : Fin m=>SSNP.netFun Theta (fun j=>x (Fin.cast hin j)) (Fin.cast hout.symm i)) =
            A.mulVec x+b := by
      intro m n A b c hc hA
      let p : ℕ→ℕ := fun i=>if i=0 then n else m
      let Theta : SSNP.Representation 0 p :=
        {W:=Fin.cases A (fun i=>Fin.elim0 i),b:=Fin.cases b (fun i=>Fin.elim0 i)}
      refine ⟨p,Theta,rfl,rfl,?_,ssnp_affine_rho_le Theta c hc hA,?_⟩
      · apply Finset.sup_le
        intro k hk
        dsimp only [p]
        split_ifs
        · exact le_max_right _ _
        · exact le_max_left _ _
      · intro x
        funext i
        change SSNP.netFun Theta x i = _
        simp [SSNP.netFun,SSNP.netFunAux,Fin.induction,Fin.induction.go,Theta,SSNP.affineMap]
    have univariate_frobenius_bound : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
      (c : ℝ) (hc : 0≤c) (hA : (∑i,∑j,(A i j)^2)≤c^2),
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖≤c := by
      intro m n A c hc hA
      apply ContinuousLinearMap.opNorm_le_bound _ hc
      intro x
      have hx : (∑ j : Fin n, x.ofLp j ^ 2) = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs,sq_abs]
      have hmv : ∀ i : Fin m, (A.mulVec x.ofLp i)^2≤(∑j,(A i j)^2)*‖x‖^2 := by
        intro i
        simpa only [Matrix.mulVec,dotProduct,hx] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun j=>A i j) x.ofLp
      have hsq : ‖(Matrix.toEuclideanLin A) x‖^2≤(c*‖x‖)^2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc (∑i:Fin m,‖((Matrix.toEuclideanLin A) x).ofLp i‖^2)
            ≤ ∑i:Fin m,(∑j,(A i j)^2)*‖x‖^2 := by
              apply Finset.sum_le_sum
              intro i hi
              rw [Real.norm_eq_abs,sq_abs,Matrix.ofLp_toEuclideanLin_apply]
              exact hmv i
          _ = (∑i,∑j,(A i j)^2)*‖x‖^2 := by rw [Finset.sum_mul]
          _ ≤ c^2*‖x‖^2 := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
          _ = (c*‖x‖)^2 := by ring
      simpa only [abs_of_nonneg (norm_nonneg _)] using
        abs_le_of_sq_le_sq hsq (mul_nonneg hc (norm_nonneg _))
    have univariate_init_ssnp : ∀ (a b : ℝ),
  ∃ (p : ℕ→ℕ) (Theta : SSNP.Representation 0 p) (hin : p 0=1) (hout : p 1=4),
        SSNP.width 0 p ≤ 4 ∧ SSNP.rho Theta ≤ Real.sqrt (1+a^2) ∧
        ∀ x : Fin 1→ℝ,
          (fun i : Fin 4=>SSNP.netFun Theta (fun j=>x (Fin.cast hin j)) (Fin.cast hout.symm i)) =
            vec4 (a*x 0+b) 0 0 (x 0) := by
      intro a b
      let A : Matrix (Fin 4) (Fin 1) ℝ := fun i _=> ![a,0,0,1] i
      have hA : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖≤Real.sqrt (1+a^2) := by
        apply univariate_frobenius_bound A _ (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt (by positivity)]
        simp [A,Fin.sum_univ_succ]
        ring_nf
        exact le_rfl
      obtain ⟨p,T,hi,ho,hw,hr,hf⟩ := univariate_affine_ssnp A (vec4 b 0 0 0) _ (Real.sqrt_nonneg _) hA
      refine ⟨p,T,hi,ho,hw,hr,?_⟩
      intro x
      rw [hf]
      ext i
      fin_cases i <;> simp [A,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,vec4]
    have univariate_readout_ssnp : ∀ (b : ℝ),
  ∃ (p : ℕ→ℕ) (Theta : SSNP.Representation 0 p) (hin : p 0=4) (hout : p 1=1),
        SSNP.width 0 p ≤ 4 ∧ SSNP.rho Theta ≤ 1 ∧
        ∀ x : Fin 4→ℝ,
          (fun i : Fin 1=>SSNP.netFun Theta (fun j=>x (Fin.cast hin j)) (Fin.cast hout.symm i)) =
            fun _=>x 0-b := by
      intro b
      let A : Matrix (Fin 1) (Fin 4) ℝ := fun _=> ![1,0,0,0]
      have hA : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖≤1 := by
        apply univariate_frobenius_bound A _ (by norm_num)
        norm_num [A,Fin.sum_univ_succ]
      obtain ⟨p,T,hi,ho,hw,hr,hf⟩ := univariate_affine_ssnp A (fun _=> -b) 1 (by norm_num) hA
      refine ⟨p,T,hi,ho,hw,hr,?_⟩
      intro x
      rw [hf]
      ext i
      fin_cases i <;> simp [A,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,sub_eq_add_neg]
    exact ⟨dyadic_max_block_ssnp,dyadic_reset_ssnp,univariate_affine_ssnp,univariate_init_ssnp,univariate_readout_ssnp⟩
  /- @proof-region region.target-node.session.503e36bdabb2eb5e end -/

end

end Statlib.Imported

