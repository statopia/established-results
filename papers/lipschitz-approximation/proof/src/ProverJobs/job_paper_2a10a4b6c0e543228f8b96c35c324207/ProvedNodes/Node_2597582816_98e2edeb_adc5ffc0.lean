import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2372796060_d1546f09_fe252226
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2726035504_0851402a_bfceae1b
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2971623466_fe6ba726_474f8c21
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3023446305_6d4c945c_ad94cbec
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3810702606_e7da5aa6_30fb9d76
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
theorem statopia_math_node_2597582816_98e2edeb : ∀ (b slope : ℝ) (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ)
    (J : ℕ) (hJ : 1≤J) (L : ℕ) (hDL : 2*2^J-2≤L),
∃ R : LNN.FNNRep 1 L, R.width≤10 ∧
      R.rho≤Real.sqrt (1+slope^2)*(∏j∈Finset.range J,
        Real.sqrt (1+2*(delta j)^2)*(∏k∈Finset.range (Kj j),Real.sqrt (1+(a j k)^2))) ∧
      ∀x∈unitCube 1,R.toFun x=b+slope*x 0+∑j∈Finset.range J,dyadicLevelValue a delta j (x 0) := by
  /- @proof-region region.target-node.session.aba556ad8341ce06 begin -/
    let ssnpFixedEval {D : ℕ} {p : ℕ→ℕ} (T : SSNP.Representation D p)
        {m n : ℕ} (hi : p 0=m) (ho : p (D+1)=n) (x : Fin m→ℝ) : Fin n→ℝ :=
      fun i=>SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm i)
    have statopia_math_node_2971623466_fe6ba726 : ∀ (m n k D1 D2 W1 W2 : ℕ) (p1 p2 : ℕ→ℕ)
      (T1 : SSNP.Representation D1 p1) (T2 : SSNP.Representation D2 p2)
      (hi1 : p1 0=m) (ho1 : p1 (D1+1)=n) (hi2 : p2 0=n) (ho2 : p2 (D2+1)=k)
      (hw1 : SSNP.width D1 p1≤W1) (hw2 : SSNP.width D2 p2≤W2),
  ∃ (p : ℕ→ℕ) (T : SSNP.Representation (D1+D2) p)
        (hi : p 0=m) (ho : p (D1+D2+1)=k),
        SSNP.width (D1+D2) p≤ max W1 W2 ∧
        SSNP.rho T≤SSNP.rho T2*SSNP.rho T1 ∧
        ∀x,ssnpFixedEval T hi ho x=ssnpFixedEval T2 hi2 ho2 (ssnpFixedEval T1 hi1 ho1 x) := Statlib.Imported.statopia_math_node_2971623466_fe6ba726
    have univariate_init_ssnp : ∀ (a b : ℝ),
  ∃ (p : ℕ→ℕ) (Theta : SSNP.Representation 0 p) (hin : p 0=1) (hout : p 1=4),
        SSNP.width 0 p ≤ 4 ∧ SSNP.rho Theta ≤ Real.sqrt (1+a^2) ∧
        ∀ x : Fin 1→ℝ,
          (fun i : Fin 4=>SSNP.netFun Theta (fun j=>x (Fin.cast hin j)) (Fin.cast hout.symm i)) =
            vec4 (a*x 0+b) 0 0 (x 0) := statopia_math_node_3023446305_6d4c945c.2.2.2.1
    have univariate_readout_ssnp : ∀ (b : ℝ),
  ∃ (p : ℕ→ℕ) (Theta : SSNP.Representation 0 p) (hin : p 0=4) (hout : p 1=1),
        SSNP.width 0 p ≤ 4 ∧ SSNP.rho Theta ≤ 1 ∧
        ∀ x : Fin 4→ℝ,
          (fun i : Fin 1=>SSNP.netFun Theta (fun j=>x (Fin.cast hin j)) (Fin.cast hout.symm i)) =
            fun _=>x 0-b := statopia_math_node_3023446305_6d4c945c.2.2.2.2
    have dyadic_chain_ssnp : ∀ (b slope : ℝ) (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ)
      (J : ℕ) (hJ : 1≤J),
  ∃ (D : ℕ) (p : ℕ→ℕ) (Theta : SSNP.Representation D p)
        (hin : p 0=4) (hout : p (D+1)=4) (B : ℝ),
        D=2*2^J-2 ∧ SSNP.width D p≤10 ∧
        SSNP.rho Theta≤∏j∈Finset.range J,
          Real.sqrt (1+2*(delta j)^2)*(∏k∈Finset.range (Kj j),Real.sqrt (1+(a j k)^2)) ∧
        ∀ x : ℝ, x∈Set.Icc (0:ℝ) 1 →
          (fun i:Fin 4=>SSNP.netFun Theta
            (fun k=>vec4 (b+B+slope*x) 0 0 x (Fin.cast hin k)) (Fin.cast hout.symm i)) =
            vec4 (b+B+slope*x+∑j∈Finset.range J,dyadicLevelValue a delta j x) 0 0 x := statopia_math_node_2372796060_d1546f09
    have dyadic_chain_FNN : ∀ (b slope : ℝ) (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ)
      (J : ℕ) (hJ : 1≤J) (L : ℕ) (hDL : 2*2^J-2≤L),
  ∃ R : LNN.FNNRep 1 L, R.width≤10 ∧
        R.rho≤Real.sqrt (1+slope^2)*(∏j∈Finset.range J,
          Real.sqrt (1+2*(delta j)^2)*(∏k∈Finset.range (Kj j),Real.sqrt (1+(a j k)^2))) ∧
        ∀x∈unitCube 1,R.toFun x=b+slope*x 0+∑j∈Finset.range J,dyadicLevelValue a delta j (x 0) := by
      intro b slope a delta J hJ L hDL
      obtain ⟨D,p,T,hi,ho,B,hD,hw,hr,hf⟩ := dyadic_chain_ssnp b slope a delta J hJ
      subst D
      obtain ⟨pi,Ti,hii,hoi,hwi,hri,hfi⟩ := univariate_init_ssnp slope (b+B)
      obtain ⟨po,To,hio,hoo,hwo,hro,hfo⟩ := univariate_readout_ssnp B
      have tmp := statopia_math_node_2971623466_fe6ba726 1 4 4 0 (2*2^J-2) 4 10 pi p Ti T hii hoi hi ho hwi hw
      simp only [max_eq_right (by norm_num : 4≤10)] at tmp
      obtain ⟨p1,T1,hi1,ho1,hw1,hr1,hf1⟩ := tmp
      have tmp := statopia_math_node_2971623466_fe6ba726 1 4 1 (0+(2*2^J-2)) 0 10 4 p1 po T1 To hi1 ho1 hio hoo hw1 hwo
      simp only [max_eq_left (by norm_num : 4≤10)] at tmp
      obtain ⟨p2,T2,hi2,ho2,hw2,hr2,hf2⟩ := tmp
      obtain ⟨R,hRw,hRrho,hRv⟩ := statopia_math_node_2726035504_0851402a 1 ((0+(2*2^J-2))+0) L 10 (by norm_num) (by norm_num) p2 T2 hi2 ho2 hw2 (by simpa using hDL)
      have hrT : 0≤SSNP.rho T := by
        unfold SSNP.rho
        apply Finset.prod_nonneg
        intro l hl
        unfold SSNP.ssnp
        apply Real.sSup_nonneg
        rintro v ⟨I,_,K,_,rfl⟩
        exact norm_nonneg _
      have hrT1 : 0≤SSNP.rho T1 := by
        unfold SSNP.rho
        apply Finset.prod_nonneg
        intro l hl
        unfold SSNP.ssnp
        apply Real.sSup_nonneg
        rintro v ⟨I,_,K,_,rfl⟩
        exact norm_nonneg _
      refine ⟨R,hRw,?_,?_⟩
      · apply hRrho.trans
        apply hr2.trans
        calc SSNP.rho To*SSNP.rho T1≤1*SSNP.rho T1 := mul_le_mul_of_nonneg_right hro hrT1
          _ ≤ SSNP.rho T*SSNP.rho Ti := by simpa using hr1
          _ ≤ (∏j∈Finset.range J,Real.sqrt (1+2*(delta j)^2)*(∏k∈Finset.range (Kj j),Real.sqrt (1+(a j k)^2)))*
              Real.sqrt (1+slope^2) := mul_le_mul hr hri (by
                unfold SSNP.rho; apply Finset.prod_nonneg; intro l hl; unfold SSNP.ssnp
                apply Real.sSup_nonneg; rintro v ⟨I,_,K,_,rfl⟩; exact norm_nonneg _) (by positivity)
          _ = _ := mul_comm _ _
      · intro x hx
        have hxx : x 0∈Set.Icc (0:ℝ) 1  := ⟨hx.1 0,hx.2 0⟩
        have hinit : ssnpFixedEval Ti hii hoi x=vec4 (b+B+slope*x 0) 0 0 (x 0) := by
          rw [show ssnpFixedEval Ti hii hoi x=vec4 (slope*x 0+(b+B)) 0 0 (x 0) from hfi x]
          congr 1
          ring
        have hchain : ssnpFixedEval T hi ho (vec4 (b+B+slope*x 0) 0 0 (x 0))=
            vec4 (b+B+slope*x 0+∑j∈Finset.range J,dyadicLevelValue a delta j (x 0)) 0 0 (x 0) := hf (x 0) hxx
        have hxLNN : x∈LNN.cube 1 := by
          intro i hi
          exact ⟨hx.1 i,hx.2 i⟩
        rw [hRv x hxLNN]
        change ssnpFixedEval T2 hi2 ho2 x 0 = _
        rw [hf2,hf1,hinit,hchain]
        change ssnpFixedEval To hio hoo _ 0 = _
        rw [show ssnpFixedEval To hio hoo _=fun _=>
          (vec4 (b+B+slope*x 0+∑j∈Finset.range J,dyadicLevelValue a delta j (x 0)) 0 0 (x 0)) 0-B from hfo _]
        simp only [vec4,Matrix.cons_val_zero]
        ring
    exact dyadic_chain_FNN
  /- @proof-region region.target-node.session.aba556ad8341ce06 end -/

end

end Statlib.Imported

