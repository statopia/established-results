import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1486206162_ae6163a2_fe669680
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1944175759_bbbc8ae0_0ea6e48c
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2549887494_41915e8c_027f5e9e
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
theorem statopia_math_node_2372796060_d1546f09 : ∀ (b slope : ℝ) (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ)
    (J : ℕ) (hJ : 1≤J),
∃ (D : ℕ) (p : ℕ→ℕ) (Theta : SSNP.Representation D p)
      (hin : p 0=4) (hout : p (D+1)=4) (B : ℝ),
      D=2*2^J-2 ∧ SSNP.width D p≤10 ∧
      SSNP.rho Theta≤∏j∈Finset.range J,
        Real.sqrt (1+2*(delta j)^2)*(∏k∈Finset.range (Kj j),Real.sqrt (1+(a j k)^2)) ∧
      ∀ x : ℝ, x∈Set.Icc (0:ℝ) 1 →
        (fun i:Fin 4=>SSNP.netFun Theta
          (fun k=>vec4 (b+B+slope*x) 0 0 x (Fin.cast hin k)) (Fin.cast hout.symm i)) =
          vec4 (b+B+slope*x+∑j∈Finset.range J,dyadicLevelValue a delta j x) 0 0 x := by
  /- @proof-region region.target-node.session.5df14184a4efc1f2 begin -/
    let ssnpFixedEval {D : ℕ} {p : ℕ→ℕ} (T : SSNP.Representation D p)
        {m n : ℕ} (hi : p 0=m) (ho : p (D+1)=n) (x : Fin m→ℝ) : Fin n→ℝ :=
      fun i=>SSNP.netFun T (fun j=>x (Fin.cast hi j)) (Fin.cast ho.symm i)
    have dyadic_chain_nonnegative : ∀ (b slope : ℝ) (a : ℕ→ℕ→ℝ) (delta : ℕ→ℝ)
      (J n : ℕ) (hn : n≤J) (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1),
  0≤dyadicChainValue b slope (dyadicChainShift b slope a delta J) a delta n x := statopia_math_node_1944175759_bbbc8ae0.2.2
    have dyadic_level_reset_ssnp : ∀ (j : ℕ) (a : ℕ→ℝ) (delta : ℝ),
  ∃ (D : ℕ) (p : ℕ→ℕ) (Theta : SSNP.Representation D p)
        (hin : p 0=4) (hout : p (D+1)=4),
        D=2*Kj j ∧ SSNP.width D p≤10 ∧
        SSNP.rho Theta ≤ Real.sqrt (1+2*delta^2)*(∏k∈Finset.range (Kj j),Real.sqrt (1+(a k)^2)) ∧
        ∀ Ibar x : ℝ, 0≤Ibar → x∈Set.Icc (0:ℝ) 1 →
          (fun i:Fin 4=>SSNP.netFun Theta
            (fun k=>vec4 Ibar 0 0 x (Fin.cast hin k)) (Fin.cast hout.symm i)) =
            vec4 (Ibar+delta*(∑k∈Finset.range (Kj j),a k*max (taujk j k x) 0)) 0 0 x := statopia_math_node_2549887494_41915e8c.2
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
            vec4 (b+B+slope*x+∑j∈Finset.range J,dyadicLevelValue a delta j x) 0 0 x := by
      intro b slope a delta J hJ
      classical
      choose D p T hi ho hD hw hr hv using fun j : ℕ=>dyadic_level_reset_ssnp j (a j) (delta j)
      let block : ℕ→(Σ D:ℕ,Σ p:ℕ→ℕ,SSNP.Representation D p) := fun j=>⟨D j,p j,T j⟩
      let L := (List.range J).map block
      let B := dyadicChainShift b slope a delta J
      have hend : ∀ Q∈L,Q.2.1 0=4 ∧ Q.2.1 (Q.1+1)=4 := by
        intro Q hQ
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hQ
        exact ⟨hi j,ho j⟩
      have hwide : ∀Q∈L,SSNP.width Q.1 Q.2.1≤10 := by
        intro Q hQ
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hQ
        exact hw j
      have hne : L≠[] := by simp [L,List.map_eq_nil_iff,show J≠0 by omega]
      obtain ⟨D',p',T',hin,hout,hdepth,hwidth,hnorm,hval⟩ := statopia_math_node_1486206162_ae6163a2 4 10 L hne hend hwide
      let step : (Fin 4→ℝ)→(Σ D:ℕ,Σ p:ℕ→ℕ,SSNP.Representation D p)→(Fin 4→ℝ) :=
        fun x Q=>if h : Q.2.1 0=4 ∧ Q.2.1 (Q.1+1)=4 then
          fun i=>SSNP.netFun Q.2.2 (fun j=>x (Fin.cast h.1 j)) (Fin.cast h.2.symm i)
          else x
      have hstep : ∀ j Ibar x, 0≤Ibar → x∈Set.Icc (0:ℝ) 1 →
          step (vec4 Ibar 0 0 x) (block j)=
            vec4 (Ibar+dyadicLevelValue a delta j x) 0 0 x := by
        intro j Ibar x hI hx
        simpa only [step,block,dif_pos (show p j 0=4 ∧ p j (D j+1)=4 from ⟨hi j,ho j⟩),
          dyadicLevelValue] using hv j Ibar x hI hx
      have hfold : ∀ n,n≤J→∀x:ℝ,x∈Set.Icc (0:ℝ) 1→
          (((List.range n).map block).foldl step (vec4 (b+B+slope*x) 0 0 x)) =
            vec4 (dyadicChainValue b slope B a delta n x) 0 0 x := by
        intro n
        induction n with
        | zero => intro hn x hx; simp [dyadicChainValue]
        | succ n ih =>
          intro hn x hx
          rw [List.range_succ,List.map_append,List.foldl_append,ih (by omega) x hx]
          simp only [List.map_singleton,List.foldl_cons,List.foldl_nil]
          rw [hstep n _ x (dyadic_chain_nonnegative b slope a delta J n (by omega) x hx) hx]
          apply congrArg (fun y=>vec4 y 0 0 x)
          change (b+B+slope*x+∑j∈Finset.range n,dyadicLevelValue a delta j x)+
            dyadicLevelValue a delta n x = b+B+slope*x+∑j∈Finset.range (n+1),dyadicLevelValue a delta j x
          rw [Finset.sum_range_succ]
          ring
      have hdepthsum : ∀n, (((List.range n).map block).map (fun Q=>Q.1)).sum+2=2*2^n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,
            pow_succ]
          change (((List.range n).map block).map (fun Q=>Q.1)).sum+D n+2=2*(2^n*2)
          rw [hD]
          unfold Kj
          omega
      have hprod : ∀n, (((List.range n).map block).map (fun Q=>SSNP.rho Q.2.2)).prod≤
          ∏j∈Finset.range n,Real.sqrt (1+2*(delta j)^2)*(∏k∈Finset.range (Kj j),Real.sqrt (1+(a j k)^2)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          simp only [List.range_succ,List.map_append,List.map_singleton,List.prod_append,List.prod_singleton,
            Finset.prod_range_succ]
          apply mul_le_mul ih (hr n) ?_ (Finset.prod_nonneg (fun _ _=>by positivity))
          unfold SSNP.rho
          apply Finset.prod_nonneg
          intro l hl
          unfold SSNP.ssnp
          apply Real.sSup_nonneg
          rintro v ⟨I,_,K,_,rfl⟩
          exact norm_nonneg _
      refine ⟨D',p',T',hin,hout,B,?_,hwidth,hnorm.trans (hprod _),?_⟩
      · have hs := hdepthsum J
        change D'=2*2^J-2
        rw [hdepth]
        change (((List.range J).map block).map (fun Q=>Q.1)).sum=2*2^J-2
        omega
      · intro x hx
        funext i
        exact (hval (vec4 (b+B+slope*x) 0 0 x) i).trans (congrFun (hfold J le_rfl x hx) i)
    exact dyadic_chain_ssnp
  /- @proof-region region.target-node.session.5df14184a4efc1f2 end -/

end

end Statlib.Imported

