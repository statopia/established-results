import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2959277430_e650272c_e971089a
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3373486820_4fde09ff_08ab4bfe
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_4152630410_666a1a09_8d4645dc
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_460137566_500ad6b9_9b114c23
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207





open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator.ReluNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator.ReluNet))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator.ReluNet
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
theorem statopia_math_node_2305850881_02f78aea : ∀ (d K : ℕ) (N : LNN.FNNRep d K) (hK : 1 ≤ K) (C : ℝ) (hC : 0 < C) (hrho : N.rho ≤ C) (hnc : ∃ x y : Fin d → ℝ, N.toFun x ≠ N.toFun y),
    ∃ (p : ℕ → ℕ) (T : SSNP.Representation (K+1) p)
      (hin : p 0 = N.p 0+1) (hout : p (K+2) = N.p 0+1),
      SSNP.width (K+1) p ≤ N.width + d + 1 ∧
      SSNP.rho T ≤ 1+C ∧
      ∀ (v : Fin (N.p 0+1) → ℝ), (∀j,0≤v j) →
        0 ≤ v 0 + N.toFun (fun k => v (Fin.succ (Fin.cast N.hp_zero.symm k))) →
        ∀ i : Fin (N.p 0+1),
          SSNP.netFun T (fun j => v (Fin.cast hin j)) (Fin.cast hout.symm i) =
            Fin.cases (v 0 + N.toFun (fun k => v (Fin.succ (Fin.cast N.hp_zero.symm k))))
              (fun k => v (Fin.succ k)) i := by
  /- @proof-region region.target-node.session.cb8345cdde0dd3b3 begin -/
  intro d K N hK C hC hrho hnc
  classical
  have htransport : ∀ (m n : ℕ) (h : m=n) (a : Fin m), (h ▸ a : Fin n)=Fin.cast h a := by
    intro m n h a
    subst n
    rfl
  obtain ⟨R,hRval,hRrho⟩ := statopia_math_node_460137566_500ad6b9 d K N
  have hRfun : ∀ x : Fin d → ℝ,
      R.eval N.hp_last (fun j => x (Fin.cast N.hp_zero j)) = N.toFun x := by
    intro x
    rw [hRval]
    congr 1
  have hRnc : ∃ u v : Fin (N.p 0) → ℝ, R.eval N.hp_last u ≠ R.eval N.hp_last v := by
    obtain ⟨x,y,hxy⟩ := hnc
    refine ⟨(fun j => x (Fin.cast N.hp_zero j)),(fun j => y (Fin.cast N.hp_zero j)),?_⟩
    simpa only [hRfun] using hxy
  let z : Fin (N.p 0) → ℝ := fun _ => 0
  let S : ℝ := max 0 (-R.eval N.hp_last z)
  have hS : 0 ≤ S := le_max_left _ _
  have hS' : 0 ≤ S + R.eval N.hp_last z := by
    have := le_max_right 0 (-R.eval N.hp_last z)
    dsimp only [S]
    linarith
  obtain ⟨Rb,hbval,hbal⟩ :=
    statopia_math_node_3373486820_4fde09ff d K N.p R hK N.hp_last hRnc C hC (hRrho.trans hrho)
  obtain ⟨p,hin,hout,Ru,hwidth,hcomp,hbalanced,hnorm,hfull⟩ :=
    statopia_math_node_2959277430_e650272c d K N.p Rb hK N.hp_last C 1 hC zero_lt_one hbal
  obtain ⟨hcarrier,hcarriernorm⟩ := statopia_math_node_4152630410_666a1a09 (N.p 0+1) (K+1) p Ru hfull
  let T : SSNP.Representation (K+1) p := ⟨Ru.W,Ru.b⟩
  have hvalRb : ∀ u : Fin (N.p 0) → ℝ,
      Rb.eval N.hp_last u = N.toFun (fun k => u (Fin.cast N.hp_zero.symm k)) := by
    intro u
    rw [hbval,hRval]
  refine ⟨p,T,hin,hout,?_,?_,?_⟩
  · apply Finset.sup_le
    intro l hl
    have hl' : l ≤ K+2 := by have := Finset.mem_range.mp hl; omega
    by_cases h0 : l=0
    · subst l
      rw [hin,N.hp_zero]
      omega
    · by_cases ho : l=K+2
      · subst l
        rw [hout,N.hp_zero]
        omega
      · have he : 1 ≤ l ∧ l ≤ K+1 := by omega
        have hw := hwidth l he.1 he.2
        have hp : N.p l ≤ N.width := Finset.le_sup (Finset.mem_range.mpr (show l<K+2 by omega))
        rw [N.hp_zero] at hw
        omega
  · exact hcarriernorm.trans (by simpa only [one_mul] using hnorm)
  · intro v hv hsum i
    have hs' : 0 ≤ v 0 + 1 * Rb.eval N.hp_last (fun j => v (Fin.succ j)) := by
      simpa only [one_mul,hvalRb] using hsum
    have hh := hcomp v hv hs' (Fin.cast hout.symm i)
    have hc := congrFun (hcarrier (fun j => v (Fin.cast hin j))) (Fin.cast hout.symm i)
    change SSNP.netFun T _ _ = _ at hc
    rw [hc]
    convert hh using 1
    · apply congrArg₂ (Ru.output)
      · funext j
        rw [htransport]
      · rfl
    · simp only [htransport, Fin.cast_trans, Fin.cast_refl]
      simp only [ReluNet.updateFun,one_mul,hvalRb,id_eq]
      congr 2 <;> apply Fin.ext <;> simp
  /- @proof-region region.target-node.session.cb8345cdde0dd3b3 end -/

end

end Statlib.Imported

