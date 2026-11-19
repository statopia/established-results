import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1328636_5103508e_7b323bec
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2783213895_a8f65f8c_2f6cfb33
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3494797940_51a67957_d2320987
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207




open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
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
theorem statopia_math_node_2449423840_fef605f8 : ∀ (d : ℕ) (hd : 1≤d),
    ∃ beta : ℝ, 1≤beta ∧ ∀ (ι : Type) [Fintype ι]
      (B : ℕ) (R : ℝ) (hR : 0≤R)
      (N : ι → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
      (hin : ∀i,(N i).dim 0=d) (hout : ∀i,(N i).dim ((N i).depth+1)=1)
      (hw : ∀i j,j≤(N i).depth+1 → (N i).dim j≤B)
      (hr : ∀i,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct (N i)≤R),
      ∃ (D : ℕ) (F : LNN.FNNRep d D),
        F.width≤B+2^d+2*d+2 ∧
        (D:ℝ)≤∑i : ι,(beta*(1+((N i).depth:ℝ))+1) ∧
        F.rho≤(1+2*(beta*max 1 R))^(Fintype.card ι) ∧
        ∀x∈unitCube d,F.toFun x=
          ∑i : ι,(N i).eval (fun j=>x (Fin.cast (hin i) j)) (Fin.cast (hout i).symm 0) := by
  /- @proof-region region.target-node.session.3a21e05346a8437f begin -/
  have zero_cross_ssnp_transport : ∀ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN),
    ∃ Theta : SSNP.Representation T.depth T.dim,
      (∀ x : Fin (T.dim 0) → ℝ, SSNP.netFun Theta x = T.eval x) ∧
      SSNP.rho Theta = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ∧
      ∀ B : ℕ, (∀ j, j≤T.depth+1 → T.dim j≤B) → SSNP.width T.depth T.dim≤B := statopia_math_node_1328636_5103508e
  classical
  intro d hd
  obtain ⟨beta,hbeta,hconvert⟩ := statopia_math_node_2783213895_a8f65f8c d hd
  refine ⟨beta,hbeta,?_⟩
  intro ι _ B R hR N hin hout hw hr
  have build : ∀i : ι,∃ (D : ℕ) (F : LNN.FNNRep d D),
      F.width≤B+2^d+d ∧ (D:ℝ)≤beta*(1+((N i).depth:ℝ)) ∧
      F.rho≤beta*max 1 R ∧
      ∀x∈unitCube d,F.toFun x=(N i).eval
        (fun j=>x (Fin.cast (hin i) j)) (Fin.cast (hout i).symm 0) := by
    intro i
    obtain ⟨T,hTval,hTrho,hTwidth⟩ := zero_cross_ssnp_transport (N i)
    obtain ⟨D,F,hFw,hFd,hFr,hFval⟩ := hconvert B (N i).depth (N i).dim T R
      (hin i) (hout i) (hTwidth B (hw i)) hR (hTrho.trans_le (hr i))
    refine ⟨D,F,hFw,hFd,hFr,?_⟩
    intro x hx
    rw [hFval x hx]
    exact congrFun (hTval _) _
  choose K P hPw hPd hPr hPf using build
  have hb0 : 0≤beta*max 1 R := mul_nonneg (by linarith) (le_trans zero_le_one (le_max_left _ _))
  obtain ⟨D,F,hf,hw',hD,hr'⟩ := statopia_math_node_3494797940_51a67957 d hd ι K P
    (fun _=>beta*max 1 R) (fun _=>hb0) hPr 0
  refine ⟨D,F,?_,?_,?_,?_⟩
  · have hsup : (Finset.univ : Finset ι).sup (fun i=>(P i).width)≤B+2^d+d :=
      Finset.sup_le (fun i _=>hPw i)
    have h := hw'.trans (Nat.add_le_add_right (Nat.add_le_add_right hsup d) 2)
    omega
  · have hDr : (D:ℝ)≤∑i : ι,((K i:ℝ)+1) := by exact_mod_cast hD
    exact hDr.trans (Finset.sum_le_sum (fun i _=> by linarith [hPd i]))
  · simpa using hr'
  · intro x hx
    have hxL : x∈LNN.cube d := by
      intro i hi
      exact ⟨hx.1 i,hx.2 i⟩
    rw [hf x hxL,zero_add]
    exact Finset.sum_congr rfl (fun i _=>hPf i x hx)
  /- @proof-region region.target-node.session.3a21e05346a8437f end -/

end

end Statlib.Imported

