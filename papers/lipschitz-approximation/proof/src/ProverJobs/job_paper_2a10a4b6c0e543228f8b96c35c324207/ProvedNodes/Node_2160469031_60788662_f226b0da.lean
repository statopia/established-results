import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2453863403_4f35538b_9bdfa285
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3533089659_8576ca8f_8cda003f

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207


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
theorem statopia_math_node_2160469031_60788662 : ∀d : ℕ,2≤d→∃ A : ℝ,1≤A ∧ ∃c : ℝ,0<c ∧
    ∀s : ℝ,(d:ℝ)/2+1<s→∃C : ℝ,0<C ∧ ∃G : ℝ,1≤G ∧
    ∀J : ℕ,1≤J→∀f,LNN.holderClass d s 1 f→∀L : ℕ,A*((2:ℝ)^J)^d≤(L:ℝ)→
      ∃N : LNN.FNNRep d L,N.width≤W0 d ∧ N.rho≤G ∧
        LNN.supNormOn (LNN.cube d) (fun x=>N.toFun x-interp0 d (2^J) f x)≤
          C*Real.rpow 2 (-((c*(L:ℝ))/((J:ℝ)+1)^d)) := by
  /- @proof-region region.target-node.session.695a4136d2e89efa begin -/
  classical
  have zero_J_succ_le_pow : ∀ (J : ℕ),
    J+1≤2^J := by
    intro J
    induction J with
    | zero=>norm_num
    | succ J ih=>rw [pow_succ];omega
  classical
  intro d hd
  obtain ⟨B,hB,hasm⟩ := statopia_math_node_2453863403_4f35538b d hd
  have hB0 : 0<B := by linarith
  refine ⟨4*B,by linarith,1/B,by positivity,?_⟩
  intro s hs
  have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hz : 0<zetaExp d s := by
    unfold zetaExp
    apply mul_pos (by norm_num)
    apply lt_min (by norm_num)
    exact div_pos (by linarith) hd0
  obtain ⟨C,G,hC,hG,hbuild⟩ := hasm s hs (zetaExp d s/2) (by positivity) (by linarith)
  refine ⟨4*C,by positivity,G,hG,?_⟩
  intro J hJ f hf L hL
  let T : ℝ := ((J:ℝ)+1)^d
  let K : ℝ := ((2:ℝ)^J)^d
  let M := Nat.floor ((L:ℝ)/(2*B*T))
  have hT : 0<T := by dsimp [T];positivity
  have hTK : T≤K := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast zero_J_succ_le_pow J
  obtain ⟨hM,hbudget,herr⟩ := statopia_math_node_3533089659_8576ca8f B T K (L:ℝ) hB0 hT hTK hL
  obtain ⟨N,hw,hr,he⟩ := (hbuild J M hJ (by omega) f hf).2 L (by
    dsimp [M,T,K] at *
    nlinarith [hbudget])
  refine ⟨N,hw,hr,he.trans ?_⟩
  have heq : (L:ℝ)/(B*T)=((1/B)*(L:ℝ))/T := by field_simp
  have hh := mul_le_mul_of_nonneg_left herr hC.le
  rw [heq] at hh
  simpa only [M,T,mul_assoc,mul_left_comm,mul_comm] using hh
  /- @proof-region region.target-node.session.695a4136d2e89efa end -/

end

end Statlib.Imported

