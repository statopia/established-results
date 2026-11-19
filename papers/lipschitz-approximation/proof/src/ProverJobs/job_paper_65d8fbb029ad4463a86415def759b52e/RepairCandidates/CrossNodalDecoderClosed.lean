import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SafeCrossTentGeometry
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.NodalStateDecoder

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace LipschitzIntermediateRepair
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LipschitzIntermediateRepair then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LipschitzIntermediateRepair))
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported (tent mesh levK)

theorem safe_cross_nodal_state_decoder_closed (d:ℕ) (ell:Fin d→ℕ) (i:Fin d) (x:ℝ)
    (hx:x∈Set.Icc (0:ℝ) 1) (Y:Fin 2→ℝ)
    (hY:∀g:Fin 2,Y g=(mesh ell i)^(1/2:ℝ)*∑a:Fin (levK ell i),
      if (a:ℕ)%2=(g:ℕ) then tent ell i a x else 0) :
    let R:ℕ→Fin 2→ℝ→ℝ:=fun K e x=>∑j:Fin (K+1),
      if (j:ℕ)%2=(e:ℕ) then max (1-|((K:ℝ)*x)-(j:ℝ)|) 0 else 0
    let B:ℝ:=(mesh ell i)^(3/2:ℝ)/2
    let S:ℝ:=Y 0+Y 1
    0 < B ∧ S∈Set.Icc 0 B ∧
    R (2*levK ell i) 1 x=S/B ∧
    R (2*levK ell i) 0 x=(B-S)/B ∧
    max (R (2*levK ell i) 0 x) (R (2*levK ell i) 1 x)=max (B-S) S/B := by
  intro R B S
  have hh:0 < mesh ell i:=by unfold mesh levK;positivity
  have hN:0 < levK ell i:=by unfold levK;positivity
  have hB:B=((mesh ell i)^(1/2:ℝ))*(mesh ell i)/2:=by
    dsimp only[B]
    rw[show (3/2:ℝ)=(1/2:ℝ)+1 by norm_num,Real.rpow_add hh,Real.rpow_one]
  have hy:∀gam:Fin 2,Y gam=(((levK ell i:ℕ):ℝ)⁻¹)^(1/2:ℝ)*
      ∑a:Fin (levK ell i),if (a:ℕ)%2=(gam:ℕ) then
        max ((((levK ell i:ℕ):ℝ)⁻¹)/2-|x-((a:ℝ)+1/2)*(((levK ell i:ℕ):ℝ)⁻¹)|) 0 else 0:=by
    intro gam
    rw[hY gam]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    split_ifs
    · rw[safe_cross_tent_eq_vTentLvl]
      unfold Statlib.Imported.vTentLvl Statlib.Imported.vTent
      rw[zpow_neg,zpow_natCast]
      simp only[levK,Nat.cast_pow,Nat.cast_ofNat]
    · rfl
  have hd:=nodal_state_decoder (levK ell i) hN x hx Y hy
  dsimp only at hd
  have hB':B=(((levK ell i:ℕ):ℝ)⁻¹)^(1/2:ℝ)*(((levK ell i:ℕ):ℝ)⁻¹)/2:=by simpa only[mesh] using hB
  rw[←hB'] at hd
  change 0 < B ∧ 0 ≤ S ∧ S ≤ B ∧ _ at hd
  exact ⟨hd.1,⟨hd.2.1,hd.2.2.1⟩,hd.2.2.2⟩
end LipschitzIntermediateRepair
#print axioms LipschitzIntermediateRepair.safe_cross_nodal_state_decoder_closed

