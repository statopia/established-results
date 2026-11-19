import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.OneDimIntermediateManual.Native.FixedDepth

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
theorem inter_one_one_dim_root_instance : ∀s : ℝ,(1:ℝ)/2+1< s →
      ∃ A c : ℝ,1≤ A ∧ 0< c ∧
        ∀J : ℕ,1≤ J → ∀f : (Fin 1→ℝ)→ℝ,f∈HolderClass 1 s 1 →
          ∀r : ℕ,1≤ r → r≤ min 1 (Nat.ceil s-1) →
            ∀L : ℕ,A*((2:ℝ)^J)^1≤(L:ℝ) →
              ∃Phi : (Fin 1→ℝ)→ℝ,
                Phi∈Statlib.Imported.SSNN 1 (Wd 1) L (Gds 1 s) ∧
                sSup {t : ℝ | ∃x∈unitCube 1,t=|Phi x-TKr r (2^J) f x|}≤
                  (2:ℝ)^(3*1+2)*(Nd 1:ℝ)*(((2:ℝ)^J)^r)⁻¹*
                    (2:ℝ)^(-(c*(L:ℝ)/(((J:ℝ)+2)^(1-1)))) := by
  /- @proof-region region.native.InterOne.RootInstance begin -/
  classical
  intro s hs
  refine ⟨16,1,by norm_num,by norm_num,?_⟩
  intro J hJ f hf r hr hrmax L hL
  have hr1 : r=1 := by have hh:=hrmax.trans (Nat.min_le_left _ _);omega
  subst r
  have hL' : (16:ℝ)*(2:ℝ)^J≤(L:ℝ) := by simpa only [pow_one] using hL
  obtain ⟨Phi,hPhi,hErr⟩ := inter_one_one_dim_fixed_depth s (by linarith) J hJ f hf L hL'
  refine ⟨Phi,hPhi,?_⟩
  convert hErr using 1 <;> norm_num [Nd]
  /- @proof-region region.native.InterOne.RootInstance end -/
end
end Statlib.Imported

