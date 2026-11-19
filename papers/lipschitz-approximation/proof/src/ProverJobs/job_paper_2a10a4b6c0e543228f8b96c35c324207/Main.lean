import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

theorem paper_2a10a4b6c0e543228f8b96c35c324207 :
    ∀ d : ℕ, 1 ≤ d → ∃ A : ℝ, 1 ≤ A ∧ ∃ c : ℝ, 0 < c ∧
      ∀ s : ℝ, (d : ℝ) / 2 + 1 < s → ∃ C : ℝ, 0 < C ∧ ∃ G : ℝ, 1 ≤ G ∧
        ∀ J : ℕ, 1 ≤ J → ∀ f : (Fin d → ℝ) → ℝ, LNN.holderClass d s 1 f →
          ∀ L : ℕ, A * ((2 : ℝ) ^ J) ^ d ≤ (L : ℝ) →
            ∃ N : LNN.FNNRep d L,
              N.width ≤ W0 d ∧ N.rho ≤ G ∧
                LNN.supNormOn (LNN.cube d) (fun x => N.toFun x - interp0 d (2 ^ J) f x) ≤
                  C * Real.rpow 2 (-(c * (L : ℝ)) / ((J : ℝ) + 1) ^ d)
:= by
  /- @proof-region region.root.f3decceae4ba begin -/
  intro d hd
  by_cases h1 : d=1
  · subst d
    refine ⟨2,by norm_num,1,by norm_num,?_⟩
    intro s hs
    have hs1 : 3/2<s := by norm_num at hs ⊢;exact hs
    obtain ⟨G,hG,hnet⟩ := statopia_math_node_683174950_7e25a5eb s hs1
    refine ⟨1,by norm_num,G,hG,?_⟩
    intro J hJ f hf L hL
    have hbase : 2*2^J≤L := by
      exact_mod_cast (show (2:ℝ)*2^J≤(L:ℝ) by simpa using hL)
    obtain ⟨R,hp,hw,hr,he,hzero⟩ := hnet f hf J hJ L (by omega)
    refine ⟨R,hw,hr,?_⟩
    rw [statopia_math_node_1078507908_d411473e 1,hzero]
    simpa only [one_mul] using (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (-(1*(L:ℝ))/((J:ℝ)+1)^1))
  · simpa only [neg_div] using statopia_math_node_2160469031_60788662 d (by omega : 2≤d)
  /- @proof-region region.root.f3decceae4ba end -/

end

end Statlib.Imported

-- Paper root revision 0ee215b8-8b10-4794-b18c-d6ace374d98a

