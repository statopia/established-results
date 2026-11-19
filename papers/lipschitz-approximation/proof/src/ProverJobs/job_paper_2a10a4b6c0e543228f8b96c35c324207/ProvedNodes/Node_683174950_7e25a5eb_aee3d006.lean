import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1724977653_0ba523d2_c5180107


import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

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
theorem statopia_math_node_683174950_7e25a5eb : ∀ (s : ℝ) (hs : 3 / 2 < s),
    ∃ G : ℝ, 1 ≤ G ∧
      ∀ (f : (Fin 1 → ℝ) → ℝ), LNN.holderClass 1 s 1 f →
        ∀ (J : ℕ), 1 ≤ J → ∀ (L : ℕ), 2 * 2 ^ J - 2 ≤ L →
          ∃ R : LNN.FNNRep 1 L,
            (∀ n : ℕ, n ≤ L + 1 → R.p n ≤ 10) ∧
              R.width ≤ W0 1 ∧
                R.rho ≤ G ∧
                  (∀ x ∈ unitCube 1, R.toFun x = interp0 1 (2 ^ J) f x) ∧
                    LNN.supNormOn (unitCube 1)
                      (fun x => R.toFun x - interp0 1 (2 ^ J) f x) = 0 := by
  /- @proof-region region.target-node.session.795fccce81d759b2 begin -/
  intro s hs
  obtain ⟨G,hG,hnet⟩ := statopia_math_node_1724977653_0ba523d2 s hs
  refine ⟨G,hG,?_⟩
  intro f hf J hJ L hDL
  obtain ⟨R,hw,hr,hp,he⟩ := hnet f hf J hJ L hDL
  refine ⟨R,hp,hw,hr,he,?_⟩
  unfold LNN.supNormOn
  have hz : (fun _ : Fin 1 => (0:ℝ))∈unitCube 1 := ⟨fun _=>le_rfl,fun _=>zero_le_one⟩
  have hi : (fun x=>|R.toFun x-interp0 1 (2^J) f x|) '' unitCube 1 = {(0:ℝ)} := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      simp [he x hx]
    · intro hy
      have hy0 : y=0 := by simpa using hy
      subst y
      refine ⟨fun _=>0,hz,?_⟩
      simp [he _ hz]
  rw [hi]
  simp
  /- @proof-region region.target-node.session.795fccce81d759b2 end -/

end

end Statlib.Imported

