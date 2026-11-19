import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_3167915390_0cbf766d_c2e03e52
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_941bf1ae4dae4d2c9a97

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1668152196_d85343bd : ∀ (d L : ℕ) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (M : PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep d L)
    (N : LNN.FNNRep d L)
    (hN : N = ⟨M.p, M.hp_pos, M.hp_zero, M.hp_last, M.W, M.b⟩),
    LNN.FNNRep.rho N ≤
      PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep.rho M := by
  /- @proof-region region.target-node.session.9f795f4a722b482d begin -/
  intro d L hd hL M N hN
  rw [hN]
  have hidx : ∀ {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
      idxFamily W b
        = PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.admissibleRows W b := by
    intro m n W b
    simp only [idxFamily,
      PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.admissibleRows]
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.subset_univ]
    constructor
    · intro h i hi j hj hij hD
      have hD' : (W i, b i) = (-W j, -b j) := hD
      rw [Prod.mk.injEq] at hD'
      exact h i hi j hj hij ⟨fun k => congrFun hD'.1 k, hD'.2⟩
    · intro h i hi j hj hij hC
      obtain ⟨h1, h2⟩ := hC
      exact h i hi j hj hij (by
        have hpair : (W i, b i) = (-W j, -b j) := by
          rw [Prod.mk.injEq]
          exact ⟨funext h1, h2⟩
        exact hpair)
  have hsub : ∀ {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m))
      (J : Finset (Fin n)),
      subOpNorm W I J
        = PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.subOpNorm W I J := by
    intro m n W I J
    exact statopia_math_node_3167915390_0cbf766d m n W I J
  have hrowAbove : ∀ x ≤ L,
      (⟨M.p, M.hp_pos, M.hp_zero, M.hp_last, M.W, M.b⟩ : LNN.FNNRep d L).vertexFam (x + 1)
        = M.rowFamAbove x := by
    intro x hx
    simp only [vertexFam,
      PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep.rowFamAbove]
    by_cases h : x + 1 = L + 1
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      simp only [vertexFamAux, hidx]
  have hrow : ∀ x ≤ L,
      (⟨M.p, M.hp_pos, M.hp_zero, M.hp_last, M.W, M.b⟩ : LNN.FNNRep d L).vertexFam x
        = M.rowFam x := by
    intro x hx
    cases x with
    | zero =>
        simp only [vertexFam,
          PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep.rowFam]
        rw [if_neg (by omega : ¬((0 : ℕ) = L + 1)), dif_pos trivial]
        simp only [vertexFamAux]
    | succ k =>
        simp only [vertexFam,
          PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep.rowFam]
        rw [if_neg (by omega : ¬(k + 1 = L + 1)), dif_neg (by omega : ¬(k + 1 = 0))]
        simp only [vertexFamAux, hidx]
        exact rfl
  have hlayer : ∀ x ≤ L,
      (⟨M.p, M.hp_pos, M.hp_zero, M.hp_last, M.W, M.b⟩ : LNN.FNNRep d L).ssnpLayer x
        = M.ssnpLayer x := by
    intro x hx
    simp only [ssnpLayer,
      PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep.ssnpLayer,
      hrowAbove x hx, hrow x hx, hsub]
  have hrho : (⟨M.p, M.hp_pos, M.hp_zero, M.hp_last, M.W, M.b⟩ : LNN.FNNRep d L).rho = M.rho := by
    simp only [rho,
      PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep.rho]
    refine Finset.prod_congr rfl ?_
    intro x hx
    exact hlayer x (by simp only [Finset.mem_range] at hx; omega)
  exact le_of_eq hrho
  /- @proof-region region.target-node.session.9f795f4a722b482d end -/

end Statlib.Imported

