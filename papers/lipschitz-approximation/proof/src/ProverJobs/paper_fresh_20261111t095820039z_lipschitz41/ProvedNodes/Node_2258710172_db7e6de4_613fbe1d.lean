import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_3327436865_9a84212b_b423ffbc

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
theorem statopia_math_node_2258710172_db7e6de4 : ∀ (m n1 n2 n3 : ℕ)
    (pFun qFun rFun : Fin m → ℕ)
    (A : (j : Fin m) → Matrix (Fin (pFun j)) (Fin (qFun j)) ℝ)
    (Ab : (j : Fin m) → Fin (pFun j) → ℝ)
    (C : (j : Fin m) → Matrix (Fin (qFun j)) (Fin (rFun j)) ℝ)
    (Cb : (j : Fin m) → Fin (qFun j) → ℝ)
    (e : (Σ j : Fin m, Fin (pFun j)) ≃ Fin n1)
    (f : (Σ j : Fin m, Fin (qFun j)) ≃ Fin n2)
    (Mprev : Matrix (Fin n2) (Fin n3) ℝ)
    (bprev : Fin n2 → ℝ)
    (I : Finset (Fin n1)) (J : Finset (Fin n2)) (B : ℝ)
    (hB : 0 ≤ B)
    (hrow : ∀ (j : Fin m) (i1 i2 : Fin (qFun j)),
      (∀ q, C j i1 q = - C j i2 q) →
        ∀ a : Fin n3, Mprev (f ⟨j, i1⟩) a = - Mprev (f ⟨j, i2⟩) a)
    (hbias : ∀ (j : Fin m) (i : Fin (qFun j)), bprev (f ⟨j, i⟩) = Cb j i)
    (hI : I ∈ idxFamily ((Matrix.blockDiagonal' A).submatrix (⇑e.symm) (⇑f.symm))
        (fun a => Ab (e.symm a).1 (e.symm a).2))
    (hJ : J ∈ idxFamily Mprev bprev)
    (hblock : ∀ (j : Fin m) (Ij : Finset (Fin (pFun j))) (Jj : Finset (Fin (qFun j))),
      Ij ∈ idxFamily (A j) (Ab j) →
        Jj ∈ idxFamily (C j) (Cb j) → subOpNorm (A j) Ij Jj ≤ B),
    subOpNorm ((Matrix.blockDiagonal' A).submatrix (⇑e.symm) (⇑f.symm)) I J ≤ B := by
  /- @proof-region region.target-node.session.0b115f36f36321a7 begin -/
  classical
  intro m n1 n2 n3 pFun qFun rFun A Ab C Cb e f Mprev bprev I J B hB hrow hbias hI hJ hblock
  have hI' : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ¬ ((∀ k, ((Matrix.blockDiagonal' A).submatrix (⇑e.symm) (⇑f.symm)) i k
            = - ((Matrix.blockDiagonal' A).submatrix (⇑e.symm) (⇑f.symm)) j k)
          ∧ (fun a => Ab (e.symm a).1 (e.symm a).2) i
            = - (fun a => Ab (e.symm a).1 (e.symm a).2) j) := by
    simpa only [idxFamily, Finset.mem_filter, Finset.mem_univ, true_and] using hI
  have hJ' : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      ¬ ((∀ k, Mprev i k = - Mprev j k) ∧ bprev i = - bprev j) := by
    simpa only [idxFamily, Finset.mem_filter, Finset.mem_univ, true_and] using hJ
  have hIj : ∀ j : Fin m,
      (Finset.univ.filter (fun i : Fin (pFun j) => e ⟨j, i⟩ ∈ I)) ∈ idxFamily (A j) (Ab j) := by
    intro j
    rw [idxFamily]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro i hi i' hi' hne hcon
    rw [Finset.mem_filter] at hi hi'
    refine hI' (e ⟨j, i⟩) hi.2 (e ⟨j, i'⟩) hi'.2 (fun h => hne (by simpa using e.injective h)) ⟨?_, ?_⟩
    · intro k
      have hk : f.symm k = ⟨(f.symm k).1, (f.symm k).2⟩ := (Sigma.eta (f.symm k)).symm
      simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
      obtain ⟨j', q, hq⟩ : ∃ (j' : Fin m) (q : Fin (qFun j')), f.symm k = ⟨j', q⟩ :=
        ⟨(f.symm k).1, (f.symm k).2, hk⟩
      rw [hq]
      by_cases hj : j = j'
      · subst hj
        rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]
        exact hcon.1 q
      · rw [Matrix.blockDiagonal'_apply_ne A i q hj, Matrix.blockDiagonal'_apply_ne A i' q hj]
        simp
    · show Ab (e.symm (e ⟨j, i⟩)).1 (e.symm (e ⟨j, i⟩)).2
        = - Ab (e.symm (e ⟨j, i'⟩)).1 (e.symm (e ⟨j, i'⟩)).2
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hcon.2
  have hJj : ∀ j : Fin m,
      (Finset.univ.filter (fun q : Fin (qFun j) => f ⟨j, q⟩ ∈ J)) ∈ idxFamily (C j) (Cb j) := by
    intro j
    rw [idxFamily]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro i hi i' hi' hne hcon
    rw [Finset.mem_filter] at hi hi'
    refine hJ' (f ⟨j, i⟩) hi.2 (f ⟨j, i'⟩) hi'.2 (fun h => hne (by simpa using f.injective h)) ⟨?_, ?_⟩

    · exact hrow j i i' hcon.1
    · show bprev (f ⟨j, i⟩) = - bprev (f ⟨j, i'⟩)
      rw [hbias j i, hbias j i', hcon.2]
  exact statopia_math_node_3327436865_9a84212b m n1 n2 pFun qFun A e f I J B hB
    (fun j => hblock j _ _ (hIj j) (hJj j))
  /- @proof-region region.target-node.session.0b115f36f36321a7 end -/

end Statlib.Imported

