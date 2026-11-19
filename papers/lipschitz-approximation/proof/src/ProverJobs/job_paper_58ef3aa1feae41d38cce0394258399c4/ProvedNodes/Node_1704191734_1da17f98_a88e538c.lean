import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1697061030_a59862ca_637fbfda
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_4035449227_f3d83bb5_c851311e

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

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
theorem statopia_math_node_1704191734_1da17f98 : ∀ (m D dd : ℕ) (hm : 1 ≤ m) (hD : 1 ≤ D) (hdd : 1 ≤ dd)
    (Theta : SSNN) (hThetaDepth : Theta.depth = D) (hThetaDim : Theta.dim 0 = dd),
    ∃ (Pi : SSNN) (hPiDepth : Pi.depth = D)
      (hPiDim : ∀ i : ℕ, i ≤ D + 1 → Pi.dim i = m * Theta.dim i),
      SSNN.splitNormProduct Pi ≤ SSNN.splitNormProduct Theta ∧
        ∀ (x : Fin (m * dd) → ℝ) (j : Fin m) (i : Fin (Theta.dim (Theta.depth + 1))),
          Pi.eval
              (fun t : Fin (Pi.dim 0) =>
                x (Fin.cast (by rw [hPiDim 0 (Nat.zero_le (D + 1)), hThetaDim]) t))
              (Fin.cast (by rw [hPiDepth, hThetaDepth];
                            exact (hPiDim (D + 1) (le_refl (D + 1))).symm)
                (finProdFinEquiv (j, i)))
            = Theta.eval (fun k : Fin (Theta.dim 0) =>
                x (finProdFinEquiv (j, Fin.cast hThetaDim k))) i := by
  /- @proof-region region.target-node.session.97039611e126d95f begin -/
  intro m D dd hm hD hdd Theta hThetaDepth hThetaDim
  classical
  have h1 : ∀ (N : ℕ) (b : Fin m) (k : Fin N),
      ((finProdFinEquiv (m := m) (n := N) (b, k) : Fin (m * N)) : ℕ)
        = b.val * N + k.val := by
    intro N b k
    simp [finProdFinEquiv]
    ring
  have h2 : ∀ (N : ℕ) (b : Fin m) (k : Fin N),
      ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => N)
          (Sigma.mk b k) : Fin (∑ _b : Fin m, N)) : ℕ)
        = b.val * N + k.val := by
    intro N b k
    simp [finSigmaFinEquiv_apply, Finset.sum_const]
  have hdx : ∀ l : ℕ, (∑ _b : Fin m, Theta.dim l) = m * Theta.dim l := by
    intro l
    simp
  let Pi : SSNN :=
    { depth := Theta.depth
      dim := fun k => ∑ _b : Fin m, Theta.dim k
      weight := fun n r c =>
        if h : ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).1 =
               ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c).1 then
          Theta.weight n
            ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).2
            (Fin.cast (congrArg (fun _ : Fin m => Theta.dim n) h.symm)
              ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm c).2)
        else 0
      bias := fun n r =>
        Theta.bias n ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1))).symm r).2 }
  refine ⟨Pi, hThetaDepth, fun i _ => ?_, ?_, ?_⟩
  · exact hdx i
  · exact statopia_math_node_4035449227_f3d83bb5 m hm Theta
  · intro x j i
    have h0 : Pi.dim 0 = m * dd := by
      show (∑ _b : Fin m, Theta.dim 0) = m * dd
      rw [hdx 0, hThetaDim]
    let sl : Fin m → Fin (Theta.dim 0) → ℝ := fun b q =>
      x (Fin.cast h0 (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim 0) (Sigma.mk b q)))
    have key : ∀ (n : ℕ) (b : Fin m) (k : Fin (Theta.dim n)),
        Pi.evalAux n (fun t : Fin (Pi.dim 0) => x (Fin.cast h0 t))
            (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) (Sigma.mk b k))
          = Theta.evalAux n (sl b) k := by
      intro n
      induction n with
      | zero =>
        intro b k
        rfl
      | succ n ih =>
        intro b k
        set xf := fun t : Fin (Pi.dim 0) => x (Fin.cast h0 t) with hxf
        set ri := finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (n + 1)) (Sigma.mk b k) with hri
        show (if n < Pi.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ q : Fin (Pi.dim n), Pi.weight n ri q * Pi.evalAux n xf q) + Pi.bias n ri)
          = (if n < Theta.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ q : Fin (Theta.dim n), Theta.weight n k q * Theta.evalAux n (sl b) q) + Theta.bias n k)
        have hbias : Pi.bias n ri = Theta.bias n k := by
          simp only [Pi, hri, Equiv.symm_apply_apply]
        have hweight : ∀ k' : Fin (Theta.dim n),
            Pi.weight n ri (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) (Sigma.mk b k'))
              = Theta.weight n k k' := by
          intro k'
          simp only [Pi, hri, Equiv.symm_apply_apply]
          rw [dif_pos trivial]
          simp only [Fin.cast_eq_self]
        have hzero : ∀ q : Fin (Pi.dim n),
            (∀ k' : Fin (Theta.dim n),
              finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) (Sigma.mk b k') ≠ q) →
            Pi.weight n ri q = 0 := by
          intro q hq
          have hne : ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm q).1 ≠ b := by
            intro hc
            refine hq ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm q).2 ?_
            have h1 : finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)
                (Sigma.mk ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm q).1
                  ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm q).2) = q :=
              Equiv.apply_symm_apply _ q
            rw [hc] at h1
            exact h1
          simp only [Pi, hri, Equiv.symm_apply_apply, dif_neg (fun hc : b = ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm q).fst => hne hc.symm)]
        have hsum : (∑ q : Fin (Pi.dim n), Pi.weight n ri q * Pi.evalAux n xf q)
            = ∑ k' : Fin (Theta.dim n), Theta.weight n k k' * Theta.evalAux n (sl b) k' := by
          calc (∑ q : Fin (Pi.dim n), Pi.weight n ri q * Pi.evalAux n xf q)
              = ∑ q ∈ Finset.univ.image
                    (fun k' : Fin (Theta.dim n) =>
                      finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) (Sigma.mk b k')),
                  Pi.weight n ri q * Pi.evalAux n xf q := by
                  refine (Finset.sum_subset ?_ ?_).symm
                  · intro y _
                    exact Finset.mem_univ y
                  · intro y _ hy
                    rw [hzero y (fun k' hc => hy (Finset.mem_image.mpr ⟨k', Finset.mem_univ k', hc⟩))]
                    exact zero_mul _
              _ = ∑ k' : Fin (Theta.dim n),
                    Pi.weight n ri (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) (Sigma.mk b k'))
                      * Pi.evalAux n xf (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) (Sigma.mk b k')) := by
                  refine Finset.sum_image ?_
                  intro y _ z _ hyz
                  have h2 : (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm
                        (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) (Sigma.mk b y))
                      = (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm
                        (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n) (Sigma.mk b z)) :=
                    congrArg (fun w =>
                      (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim n)).symm w) hyz
                  simp only [Equiv.symm_apply_apply] at h2
                  exact congrArg Sigma.snd h2
              _ = ∑ k' : Fin (Theta.dim n), Theta.weight n k k' * Theta.evalAux n (sl b) k' := by
                  refine Finset.sum_congr rfl ?_
                  intro k' _
                  rw [hweight k']
                  exact congrArg (fun u => Theta.weight n k k' * u) (ih b k')
        have hd : Pi.depth = Theta.depth := rfl
        simp only [hbias, hsum, hd]
    have hk : m * Theta.dim (Theta.depth + 1) = Pi.dim (Theta.depth + 1) := by
      show m * Theta.dim (Theta.depth + 1) = ∑ _b : Fin m, Theta.dim (Theta.depth + 1)
      rw [hdx (Theta.depth + 1)]
    have hidx : (Fin.cast hk (finProdFinEquiv (m := m) (n := Theta.dim (Theta.depth + 1)) (j, i)))
        = finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim (Theta.depth + 1)) (Sigma.mk j i) := by
      have hc : ((Fin.cast hk (finProdFinEquiv (m := m) (n := Theta.dim (Theta.depth + 1)) (j, i)) :
            Fin (Pi.dim (Theta.depth + 1))) : ℕ)
          = ((finProdFinEquiv (m := m) (n := Theta.dim (Theta.depth + 1)) (j, i) :
              Fin (m * Theta.dim (Theta.depth + 1))) : ℕ) := rfl
      refine Fin.ext ?_
      rw [hc, h1, h2]
    have hsl : (fun k : Fin (Theta.dim 0) => x (finProdFinEquiv (m := m) (n := dd) (j, Fin.cast hThetaDim k)))
        = sl j := by
      funext q
      show x (finProdFinEquiv (m := m) (n := dd) (j, Fin.cast hThetaDim q))
        = x (Fin.cast h0 (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim 0) (Sigma.mk j q)))
      congr 1
      have hcq : ((Fin.cast hThetaDim q : Fin dd) : ℕ) = (q : ℕ) := rfl
      have hc : ((Fin.cast h0 (finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim 0) (Sigma.mk j q)) :
            Fin (m * dd)) : ℕ)
          = ((finSigmaFinEquiv (m := m) (n := fun _ : Fin m => Theta.dim 0) (Sigma.mk j q) :
              Fin (∑ _b : Fin m, Theta.dim 0)) : ℕ) := rfl
      refine Fin.ext ?_
      rw [hc, h1, hcq, h2, ← hThetaDim]
    rw [hidx, hsl]
    exact key (Theta.depth + 1) j i
  /- @proof-region region.target-node.session.97039611e126d95f end -/

end
end Statlib.Imported

