import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_c23e38b59a9142ed90d0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.InputCrossPort.Node_3207542314_84500998_e13b4a82
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.InputCrossPort.Node_4017677425_b5a12e6c_a8a170bd

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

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
theorem input_cross_statopia_math_node_3991659383_9639b946 : ∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0)
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (hdepth : Theta.depth = Theta1.depth + Theta2.depth)
    (hdim1 : ∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j)
    (hdim2 : ∀ t : ℕ, t ≤ Theta2.depth →
      Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1))
    (hWf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (e2 : Theta.dim Theta1.depth = Theta1.dim Theta1.depth)
      (i : Fin (Theta.dim (Theta1.depth + 1))) (q : Fin (Theta.dim Theta1.depth)),
      Theta.weight Theta1.depth i q =
        Finset.sum Finset.univ (fun p : Fin (Theta2.dim 0) =>
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.weight Theta1.depth (Fin.cast (Eq.symm h12) p) (Fin.cast e2 q)))
    (hBf : ∀ (e1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
      (i : Fin (Theta.dim (Theta1.depth + 1))),
      Theta.bias Theta1.depth i =
        Finset.sum Finset.univ (fun p : Fin (Theta2.dim 0) =>
          Theta2.weight 0 (Fin.cast e1 i) p *
            Theta1.bias Theta1.depth (Fin.cast (Eq.symm h12) p)) +
          Theta2.bias 0 (Fin.cast e1 i))
    (hW2 : ∀ (j : ℕ), Theta1.depth < j →
      ∀ (e1 : Theta.dim (j + 1) = Theta2.dim (j - Theta1.depth + 1))
        (e2 : Theta.dim j = Theta2.dim (j - Theta1.depth))
        (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
        Theta.weight j i q =
          Theta2.weight (j - Theta1.depth) (Fin.cast e1 i) (Fin.cast e2 q))
    (hB2 : ∀ (j : ℕ), Theta1.depth < j →
      ∀ (e1 : Theta.dim (j + 1) = Theta2.dim (j - Theta1.depth + 1))
        (i : Fin (Theta.dim (j + 1))),
        Theta.bias j i = Theta2.bias (j - Theta1.depth) (Fin.cast e1 i)),
    Finset.prod (Finset.range Theta2.depth)
        (fun t => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + 1 + t)) ≤
      Finset.prod (Finset.range Theta2.depth) (fun t => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 (t + 1)) := by
  /- @proof-region region.target-node.session.d66c77c8d982cdea begin -/
  intro Theta1 Theta2 h12 Theta hdepth hdim1 hdim2 hWf hBf hW2 hB2
  have hbound : ∀ t ∈ Finset.range Theta2.depth,
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + 1 + t) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta2 (t + 1) := by
    intro t ht
    have htd : t < Theta2.depth := Finset.mem_range.mp ht
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      have hD2 : 1 ≤ Theta2.depth := by omega
      have hSm0 : 1 ≤ Theta1.depth → Theta.dim ((Theta1.depth - 1) + 1) = Theta1.dim ((Theta1.depth - 1) + 1) :=
        fun _ => hdim1 ((Theta1.depth - 1) + 1) (by omega)
      have hQ0 : 1 ≤ Theta1.depth → Theta.dim (Theta1.depth - 1) = Theta1.dim (Theta1.depth - 1) :=
        fun _ => hdim1 (Theta1.depth - 1) (by omega)
      let T1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
        { depth := Theta1.depth
          dim := Theta1.dim
          weight := fun j =>
            if h : j + 1 = Theta1.depth then
              (Theta.weight (Theta1.depth - 1)).submatrix
                (fun i => Fin.cast (hSm0 (by omega)).symm
                  (Fin.cast (by rw [show j + 1 = (Theta1.depth - 1) + 1 by omega]) i))
                (fun q => Fin.cast (hQ0 (by omega)).symm
                  (Fin.cast (by rw [show j = Theta1.depth - 1 by omega]) q))
            else Theta1.weight j
          bias := fun j =>
            if h : j + 1 = Theta1.depth then
              fun i => Theta.bias (Theta1.depth - 1)
                (Fin.cast (hSm0 (by omega)).symm
                  (Fin.cast (by rw [show j + 1 = (Theta1.depth - 1) + 1 by omega]) i))
            else Theta1.bias j }
      have hT1w : T1.weight Theta1.depth = Theta1.weight Theta1.depth := by
        simp only [T1]
        rw [dif_neg (by omega)]
      have hT1b : T1.bias Theta1.depth = Theta1.bias Theta1.depth := by
        simp only [T1]
        rw [dif_neg (by omega)]
      have hDim0 : Theta2.dim 0 = Theta1.dim (Theta1.depth + 1) := h12.symm
      have hDepth : Theta.depth = T1.depth + Theta2.depth := hdepth
      have hS1 : Theta.dim (T1.depth + 1) = Theta2.dim 1 := by
        simpa only [show Theta1.depth + 1 + 0 = Theta1.depth + 1 by omega, T1]
          using hdim2 0 (by omega)
      have hSm1 : Theta.dim (T1.depth + 2) = Theta2.dim 2 := by
        simpa only [show Theta1.depth + 1 + 1 = Theta1.depth + 2 by omega, T1]
          using hdim2 1 (by omega)
      have hQ1 : Theta.dim T1.depth = T1.dim T1.depth := by
        simpa only [T1] using hdim1 Theta1.depth le_rfl
      have wcast : ∀ (a b : ℕ) (hab : a = b)
          (x : Fin (Theta2.dim (a + 1))) (y : Fin (Theta2.dim a))
          (x' : Fin (Theta2.dim (b + 1))) (y' : Fin (Theta2.dim b)),
          x.val = x'.val → y.val = y'.val → Theta2.weight a x y = Theta2.weight b x' y' := by
        intro a b hab x y x' y' hx hy
        subst hab
        rw [Fin.ext hx, Fin.ext hy]
      have bcast : ∀ (a b : ℕ) (hab : a = b)
          (x : Fin (Theta2.dim (a + 1))) (x' : Fin (Theta2.dim (b + 1))),
          x.val = x'.val → Theta2.bias a x = Theta2.bias b x' := by
        intro a b hab x x' hx
        subst hab
        rw [Fin.ext hx]
      have hWprev : ∀ (h1 : 1 ≤ T1.depth) (i : Fin (Theta.dim ((T1.depth - 1) + 1))) (q : Fin (Theta.dim (T1.depth - 1))),
          Theta.weight (T1.depth - 1) i q = T1.weight (T1.depth - 1) (Fin.cast (hSm0 h1) i) (Fin.cast (hQ0 h1) q) := by
        intro h1 i q
        simp only [T1]
        rw [dif_pos (show (Theta1.depth - 1) + 1 = Theta1.depth by omega)]
        simp only [Matrix.submatrix]
        congr 2 <;> exact Fin.ext rfl
      have hBprev : ∀ (h1 : 1 ≤ T1.depth) (i : Fin (Theta.dim ((T1.depth - 1) + 1))),
          Theta.bias (T1.depth - 1) i = T1.bias (T1.depth - 1) (Fin.cast (hSm0 h1) i) := by
        intro h1 i
        simp only [T1]
        rw [dif_pos (show (Theta1.depth - 1) + 1 = Theta1.depth by omega)]
        congr 1 <;> exact Fin.ext rfl
      have hWglue : ∀ (i : Fin (Theta.dim (T1.depth + 1))) (q : Fin (Theta.dim T1.depth)),
          Theta.weight T1.depth i q =
            ∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast hS1 i) p * T1.weight T1.depth (Fin.cast hDim0 p) (Fin.cast hQ1 q) := by
        intro i q
        rw [show T1.weight T1.depth = Theta1.weight Theta1.depth from hT1w]
        exact hWf hS1 hQ1 i q
      have hBglue : ∀ (i : Fin (Theta.dim (T1.depth + 1))),
          Theta.bias T1.depth i =
            (∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast hS1 i) p * T1.bias T1.depth (Fin.cast hDim0 p)) + Theta2.bias 0 (Fin.cast hS1 i) := by
        intro i
        rw [show T1.bias T1.depth = Theta1.bias Theta1.depth from hT1b]
        exact hBf hS1 i
      have hWnext : ∀ (i : Fin (Theta.dim (T1.depth + 2))) (q : Fin (Theta.dim (T1.depth + 1))),
          Theta.weight (T1.depth + 1) i q = Theta2.weight 1 (Fin.cast hSm1 i) (Fin.cast hS1 q) := by
        intro i q
        have ex1 : Theta.dim ((Theta1.depth + 1) + 1) = Theta2.dim ((Theta1.depth + 1) - Theta1.depth + 1) := by
          simpa only [T1, show Theta1.depth + 2 = (Theta1.depth + 1) + 1 by omega,
            show (Theta1.depth + 1) - Theta1.depth + 1 = 2 by omega] using hSm1
        have ex2 : Theta.dim (Theta1.depth + 1) = Theta2.dim ((Theta1.depth + 1) - Theta1.depth) := by
          simpa only [T1, show (Theta1.depth + 1) - Theta1.depth = 1 by omega] using hS1
        have key := hW2 (Theta1.depth + 1) (by omega) ex1 ex2 i q
        exact key.trans (wcast ((Theta1.depth + 1) - Theta1.depth) 1 (by omega)
          (Fin.cast ex1 i) (Fin.cast ex2 q) (Fin.cast hSm1 i) (Fin.cast hS1 q) rfl rfl)
      have hBnext : ∀ (i : Fin (Theta.dim (T1.depth + 2))),
          Theta.bias (T1.depth + 1) i = Theta2.bias 1 (Fin.cast hSm1 i) := by
        intro i
        have ex1 : Theta.dim ((Theta1.depth + 1) + 1) = Theta2.dim ((Theta1.depth + 1) - Theta1.depth + 1) := by
          simpa only [T1, show Theta1.depth + 2 = (Theta1.depth + 1) + 1 by omega,
            show (Theta1.depth + 1) - Theta1.depth + 1 = 2 by omega] using hSm1
        have key := hB2 (Theta1.depth + 1) (by omega) ex1 i
        exact key.trans (bcast ((Theta1.depth + 1) - Theta1.depth) 1 (by omega)
          (Fin.cast ex1 i) (Fin.cast hSm1 i) rfl)
      have hconj := input_cross_statopia_math_node_3207542314_84500998 T1 Theta2 Theta hD2 hDim0 hDepth hS1 hSm1 hQ1 hSm0 hQ0 hWprev hBprev hWglue hBglue hWnext hBnext
      exact hconj.2
    · have wcast : ∀ (a b : ℕ) (hab : a = b)
          (x : Fin (Theta2.dim (a + 1))) (y : Fin (Theta2.dim a))
          (x' : Fin (Theta2.dim (b + 1))) (y' : Fin (Theta2.dim b)),
          x.val = x'.val → y.val = y'.val → Theta2.weight a x y = Theta2.weight b x' y' := by
        intro a b hab x y x' y' hx hy
        subst hab
        rw [Fin.ext hx, Fin.ext hy]
      have bcast : ∀ (a b : ℕ) (hab : a = b)
          (x : Fin (Theta2.dim (a + 1))) (x' : Fin (Theta2.dim (b + 1))),
          x.val = x'.val → Theta2.bias a x = Theta2.bias b x' := by
        intro a b hab x x' hx
        subst hab
        rw [Fin.ext hx]
      have hS : Theta.dim ((Theta1.depth + 1 + t) + 1) = Theta2.dim ((t + 1) + 1) := by
        simpa only [show Theta1.depth + 1 + (t + 1) = (Theta1.depth + 1 + t) + 1 by omega]
          using hdim2 (t + 1) (by omega)
      have hQ : Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1) := hdim2 t (by omega)
      have hQp : 1 ≤ Theta1.depth + 1 + t →
          Theta.dim ((Theta1.depth + 1 + t) - 1) = Theta2.dim ((t + 1) - 1) := by
        intro hn
        have h := hdim2 (t - 1) (by omega)
        rw [show Theta1.depth + 1 + (t - 1) = (Theta1.depth + 1 + t) - 1 by omega,
            show (t - 1) + 1 = (t + 1) - 1 by omega] at h
        exact h
      refine le_of_eq (input_cross_statopia_math_node_4017677425_b5a12e6c Theta Theta2
        (Theta1.depth + 1 + t) (t + 1) ?_ ?_ ?_ ?_ hS hQ hQp ?_ ?_ ?_ ?_)
      · omega
      · omega
      · constructor <;> intro hh <;> omega
      · constructor <;> intro hh <;> omega
      · intro i q
        have ex1 : Theta.dim ((Theta1.depth + 1 + t) + 1)
            = Theta2.dim ((Theta1.depth + 1 + t) - Theta1.depth + 1) := by
          rw [show (Theta1.depth + 1 + t) - Theta1.depth + 1 = (t + 1) + 1 by omega]; exact hS
        have ex2 : Theta.dim (Theta1.depth + 1 + t)
            = Theta2.dim ((Theta1.depth + 1 + t) - Theta1.depth) := by
          rw [show (Theta1.depth + 1 + t) - Theta1.depth = t + 1 by omega]; exact hQ
        have key := hW2 (Theta1.depth + 1 + t) (by omega) ex1 ex2 i q
        exact key.trans (wcast ((Theta1.depth + 1 + t) - Theta1.depth) (t + 1) (by omega)
          (Fin.cast ex1 i) (Fin.cast ex2 q) (Fin.cast hS i) (Fin.cast hQ q) rfl rfl)
      · intro i
        have ex1 : Theta.dim ((Theta1.depth + 1 + t) + 1)
            = Theta2.dim ((Theta1.depth + 1 + t) - Theta1.depth + 1) := by
          rw [show (Theta1.depth + 1 + t) - Theta1.depth + 1 = (t + 1) + 1 by omega]; exact hS
        have key := hB2 (Theta1.depth + 1 + t) (by omega) ex1 i
        exact key.trans (bcast ((Theta1.depth + 1 + t) - Theta1.depth) (t + 1) (by omega)
          (Fin.cast ex1 i) (Fin.cast hS i) rfl)
      · intro hn i q
        have pn : Theta.dim (Theta1.depth + 1 + t) = Theta.dim ((Theta1.depth + 1 + t) - 1 + 1) := by
          rw [Nat.sub_add_cancel hn]
        have e1 : Theta.dim (((Theta1.depth + 1 + t) - 1) + 1)
            = Theta2.dim (((Theta1.depth + 1 + t) - 1) - Theta1.depth + 1) := by
          simpa only [show ((Theta1.depth + 1 + t) - 1) + 1 = Theta1.depth + 1 + t by omega,
            show ((Theta1.depth + 1 + t) - 1) - Theta1.depth + 1 = t + 1 by omega] using hQ
        have e2 : Theta.dim ((Theta1.depth + 1 + t) - 1)
            = Theta2.dim (((Theta1.depth + 1 + t) - 1) - Theta1.depth) := by
          have h := hdim2 (t - 1) (by omega)
          rw [show Theta1.depth + 1 + (t - 1) = (Theta1.depth + 1 + t) - 1 by omega,
              show (t - 1) + 1 = ((Theta1.depth + 1 + t) - 1) - Theta1.depth by omega] at h
          exact h
        have key := hW2 ((Theta1.depth + 1 + t) - 1) (by omega) e1 e2 (Fin.cast pn i) q
        exact key.trans (wcast (((Theta1.depth + 1 + t) - 1) - Theta1.depth) ((t + 1) - 1) (by omega)
          (Fin.cast e1 (Fin.cast pn i)) (Fin.cast e2 q)
          (Fin.cast (by rw [Nat.sub_add_cancel (by omega : 1 ≤ t + 1)]) (Fin.cast hQ i))
          (Fin.cast (hQp hn) q) rfl rfl)
      · intro hn i
        have pn : Theta.dim (Theta1.depth + 1 + t) = Theta.dim ((Theta1.depth + 1 + t) - 1 + 1) := by
          rw [Nat.sub_add_cancel hn]
        have e1 : Theta.dim (((Theta1.depth + 1 + t) - 1) + 1)
            = Theta2.dim (((Theta1.depth + 1 + t) - 1) - Theta1.depth + 1) := by
          simpa only [show ((Theta1.depth + 1 + t) - 1) + 1 = Theta1.depth + 1 + t by omega,
            show ((Theta1.depth + 1 + t) - 1) - Theta1.depth + 1 = t + 1 by omega] using hQ
        have key := hB2 ((Theta1.depth + 1 + t) - 1) (by omega) e1 (Fin.cast pn i)
        exact key.trans (bcast (((Theta1.depth + 1 + t) - 1) - Theta1.depth) ((t + 1) - 1) (by omega)
          (Fin.cast e1 (Fin.cast pn i))
          (Fin.cast (by rw [Nat.sub_add_cancel (by omega : 1 ≤ t + 1)]) (Fin.cast hQ i)) rfl)
  have hnn : ∀ t ∈ Finset.range Theta2.depth,
      0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta (Theta1.depth + 1 + t) := by
    intro t ht
    apply Real.sSup_nonneg
    rintro c ⟨I, J, hI, hJ, rfl⟩
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
    split_ifs with h
    · unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
      positivity
    · exact le_refl 0
  exact Finset.prod_le_prod hnn hbound
  /- @proof-region region.target-node.session.d66c77c8d982cdea end -/

end
end Statlib.Imported

