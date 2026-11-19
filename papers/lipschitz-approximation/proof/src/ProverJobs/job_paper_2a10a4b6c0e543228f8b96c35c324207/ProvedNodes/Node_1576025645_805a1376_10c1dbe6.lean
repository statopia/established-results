import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1045906645_043be394_9b14119d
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
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported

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
theorem statopia_math_node_1576025645_805a1376 : ∀ (d : ℕ) (hd : 1 ≤ d),
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ (Wmax D : ℕ) (q : ℕ → ℕ) (hq0 : q 0 = d) (hql : q (D + 1) = 1)
        (hqpos : ∀ n : ℕ, n ≤ D + 1 → 0 < q n)
        (hqle : ∀ n : ℕ, n ≤ D + 1 → q n ≤ Wmax)
        (p : ℕ → ℕ) (h0 : p 0 = d) (hout : p (D + 1) = 1)
        (hpq : ∀ n : ℕ, n ≤ D + 1 → p n ≤ q n) (Theta : SSNP.Representation D p),
        LNN.FNNRep.rho
          ({ p := q
             hp_pos := fun n hn => Nat.succ_le_of_lt (hqpos n hn)
             hp_zero := hq0
             hp_last := hql
             W := fun (n : ℕ) (i : Fin (q (n + 1))) (j : Fin (q n)) =>
               if hn : n < D + 1 then
                 (if hi : (i : ℕ) < p (n + 1) then
                   (if hj : (j : ℕ) < p n then
                     Theta.W ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩ else 0)
                   else 0)
                 else 0
             b := fun (n : ℕ) (i : Fin (q (n + 1))) =>
               if hn : n < D + 1 then
                 (if hi : (i : ℕ) < p (n + 1) then Theta.b ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ else 0)
                 else 0 } : LNN.FNNRep d D) ≤
          c * SSNP.rho Theta := by
  /- @proof-region region.target-node.session.32b387fe30b0f670 begin -/
  classical
  intro d hd
  refine ⟨1, le_refl 1, ?_⟩
  intro Wmax D q hq0 hql hqpos hqle p h0 hout hpq Theta
  set Nq : LNN.FNNRep d D :=
    { p := q
      hp_pos := fun n hn => Nat.succ_le_of_lt (hqpos n hn)
      hp_zero := hq0
      hp_last := hql
      W := fun (n : ℕ) (i : Fin (q (n + 1))) (j : Fin (q n)) =>
        if hn : n < D + 1 then
          (if hi : (i : ℕ) < p (n + 1) then
            (if hj : (j : ℕ) < p n then
              Theta.W ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩ else 0)
            else 0)
          else 0
      b := fun (n : ℕ) (i : Fin (q (n + 1))) =>
        if hn : n < D + 1 then
          (if hi : (i : ℕ) < p (n + 1) then Theta.b ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ else 0)
          else 0 } with hNq
  have hWpad : ∀ (n : ℕ) (hn : n < D + 1) (i : Fin (q (n + 1))),
      ¬ ((i : ℕ) < p (n + 1)) → Nq.W n i = 0 := by
    intro n hn i hi
    funext j
    show (if hn' : n < D + 1 then
        (if hi' : (i : ℕ) < p (n + 1) then
          (if hj' : (j : ℕ) < p n then
            Theta.W ⟨n, hn'⟩ ⟨(i : ℕ), hi'⟩ ⟨(j : ℕ), hj'⟩ else 0)
          else 0)
        else 0) = 0
    simp only [dif_pos hn, dif_neg hi]
  have hWgen : ∀ (n : ℕ) (hn : n < D + 1) (i : Fin (q (n + 1))) (hi : (i : ℕ) < p (n + 1))
      (j : Fin (q n)) (hj : (j : ℕ) < p n),
      Nq.W n i j = Theta.W ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩ := by
    intro n hn i hi j hj
    show (if hn' : n < D + 1 then
        (if hi' : (i : ℕ) < p (n + 1) then
          (if hj' : (j : ℕ) < p n then
            Theta.W ⟨n, hn'⟩ ⟨(i : ℕ), hi'⟩ ⟨(j : ℕ), hj'⟩ else 0)
          else 0)
        else 0) = Theta.W ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩
    simp only [dif_pos hn, dif_pos hi, dif_pos hj]
  have hbpad : ∀ (n : ℕ) (hn : n < D + 1) (i : Fin (q (n + 1))),
      ¬ ((i : ℕ) < p (n + 1)) → Nq.b n i = 0 := by
    intro n hn i hi
    show (if hn' : n < D + 1 then
        (if hi' : (i : ℕ) < p (n + 1) then Theta.b ⟨n, hn'⟩ ⟨(i : ℕ), hi'⟩ else 0)
        else 0) = 0
    simp only [dif_pos hn, dif_neg hi]
  have hbgen : ∀ (n : ℕ) (hn : n < D + 1) (i : Fin (q (n + 1))) (hi : (i : ℕ) < p (n + 1)),
      Nq.b n i = Theta.b ⟨n, hn⟩ ⟨(i : ℕ), hi⟩ := by
    intro n hn i hi
    show (if hn' : n < D + 1 then
        (if hi' : (i : ℕ) < p (n + 1) then Theta.b ⟨n, hn'⟩ ⟨(i : ℕ), hi'⟩ else 0)
        else 0) = Theta.b ⟨n, hn⟩ ⟨(i : ℕ), hi⟩
    simp only [dif_pos hn, dif_pos hi]
  have hsupnn : ∀ (s : Set ℝ), (∀ a ∈ s, 0 ≤ a) → 0 ≤ sSup s := by
    intro s hs
    exact Real.sSup_nonneg hs
  have hbridge : ∀ (n : ℕ) (f : ℕ → ℝ),
      (∏ j : Fin n, f j) = ∏ l ∈ Finset.range n, f l := by
    intro n f
    exact Fin.prod_univ_eq_prod_range f n
  have hprodle : ∀ (s : Finset ℕ) (f g : ℕ → ℝ), (∀ i ∈ s, f i ≤ g i) → (∀ i ∈ s, 0 ≤ f i) →
      ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    intro s f g h1 h2
    exact Finset.prod_le_prod (s := s) h2 h1
  have hlayer : ∀ (l : ℕ) (hl : l ≤ D),
      Nq.ssnpLayer l ≤ SSNP.ssnp Theta ⟨l, Nat.lt_succ_of_le hl⟩ := by
    intro l hl
    exact statopia_math_node_1045906645_043be394 d D q p hq0 hql hqpos h0 hout hpq Theta l hl
  have hrho : Nq.rho ≤ SSNP.rho Theta := by
    have hnn : ∀ l : ℕ, 0 ≤ Nq.ssnpLayer l := by
      intro l
      apply hsupnn
      rintro c ⟨I, _, J, _, rfl⟩
      apply hsupnn
      rintro v ⟨x, _, rfl⟩
      exact Real.sqrt_nonneg _
    show (∏ l ∈ Finset.range (D + 1), Nq.ssnpLayer l) ≤ ∏ j : Fin (D + 1), SSNP.ssnp Theta j
    rw [← hbridge (D + 1) Nq.ssnpLayer]
    refine Finset.prod_le_prod (s := Finset.univ) ?_ ?_
    · intro j _
      exact hnn ↑j
    · intro j _
      exact hlayer ↑j (Nat.le_of_lt_succ j.isLt)
  calc Nq.rho ≤ SSNP.rho Theta := hrho
    _ = 1 * SSNP.rho Theta := by rw [one_mul]
  /- @proof-region region.target-node.session.32b387fe30b0f670 end -/

end

end Statlib.Imported

