import Lean
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Vocabulary
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Base
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.ProvedNodes.Node_666988895_bdf287e6_9456b765

namespace PaperProofTasks.job_paper_8fc4655fc8ae41a28436a39831a04bdb
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Statlib.Imported
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_2165207284_386d6065 : ∀ (d k L : ℕ) (hd : 0 < d) (hk : 0 < k) (hL : 1 ≤ L)
    (N : FNNRep k L) (hNpos : ∀ n, n ≤ L + 1 → 0 < N.p n)
    (A : Matrix (Fin k) (Fin d) ℝ) (b : Fin k → ℝ),
    ∃ (Nf : FNNRep d L) (hpf : ∀ n, n ≤ L → Nf.p (n + 1) = N.p (n + 1)),
      (∀ (i : Fin (Nf.p 1)) (j : Fin (Nf.p 0)),
        Nf.W 0 i j =
          ∑ jj : Fin k,
            N.W 0 (Fin.cast (hpf 0 (by omega)) i) (Fin.cast N.p_zero.symm jj) *
              A jj (Fin.cast Nf.p_zero j)) ∧
      (∀ i : Fin (Nf.p 1),
        Nf.b 0 i =
          (∑ jj : Fin k,
            N.W 0 (Fin.cast (hpf 0 (by omega)) i) (Fin.cast N.p_zero.symm jj) * b jj) +
            N.b 0 (Fin.cast (hpf 0 (by omega)) i)) ∧
      (∀ (n : ℕ), ∀ hn : n + 1 ≤ L,
        Nf.W (n + 1) =
          (N.W (n + 1)).submatrix (Fin.cast (hpf (n + 1) hn))
            (Fin.cast (hpf n (Nat.le_of_succ_le hn)))) ∧
      (∀ (n : ℕ), ∀ hn : n + 1 ≤ L,
        Nf.b (n + 1) = fun i => N.b (n + 1) (Fin.cast (hpf (n + 1) hn) i)) ∧
      (∀ n, n ≤ L + 1 → 0 < Nf.p n) ∧
      (∀ Wc : ℕ, (∀ n, n ≤ L + 1 → N.p n ≤ Wc) → ∀ n, n ≤ L + 1 → Nf.p n ≤ max d Wc) ∧
      (∀ x : Fin d → ℝ, (∀ j : Fin d, 0 ≤ x j) →
        (∀ p : Fin k, 0 ≤ (A.mulVec x + b) p) →
        Nf.toFun x = N.toFun (A.mulVec x + b)) ∧
      Nf.ssnpRho ≤ matOpNorm A * N.ssnpRho := by
  /- @proof-region region.target-node.session.6c8fb1914af27bdd begin -/
  intro d k L hd hk hL N hNpos A b
  let pf : ℕ → ℕ := fun n => if n = 0 then d else N.p n
  have hpf : ∀ n, pf (n + 1) = N.p (n + 1) := fun n => rfl
  have hpf0 : pf 0 = d := rfl
  let Wf : (n : ℕ) → Matrix (Fin (pf (n + 1))) (Fin (pf n)) ℝ := fun n =>
    match n with
    | 0 => fun i j => ∑ jj : Fin k,
        (N.W 0) (Fin.cast (hpf 0) i) (Fin.cast N.p_zero.symm jj) * A jj (Fin.cast hpf0 j)
    | (m + 1) => (N.W (m + 1)).submatrix (Fin.cast (hpf (m + 1))) (Fin.cast (hpf m))
  let bf : (n : ℕ) → Fin (pf (n + 1)) → ℝ := fun n =>
    match n with
    | 0 => fun i => (∑ jj : Fin k,
        (N.W 0) (Fin.cast (hpf 0) i) (Fin.cast N.p_zero.symm jj) * b jj)
        + N.b 0 (Fin.cast (hpf 0) i)
    | (m + 1) => fun i => N.b (m + 1) (Fin.cast (hpf (m + 1)) i)
  let Nf : FNNRep d L :=
    { p := pf, p_zero := hpf0, p_last := N.p_last, W := Wf, b := bf }
  refine ⟨Nf, fun n _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; rfl
  · intro i; rfl
  · intro n hn; rfl
  · intro n hn; rfl
  · intro n hn
    cases n with
    | zero => exact hd
    | succ m => exact hNpos (Nat.succ m) (by omega)
  · intro Wc hW n hn
    cases n with
    | zero => exact le_max_left d Wc
    | succ m => exact le_trans (hW (Nat.succ m) hn) (le_max_right d Wc)
  · intro x hx hAx
    let u : Fin k → ℝ := A.mulVec x + b
    have hbase : ∀ (hm : 1 ≤ L + 1), Nf.forward 1 hm x = N.forward 1 hm u := by
      intro hm
      have hrelu : ∀ t : ℝ, 0 ≤ t → relu t = t := by
        intro t ht
        unfold relu
        exact le_antisymm (max_le (le_refl t) ht) (le_max_left t 0)
      set M0 : Matrix (Fin (pf 1)) (Fin k) ℝ :=
        (N.W 0).submatrix (Fin.cast (hpf 0)) (⇑((finCongr N.p_zero).symm)) with hM0
      set A' : Matrix (Fin k) (Fin (pf 0)) ℝ := A.submatrix id (Fin.cast hpf0) with hA'
      have hW0 : Nf.W 0 = M0 * A' := by
        funext i j
        rw [Matrix.mul_apply]
        rfl
      have hb0 : ∀ i : Fin (pf 1), Nf.b 0 i = (M0.mulVec b) i + N.b 0 i := by
        intro i
        rfl
      have hcomp : (M0 * A').mulVec x = M0.mulVec (A.mulVec x) := by
        rw [Matrix.mulVec_mulVec]
        rfl
      have hN : (N.W 0).mulVec (fun jj : Fin (N.p 0) => u (Fin.cast N.p_zero jj))
          = M0.mulVec u := by
        have h := Matrix.submatrix_mulVec_equiv (N.W 0) u (Fin.cast (hpf 0)) ((finCongr N.p_zero).symm)
        rw [← hM0] at h
        rw [h]
        rfl
      funext i
      rw [show Nf.forward 1 hm x i
            = (Nf.W 0).mulVec
                (fun j => relu (Nf.forward 0 (Nat.le_of_succ_le hm) x j)) i + Nf.b 0 i from rfl]
      rw [show N.forward 1 hm u i
            = (N.W 0).mulVec
                (fun j => relu (N.forward 0 (Nat.le_of_succ_le hm) u j)) i + N.b 0 i from rfl]
      have hvx : (fun j : Fin (pf 0) => relu (Nf.forward 0 (Nat.le_of_succ_le hm) x j)) = x := by
        funext j
        show relu (x (Fin.cast Nf.p_zero j)) = x j
        rw [show Fin.cast Nf.p_zero j = j from rfl]
        exact hrelu (x j) (hx j)
      have hvu : (fun jj : Fin (N.p 0) => relu (N.forward 0 (Nat.le_of_succ_le hm) u jj))
          = (fun jj : Fin (N.p 0) => u (Fin.cast N.p_zero jj)) := by
        funext jj
        show relu (u (Fin.cast N.p_zero jj)) = u (Fin.cast N.p_zero jj)
        exact hrelu _ (hAx (Fin.cast N.p_zero jj))
      rw [hW0, hvx, hvu, hcomp, hN, hb0 i]
      rw [show u = A.mulVec x + b from rfl, Matrix.mulVec_add]
      simp only [Pi.add_apply]
      ring
    have key : ∀ (m : ℕ) (hm : m + 1 ≤ L + 1),
        Nf.forward (m + 1) hm x = N.forward (m + 1) hm u := by
      intro m
      induction m with
      | zero =>
        intro hm
        exact hbase hm
      | succ m ih =>
        intro hm
        have hL' : m + 1 ≤ L + 1 := Nat.le_of_succ_le hm
        have hinner := ih hL'
        funext i
        rw [show Nf.forward ((m + 1) + 1) hm x
              = fun i => (Nf.W (m + 1)).mulVec
                  (fun j => relu (Nf.forward (m + 1) hL' x j)) i + Nf.b (m + 1) i from rfl]
        rw [show N.forward ((m + 1) + 1) hm u
              = fun i => (N.W (m + 1)).mulVec
                  (fun j => relu (N.forward (m + 1) hL' u j)) i + N.b (m + 1) i from rfl]
        rw [hinner]
        rfl
    have keyL : Nf.forward (L + 1) le_rfl x = N.forward (L + 1) le_rfl u := key L le_rfl
    calc Nf.toFun x = Nf.forward (L + 1) le_rfl x Nf.outIdx := rfl
      _ = N.forward (L + 1) le_rfl u Nf.outIdx := by rw [keyL]
      _ = N.forward (L + 1) le_rfl u N.outIdx := by
            rw [show Nf.outIdx = N.outIdx from Fin.ext rfl]
      _ = N.toFun u := rfl
  · exact statopia_math_node_666988895_bdf287e6 d k L hd hk hL N hNpos A b
  /- @proof-region region.target-node.session.6c8fb1914af27bdd end -/

end Statlib.Imported

