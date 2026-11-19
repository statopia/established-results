import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1245315882_227fb5c2_b3ed8cb0
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1697061030_a59862ca_637fbfda
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1723033659_7ae14849_50495e33
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2679696619_9f691085_ede9e50e
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3381695938_8789c028_e319f14e
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_731782076_b233da19_4d39315e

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
theorem statopia_math_node_3380734485_0dcbf229 : ∀ (m : ℕ) (hm : 1 ≤ m) (D N_in : ℕ)
    (Theta : Fin m → SSNN) (Ndim W : Fin m → ℕ)
    (hdepth : ∀ j : Fin m, (Theta j).depth = D)
    (hin : ∀ j : Fin m, (Theta j).dim 0 = N_in)
    (hout : ∀ j : Fin m, (Theta j).dim (D + 1) = Ndim j)
    (hwidth : ∀ (j : Fin m) (i : ℕ), (Theta j).dim i ≤ W j),
    (∃ (Theta' : SSNN) (hD : Theta'.depth = D) (h0 : Theta'.dim 0 = N_in)
        (h1 : Theta'.dim (D + 1) = ∑ j : Fin m, Ndim j),
      (∀ i : ℕ, Theta'.dim i ≤ ∑ j : Fin m, W j) ∧
      (∀ (x : Fin N_in → ℝ) (j : Fin m) (i : Fin (Ndim j)),
        Theta'.eval (fun k => x (Fin.cast h0 k))
            (Fin.cast (show (∑ j' : Fin m, Ndim j') = Theta'.dim (Theta'.depth + 1) from by
                rw [hD]
                exact h1.symm)
              (show Fin (∑ j' : Fin m, Ndim j') from
                ⟨(∑ j' ∈ Finset.univ.filter (fun j' : Fin m => j' < j), Ndim j') + (i : ℕ), by
                  have hmem : j ∉ Finset.univ.filter (fun j' : Fin m => j' < j) := by simp
                  have hle : Ndim j
                        + (∑ j' ∈ Finset.univ.filter (fun j' : Fin m => j' < j), Ndim j')
                      ≤ ∑ j' : Fin m, Ndim j' := by
                    rw [← Finset.sum_insert hmem]
                    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      (fun y _ _ => Nat.zero_le _)
                  have hi : (i : ℕ) < Ndim j := i.isLt
                  omega⟩))
          = (Theta j).eval (fun k => x (Fin.cast (hin j) k))
              (Fin.cast (show Ndim j = (Theta j).dim ((Theta j).depth + 1) from by
                  rw [hdepth j]
                  exact (hout j).symm) i)) ∧
      SSNN.ssnpFactor Theta' 0 ≤
        Real.sqrt (m : ℝ) * (⨆ j : Fin m, SSNN.ssnpFactor (Theta j) 0) ∧
      (∀ l : ℕ, 1 ≤ l → l ≤ D →
        SSNN.ssnpFactor Theta' l ≤ ⨆ j : Fin m, SSNN.ssnpFactor (Theta j) l) ∧
      SSNN.splitNormProduct Theta' ≤
        Real.sqrt (m : ℝ) * (⨆ j : Fin m, SSNN.splitNormProduct (Theta j))) ∧
    (∀ (Theta0 : SSNN), Theta0.depth = D → Theta0.dim 0 = N_in →
      (∀ i : ℕ, Theta0.dim i ≤ N_in) →
      ∃ Theta' : SSNN,
        Theta'.depth = D ∧ Theta'.dim 0 = N_in ∧
        Theta'.dim (D + 1) = ∑ j : Fin m, Theta0.dim (D + 1) ∧
        (∀ i : ℕ, Theta'.dim i ≤ ∑ j : Fin m, N_in) ∧
        SSNN.splitNormProduct Theta' ≤ SSNN.splitNormProduct Theta0) := by
  /- @proof-region region.target-node.session.379a3e966c19395b begin -/
  intro m hm D Nin Theta Ndim W hdepth hin hout hW
  refine ⟨?_, ?_⟩
  · have hpos : 0 < m := hm
    have hNle : Nin ≤ ∑ j : Fin m, W j := by
      calc Nin = (Theta ⟨0, hpos⟩).dim 0 := (hin ⟨0, hpos⟩).symm
        _ ≤ W ⟨0, hpos⟩ := hW ⟨0, hpos⟩ 0
        _ ≤ ∑ j : Fin m, W j := by
            refine Finset.single_le_sum (f := W) (fun j _ => Nat.zero_le _) (Finset.mem_univ _)
    let dimB : ℕ → ℕ := fun n =>
      Nat.rec (motive := fun _ => ℕ) Nin (fun k _ => ∑ j : Fin m, (Theta j).dim (k + 1)) n
    let sig : (n : ℕ) → Fin (dimB (n + 1)) → (j : Fin m) × Fin ((Theta j).dim (n + 1)) :=
      fun n r => (finSigmaFinEquiv (n := fun j : Fin m => (Theta j).dim (n + 1))).symm r
    let wfun : (l : ℕ) → Matrix (Fin (dimB (l + 1))) (Fin (dimB l)) ℝ :=
      fun l => match l with
        | 0 => fun r q =>
            (Theta (sig 0 r).1).weight 0 (sig 0 r).2 (Fin.cast (hin (sig 0 r).1).symm q)
        | (k + 1) => fun r c =>
            if h : (sig (k + 1) r).1 = (sig k c).1 then
              (Theta (sig (k + 1) r).1).weight (k + 1) (sig (k + 1) r).2
                (Fin.cast (by rw [h]) (sig k c).2)
            else 0
    let bfun : (l : ℕ) → Fin (dimB (l + 1)) → ℝ :=
      fun l => match l with
        | 0 => fun r => (Theta (sig 0 r).1).bias 0 (sig 0 r).2
        | (k + 1) => fun r => (Theta (sig (k + 1) r).1).bias (k + 1) (sig (k + 1) r).2
    let Theta' : SSNN := { depth := D, dim := dimB, weight := wfun, bias := bfun }
    haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have factor_nonneg : ∀ (P : SSNN) (l : ℕ), 0 ≤ SSNN.ssnpFactor P l := by
      intro P l
      unfold SSNN.ssnpFactor
      refine Real.sSup_nonneg ?_
      rintro c ⟨I, J, -, -, rfl⟩
      unfold submatrixNorm
      split_ifs with h
      · unfold matOpNorm
        exact norm_nonneg _
      · exact le_refl 0
    have ciSup_nonneg : ∀ (f : Fin m → ℝ), (∀ j, 0 ≤ f j) → 0 ≤ ⨆ j, f j := by
      intro f hf
      exact le_trans (hf ⟨0, hm⟩) (le_ciSup (Finite.bddAbove_range f) ⟨0, hm⟩)
    have hsum_mul : ∀ (n : ℕ) (c : ℝ) (g : Fin n → ℝ), (∑ q, c * g q) = c * ∑ q, g q := by
      intro n c g
      rw [Finset.mul_sum]
    have hrelu_mul : ∀ (c u : ℝ), 0 ≤ c → max (c * u) 0 = c * max u 0 := by
      intro c u hc
      rcases le_total 0 u with hu | hu
      · rw [max_eq_left hu, max_eq_left (mul_nonneg hc hu)]
      · rw [max_eq_right hu, mul_zero]
        exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hu)
    have hD1 : Theta'.depth = D := rfl
    have h01 : Theta'.dim 0 = Nin := rfl
    have h11 : Theta'.dim (D + 1) = ∑ j : Fin m, Ndim j := by
      show (∑ j : Fin m, (Theta j).dim (D + 1)) = ∑ j : Fin m, Ndim j
      exact Finset.sum_congr rfl (fun j _ => hout j)
    have hwd : ∀ i : ℕ, Theta'.dim i ≤ ∑ j : Fin m, W j := by
      intro i
      cases i with
      | zero => exact hNle
      | succ k =>
        show (∑ j : Fin m, (Theta j).dim (k + 1)) ≤ ∑ j : Fin m, W j
        exact Finset.sum_le_sum (fun j _ => hW j (k + 1))
    have hle_factor : ∀ (P : SSNN) (l : ℕ) (I : Finset (Fin (P.dim (l + 1))))
        (J : Finset (Fin (P.dim l))), I ∈ admSet P (l + 1) → J ∈ admSet P l →
        submatrixNorm (P.weight l) I J ≤ SSNN.ssnpFactor P l := by
      intro P l I J hI hJ
      haveI h1 : Finite {I : Finset (Fin (P.dim (l + 1))) // I ∈ admSet P (l + 1)} :=
        Finite.of_injective (fun x => x.1) (fun a b h => Subtype.ext h)
      haveI h2 : Finite {J : Finset (Fin (P.dim l)) // J ∈ admSet P l} :=
        Finite.of_injective (fun x => x.1) (fun a b h => Subtype.ext h)
      have hFin : ({c : ℝ | ∃ (I : Finset (Fin (P.dim (l + 1))))
          (J : Finset (Fin (P.dim l))),
          I ∈ admSet P (l + 1) ∧ J ∈ admSet P l ∧
            c = submatrixNorm (P.weight l) I J}).Finite := by
        have hEq : {c : ℝ | ∃ (I : Finset (Fin (P.dim (l + 1))))
            (J : Finset (Fin (P.dim l))),
            I ∈ admSet P (l + 1) ∧ J ∈ admSet P l ∧
              c = submatrixNorm (P.weight l) I J}
            = Set.range (fun (pq : {I : Finset (Fin (P.dim (l + 1))) // I ∈ admSet P (l + 1)}
                × {J : Finset (Fin (P.dim l)) // J ∈ admSet P l}) =>
                submatrixNorm (P.weight l) pq.1.1 pq.2.1) := by
          ext c
          constructor
          · rintro ⟨I, J, hI, hJ, rfl⟩
            exact ⟨(⟨I, hI⟩, ⟨J, hJ⟩), rfl⟩
          · rintro ⟨⟨⟨I, hI⟩, ⟨J, hJ⟩⟩, rfl⟩
            exact ⟨I, J, hI, hJ, rfl⟩
        rw [hEq]
        exact Set.finite_range _
      have hbdd : BddAbove {c : ℝ | ∃ (I : Finset (Fin (P.dim (l + 1))))
          (J : Finset (Fin (P.dim l))),
          I ∈ admSet P (l + 1) ∧ J ∈ admSet P l ∧
            c = submatrixNorm (P.weight l) I J} := hFin.bddAbove
      unfold SSNN.ssnpFactor
      exact le_csSup hbdd ⟨I, J, hI, hJ, rfl⟩
    have le_ciSup_factor : ∀ (l : ℕ) (j : Fin m) (I : Finset (Fin ((Theta j).dim (l + 1))))
        (J : Finset (Fin ((Theta j).dim l))), I ∈ admSet (Theta j) (l + 1) →
        J ∈ admSet (Theta j) l →
        submatrixNorm ((Theta j).weight l) I J ≤ ⨆ j' : Fin m, SSNN.ssnpFactor (Theta j') l := by
      intro l j I J hI hJ
      exact le_trans (hle_factor (Theta j) l I J hI hJ)
        (le_ciSup (Finite.bddAbove_range (fun j' : Fin m => SSNN.ssnpFactor (Theta j') l)) j)
    have factorBound_of_submatrix : ∀ (l : ℕ),
        (∀ (I : Finset (Fin (Theta'.dim (l + 1)))) (J : Finset (Fin (Theta'.dim l))),
          I ∈ admSet Theta' (l + 1) → J ∈ admSet Theta' l →
          submatrixNorm (Theta'.weight l) I J ≤ ⨆ j : Fin m, SSNN.ssnpFactor (Theta j) l) →
        SSNN.ssnpFactor Theta' l ≤ ⨆ j : Fin m, SSNN.ssnpFactor (Theta j) l := by
      intro l hstep
      unfold SSNN.ssnpFactor
      refine Real.sSup_le ?_ (ciSup_nonneg _ (fun j => factor_nonneg (Theta j) l))
      rintro c ⟨I, J, hI, hJ, rfl⟩
      exact hstep I J hI hJ
    have factorBound0_of_submatrix :
        (∀ (I : Finset (Fin (Theta'.dim 1))) (J : Finset (Fin (Theta'.dim 0))),
          I ∈ admSet Theta' 1 → J ∈ admSet Theta' 0 →
          submatrixNorm (Theta'.weight 0) I J ≤
            Real.sqrt (m : ℝ) * ⨆ j : Fin m, SSNN.ssnpFactor (Theta j) 0) →
        SSNN.ssnpFactor Theta' 0 ≤
          Real.sqrt (m : ℝ) * ⨆ j : Fin m, SSNN.ssnpFactor (Theta j) 0 := by
      intro hstep
      unfold SSNN.ssnpFactor
      refine Real.sSup_le ?_
        (mul_nonneg (Real.sqrt_nonneg _) (ciSup_nonneg _ (fun j => factor_nonneg (Theta j) 0)))
      rintro c ⟨I, J, hI, hJ, rfl⟩
      exact hstep I J hI hJ
    have bfun_blk : ∀ (k : ℕ) (j : Fin m) (t : Fin ((Theta j).dim ((k + 1) + 1))),
        bfun (k + 1)
            (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t⟩)
          = (Theta j).bias (k + 1) t := by
      intro k j t
      exact congrArg (fun P : (j' : Fin m) × Fin ((Theta j').dim ((k + 1) + 1)) =>
          (Theta P.1).bias (k + 1) P.2) (Equiv.symm_apply_apply _ _)
    have wfun_blk : ∀ (k : ℕ) (j : Fin m) (t : Fin ((Theta j).dim ((k + 1) + 1)))
        (c : Fin ((Theta j).dim (k + 1))),
        wfun (k + 1)
            (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t⟩)
            (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1)) ⟨j, c⟩)
          = (Theta j).weight (k + 1) t c := by
      intro k j t c
      let F : ((j' : Fin m) × Fin ((Theta j').dim ((k + 1) + 1))) →
          ((j' : Fin m) × Fin ((Theta j').dim (k + 1))) → ℝ :=
        fun P Q => if h : P.1 = Q.1 then
            (Theta P.1).weight (k + 1) P.2 (Fin.cast (by rw [h]) Q.2) else 0
      have h1 : sig (k + 1)
          (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t⟩)
          = ⟨j, t⟩ := Equiv.symm_apply_apply _ _
      have h2 : sig k
          (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1)) ⟨j, c⟩)
          = ⟨j, c⟩ := Equiv.symm_apply_apply _ _
      have hstep : wfun (k + 1)
          (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t⟩)
          (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1)) ⟨j, c⟩)
          = F ⟨j, t⟩ ⟨j, c⟩ := by
        refine (congrArg (fun P => F P (sig k
          (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1)) ⟨j, c⟩))) h1).trans ?_
        exact congrArg (F ⟨j, t⟩) h2
      rw [hstep]
      dsimp only [F]
      split_ifs with hzero
      · exact congrArg (fun x => (Theta j).weight (k + 1) t x) (Fin.ext rfl)
      · exact absurd rfl hzero
    have wfun_off : ∀ (k : ℕ) (j j' : Fin m) (t : Fin ((Theta j).dim ((k + 1) + 1)))
        (c : Fin ((Theta j').dim (k + 1))), j' ≠ j →
        wfun (k + 1)
            (finSigmaFinEquiv (n := fun i : Fin m => (Theta i).dim ((k + 1) + 1)) ⟨j, t⟩)
            (finSigmaFinEquiv (n := fun i : Fin m => (Theta i).dim (k + 1)) ⟨j', c⟩) = 0 := by
      intro k j j' t c hne
      let F : ((i : Fin m) × Fin ((Theta i).dim ((k + 1) + 1))) →
          ((i : Fin m) × Fin ((Theta i).dim (k + 1))) → ℝ :=
        fun P Q => if h : P.1 = Q.1 then
            (Theta P.1).weight (k + 1) P.2 (Fin.cast (by rw [h]) Q.2) else 0
      have h1 : sig (k + 1)
          (finSigmaFinEquiv (n := fun i : Fin m => (Theta i).dim ((k + 1) + 1)) ⟨j, t⟩)
          = ⟨j, t⟩ := Equiv.symm_apply_apply _ _
      have h2 : sig k
          (finSigmaFinEquiv (n := fun i : Fin m => (Theta i).dim (k + 1)) ⟨j', c⟩)
          = ⟨j', c⟩ := Equiv.symm_apply_apply _ _
      have hstep : wfun (k + 1)
          (finSigmaFinEquiv (n := fun i : Fin m => (Theta i).dim ((k + 1) + 1)) ⟨j, t⟩)
          (finSigmaFinEquiv (n := fun i : Fin m => (Theta i).dim (k + 1)) ⟨j', c⟩)
          = F ⟨j, t⟩ ⟨j', c⟩ := by
        refine (congrArg (fun P => F P (sig k
          (finSigmaFinEquiv (n := fun i : Fin m => (Theta i).dim (k + 1)) ⟨j', c⟩))) h1).trans ?_
        exact congrArg (F ⟨j, t⟩) h2
      rw [hstep]
      dsimp only [F]
      split_ifs with hzero
      · exact absurd hzero (Ne.symm hne)
      · rfl
    have bfun0_blk : ∀ (j : Fin m) (t : Fin ((Theta j).dim 1)),
        bfun 0 (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (0 + 1)) ⟨j, t⟩)
          = (Theta j).bias 0 t := by
      intro j t
      exact congrArg (fun P : (j' : Fin m) × Fin ((Theta j').dim (0 + 1)) =>
          (Theta P.1).bias 0 P.2) (Equiv.symm_apply_apply _ _)
    have wfun0_blk : ∀ (j : Fin m) (t : Fin ((Theta j).dim 1)) (c : Fin Nin),
        wfun 0 (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (0 + 1)) ⟨j, t⟩) c
          = (Theta j).weight 0 t (Fin.cast (hin j).symm c) := by
      intro j t c
      exact congrArg (fun P : (j' : Fin m) × Fin ((Theta j').dim (0 + 1)) =>
          (Theta P.1).weight 0 P.2 (Fin.cast (hin P.1).symm c))
        (Equiv.symm_apply_apply _ _)
    have rowFun_succ : ∀ (k : ℕ) (j : Fin m) (t t' : Fin ((Theta j).dim ((k + 1) + 1))),
        (fun c => (Theta j).weight (k + 1) t c) = -(fun c => (Theta j).weight (k + 1) t' c) →
        (fun c : Fin (dimB (k + 1)) =>
            wfun (k + 1)
              (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t⟩) c)
          = -(fun c : Fin (dimB (k + 1)) =>
            wfun (k + 1)
              (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t'⟩) c) := by
      intro k j t t' hW'
      let F : ((j' : Fin m) × Fin ((Theta j').dim ((k + 1) + 1))) →
          ((j' : Fin m) × Fin ((Theta j').dim (k + 1))) → ℝ :=
        fun P Q => if h : P.1 = Q.1 then
            (Theta P.1).weight (k + 1) P.2 (Fin.cast (by rw [h]) Q.2) else 0
      have h1 : sig (k + 1)
          (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t⟩) = ⟨j, t⟩ :=
        Equiv.symm_apply_apply _ _
      have h2 : sig (k + 1)
          (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t'⟩) = ⟨j, t'⟩ :=
        Equiv.symm_apply_apply _ _
      have e1 : (fun c : Fin (dimB (k + 1)) =>
            wfun (k + 1)
              (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t⟩) c)
          = (fun c => F ⟨j, t⟩ (sig k c)) := by
        funext c
        exact congrArg (fun P => F P (sig k c)) h1
      have e2 : (fun c : Fin (dimB (k + 1)) =>
            wfun (k + 1)
              (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t'⟩) c)
          = (fun c => F ⟨j, t'⟩ (sig k c)) := by
        funext c
        exact congrArg (fun P => F P (sig k c)) h2
      have hF : ∀ (u : Fin ((Theta j).dim ((k + 1) + 1))) (c : Fin (dimB (k + 1))),
          F ⟨j, u⟩ (sig k c)
            = (if h : j = (sig k c).1 then
                (Theta j).weight (k + 1) u (Fin.cast (by rw [h]) (sig k c).2) else 0) :=
        fun u c => rfl
      rw [e1, e2]
      funext c
      have hgoal : F ⟨j, t⟩ (sig k c) = -(F ⟨j, t'⟩ (sig k c)) := by
        rw [hF t c, hF t' c]
        split_ifs with hb
        · exact congrFun hW' (Fin.cast (by rw [hb]) (sig k c).2)
        · simp
      exact hgoal
    have rowBias_succ : ∀ (k : ℕ) (j : Fin m) (t t' : Fin ((Theta j).dim ((k + 1) + 1))),
        (Theta j).bias (k + 1) t = -((Theta j).bias (k + 1) t') →
        bfun (k + 1)
            (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t⟩)
          = -bfun (k + 1)
            (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t'⟩) := by
      intro k j t t' hb'
      rw [bfun_blk k j t, bfun_blk k j t']
      exact hb'
    have rowP_succ : ∀ (k : ℕ) (j : Fin m) (t t' : Fin ((Theta j).dim ((k + 1) + 1))),
        rowPair (Theta j) (k + 1) t = -(rowPair (Theta j) (k + 1) t') →
        rowPair Theta' (k + 1)
            (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t⟩)
          = -(rowPair Theta' (k + 1)
            (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t'⟩)) := by
      intro k j t t' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only [rowPair] at h1 h2
      refine Prod.ext ?_ ?_
      · have hF1 : (fun c => (Theta j).weight (k + 1) t c)
            = -(fun c => (Theta j).weight (k + 1) t' c) := h1
        exact rowFun_succ k j t t' hF1
      · have hB1 : (Theta j).bias (k + 1) t = -((Theta j).bias (k + 1) t') := h2
        exact rowBias_succ k j t t' hB1



    have rowP0 : ∀ (j : Fin m) (t t' : Fin ((Theta j).dim 1)),
        rowPair (Theta j) 0 t = -(rowPair (Theta j) 0 t') →
        rowPair Theta' 0
            (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (0 + 1)) ⟨j, t⟩)
          = -(rowPair Theta' 0
            (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (0 + 1)) ⟨j, t'⟩)) := by
      intro j t t' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only [rowPair, Theta'] at h1 h2
      refine Prod.ext ?_ ?_
      · funext c
        have hc : wfun 0
              (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (0 + 1)) ⟨j, t⟩) c
            = - wfun 0
              (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (0 + 1)) ⟨j, t'⟩) c := by
          rw [wfun0_blk j t c, wfun0_blk j t' c]
          exact congrFun h1 (Fin.cast (hin j).symm c)
        exact hc
      · have hb : (Theta j).bias 0 t = -((Theta j).bias 0 t') := h2
        have hb2 : bfun 0
              (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (0 + 1)) ⟨j, t⟩)
            = - bfun 0
              (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (0 + 1)) ⟨j, t'⟩) := by
          rw [bfun0_blk j t, bfun0_blk j t']
          exact hb
        exact hb2
    have colInv : ∀ (P n q : ℕ) (h : n = q) (W : Matrix (Fin P) (Fin q) ℝ)
        (I : Finset (Fin P)),
        submatrixNorm (fun (i : Fin P) (c : Fin n) => W i (Fin.cast h c)) I Finset.univ
          = submatrixNorm W I Finset.univ := by
      intro P n q h W I
      subst h
      rfl
    have hClause0 : SSNN.ssnpFactor Theta' 0 ≤
        Real.sqrt (m : ℝ) * (⨆ j : Fin m, SSNN.ssnpFactor (Theta j) 0) := by
      refine factorBound0_of_submatrix ?_
      intro I J hI hJ
      let I' : Finset (Fin (∑ j : Fin m, (Theta j).dim (0 + 1))) := I
      have hI' : I' ∈ admSet Theta' (0 + 1) := hI
      have hJu : J = (Finset.univ : Finset (Fin Nin)) := hJ
      rw [hJu]
      have hrow : ∀ j : Fin m,
          (Finset.univ.filter (fun t : Fin ((Theta j).dim (0 + 1)) =>
            finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (0 + 1)) ⟨j, t⟩ ∈ I'))
          ∈ admSet (Theta j) (0 + 1) := by
        intro j
        have hinjL : ∀ {t t' : Fin ((Theta j).dim (0 + 1))}, t ≠ t' →
            finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (0 + 1)) ⟨j, t⟩
              ≠ finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (0 + 1)) ⟨j, t'⟩ := by
          intro t t' hne heq
          refine hne ?_
          have h2 := congrArg (fun x =>
            (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (0 + 1))).symm x) heq
          simpa using h2
        by_cases hD0 : D = 0
        · have h2 : (0 : ℕ) = (Theta j).depth := by rw [hdepth j]; exact hD0.symm
          have hIu : I' = Finset.univ := by
            have h3 := hI'
            simp only [admSet] at h3
            rw [if_pos (by rw [hD1]; exact hD0.symm)] at h3
            exact h3
          simp [hIu, admSet, h2]
        · have hIadm : ∀ i ∈ I', ∀ i' ∈ I', i ≠ i' →
              rowPair Theta' 0 i ≠ -(rowPair Theta' 0 i') := by
            have h3 := hI'
            simp only [admSet] at h3
            rw [if_neg (by rw [hD1]; exact fun h => hD0 h.symm)] at h3
            exact h3
          simp only [admSet]
          rw [if_neg (by rw [hdepth j]; exact fun h => hD0 h.symm)]
          intro t ht t' ht' hne hneg
          exact hIadm _ (Finset.mem_filter.mp ht).2 _ (Finset.mem_filter.mp ht').2
            (hinjL hne) (rowP0 j t t' hneg)
      refine le_trans (statopia_math_node_731782076_b233da19 m hm
        (fun j : Fin m => (Theta j).dim (0 + 1)) Nin
        (fun j (r : Fin ((Theta j).dim (0 + 1))) (c : Fin Nin) =>
          (Theta j).weight 0 r (Fin.cast (hin j).symm c)) I' Finset.univ) ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg (m : ℝ))
      refine Real.iSup_le (fun j => ?_) (ciSup_nonneg _ (fun j => factor_nonneg (Theta j) 0))
      rw [colInv ((Theta j).dim (0 + 1)) Nin ((Theta j).dim 0) (hin j).symm ((Theta j).weight 0)]
      exact le_ciSup_factor 0 j _ Finset.univ (hrow j) (by simp [admSet])
    have hClauseL : ∀ l : ℕ, 1 ≤ l → l ≤ D →
        SSNN.ssnpFactor Theta' l ≤ ⨆ j : Fin m, SSNN.ssnpFactor (Theta j) l := by
      intro l hl1 hlD
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      have hcolT : ∀ (j : Fin m) (t t' : Fin ((Theta j).dim (k + 1))),
          rowPair (Theta j) k t = -(rowPair (Theta j) k t') →
          rowPair Theta' k
              (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1)) ⟨j, t⟩)
            = -(rowPair Theta' k
              (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1)) ⟨j, t'⟩)) := by
        intro j t t'
        cases k with
        | zero => exact fun h => rowP0 j t t' h
        | succ k1 => exact fun h => rowP_succ k1 j t t' h
      refine factorBound_of_submatrix (k + 1) ?_
      intro I J hI hJ
      have hbd := statopia_math_node_1697061030_a59862ca m hm
        (fun j : Fin m => (Theta j).dim ((k + 1) + 1)) (fun j : Fin m => (Theta j).dim (k + 1))
        (fun j => (Theta j).weight (k + 1)) I J
      refine le_trans hbd ?_
      refine Real.iSup_le ?_ (ciSup_nonneg _ (fun j => factor_nonneg (Theta j) (k + 1)))
      intro j
      have hinj : ∀ {t t' : Fin ((Theta j).dim ((k + 1) + 1))}, t ≠ t' →
          finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t⟩
            ≠ finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t'⟩ := by
        intro t t' hne heq
        refine hne ?_
        have h2 := congrArg (fun x =>
          (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1))).symm x) heq
        simpa using h2
      have hinj0 : ∀ {t t' : Fin ((Theta j).dim (k + 1))}, t ≠ t' →
          finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1)) ⟨j, t⟩
            ≠ finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1)) ⟨j, t'⟩ := by
        intro t t' hne heq
        refine hne ?_
        have h2 := congrArg (fun x =>
          (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1))).symm x) heq
        simpa using h2
      have hkD' : ¬ (k = D) := by omega
      have hIj : (Finset.univ.filter (fun t : Fin ((Theta j).dim ((k + 1) + 1)) =>
          finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t⟩ ∈ I))
          ∈ admSet (Theta j) ((k + 1) + 1) := by
        by_cases hkD : k + 1 = D
        · have hIuniv : I = Finset.univ := by
            have h2 := hI
            simp only [admSet] at h2
            rw [if_pos (by rw [hD1]; exact hkD)] at h2
            simpa using h2
          have hfil : (Finset.univ.filter (fun t : Fin ((Theta j).dim ((k + 1) + 1)) =>
              finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t⟩ ∈ I))
              = Finset.univ := by
            rw [hIuniv]
            simp
          rw [hfil]
          have h2 : (k + 1) = (Theta j).depth := by rw [hdepth j]; exact hkD
          simp [admSet, h2]
        · have hIadm : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' →
              rowPair Theta' (k + 1) i ≠ -(rowPair Theta' (k + 1) i') := by
            have h2 := hI
            simp only [admSet] at h2
            rw [if_neg (by rw [hD1]; exact hkD)] at h2
            exact h2
          simp only [admSet]
          rw [if_neg (by rw [hdepth j]; exact hkD)]
          intro t ht t' ht' hne hneg
          exact hIadm _ (Finset.mem_filter.mp ht).2 _ (Finset.mem_filter.mp ht').2
            (hinj hne) (rowP_succ k j t t' hneg)
      have hJj : (Finset.univ.filter (fun t : Fin ((Theta j).dim (k + 1)) =>
          finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1)) ⟨j, t⟩ ∈ J))
          ∈ admSet (Theta j) (k + 1) := by
        have hJadm : ∀ i ∈ J, ∀ i' ∈ J, i ≠ i' →
            rowPair Theta' k i ≠ -(rowPair Theta' k i') := by
          have h2 := hJ
          simp only [admSet] at h2
          rw [if_neg (by rw [hD1]; exact hkD')] at h2
          exact h2
        simp only [admSet]
        rw [if_neg (by rw [hdepth j]; exact hkD')]
        intro t ht t' ht' hne hneg
        exact hJadm _ (Finset.mem_filter.mp ht).2 _ (Finset.mem_filter.mp ht').2
          (hinj0 hne) (hcolT j t t' hneg)
      exact le_ciSup_factor (k + 1) j _ _ hIj hJj
    have hsum_cast : ∀ (n q : ℕ) (h : n = q) (f : Fin q → ℝ),
        (∑ c : Fin n, f (Fin.cast h c)) = ∑ c : Fin q, f c := by
      intro n q h f
      subst h
      rfl
    have hmap_sum : ∀ {α β : Type} [DecidableEq α] [DecidableEq β] (s : Finset α)
        (e : α ↪ β) (g : β → ℝ),
        (∑ y ∈ s.map e, g y) = ∑ x ∈ s, g (e x) := by
      intro α β _ _ s e g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          have hmem : e a ∉ s.map e := by
            rw [Finset.mem_map]
            rintro ⟨b, hb, hba⟩
            exact ha ((e.injective hba) ▸ hb)
          rw [Finset.map_insert, Finset.sum_insert hmem, Finset.sum_insert ha, ih]
    have hsum_equiv : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
        (e : α ≃ β) (g : β → ℝ), (∑ a : α, g (e a)) = ∑ b : β, g b := by
      intro α β _ _ _ _ e g
      have h1 := hmap_sum (Finset.univ : Finset α) e.toEmbedding g
      rw [Finset.map_univ_equiv e] at h1
      exact h1.symm
    have hsum_subset : ∀ {α : Type} [DecidableEq α] (s t : Finset α) (f : α → ℝ),
        s ⊆ t → (∀ x ∈ t, x ∉ s → f x = 0) → (∑ x ∈ s, f x) = ∑ x ∈ t, f x := by
      intro α _ s t f
      revert s f
      induction t using Finset.induction_on with
      | empty =>
          intro s f hs hz
          have hse : s = ∅ := Finset.subset_empty.mp hs
          simp [hse]
      | insert a t ha ih =>
          intro s f hs hz
          by_cases has : a ∈ s
          · have hsub : s.erase a ⊆ t := by
              intro x hx
              have hx1 : x ∈ s := Finset.mem_of_mem_erase hx
              have hx2 : x ≠ a := Finset.ne_of_mem_erase hx
              rcases Finset.mem_insert.mp (hs hx1) with h | h
              · exact absurd h hx2
              · exact h
            have hz' : ∀ x ∈ t, x ∉ s.erase a → f x = 0 := by
              intro x hxt hxne
              refine hz x (Finset.mem_insert_of_mem hxt) ?_
              intro hxs
              exact hxne (Finset.mem_erase.mpr ⟨fun hxa => ha (hxa ▸ hxt), hxs⟩)
            rw [← Finset.insert_erase has, Finset.sum_insert (by simp),
              Finset.sum_insert ha, ih (s.erase a) f hsub hz']
          · have hsub : s ⊆ t := by
              intro x hx
              rcases Finset.mem_insert.mp (hs hx) with h | h
              · exact absurd (h ▸ hx) has
              · exact h
            have hfa : f a = 0 := hz a (Finset.mem_insert_self a t) has
            have hz2 : ∀ x ∈ t, x ∉ s → f x = 0 := by
              intro x hxt hxns
              exact hz x (Finset.mem_insert_of_mem hxt) hxns
            rw [Finset.sum_insert ha, hfa, zero_add, ih s f hsub hz2]
    have hsum_subtype : ∀ {α : Type} [DecidableEq α] (u : Finset α) (f : α → ℝ),
        (∑ x ∈ u, f x) = ∑ x : ↥u, f ↑x := by
      intro α _ u f
      have h1 := hmap_sum (Finset.univ : Finset ↥u)
        (⟨Subtype.val, fun a b h => Subtype.ext h⟩ : ↥u ↪ α) f
      have h2 : (Finset.univ : Finset ↥u).map
          (⟨Subtype.val, fun a b h => Subtype.ext h⟩ : ↥u ↪ α) = u := by
        refine Finset.ext (fun y => ?_)
        rw [Finset.mem_map]
        constructor
        · rintro ⟨a, -, rfl⟩
          exact a.2
        · intro hy
          exact ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩
      rw [h2] at h1
      exact h1
    have hsigma_cast : ∀ (p : Fin m → ℕ) (a a' : Fin m) (h : a = a') (c : Fin (p a)),
        (⟨a', Fin.cast (congrArg p h) c⟩ : Sigma fun x : Fin m => Fin (p x)) = ⟨a, c⟩ := by
      intro p a a' h c
      cases h
      rfl
    have hblk : ∀ (n : ℕ) (j : Fin m) (G : Fin (dimB (n + 1)) → ℝ),
        (∀ (r : Fin (dimB (n + 1))), (sig n r).1 ≠ j → G r = 0) →
        (∑ r : Fin (dimB (n + 1)), G r)
          = ∑ c : Fin ((Theta j).dim (n + 1)),
              G (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (n + 1)) ⟨j, c⟩) := by
      intro n j G hG
      let e' : Fin ((Theta j).dim (n + 1)) ↪ Fin (dimB (n + 1)) :=
        ⟨fun c => finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (n + 1)) ⟨j, c⟩, by
          intro c c' hcc
          have h2 : ((⟨j, c⟩ : Sigma fun j' : Fin m => Fin ((Theta j').dim (n + 1)))
              = ⟨j, c'⟩) :=
            (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (n + 1))).injective hcc
          have hv := congrArg
            (fun z : Sigma fun j' : Fin m => Fin ((Theta j').dim (n + 1)) => (z.2 : ℕ)) h2
          exact Fin.ext hv⟩
      let s : Finset (Fin (dimB (n + 1))) :=
        (Finset.univ : Finset (Fin ((Theta j).dim (n + 1)))).map e'
      have hmapmem : ∀ x : Fin (dimB (n + 1)), (x ∈ s) ↔
          ∃ c ∈ (Finset.univ : Finset (Fin ((Theta j).dim (n + 1)))), e' c = x := by
        intro x
        rw [show s = (Finset.univ : Finset (Fin ((Theta j).dim (n + 1)))).map e' from rfl]
        exact Finset.mem_map
      have hmem : ∀ x : Fin (dimB (n + 1)), (x ∈ s) ↔ (sig n x).1 = j := by
        intro x
        constructor
        · intro hx
          obtain ⟨c, -, hc⟩ := (hmapmem x).mp hx
          rw [← hc]
          exact congrArg (fun z : (j' : Fin m) × Fin ((Theta j').dim (n + 1)) => z.1)
            (Equiv.symm_apply_apply _ _)
        · intro hx
          refine (hmapmem x).mpr ⟨Fin.cast
            (congrArg (fun j' : Fin m => (Theta j').dim (n + 1)) hx) (sig n x).2,
            Finset.mem_univ _, ?_⟩
          show finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (n + 1))
            ⟨j, Fin.cast (congrArg (fun j' : Fin m => (Theta j').dim (n + 1)) hx)
              (sig n x).2⟩ = x
          rw [hsigma_cast (fun j' : Fin m => (Theta j').dim (n + 1)) (sig n x).1 j hx (sig n x).2]
          exact Equiv.apply_symm_apply _ _
      have hA := hsum_subset s Finset.univ G (Finset.subset_univ s)
        (fun x _ hx => hG x (fun hc => hx ((hmem x).mpr hc)))
      have hB := hmap_sum (Finset.univ : Finset (Fin ((Theta j).dim (n + 1)))) e' G
      exact hA.symm.trans hB
    have hpt : ∀ (n : ℕ) (x : Fin Nin → ℝ) (r : Fin (dimB (n + 1))),
        Theta'.evalAux (n + 1) x r
          = (Theta (sig n r).1).evalAux (n + 1) (fun k => x (Fin.cast (hin (sig n r).1) k))
              (sig n r).2 := by
      intro n
      induction n with
      | zero =>
        intro x r
        have hwid : ∀ q : Fin Nin, wfun 0 r q
            = (Theta (sig 0 r).1).weight 0 (sig 0 r).2
                (Fin.cast (hin (sig 0 r).1).symm q) := fun q => rfl
        have hbid : bfun 0 r = (Theta (sig 0 r).1).bias 0 (sig 0 r).2 := rfl
        have hsum0 : (∑ q : Fin Nin, wfun 0 r q * x q)
            = ∑ q : Fin ((Theta (sig 0 r).1).dim 0),
                (Theta (sig 0 r).1).weight 0 (sig 0 r).2 q
                  * x (Fin.cast (hin (sig 0 r).1) q) := by
          have h1 : (∑ q : Fin Nin, wfun 0 r q * x q)
              = ∑ q : Fin Nin,
                  (Theta (sig 0 r).1).weight 0 (sig 0 r).2
                      (Fin.cast (hin (sig 0 r).1).symm q)
                    * x (Fin.cast (hin (sig 0 r).1)
                        (Fin.cast (hin (sig 0 r).1).symm q)) := by
            refine Finset.sum_congr rfl (fun q _ => ?_)
            rw [hwid q]
            exact (congrArg (fun z => (Theta (sig 0 r).1).weight 0 (sig 0 r).2
              (Fin.cast (hin (sig 0 r).1).symm q) * x z) (Fin.ext rfl)).symm
          rw [h1]
          exact hsum_cast Nin ((Theta (sig 0 r).1).dim 0) (hin (sig 0 r).1).symm
            (fun c => (Theta (sig 0 r).1).weight 0 (sig 0 r).2 c
              * x (Fin.cast (hin (sig 0 r).1) c))
        show (if 0 < D then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ q : Fin Nin, wfun 0 r q * x q) + bfun 0 r)
          = (if 0 < (Theta (sig 0 r).1).depth then (fun u : ℝ => max u 0)
              else fun u : ℝ => u)
            ((∑ q : Fin ((Theta (sig 0 r).1).dim 0),
                (Theta (sig 0 r).1).weight 0 (sig 0 r).2 q
                  * (fun k => x (Fin.cast (hin (sig 0 r).1) k)) q)
              + (Theta (sig 0 r).1).bias 0 (sig 0 r).2)
        rw [hsum0, hdepth (sig 0 r).1]
      | succ k ih =>
        intro x r
        have hs1 : sig (k + 1) r = (⟨(sig (k + 1) r).1, (sig (k + 1) r).2⟩ :
            (j' : Fin m) × Fin ((Theta j').dim ((k + 1) + 1))) := by
          cases h : sig (k + 1) r
          rfl
        have hrt : r = finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1))
            (⟨(sig (k + 1) r).1, (sig (k + 1) r).2⟩ :
              (j' : Fin m) × Fin ((Theta j').dim ((k + 1) + 1))) :=
          (Equiv.apply_symm_apply _ _).symm.trans
            (congrArg (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1))) hs1)
        have hpt_at : ∀ (S : (j' : Fin m) × Fin ((Theta j').dim (k + 1))),
            Theta'.evalAux (k + 1) x
                (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1)) S)
              = (Theta S.1).evalAux (k + 1) (fun k' => x (Fin.cast (hin S.1) k')) S.2 := by
          intro S
          have hS : sig k (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1)) S) = S :=
            Equiv.symm_apply_apply _ _
          exact (ih x (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1)) S)).trans
            (congrArg (fun S' : (j' : Fin m) × Fin ((Theta j').dim (k + 1)) =>
              (Theta S'.1).evalAux (k + 1) (fun k' => x (Fin.cast (hin S'.1) k')) S'.2) hS)
        let G : Fin (dimB (k + 1)) → ℝ :=
          fun c => wfun (k + 1) r c * Theta'.evalAux (k + 1) x c
        have hG0 : ∀ (c : Fin (dimB (k + 1))), (sig k c).1 ≠ (sig (k + 1) r).1 → G c = 0 := by
          intro c hne
          show wfun (k + 1) r c * Theta'.evalAux (k + 1) x c = 0
          have hw0 : wfun (k + 1) r c = 0 := by
            dsimp only [wfun]
            split_ifs with hh
            · exact absurd hh.symm hne
            · rfl
          rw [hw0, zero_mul]
        have hred := hblk k (sig (k + 1) r).1 G hG0
        have hsumrw : (∑ c : Fin ((Theta (sig (k + 1) r).1).dim (k + 1)),
              G (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1))
                ⟨(sig (k + 1) r).1, c⟩))
            = ∑ c : Fin ((Theta (sig (k + 1) r).1).dim (k + 1)),
                (Theta (sig (k + 1) r).1).weight (k + 1) (sig (k + 1) r).2 c
                  * (Theta (sig (k + 1) r).1).evalAux (k + 1)
                      (fun k' => x (Fin.cast (hin (sig (k + 1) r).1) k')) c := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          have hw : wfun (k + 1) r
              (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1))
                ⟨(sig (k + 1) r).1, c⟩)
              = (Theta (sig (k + 1) r).1).weight (k + 1) (sig (k + 1) r).2 c :=
            (congrArg (fun r' => wfun (k + 1) r'
              (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1))
                ⟨(sig (k + 1) r).1, c⟩)) hrt).trans
              (wfun_blk k (sig (k + 1) r).1 (sig (k + 1) r).2 c)
          have he : Theta'.evalAux (k + 1) x
              (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1))
                ⟨(sig (k + 1) r).1, c⟩)
              = (Theta (sig (k + 1) r).1).evalAux (k + 1)
                  (fun k' => x (Fin.cast (hin (sig (k + 1) r).1) k')) c :=
            hpt_at (⟨(sig (k + 1) r).1, c⟩ : (j' : Fin m) × Fin ((Theta j').dim (k + 1)))
          show wfun (k + 1) r
              (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1))
                ⟨(sig (k + 1) r).1, c⟩)
              * Theta'.evalAux (k + 1) x
                (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1))
                  ⟨(sig (k + 1) r).1, c⟩)
            = (Theta (sig (k + 1) r).1).weight (k + 1) (sig (k + 1) r).2 c
              * (Theta (sig (k + 1) r).1).evalAux (k + 1)
                  (fun k' => x (Fin.cast (hin (sig (k + 1) r).1) k')) c
          rw [hw, he]
        show (if k + 1 < D then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ c : Fin (dimB (k + 1)), G c) + bfun (k + 1) r)
          = (if k + 1 < (Theta (sig (k + 1) r).1).depth then (fun u : ℝ => max u 0)
              else fun u : ℝ => u)
            ((∑ c : Fin ((Theta (sig (k + 1) r).1).dim (k + 1)),
                (Theta (sig (k + 1) r).1).weight (k + 1) (sig (k + 1) r).2 c
                  * (Theta (sig (k + 1) r).1).evalAux (k + 1)
                      (fun k' => x (Fin.cast (hin (sig (k + 1) r).1) k')) c)
              + (Theta (sig (k + 1) r).1).bias (k + 1) (sig (k + 1) r).2)
        rw [show bfun (k + 1) r
              = (Theta (sig (k + 1) r).1).bias (k + 1) (sig (k + 1) r).2 from rfl,
          ← hsumrw, ← hred, hdepth (sig (k + 1) r).1]
    have hptD : ∀ (y : Fin Nin → ℝ) (S : (j' : Fin m) × Fin ((Theta j').dim (D + 1))),
        Theta'.evalAux (D + 1) y
            (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (D + 1)) S)
          = (Theta S.1).evalAux (D + 1) (fun k' => y (Fin.cast (hin S.1) k')) S.2 := by
      intro y S
      have hS : sig D (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (D + 1)) S) = S :=
        Equiv.symm_apply_apply _ _
      exact (hpt D y (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (D + 1)) S)).trans
        (congrArg (fun S' : (j' : Fin m) × Fin ((Theta j').dim (D + 1)) =>
          (Theta S'.1).evalAux (D + 1) (fun k' => y (Fin.cast (hin S'.1) k')) S'.2) hS)
    have hle_sumR : ∀ (j : Fin m),
        (∑ j' ∈ Finset.univ.filter (fun j' : Fin m => j' < j), ((Theta j').dim (D + 1) : ℝ))
          = ∑ i : Fin (j : ℕ),
              ((Theta (Fin.castLE (Nat.le_of_lt j.isLt) i)).dim (D + 1) : ℝ) := by
      intro j
      let e : Fin (j : ℕ) ≃ ↥(Finset.univ.filter (fun j' : Fin m => j' < j)) :=
        { toFun := fun i => ⟨Fin.castLE (Nat.le_of_lt j.isLt) i, by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, i.isLt⟩⟩
          invFun := fun x => ⟨(x : Fin m), by
            have h := x.2
            rw [Finset.mem_filter] at h
            exact h.2⟩
          left_inv := fun i => Fin.ext rfl
          right_inv := fun x => Subtype.ext (Fin.ext rfl) }
      calc (∑ j' ∈ Finset.univ.filter (fun j' : Fin m => j' < j), ((Theta j').dim (D + 1) : ℝ))
          = ∑ x : ↥(Finset.univ.filter (fun j' : Fin m => j' < j)),
              ((Theta (↑x : Fin m)).dim (D + 1) : ℝ) :=
            hsum_subtype _ (fun j' => ((Theta j').dim (D + 1) : ℝ))
        _ = ∑ i : Fin (j : ℕ), ((Theta (↑(e i) : Fin m)).dim (D + 1) : ℝ) :=
            (hsum_equiv e (fun x => ((Theta (↑x : Fin m)).dim (D + 1) : ℝ))).symm
        _ = ∑ i : Fin (j : ℕ),
              ((Theta (Fin.castLE (Nat.le_of_lt j.isLt) i)).dim (D + 1) : ℝ) := rfl
    have hle_sum : ∀ (j : Fin m),
        (∑ j' ∈ Finset.univ.filter (fun j' : Fin m => j' < j), (Theta j').dim (D + 1))
          = ∑ i : Fin (j : ℕ),
              (Theta (Fin.castLE (Nat.le_of_lt j.isLt) i)).dim (D + 1) := by
      intro j
      have hcast : ((∑ j' ∈ Finset.univ.filter (fun j' : Fin m => j' < j),
            (Theta j').dim (D + 1) : ℕ) : ℝ)
          = (((∑ i : Fin (j : ℕ),
              (Theta (Fin.castLE (Nat.le_of_lt j.isLt) i)).dim (D + 1)) : ℕ) : ℝ) := by
        push_cast
        exact hle_sumR j
      exact_mod_cast hcast










    have heval0 : ∀ (x : Fin Nin → ℝ) (j : Fin m) (i : Fin (Ndim j)),
        Theta'.eval (fun k => x (Fin.cast h01 k))
            (Fin.cast (show (∑ j' : Fin m, Ndim j') = Theta'.dim (Theta'.depth + 1) from by
                rw [hD1]
                exact h11.symm)
              (show Fin (∑ j' : Fin m, Ndim j') from
                ⟨(∑ j' ∈ Finset.univ.filter (fun j' : Fin m => j' < j), Ndim j') + (i : ℕ), by
                  have hmem : j ∉ Finset.univ.filter (fun j' : Fin m => j' < j) := by simp
                  have hle : Ndim j
                        + (∑ j' ∈ Finset.univ.filter (fun j' : Fin m => j' < j), Ndim j')
                      ≤ ∑ j' : Fin m, Ndim j' := by
                    rw [← Finset.sum_insert hmem]
                    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      (fun y _ _ => Nat.zero_le _)
                  have hi : (i : ℕ) < Ndim j := i.isLt
                  omega⟩))
          = (Theta j).eval (fun k => x (Fin.cast (hin j) k))
              (Fin.cast (show Ndim j = (Theta j).dim ((Theta j).depth + 1) from by
                  rw [hdepth j]
                  exact (hout j).symm) i) := by
      intro x j i
      have hcastD : Ndim j = (Theta j).dim (D + 1) := by rw [hout j]
      have hbnd : (∑ j' ∈ Finset.univ.filter (fun j' : Fin m => j' < j), Ndim j') + (i : ℕ)
          < ∑ j' : Fin m, Ndim j' := by
        have hmem : j ∉ Finset.univ.filter (fun j' : Fin m => j' < j) := by simp
        have hle : Ndim j + (∑ j' ∈ Finset.univ.filter (fun j' : Fin m => j' < j), Ndim j')
              ≤ ∑ j' : Fin m, Ndim j' := by
          rw [← Finset.sum_insert hmem]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun y _ _ => Nat.zero_le _)
        have hi : (i : ℕ) < Ndim j := i.isLt
        omega
      have hval : ((∑ j' ∈ Finset.univ.filter (fun j' : Fin m => j' < j), Ndim j') + (i : ℕ))
          = ((finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (D + 1))
              (⟨j, Fin.cast hcastD i⟩ : (j' : Fin m) × Fin ((Theta j').dim (D + 1))) :
                Fin (∑ j' : Fin m, (Theta j').dim (D + 1))) : ℕ) := by
        rw [finSigmaFinEquiv_apply]
        rw [← hle_sum j]
        rw [Finset.sum_congr rfl (fun j' _ => hout j')]
        rw [show ((Fin.cast hcastD i : Fin ((Theta j).dim (D + 1))) : ℕ) = (i : ℕ) from rfl]
      have hidx : (Fin.cast h11.symm
            (⟨(∑ j' ∈ Finset.univ.filter (fun j' : Fin m => j' < j), Ndim j') + (i : ℕ), hbnd⟩ :
              Fin (∑ j' : Fin m, Ndim j')))
          = (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (D + 1))
              (⟨j, Fin.cast hcastD i⟩ : (j' : Fin m) × Fin ((Theta j').dim (D + 1))) :
                Fin (∑ j' : Fin m, (Theta j').dim (D + 1))) := by
        refine Fin.ext ?_
        show ((∑ j' ∈ Finset.univ.filter (fun j' : Fin m => j' < j), Ndim j') + (i : ℕ))
          = ((finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (D + 1))
              (⟨j, Fin.cast hcastD i⟩ : (j' : Fin m) × Fin ((Theta j').dim (D + 1))) :
                Fin (∑ j' : Fin m, (Theta j').dim (D + 1))) : ℕ)
        exact hval
      show Theta'.evalAux (D + 1) x
            (Fin.cast h11.symm
              (⟨(∑ j' ∈ Finset.univ.filter (fun j' : Fin m => j' < j), Ndim j') + (i : ℕ), hbnd⟩ :
                Fin (∑ j' : Fin m, Ndim j')))
          = (Theta j).eval (fun k => x (Fin.cast (hin j) k))
              (Fin.cast (show Ndim j = (Theta j).dim ((Theta j).depth + 1) from by
                  rw [hdepth j]
                  exact (hout j).symm) i)
      have heval_tr : ∀ (P : SSNN) (d N : ℕ) (hd : P.depth = d) (y : Fin (P.dim 0) → ℝ)
          (ii : Fin N) (q : N = P.dim (d + 1)),
          P.evalAux (d + 1) y (Fin.cast q ii) = P.eval y (Fin.cast (hd.symm ▸ q) ii) := by
        intro P d N hd y ii q
        cases hd
        rfl
      have htr : (Theta j).evalAux (D + 1) (fun k' => x (Fin.cast (hin j) k')) (Fin.cast hcastD i)
          = (Theta j).eval (fun k => x (Fin.cast (hin j) k))
              (Fin.cast (show Ndim j = (Theta j).dim ((Theta j).depth + 1) from by
                  rw [hdepth j]
                  exact (hout j).symm) i) :=
        heval_tr (Theta j) D (Ndim j) (hdepth j) (fun k' => x (Fin.cast (hin j) k')) i hcastD
      refine Eq.trans (congrArg (fun r => Theta'.evalAux (D + 1) x r) hidx) ?_
      exact (hptD x (⟨j, Fin.cast hcastD i⟩ :
        (j' : Fin m) × Fin ((Theta j').dim (D + 1)))).trans htr
    have hnn : ∀ j : Fin m, 0 ≤ SSNN.splitNormProduct (Theta j) := by
      intro j
      unfold SSNN.splitNormProduct
      exact Finset.prod_nonneg (fun l _ => factor_nonneg (Theta j) l)
    by_cases hP0 : (⨆ j : Fin m, SSNN.splitNormProduct (Theta j)) = 0
    · obtain ⟨T, hdT, h0T, h1T, hwT, hevT, hprodT, hfac0T, hfacLT⟩ :=
        statopia_math_node_2679696619_9f691085 m D Nin hm Theta Ndim W hdepth hin hout hW hP0
      refine ⟨T, hdT, h0T, h1T, hwT, ?_, hfac0T, hfacLT, ?_⟩
      · intro x j i
        have hsumN : (∑ j' ∈ Finset.univ.filter (fun j' : Fin m => j' < j), Ndim j')
            = ∑ i' : Fin (j : ℕ), Ndim (Fin.castLE (Nat.le_of_lt j.isLt) i') := by
          have e1 : (∑ i' : Fin (j : ℕ), Ndim (Fin.castLE (Nat.le_of_lt j.isLt) i'))
              = ∑ i' : Fin (j : ℕ),
                  (Theta (Fin.castLE (Nat.le_of_lt j.isLt) i')).dim (D + 1) :=
            Finset.sum_congr rfl
              (fun i' _ => (hout (Fin.castLE (Nat.le_of_lt j.isLt) i')).symm)
          rw [e1, ← hle_sum j]
          exact Finset.sum_congr rfl (fun j' _ => (hout j').symm)
        have hidxR : (Fin.cast (show Ndim j = (Theta j).dim ((Theta j).depth + 1) from by
              rw [hdepth j]
              exact (hout j).symm) i)
            = (Fin.cast (congrArg (fun n => (Theta j).dim (n + 1)) (hdepth j)).symm
                (Fin.cast (hout j).symm i)) := by
          exact Fin.ext rfl
        rw [hidxR, ← hevT x j i]
        refine congrArg (fun r => T.eval (fun k => x (Fin.cast h0T k)) r) ?_
        refine Fin.ext ?_
        show ((∑ j' ∈ Finset.univ.filter (fun j' : Fin m => j' < j), Ndim j') + (i : ℕ))
          = ((finSigmaFinEquiv (n := fun j' : Fin m => Ndim j')
              (⟨j, i⟩ : (j' : Fin m) × Fin (Ndim j')) : Fin (∑ j' : Fin m, Ndim j')) : ℕ)
        rw [finSigmaFinEquiv_apply, hsumN]
      · rw [hprodT]
        exact mul_nonneg (Real.sqrt_nonneg (m : ℝ)) (ciSup_nonneg _ hnn)
    · by_cases hD0 : D = 0
      · refine ⟨Theta', hD1, h01, h11, hwd, heval0, hClause0, hClauseL, ?_⟩
        have hprod1 : ∀ (f : ℕ → ℝ), (∏ l ∈ Finset.range 1, f l) = f 0 := by
          intro f
          rw [Finset.prod_range_succ']
          simp
        have hP' : SSNN.splitNormProduct Theta' = SSNN.ssnpFactor Theta' 0 := by
          unfold SSNN.splitNormProduct
          rw [hD1, hD0]
          exact hprod1 _
        have hQ : ∀ j : Fin m,
            SSNN.splitNormProduct (Theta j) = SSNN.ssnpFactor (Theta j) 0 := by
          intro j
          unfold SSNN.splitNormProduct
          rw [hdepth j, hD0]
          exact hprod1 _
        have hQeq : (⨆ j : Fin m, SSNN.splitNormProduct (Theta j))
            = (⨆ j : Fin m, SSNN.ssnpFactor (Theta j) 0) := by
          refine le_antisymm ?_ ?_
          · refine Real.iSup_le (fun j => ?_)
              (ciSup_nonneg _ (fun j => factor_nonneg (Theta j) 0))
            rw [hQ j]
            exact le_ciSup (Finite.bddAbove_range
              (fun j' : Fin m => SSNN.ssnpFactor (Theta j') 0)) j
          · refine Real.iSup_le (fun j => ?_) (ciSup_nonneg _ (fun j => ?_))
            · rw [← hQ j]
              exact le_ciSup (Finite.bddAbove_range
                (fun j' : Fin m => SSNN.splitNormProduct (Theta j'))) j
            · unfold SSNN.splitNormProduct
              exact Finset.prod_nonneg (fun l _ => factor_nonneg (Theta j) l)
        rw [hP', hQeq]
        exact hClause0
      · have hDpos : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr hD0
        have hPpos0 : 0 < (⨆ j : Fin m, SSNN.splitNormProduct (Theta j)) :=
          lt_of_le_of_ne (ciSup_nonneg _ hnn) (Ne.symm hP0)
        have hPprod : (⨆ j : Fin m, SSNN.splitNormProduct (Theta j))
            = ⨆ j : Fin m, ∏ l ∈ Finset.range (D + 1), SSNN.ssnpFactor (Theta j) l := by
          refine congrArg (fun F : Fin m → ℝ => ⨆ j : Fin m, F j) ?_
          funext j
          unfold SSNN.splitNormProduct
          rw [hdepth j]
        have hPpos : 0 < ⨆ j : Fin m, ∏ l ∈ Finset.range (D + 1), SSNN.ssnpFactor (Theta j) l := by
          rw [← hPprod]
          exact hPpos0
        obtain ⟨s, hs_nn, hs_out, hs_prod, hs_layer, hs_bd⟩ :=
          statopia_math_node_1245315882_227fb5c2 m D hm hDpos
            (fun j l => SSNN.ssnpFactor (Theta j) l)
            (fun j l _ => factor_nonneg (Theta j) l) hPpos
        have hs_pos : ∀ (j : Fin m) (l : ℕ), l ≤ D → 0 < s j l := by
          intro j l hl
          rcases lt_or_eq_of_le (hs_nn j l hl) with h | h
          · exact h
          · exfalso
            have hmem : l ∈ Finset.range (D + 1) := Finset.mem_range.mpr (by omega)
            have hz : (∏ l' ∈ Finset.range (D + 1), s j l') = 0 :=
              Finset.prod_eq_zero hmem h.symm
            rw [hs_prod j] at hz
            exact one_ne_zero hz
        let bet : Fin m → ℕ → ℝ := fun j l => Nat.rec 1 (fun k b => b * s j k) l
        have hbetS : ∀ (j : Fin m) (k : ℕ), bet j (k + 1) = bet j k * s j k := fun j k => rfl
        have hbet_prod : ∀ (j : Fin m) (n : ℕ),
            bet j n = ∏ k ∈ Finset.range n, s j k := by
          intro j n
          induction n with
          | zero => rfl
          | succ k ih => rw [hbetS j k, ih, Finset.prod_range_succ]
        have hbet_pos : ∀ (j : Fin m) (n : ℕ), n ≤ D → 0 < bet j n := by
          intro j n hn
          rw [hbet_prod j n]
          refine Finset.prod_pos (fun k hk => ?_)
          rw [Finset.mem_range] at hk
          exact hs_pos j k (by omega)
        have hbetD : ∀ j : Fin m, bet j (D + 1) = 1 := by
          intro j
          rw [hbet_prod j (D + 1), hs_prod j]
        have hbet_ratio : ∀ (j : Fin m) (l : ℕ), l ≤ D → bet j (l + 1) / bet j l = s j l := by
          intro j l hl
          have hne : bet j l ≠ 0 := ne_of_gt (hbet_pos j l hl)
          rw [hbetS j l]
          field_simp
        let wt : (l : ℕ) → Matrix (Fin (dimB (l + 1))) (Fin (dimB l)) ℝ :=
          fun l r c => (bet (sig l r).1 (l + 1) / bet (sig l r).1 l) * wfun l r c
        let bt : (l : ℕ) → Fin (dimB (l + 1)) → ℝ :=
          fun l r => bet (sig l r).1 (l + 1) * bfun l r
        let ThetaS : SSNN := { depth := D, dim := dimB, weight := wt, bias := bt }
        have hbet_pos' : ∀ (j : Fin m) (n : ℕ), n ≤ D + 1 → 0 < bet j n := by
          intro j n hn
          rcases lt_or_eq_of_le hn with h | h
          · exact hbet_pos j n (by omega)
          · rw [h, hbetD j]
            exact one_pos
        have hscale : ∀ (n : ℕ), n ≤ D → ∀ (x : Fin Nin → ℝ) (r : Fin (dimB (n + 1))),
            ThetaS.evalAux (n + 1) x r
              = bet (sig n r).1 (n + 1) * Theta'.evalAux (n + 1) x r := by
          intro n
          induction n with
          | zero =>
            intro _ x r
            have hwt0 : ∀ c : Fin Nin,
                wt 0 r c = bet (sig 0 r).1 (0 + 1) * wfun 0 r c := by
              intro c
              show (bet (sig 0 r).1 (0 + 1) / bet (sig 0 r).1 0) * wfun 0 r c
                = bet (sig 0 r).1 (0 + 1) * wfun 0 r c
              rw [show bet (sig 0 r).1 0 = 1 from rfl, div_one]
            have hsum0 : (∑ c : Fin Nin, wt 0 r c * x c)
                = bet (sig 0 r).1 (0 + 1) * ∑ c : Fin Nin, wfun 0 r c * x c := by
              rw [show (∑ c : Fin Nin, wt 0 r c * x c)
                  = ∑ c : Fin Nin,
                      bet (sig 0 r).1 (0 + 1) * (wfun 0 r c * x c) from
                Finset.sum_congr rfl (fun c _ => by rw [hwt0 c]; ring)]
              exact hsum_mul Nin _ _
            show (if 0 < D then (fun u : ℝ => max u 0) else fun u : ℝ => u)
                ((∑ c : Fin Nin, wt 0 r c * x c) + bt 0 r)
              = bet (sig 0 r).1 (0 + 1)
                * ((if 0 < D then (fun u : ℝ => max u 0) else fun u : ℝ => u)
                    ((∑ c : Fin Nin, wfun 0 r c * x c) + bfun 0 r))
            rw [hsum0,
              show bt 0 r = bet (sig 0 r).1 (0 + 1) * bfun 0 r from rfl, ← mul_add]
            by_cases hD : 0 < D
            · rw [if_pos hD]
              exact hrelu_mul _ _ (le_of_lt (hbet_pos' (sig 0 r).1 (0 + 1) (by omega)))
            · rw [if_neg hD]
          | succ k ih =>
            intro hk x r
            have hkD : k ≤ D := by omega
            have hpos2 : 0 < bet (sig (k + 1) r).1 (k + 2) :=
              hbet_pos' (sig (k + 1) r).1 (k + 2) (by omega)
            have hwtk : ∀ c : Fin (dimB (k + 1)),
                wt (k + 1) r c * ThetaS.evalAux (k + 1) x c
                  = bet (sig (k + 1) r).1 (k + 2)
                      * (wfun (k + 1) r c * Theta'.evalAux (k + 1) x c) := by
              intro c
              have hIH := ih hkD x c
              show (bet (sig (k + 1) r).1 ((k + 1) + 1) / bet (sig (k + 1) r).1 (k + 1))
                  * wfun (k + 1) r c * ThetaS.evalAux (k + 1) x c
                = bet (sig (k + 1) r).1 (k + 2)
                    * (wfun (k + 1) r c * Theta'.evalAux (k + 1) x c)
              rw [hIH]
              by_cases hb : (sig (k + 1) r).1 = (sig k c).1
              · rw [show bet (sig k c).1 (k + 1) = bet (sig (k + 1) r).1 (k + 1) from by rw [hb],
                  hbet_ratio (sig (k + 1) r).1 (k + 1) (by omega),
                  hbetS (sig (k + 1) r).1 (k + 1)]
                ring
              · have hw0 : wfun (k + 1) r c = 0 := by
                  have h1 : wfun (k + 1) r c
                      = (if h : (sig (k + 1) r).1 = (sig k c).1 then
                          (Theta (sig (k + 1) r).1).weight (k + 1) (sig (k + 1) r).2
                            (Fin.cast (by rw [h]) (sig k c).2)
                        else 0) := rfl
                  rw [h1, dif_neg hb]
                rw [hw0]
                ring
            have hsumk : (∑ c : Fin (dimB (k + 1)),
                  wt (k + 1) r c * ThetaS.evalAux (k + 1) x c)
                = bet (sig (k + 1) r).1 (k + 2)
                    * ∑ c : Fin (dimB (k + 1)),
                        wfun (k + 1) r c * Theta'.evalAux (k + 1) x c := by
              rw [show (∑ c : Fin (dimB (k + 1)),
                    wt (k + 1) r c * ThetaS.evalAux (k + 1) x c)
                  = ∑ c : Fin (dimB (k + 1)),
                      bet (sig (k + 1) r).1 (k + 2)
                        * (wfun (k + 1) r c * Theta'.evalAux (k + 1) x c) from
                Finset.sum_congr rfl (fun c _ => hwtk c)]
              exact hsum_mul (dimB (k + 1)) _ _
            show (if k + 1 < D then (fun u : ℝ => max u 0) else fun u : ℝ => u)
                ((∑ c : Fin (dimB (k + 1)),
                    wt (k + 1) r c * ThetaS.evalAux (k + 1) x c) + bt (k + 1) r)
              = bet (sig (k + 1) r).1 (k + 2)
                * ((if k + 1 < D then (fun u : ℝ => max u 0) else fun u : ℝ => u)
                    ((∑ c : Fin (dimB (k + 1)),
                        wfun (k + 1) r c * Theta'.evalAux (k + 1) x c) + bfun (k + 1) r))
            rw [hsumk,
              show bt (k + 1) r = bet (sig (k + 1) r).1 (k + 2) * bfun (k + 1) r from rfl,
              ← mul_add]
            by_cases hD' : k + 1 < D
            · rw [if_pos hD']
              exact hrelu_mul _ _ (le_of_lt hpos2)
            · rw [if_neg hD']
        have hnorm_smul : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
            (M : Matrix α β ℝ) (a : ℝ), 0 ≤ a →
            matOpNorm (a • M) = a * matOpNorm M := by
          intro α β _ _ _ M a ha
          have h1 : Matrix.toEuclideanLin (a • M) = a • Matrix.toEuclideanLin M :=
            (Matrix.toEuclideanLin).map_smul a M
          have h2 : LinearMap.toContinuousLinearMap (a • Matrix.toEuclideanLin M)
              = a • LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) := by
            ext v
            rfl
          unfold matOpNorm
          rw [h1, h2, norm_smul, Real.norm_of_nonneg ha]
        have hsmul_sub : ∀ (p q : ℕ) (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p))
            (J : Finset (Fin q)) (a : ℝ), 0 ≤ a →
            submatrixNorm (fun i c => a * W i c) I J = a * submatrixNorm W I J := by
          intro p q W I J a ha
          unfold submatrixNorm
          by_cases h : I.Nonempty ∧ J.Nonempty
          · rw [if_pos h, if_pos h]
            have h1 : (fun (i : ↥I) (c : ↥J) => a * W ↑i ↑c)
                = a • (fun (i : ↥I) (c : ↥J) => W ↑i ↑c) := rfl
            rw [h1]
            exact hnorm_smul _ a ha
          · rw [if_neg h, if_neg h, mul_zero]
        have hscaleRow : ∀ (l : ℕ) (j : Fin m) (t t' : Fin ((Theta j).dim (l + 1))),
            rowPair Theta' l
                (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (l + 1)) ⟨j, t⟩)
              = -(rowPair Theta' l
                (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (l + 1)) ⟨j, t'⟩)) →
            rowPair ThetaS l
                (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (l + 1)) ⟨j, t⟩)
              = -(rowPair ThetaS l
                (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (l + 1)) ⟨j, t'⟩)) := by
          intro l j t t' h
          have hst : ∀ (u : Fin ((Theta j).dim (l + 1))),
              sig l (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (l + 1)) ⟨j, u⟩)
                = ⟨j, u⟩ := fun u => Equiv.symm_apply_apply _ _
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          dsimp only [rowPair] at h1 h2
          refine Prod.ext ?_ ?_
          · funext c
            have hcc : wfun l
                  (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (l + 1)) ⟨j, t⟩) c
                = - wfun l
                  (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (l + 1)) ⟨j, t'⟩) c :=
              congrFun h1 c
            show (bet (sig l (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (l + 1))
                    ⟨j, t⟩)).1 (l + 1)
                  / bet (sig l (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (l + 1))
                    ⟨j, t⟩)).1 l)
                * wfun l (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (l + 1)) ⟨j, t⟩) c
              = -((bet (sig l (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (l + 1))
                    ⟨j, t'⟩)).1 (l + 1)
                  / bet (sig l (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (l + 1))
                    ⟨j, t'⟩)).1 l)
                * wfun l (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (l + 1)) ⟨j, t'⟩) c)
            rw [hcc, hst t, hst t']
            ring
          · have hbb : bfun l
                  (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (l + 1)) ⟨j, t⟩)
                = - bfun l
                  (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (l + 1)) ⟨j, t'⟩) := h2
            show bet (sig l (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (l + 1))
                    ⟨j, t⟩)).1 (l + 1)
                  * bfun l (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (l + 1)) ⟨j, t⟩)
              = -(bet (sig l (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (l + 1))
                    ⟨j, t'⟩)).1 (l + 1)
                  * bfun l (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (l + 1)) ⟨j, t'⟩))
            rw [hbb, hst t, hst t']
            ring
        have hScaled0 : SSNN.ssnpFactor ThetaS 0 ≤
            Real.sqrt (m : ℝ) * (⨆ j : Fin m, s j 0 * SSNN.ssnpFactor (Theta j) 0) := by
          have hwt0 : ∀ (r : Fin (dimB (0 + 1))) (c : Fin Nin),
              ThetaS.weight 0 r c
                = s (sig 0 r).1 0 * (Theta (sig 0 r).1).weight 0 (sig 0 r).2
                    (Fin.cast (hin (sig 0 r).1).symm c) := by
            intro r c
            show (bet (sig 0 r).1 (0 + 1) / bet (sig 0 r).1 0) * wfun 0 r c
              = s (sig 0 r).1 0 * (Theta (sig 0 r).1).weight 0 (sig 0 r).2
                  (Fin.cast (hin (sig 0 r).1).symm c)
            rw [hbet_ratio (sig 0 r).1 0 (by omega)]
          have hWeq : ThetaS.weight 0
              = (fun (r : Fin (∑ j' : Fin m, (Theta j').dim (0 + 1))) (c : Fin Nin) =>
                  s ((finSigmaFinEquiv (n := fun j' : Fin m =>
                      (Theta j').dim (0 + 1))).symm r).1 0
                    * (Theta ((finSigmaFinEquiv (n := fun j' : Fin m =>
                        (Theta j').dim (0 + 1))).symm r).1).weight 0
                        ((finSigmaFinEquiv (n := fun j' : Fin m =>
                          (Theta j').dim (0 + 1))).symm r).2
                        (Fin.cast (hin ((finSigmaFinEquiv (n := fun j' : Fin m =>
                          (Theta j').dim (0 + 1))).symm r).1).symm c)) := by
            funext r c
            exact hwt0 r c
          unfold SSNN.ssnpFactor
          rw [hWeq]
          refine Real.sSup_le ?_ (mul_nonneg (Real.sqrt_nonneg _) (ciSup_nonneg _
            (fun j => mul_nonneg (le_of_lt (hs_pos j 0 (by omega)))
              (factor_nonneg (Theta j) 0))))
          rintro c ⟨I, J, hI, hJ, rfl⟩
          have hJu : J = (Finset.univ : Finset (Fin Nin)) := hJ
          rw [hJu]
          have hI' : I ∈ admSet ThetaS (0 + 1) := hI
          have hIadm : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' →
              rowPair ThetaS 0 i ≠ -(rowPair ThetaS 0 i') := by
            have h3 := hI'
            simp only [admSet] at h3
            rw [if_neg (by rw [show ThetaS.depth = D from rfl]; exact fun h => hD0 h.symm)] at h3
            exact h3
          have hinjL : ∀ {j : Fin m} {t t' : Fin ((Theta j).dim (0 + 1))}, t ≠ t' →
              finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (0 + 1)) ⟨j, t⟩
                ≠ finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (0 + 1)) ⟨j, t'⟩ := by
            intro j t t' hne heq
            refine hne ?_
            have h2 := congrArg (fun x =>
              (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (0 + 1))).symm x) heq
            simpa using h2
          have hrow : ∀ j : Fin m,
              (Finset.univ.filter (fun t : Fin ((Theta j).dim (0 + 1)) =>
                finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (0 + 1)) ⟨j, t⟩ ∈ I))
              ∈ admSet (Theta j) (0 + 1) := by
            intro j
            simp only [admSet]
            rw [if_neg (by rw [hdepth j]; exact fun h => hD0 h.symm)]
            intro t ht t' ht' hne hneg
            exact hIadm _ (Finset.mem_filter.mp ht).2 _ (Finset.mem_filter.mp ht').2
              (hinjL hne) (hscaleRow 0 j t t' (rowP0 j t t' hneg))
          refine le_trans (statopia_math_node_731782076_b233da19 m hm
            (fun j : Fin m => (Theta j).dim (0 + 1)) Nin
            (fun j (x : Fin ((Theta j).dim (0 + 1))) (y : Fin Nin) =>
              s j 0 * (Theta j).weight 0 x (Fin.cast (hin j).symm y)) I Finset.univ) ?_
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg (m : ℝ))
          refine Real.iSup_le (fun j => ?_) (ciSup_nonneg _
            (fun j => mul_nonneg (le_of_lt (hs_pos j 0 (by omega)))
              (factor_nonneg (Theta j) 0)))
          rw [hsmul_sub ((Theta j).dim (0 + 1)) Nin
            (fun (x : Fin ((Theta j).dim (0 + 1))) (y : Fin Nin) =>
              (Theta j).weight 0 x (Fin.cast (hin j).symm y)) _ Finset.univ (s j 0)
            (le_of_lt (hs_pos j 0 (by omega)))]
          rw [colInv ((Theta j).dim (0 + 1)) Nin ((Theta j).dim 0) (hin j).symm
            ((Theta j).weight 0)]
          exact le_trans
            (mul_le_mul_of_nonneg_left
              (hle_factor (Theta j) 0 _ Finset.univ (hrow j) (by simp [admSet]))
              (le_of_lt (hs_pos j 0 (by omega))))
            (le_ciSup (Finite.bddAbove_range (fun j' : Fin m =>
              s j' 0 * SSNN.ssnpFactor (Theta j') 0)) j)
        have hScaledL : ∀ l : ℕ, 1 ≤ l → l ≤ D →
            SSNN.ssnpFactor ThetaS l ≤ ⨆ j : Fin m, s j l * SSNN.ssnpFactor (Theta j) l := by
          intro l hl1 hlD
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
          have hk1D : k + 1 ≤ D := by omega
          have hkD' : ¬ (k = D) := by omega
          have hcolS : ∀ (j : Fin m) (t t' : Fin ((Theta j).dim (k + 1))),
              rowPair (Theta j) k t = -(rowPair (Theta j) k t') →
              rowPair ThetaS k
                  (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1)) ⟨j, t⟩)
                = -(rowPair ThetaS k
                  (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1)) ⟨j, t'⟩)) := by
            intro j t t'
            cases k with
            | zero => exact fun h => hscaleRow 0 j t t' (rowP0 j t t' h)
            | succ k1 => exact fun h => hscaleRow (k1 + 1) j t t' (rowP_succ k1 j t t' h)
          have hWeq : ThetaS.weight (k + 1)
              = (fun (r : Fin (dimB ((k + 1) + 1))) (c : Fin (dimB (k + 1))) =>
                  if h : (sig (k + 1) r).1 = (sig k c).1 then
                    s (sig (k + 1) r).1 (k + 1) * (Theta (sig (k + 1) r).1).weight (k + 1)
                      (sig (k + 1) r).2 (Fin.cast (by rw [h]) (sig k c).2)
                  else 0) := by
            funext r c
            show (bet (sig (k + 1) r).1 ((k + 1) + 1) / bet (sig (k + 1) r).1 (k + 1))
                * wfun (k + 1) r c = _
            by_cases hb : (sig (k + 1) r).1 = (sig k c).1
            · rw [show wfun (k + 1) r c = (if h : (sig (k + 1) r).1 = (sig k c).1 then
                  (Theta (sig (k + 1) r).1).weight (k + 1) (sig (k + 1) r).2
                    (Fin.cast (by rw [h]) (sig k c).2) else 0) from rfl,
                dif_pos hb, dif_pos hb, hbet_ratio (sig (k + 1) r).1 (k + 1) hk1D]
            · rw [show wfun (k + 1) r c = (if h : (sig (k + 1) r).1 = (sig k c).1 then
                  (Theta (sig (k + 1) r).1).weight (k + 1) (sig (k + 1) r).2
                    (Fin.cast (by rw [h]) (sig k c).2) else 0) from rfl,
                dif_neg hb, dif_neg hb, mul_zero]
          unfold SSNN.ssnpFactor
          refine Real.sSup_le ?_ (ciSup_nonneg _ (fun j => mul_nonneg
            (le_of_lt (hs_pos j (k + 1) hk1D)) (factor_nonneg (Theta j) (k + 1))))
          rintro c ⟨I, J, hI, hJ, rfl⟩
          rw [hWeq]
          refine le_trans (statopia_math_node_1697061030_a59862ca m hm
            (fun j : Fin m => (Theta j).dim ((k + 1) + 1))
            (fun j : Fin m => (Theta j).dim (k + 1))
            (fun j (x : Fin ((Theta j).dim ((k + 1) + 1))) (y : Fin ((Theta j).dim (k + 1))) =>
              s j (k + 1) * (Theta j).weight (k + 1) x y) I J) ?_
          refine Real.iSup_le (fun j => ?_) (ciSup_nonneg _ (fun j => mul_nonneg
            (le_of_lt (hs_pos j (k + 1) hk1D)) (factor_nonneg (Theta j) (k + 1))))
          have hinj : ∀ {t t' : Fin ((Theta j).dim ((k + 1) + 1))}, t ≠ t' →
              finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t⟩
                ≠ finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t'⟩ := by
            intro t t' hne heq
            refine hne ?_
            have h2 := congrArg (fun x =>
              (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1))).symm x) heq
            simpa using h2
          have hinj0 : ∀ {t t' : Fin ((Theta j).dim (k + 1))}, t ≠ t' →
              finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1)) ⟨j, t⟩
                ≠ finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1)) ⟨j, t'⟩ := by
            intro t t' hne heq
            refine hne ?_
            have h2 := congrArg (fun x =>
              (finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1))).symm x) heq
            simpa using h2
          have hIj : (Finset.univ.filter (fun t : Fin ((Theta j).dim ((k + 1) + 1)) =>
              finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t⟩ ∈ I))
              ∈ admSet (Theta j) ((k + 1) + 1) := by
            by_cases hkD : k + 1 = D
            · have hIuniv : I = Finset.univ := by
                have h2 := hI
                simp only [admSet] at h2
                rw [if_pos (by rw [show ThetaS.depth = D from rfl]; exact hkD)] at h2
                simpa using h2
              have hfil : (Finset.univ.filter (fun t : Fin ((Theta j).dim ((k + 1) + 1)) =>
                  finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim ((k + 1) + 1)) ⟨j, t⟩ ∈ I))
                  = Finset.univ := by
                rw [hIuniv]
                simp
              rw [hfil]
              have h2 : (k + 1) = (Theta j).depth := by rw [hdepth j]; exact hkD
              simp [admSet, h2]
            · have hIadm : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' →
                  rowPair ThetaS (k + 1) i ≠ -(rowPair ThetaS (k + 1) i') := by
                have h2 := hI
                simp only [admSet] at h2
                rw [if_neg (by rw [show ThetaS.depth = D from rfl]; exact hkD)] at h2
                exact h2
              simp only [admSet]
              rw [if_neg (by rw [hdepth j]; exact hkD)]
              intro t ht t' ht' hne hneg
              exact hIadm _ (Finset.mem_filter.mp ht).2 _ (Finset.mem_filter.mp ht').2
                (hinj hne) (hscaleRow (k + 1) j t t' (rowP_succ k j t t' hneg))
          have hJj : (Finset.univ.filter (fun t : Fin ((Theta j).dim (k + 1)) =>
              finSigmaFinEquiv (n := fun j' : Fin m => (Theta j').dim (k + 1)) ⟨j, t⟩ ∈ J))
              ∈ admSet (Theta j) (k + 1) := by
            have hJadm : ∀ i ∈ J, ∀ i' ∈ J, i ≠ i' →
                rowPair ThetaS k i ≠ -(rowPair ThetaS k i') := by
              have h2 := hJ
              simp only [admSet] at h2
              rw [if_neg (by rw [show ThetaS.depth = D from rfl]; exact hkD')] at h2
              exact h2
            simp only [admSet]
            rw [if_neg (by rw [hdepth j]; exact hkD')]
            intro t ht t' ht' hne hneg
            exact hJadm _ (Finset.mem_filter.mp ht).2 _ (Finset.mem_filter.mp ht').2
              (hinj0 hne) (hcolS j t t' hneg)
          rw [hsmul_sub ((Theta j).dim ((k + 1) + 1)) ((Theta j).dim (k + 1))
            ((Theta j).weight (k + 1)) _ _ (s j (k + 1)) (le_of_lt (hs_pos j (k + 1) hk1D))]
          exact le_trans
            (mul_le_mul_of_nonneg_left
              (hle_factor (Theta j) (k + 1) _ _ hIj hJj)
              (le_of_lt (hs_pos j (k + 1) hk1D)))
            (le_ciSup (Finite.bddAbove_range (fun j' : Fin m =>
              s j' (k + 1) * SSNN.ssnpFactor (Theta j') (k + 1))) j)
        have hClauseS0 : SSNN.ssnpFactor ThetaS 0 ≤
            Real.sqrt (m : ℝ) * (⨆ j : Fin m, SSNN.ssnpFactor (Theta j) 0) := by
          refine le_trans hScaled0 ?_
          exact mul_le_mul_of_nonneg_left (hs_layer 0 (by omega)) (Real.sqrt_nonneg _)
        have hClauseSL : ∀ l : ℕ, 1 ≤ l → l ≤ D →
            SSNN.ssnpFactor ThetaS l ≤ ⨆ j : Fin m, SSNN.ssnpFactor (Theta j) l := by
          intro l hl1 hlD
          exact le_trans (hScaledL l hl1 hlD) (hs_layer l hlD)
        have hprodS : SSNN.splitNormProduct ThetaS ≤
            Real.sqrt (m : ℝ) * (⨆ j : Fin m, SSNN.splitNormProduct (Theta j)) := by
          have hP1 : SSNN.splitNormProduct ThetaS
              = (∏ l ∈ Finset.range D, SSNN.ssnpFactor ThetaS (l + 1))
                * SSNN.ssnpFactor ThetaS 0 := by
            unfold SSNN.splitNormProduct
            rw [show ThetaS.depth = D from rfl, Finset.prod_range_succ']
          have hstep : (∏ l ∈ Finset.range D, SSNN.ssnpFactor ThetaS (l + 1))
              ≤ ∏ l ∈ Finset.range D,
                  (⨆ j : Fin m, s j (l + 1) * SSNN.ssnpFactor (Theta j) (l + 1)) := by
            refine Finset.prod_le_prod (fun l _ => factor_nonneg ThetaS (l + 1)) (fun l hl => ?_)
            rw [Finset.mem_range] at hl
            exact hScaledL (l + 1) (by omega) (by omega)
          have hnnP : 0 ≤ ∏ l ∈ Finset.range D,
              (⨆ j : Fin m, s j (l + 1) * SSNN.ssnpFactor (Theta j) (l + 1)) := by
            refine Finset.prod_nonneg (fun l hl => ?_)
            rw [Finset.mem_range] at hl
            exact ciSup_nonneg _ (fun j => mul_nonneg
              (le_of_lt (hs_pos j (l + 1) (by omega))) (factor_nonneg (Theta j) (l + 1)))
          calc SSNN.splitNormProduct ThetaS
              = (∏ l ∈ Finset.range D, SSNN.ssnpFactor ThetaS (l + 1))
                * SSNN.ssnpFactor ThetaS 0 := hP1
            _ ≤ (∏ l ∈ Finset.range D,
                  (⨆ j : Fin m, s j (l + 1) * SSNN.ssnpFactor (Theta j) (l + 1)))
                * (Real.sqrt (m : ℝ) * (⨆ j : Fin m, s j 0 * SSNN.ssnpFactor (Theta j) 0)) :=
                mul_le_mul hstep hScaled0 (factor_nonneg ThetaS 0) hnnP
            _ = Real.sqrt (m : ℝ)
                * ((⨆ j : Fin m, s j 0 * SSNN.ssnpFactor (Theta j) 0)
                  * ∏ l ∈ Finset.range D,
                      (⨆ j : Fin m, s j (l + 1) * SSNN.ssnpFactor (Theta j) (l + 1))) := by
                ring
            _ ≤ Real.sqrt (m : ℝ)
                * (⨆ j : Fin m, ∏ l ∈ Finset.range (D + 1), SSNN.ssnpFactor (Theta j) l) :=
                mul_le_mul_of_nonneg_left hs_bd (Real.sqrt_nonneg _)
            _ = Real.sqrt (m : ℝ) * (⨆ j : Fin m, SSNN.splitNormProduct (Theta j)) := by
                rw [← hPprod]
        refine ⟨ThetaS, rfl, rfl, h11, hwd, ?_, hClauseS0, hClauseSL, hprodS⟩
        · intro x j i
          have hE : ∀ (r : Fin (ThetaS.dim (ThetaS.depth + 1))),
              ThetaS.eval (fun k => x (Fin.cast h01 k)) r
                = Theta'.eval (fun k => x (Fin.cast h01 k)) r := by
            intro r
            show ThetaS.evalAux (D + 1) (fun k => x (Fin.cast h01 k)) r
              = Theta'.evalAux (D + 1) (fun k => x (Fin.cast h01 k)) r
            rw [hscale D le_rfl, hbetD, one_mul]
          exact (hE _).trans (heval0 x j i)
  · intro Theta0 hDepth0 hIn0 hW0
    let S : ℕ := ∑ _j : Fin m, Theta0.dim (D + 1)
    let Theta' : SSNN :=
      { depth := D
        dim := fun i => Nat.rec Nin (fun _ _ => S) i
        weight := fun _ => 0
        bias := fun _ _ => 0 }
    have hd : Theta'.depth = D := rfl
    have hd0 : Theta'.dim 0 = Nin := rfl
    have hdS : Theta'.dim (D + 1) = S := rfl
    have hw : ∀ j : ℕ, Theta'.weight j = 0 := fun j => rfl
    refine ⟨Theta', hd, hd0, hdS, ?_, ?_⟩
    · intro i
      cases i with
      | zero =>
        rw [hd0]
        calc Nin = 1 * Nin := by simp
          _ ≤ m * Nin := Nat.mul_le_mul_right Nin hm
          _ = ∑ _j : Fin m, Nin := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      | succ k =>
        show S ≤ ∑ _j : Fin m, Nin
        exact Finset.sum_le_sum (fun j _ => hW0 (D + 1))
    · have hsub : ∀ (p q : ℕ) (I : Finset (Fin p)) (J : Finset (Fin q)),
          submatrixNorm (0 : Matrix (Fin p) (Fin q) ℝ) I J = 0 := by
        intro p q I J
        unfold submatrixNorm
        split_ifs with h
        · have hz : (fun (i : ↥I) (j : ↥J) => (0 : Matrix (Fin p) (Fin q) ℝ) i j)
              = (0 : Matrix ↥I ↥J ℝ) := rfl
          rw [hz]
          unfold matOpNorm
          simp
        · rfl
      have hfac : ∀ l : ℕ, SSNN.ssnpFactor Theta' l = 0 := by
        intro l
        have hset : ∀ c ∈ {c : ℝ | ∃ (I : Finset (Fin (Theta'.dim (l + 1))))
            (J : Finset (Fin (Theta'.dim l))),
            I ∈ admSet Theta' (l + 1) ∧ J ∈ admSet Theta' l ∧
              c = submatrixNorm (Theta'.weight l) I J}, c = 0 := by
          rintro c ⟨I, J, -, -, rfl⟩
          rw [hw l]
          exact hsub (Theta'.dim (l + 1)) (Theta'.dim l) I J
        unfold SSNN.ssnpFactor
        refine le_antisymm ?_ ?_
        · exact Real.sSup_le (fun x hx => le_of_eq (hset x hx)) (le_refl 0)
        · exact Real.sSup_nonneg (fun x hx => le_of_eq (hset x hx).symm)
      have hprod : SSNN.splitNormProduct Theta' = 0 := by
        unfold SSNN.splitNormProduct
        exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos D)) (hfac 0)
      have hnn : 0 ≤ SSNN.splitNormProduct Theta0 := by
        unfold SSNN.splitNormProduct
        refine Finset.prod_nonneg (fun l _ => ?_)
        unfold SSNN.ssnpFactor
        refine Real.sSup_nonneg ?_
        rintro c ⟨I, J, -, -, rfl⟩
        unfold submatrixNorm
        split_ifs with h
        · unfold matOpNorm
          exact norm_nonneg _
        · exact le_refl 0
      rw [hprod]
      exact hnn
  /- @proof-region region.target-node.session.379a3e966c19395b end -/

end
end Statlib.Imported

