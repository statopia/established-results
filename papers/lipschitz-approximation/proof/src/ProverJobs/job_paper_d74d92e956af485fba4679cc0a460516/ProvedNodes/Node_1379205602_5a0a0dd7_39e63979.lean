import Lean
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Vocabulary
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.Base
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.ProvedNodes.Node_2059537268_b44fa042_216b05b5
import ProverJobs.job_paper_d74d92e956af485fba4679cc0a460516.ProvedNodes.Node_221171912_5ce5a6b7_d6232ebd

namespace PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReLUNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReLUNet))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet
open ReLUNet

open scoped BigOperators
namespace Statlib
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
namespace Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReLUNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReLUNet))
open _root_.PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet

set_option autoImplicit false in
theorem statopia_math_node_1379205602_5a0a0dd7 : ∀ (B Hc : ℕ) (hB : 1 ≤ B) (C : Net Hc) (S : Net B)
    (hcomp : C.dims (Hc + 1) = S.dims 0) (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ B),
    ssnpAt
      (let Rdims : ℕ → ℕ := fun t => if t ≤ Hc then C.dims t else S.dims (t - Hc)
       let W' : (t : Fin (Hc + B + 1)) → Matrix (Fin (Rdims (t.1 + 1))) (Fin (Rdims t.1)) ℝ :=
         fun t =>
           if h : t.1 < Hc then
             Matrix.of (fun (i : Fin (Rdims (t.1 + 1))) (j : Fin (Rdims t.1)) =>
               C.W ⟨t.1, by omega⟩
                 (Fin.cast (by
                   have hle : t.1 + 1 ≤ Hc := by omega
                   show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = C.dims (t.1 + 1)
                   rw [if_pos hle]) i)
                 (Fin.cast (by
                   have hle : t.1 ≤ Hc := by omega
                   show (if t.1 ≤ Hc then C.dims t.1 else S.dims (t.1 - Hc)) = C.dims t.1
                   rw [if_pos hle]) j))
           else if he : t.1 = Hc then
             Matrix.of (fun (i : Fin (Rdims (t.1 + 1))) (j : Fin (Rdims t.1)) =>
               ∑ p : Fin (S.dims 0),
                 S.W ⟨0, by omega⟩
                     (Fin.cast (by
                       have hle : ¬ (t.1 + 1 ≤ Hc) := by omega
                       have hsub : t.1 + 1 - Hc = 1 := by omega
                       show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = S.dims 1
                       rw [if_neg hle, hsub]) i) p *
                   C.W ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p)
                     (Fin.cast (by
                       have hle : t.1 ≤ Hc := by omega
                       show (if t.1 ≤ Hc then C.dims t.1 else S.dims (t.1 - Hc)) = C.dims Hc
                       rw [if_pos hle, he]) j))
           else
             Matrix.of (fun (i : Fin (Rdims (t.1 + 1))) (j : Fin (Rdims t.1)) =>
               S.W ⟨t.1 - Hc, by omega⟩
                 (Fin.cast (by
                   have hle : ¬ (t.1 + 1 ≤ Hc) := by omega
                   have hsub : t.1 + 1 - Hc = t.1 - Hc + 1 := by omega
                   show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = S.dims (t.1 - Hc + 1)
                   rw [if_neg hle, hsub]) i)
                 (Fin.cast (by
                   have hle : ¬ (t.1 ≤ Hc) := by omega
                   show (if t.1 ≤ Hc then C.dims t.1 else S.dims (t.1 - Hc)) = S.dims (t.1 - Hc)
                   rw [if_neg hle]) j))
       let b' : (t : Fin (Hc + B + 1)) → Fin (Rdims (t.1 + 1)) → ℝ :=
         fun t =>
           if h : t.1 < Hc then
             fun i => C.b ⟨t.1, by omega⟩
               (Fin.cast (by
                 have hle : t.1 + 1 ≤ Hc := by omega
                 show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = C.dims (t.1 + 1)
                 rw [if_pos hle]) i)
           else if he : t.1 = Hc then
             fun i =>
               (∑ p : Fin (S.dims 0),
                 S.W ⟨0, by omega⟩
                     (Fin.cast (by
                       have hle : ¬ (t.1 + 1 ≤ Hc) := by omega
                       have hsub : t.1 + 1 - Hc = 1 := by omega
                       show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = S.dims 1
                       rw [if_neg hle, hsub]) i) p *
                   C.b ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p)) +
                 S.b ⟨0, by omega⟩
                   (Fin.cast (by
                     have hle : ¬ (t.1 + 1 ≤ Hc) := by omega
                     have hsub : t.1 + 1 - Hc = 1 := by omega
                     show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = S.dims 1
                     rw [if_neg hle, hsub]) i)
           else
             fun i => S.b ⟨t.1 - Hc, by omega⟩
               (Fin.cast (by
                 have hle : ¬ (t.1 + 1 ≤ Hc) := by omega
                 have hsub : t.1 + 1 - Hc = t.1 - Hc + 1 := by omega
                 show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = S.dims (t.1 - Hc + 1)
                 rw [if_neg hle, hsub]) i)
       ({ dims := Rdims, W := W', b := b' } : Net (Hc + B)))
      ⟨Hc + s, by omega⟩ ≤
    ssnpAt S ⟨s, by omega⟩ := by
  /- @proof-region region.target-node.session.20056b78b1b95034 begin -/
  classical
  intro B Hc hB C S hcomp s hs1 hs2
  let Rdims : ℕ → ℕ := fun t => if t ≤ Hc then C.dims t else S.dims (t - Hc)
  let W' : (t : Fin (Hc + B + 1)) → Matrix (Fin (Rdims (t.1 + 1))) (Fin (Rdims t.1)) ℝ :=
    fun t =>
      if h : t.1 < Hc then
        Matrix.of (fun (i : Fin (Rdims (t.1 + 1))) (j : Fin (Rdims t.1)) =>
          C.W ⟨t.1, by omega⟩
            (Fin.cast (by
              have hle : t.1 + 1 ≤ Hc := by omega
              show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = C.dims (t.1 + 1)
              rw [if_pos hle]) i)
            (Fin.cast (by
              have hle : t.1 ≤ Hc := by omega
              show (if t.1 ≤ Hc then C.dims t.1 else S.dims (t.1 - Hc)) = C.dims t.1
              rw [if_pos hle]) j))
      else if he : t.1 = Hc then
        Matrix.of (fun (i : Fin (Rdims (t.1 + 1))) (j : Fin (Rdims t.1)) =>
          ∑ p : Fin (S.dims 0),
            S.W ⟨0, by omega⟩
                (Fin.cast (by
                  have hle : ¬ (t.1 + 1 ≤ Hc) := by omega
                  have hsub : t.1 + 1 - Hc = 1 := by omega
                  show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = S.dims 1
                  rw [if_neg hle, hsub]) i) p *
              C.W ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p)
                (Fin.cast (by
                  have hle : t.1 ≤ Hc := by omega
                  show (if t.1 ≤ Hc then C.dims t.1 else S.dims (t.1 - Hc)) = C.dims Hc
                  rw [if_pos hle, he]) j))
      else
        Matrix.of (fun (i : Fin (Rdims (t.1 + 1))) (j : Fin (Rdims t.1)) =>
          S.W ⟨t.1 - Hc, by omega⟩
            (Fin.cast (by
              have hle : ¬ (t.1 + 1 ≤ Hc) := by omega
              have hsub : t.1 + 1 - Hc = t.1 - Hc + 1 := by omega
              show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = S.dims (t.1 - Hc + 1)
              rw [if_neg hle, hsub]) i)
            (Fin.cast (by
              have hle : ¬ (t.1 ≤ Hc) := by omega
              show (if t.1 ≤ Hc then C.dims t.1 else S.dims (t.1 - Hc)) = S.dims (t.1 - Hc)
              rw [if_neg hle]) j))
  let b' : (t : Fin (Hc + B + 1)) → Fin (Rdims (t.1 + 1)) → ℝ :=
    fun t =>
      if h : t.1 < Hc then
        fun i => C.b ⟨t.1, by omega⟩
          (Fin.cast (by
            have hle : t.1 + 1 ≤ Hc := by omega
            show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = C.dims (t.1 + 1)
            rw [if_pos hle]) i)
      else if he : t.1 = Hc then
        fun i =>
          (∑ p : Fin (S.dims 0),
            S.W ⟨0, by omega⟩
                (Fin.cast (by
                  have hle : ¬ (t.1 + 1 ≤ Hc) := by omega
                  have hsub : t.1 + 1 - Hc = 1 := by omega
                  show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = S.dims 1
                  rw [if_neg hle, hsub]) i) p *
              C.b ⟨Hc, by omega⟩ (Fin.cast hcomp.symm p)) +
            S.b ⟨0, by omega⟩
              (Fin.cast (by
                have hle : ¬ (t.1 + 1 ≤ Hc) := by omega
                have hsub : t.1 + 1 - Hc = 1 := by omega
                show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = S.dims 1
                rw [if_neg hle, hsub]) i)
      else
        fun i => S.b ⟨t.1 - Hc, by omega⟩
          (Fin.cast (by
            have hle : ¬ (t.1 + 1 ≤ Hc) := by omega
            have hsub : t.1 + 1 - Hc = t.1 - Hc + 1 := by omega
            show (if t.1 + 1 ≤ Hc then C.dims (t.1 + 1) else S.dims (t.1 + 1 - Hc)) = S.dims (t.1 - Hc + 1)
            rw [if_neg hle, hsub]) i)
  let C' : Net (Hc + B) := { dims := Rdims, W := W', b := b' }
  change ssnpAt C' ⟨Hc + s, by omega⟩ ≤ ssnpAt S ⟨s, by omega⟩
  have Irows_ne : ∀ (H : ℕ) (N : Net H) (t : ℕ) (ht : t ≤ H), (Irows N t ht).Nonempty := by
    intro H N t ht
    by_cases h : t = H
    · simp only [Irows, dif_pos h]
      exact ⟨Finset.univ, by simp⟩
    · simp only [Irows, dif_neg h]
      exact ⟨∅, by simp [admissible]⟩
  have Icols_ne : ∀ (H : ℕ) (N : Net H) (t : ℕ) (ht : t ≤ H), (Icols N t ht).Nonempty := by
    intro H N t ht
    cases t with
    | zero => exact ⟨Finset.univ, by simp [Icols]⟩
    | succ k => exact ⟨∅, by simp only [Icols, admissible]; exact fun i hi => absurd hi (Finset.notMem_empty i)⟩
  have hbdd : ∀ (H : ℕ) (N : Net H) (t : Fin (H + 1)),
      BddAbove {y : ℝ | ∃ (I : Finset (Fin (N.dims (t.1 + 1)))) (_ : I ∈ Irows N t.1 (by omega))
        (J : Finset (Fin (N.dims t.1))) (_ : J ∈ Icols N t.1 (by omega)),
        y = matOpNorm ((N.W t).submatrix (fun i : {i // i ∈ I} => i.1)
          (fun j : {j // j ∈ J} => j.1))} := by
    intro H N t
    refine Set.Finite.bddAbove ?_
    refine (Set.finite_range (fun p : Finset (Fin (N.dims (t.1 + 1))) × Finset (Fin (N.dims t.1)) =>
      matOpNorm ((N.W t).submatrix (fun i : {i // i ∈ p.1} => i.1)
        (fun j : {j // j ∈ p.2} => j.1)))).subset ?_
    rintro y ⟨I, hI, J, hJ, rfl⟩
    exact ⟨(I, J), rfl⟩
  have hnonneg : ∀ (H : ℕ) (N : Net H) (t : Fin (H + 1)), 0 ≤ ssnpAt N t := by
    intro H N t
    obtain ⟨I, hI⟩ := Irows_ne H N t.1 (by omega)
    obtain ⟨J, hJ⟩ := Icols_ne H N t.1 (by omega)
    have hle : matOpNorm ((N.W t).submatrix (fun i : {i // i ∈ I} => i.1)
        (fun j : {j // j ∈ J} => j.1)) ≤ ssnpAt N t :=
      le_csSup (hbdd H N t) ⟨I, hI, J, hJ, rfl⟩
    calc (0 : ℝ) ≤ matOpNorm ((N.W t).submatrix (fun i : {i // i ∈ I} => i.1)
          (fun j : {j // j ∈ J} => j.1)) := norm_nonneg _
      _ ≤ ssnpAt N t := hle
  rcases s with _ | k
  · exact absurd hs1 (by omega)
  refine Real.sSup_le ?_ (hnonneg B S ⟨k + 1, by omega⟩)
  intro y hy
  obtain ⟨I, hI, J, hJ, rfl⟩ := hy
  obtain ⟨eR, eC, hI', hJ', hnorm⟩ :=
    statopia_math_node_221171912_5ce5a6b7 B Hc hB C S hcomp k hs2 I J hI hJ
  exact le_csSup (hbdd B S ⟨k + 1, by omega⟩)
    ⟨I.image (Fin.cast eR), hI', J.image (Fin.cast eC), hJ', hnorm⟩
  /- @proof-region region.target-node.session.20056b78b1b95034 end -/

end Imported
end Statlib

