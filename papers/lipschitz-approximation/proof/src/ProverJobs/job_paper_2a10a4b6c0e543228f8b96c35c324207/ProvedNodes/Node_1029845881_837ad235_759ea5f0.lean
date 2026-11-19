import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2986887255_e1f465e2_7e651faf
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207


open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator.ReluNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator.ReluNet))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator.ReluNet
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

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
theorem statopia_math_node_1029845881_837ad235 : ∀ (D : ℕ) (p : ℕ → ℕ) (d : ℕ)
    (R : PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Representation D p)
    (hout : p (D + 1) = 1) (k : Fin (D + 1)),
    (⟨R.W, R.b⟩ : ReluNet d D p).ssnpFactor k
      = PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp R k := by
  /- @proof-region region.target-node.session.498fe3473914fd06 begin -/
  intro D p d R hout k
  have hreindex : ∀ (m n : ℕ) (W : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m))
      (J : Finset (Fin n)),
      opNorm (W.submatrix (Subtype.val : ↥I → Fin m) (Subtype.val : ↥J → Fin n))
        = HighDim.MatrixAnalysis.opNorm (W.submatrix (⇑(I.orderEmbOfFin (rfl : I.card = I.card)))
            (⇑(J.orderEmbOfFin (rfl : J.card = J.card)))) := by
    intro m n W I J
    have h1 : opNorm (W.submatrix (Subtype.val : ↥I → Fin m) (Subtype.val : ↥J → Fin n))
        = ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
            (W.submatrix (Subtype.val : ↥I → Fin m) (Subtype.val : ↥J → Fin n))‖ := rfl
    rw [HighDim.MatrixAnalysis.opNorm_eq_l2, h1, ← Matrix.l2_opNorm_def]
    exact statopia_math_node_2986887255_e1f465e2 m n W I J
  have hopnn : ∀ {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      (A : Matrix m n ℝ), 0 ≤ opNorm A := by
    intro m n _ _ _ _ A
    exact norm_nonneg _
  have hbdd : ∀ {M N : Type} [Fintype M] [Fintype N] (f : Finset M → Finset N → ℝ) {S : Set ℝ},
      (∀ r ∈ S, ∃ I : Finset M, ∃ J : Finset N, r = f I J) → BddAbove S := by
    intro M N _ _ f S hS
    refine Set.Finite.bddAbove (Set.Finite.subset (Set.Finite.image
      (fun q : Finset M × Finset N => f q.1 q.2)
      (Set.toFinite (Set.univ : Set (Finset M × Finset N)))) ?_)
    intro r hr
    obtain ⟨I, J, rfl⟩ := hS r hr
    exact ⟨(I, J), Set.mem_univ _, rfl⟩
  have hlast : ∀ {M N : ℕ} (hM : M = 1) (Wm : Matrix (Fin M) (Fin N) ℝ) (bm : Fin M → ℝ)
      (Rs : Set (Finset (Fin M))) (JsL JsR : Set (Finset (Fin N))), JsL.Nonempty →
      (∀ I : Finset (Fin M), I ∈ Rs ↔ I = Finset.univ) →
      (∀ J : Finset (Fin N), J ∈ JsL ↔ J ∈ JsR) →
      sSup {r : ℝ | ∃ I ∈ Iota Wm bm, ∃ J ∈ JsL,
          r = opNorm (Wm.submatrix (Subtype.val : ↥I → Fin M) (Subtype.val : ↥J → Fin N))}
        = sSup {v : ℝ | ∃ I ∈ Rs, ∃ J ∈ JsR,
            v = HighDim.MatrixAnalysis.opNorm (Wm.submatrix
              (⇑(I.orderEmbOfFin (rfl : I.card = I.card)))
              (⇑(J.orderEmbOfFin (rfl : J.card = J.card))))} := by
    intro M N hM Wm bm Rs JsL JsR hJs hRs hJeq
    obtain ⟨J₀, hJ₀⟩ := hJs
    haveI : Subsingleton (Fin M) := by
      refine ⟨fun a b => Fin.ext ?_⟩
      have ha := a.isLt
      have hb := b.isLt
      omega
    have hmem_univ : (Finset.univ : Finset (Fin M)) ∈ Iota Wm bm := by
      simp only [Iota, Set.mem_setOf_eq]
      intro i _ j _ hij
      exact absurd (Subsingleton.elim i j) hij
    have hmem_empty : (∅ : Finset (Fin M)) ∈ Iota Wm bm := by
      simp only [Iota, Set.mem_setOf_eq]
      intro i hi
      exact absurd hi (by simp)
    have hIuniv : ∀ I : Finset (Fin M), I = ∅ ∨ I = Finset.univ := by
      intro I
      rcases I.eq_empty_or_nonempty with h | ⟨x, hx⟩
      · exact Or.inl h
      · right
        ext y
        exact ⟨fun _ => Finset.mem_univ y, fun _ => by rw [Subsingleton.elim y x]; exact hx⟩
    have hIota : Iota Wm bm = ({∅, Finset.univ} : Set (Finset (Fin M))) := by
      ext I
      constructor
      · intro _
        exact hIuniv I
      · rintro (h | h)
        · rw [h]; exact hmem_empty
        · rw [h]; exact hmem_univ
    have hzero : ∀ J : Finset (Fin N),
        opNorm (Wm.submatrix (Subtype.val : ↥(∅ : Finset (Fin M)) → Fin M)
          (Subtype.val : ↥J → Fin N)) = 0 := by
      intro J
      have hmat : Wm.submatrix (Subtype.val : ↥(∅ : Finset (Fin M)) → Fin M)
          (Subtype.val : ↥J → Fin N) = 0 := by
        ext i j
        exact absurd i.2 (Finset.notMem_empty i.1)
      rw [hmat]
      simp [opNorm]
    have h0R : 0 ≤ sSup {v : ℝ | ∃ I ∈ Rs, ∃ J ∈ JsR,
        v = HighDim.MatrixAnalysis.opNorm (Wm.submatrix
          (⇑(I.orderEmbOfFin (rfl : I.card = I.card)))
          (⇑(J.orderEmbOfFin (rfl : J.card = J.card))))} := by
      have hpos : 0 ≤ HighDim.MatrixAnalysis.opNorm (Wm.submatrix
          (⇑((Finset.univ : Finset (Fin M)).orderEmbOfFin
            (rfl : (Finset.univ : Finset (Fin M)).card = (Finset.univ : Finset (Fin M)).card)))
          (⇑(J₀.orderEmbOfFin (rfl : J₀.card = J₀.card)))) := by
        rw [← hreindex M N Wm Finset.univ J₀]
        exact hopnn _
      refine le_trans hpos (le_csSup (hbdd (fun I J => HighDim.MatrixAnalysis.opNorm
        (Wm.submatrix (⇑(I.orderEmbOfFin (rfl : I.card = I.card)))
          (⇑(J.orderEmbOfFin (rfl : J.card = J.card))))) ?_)
        ⟨Finset.univ, (hRs Finset.univ).mpr rfl, J₀, (hJeq J₀).mp hJ₀, rfl⟩)
      rintro r ⟨I, -, J, -, rfl⟩
      exact ⟨I, J, rfl⟩
    have h0L : 0 ≤ sSup {r : ℝ | ∃ I ∈ ({∅, Finset.univ} : Set (Finset (Fin M))), ∃ J ∈ JsL,
        r = opNorm (Wm.submatrix (Subtype.val : ↥I → Fin M) (Subtype.val : ↥J → Fin N))} := by
      refine le_csSup (hbdd (fun I J => opNorm (Wm.submatrix
        (Subtype.val : ↥I → Fin M) (Subtype.val : ↥J → Fin N))) ?_)
        ⟨∅, by simp, J₀, hJ₀, (hzero J₀).symm⟩
      rintro r ⟨I, -, J, -, rfl⟩
      exact ⟨I, J, rfl⟩
    have hLle : sSup {r : ℝ | ∃ I ∈ ({∅, Finset.univ} : Set (Finset (Fin M))), ∃ J ∈ JsL,
        r = opNorm (Wm.submatrix (Subtype.val : ↥I → Fin M) (Subtype.val : ↥J → Fin N))}
        ≤ sSup {v : ℝ | ∃ I ∈ Rs, ∃ J ∈ JsR,
          v = HighDim.MatrixAnalysis.opNorm (Wm.submatrix
            (⇑(I.orderEmbOfFin (rfl : I.card = I.card)))
            (⇑(J.orderEmbOfFin (rfl : J.card = J.card))))} := by
      refine Real.sSup_le ?_ h0R
      rintro x ⟨I, hI, J, hJ, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
      rcases hI with rfl | rfl
      · rw [hzero J]
        exact h0R
      · rw [hreindex M N Wm Finset.univ J]
        refine le_csSup (hbdd (fun I J => HighDim.MatrixAnalysis.opNorm (Wm.submatrix
          (⇑(I.orderEmbOfFin (rfl : I.card = I.card)))
          (⇑(J.orderEmbOfFin (rfl : J.card = J.card))))) ?_)
          ⟨Finset.univ, (hRs Finset.univ).mpr rfl, J, (hJeq J).mp hJ, rfl⟩
        rintro r ⟨I, -, J, -, rfl⟩
        exact ⟨I, J, rfl⟩
    rw [hIota]
    refine le_antisymm hLle (Real.sSup_le ?_ h0L)
    rintro v ⟨I, hI, J, hJ, rfl⟩
    have hI' : I = Finset.univ := (hRs I).mp hI
    subst hI'
    rw [← hreindex M N Wm Finset.univ J]
    refine le_csSup (hbdd (fun I J => opNorm (Wm.submatrix
      (Subtype.val : ↥I → Fin M) (Subtype.val : ↥J → Fin N))) ?_)
      ⟨Finset.univ, by simp, J, (hJeq J).mpr hJ, rfl⟩
    rintro r ⟨I, -, J, -, rfl⟩
    exact ⟨I, J, rfl⟩
  obtain ⟨kn, hkn⟩ := k
  rcases kn with _ | j
  · unfold ReluNet.ssnpFactor ReluNet.levelIdx
    unfold ssnp
    unfold PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp
    unfold PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Ifam
    have hrowA : ∀ (h : ↑(⟨0, hkn⟩ : Fin (D + 1)).succ ≤ D + 1),
        PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.IfamAux
            D p R (↑(⟨0, hkn⟩ : Fin (D + 1)).succ) h
          = (if h' : (0 : ℕ) = D then {Finset.univ}
              else PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Iadmiss
                (R.W ⟨0, Nat.lt_of_succ_le (show Nat.succ 0 ≤ D + 1 from h)⟩)
                (R.b ⟨0, Nat.lt_of_succ_le (show Nat.succ 0 ≤ D + 1 from h)⟩)) := by
      intro h
      rfl
    have hcolA : ∀ (h : ↑(⟨0, hkn⟩ : Fin (D + 1)).castSucc ≤ D + 1),
        PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.IfamAux
            D p R (↑(⟨0, hkn⟩ : Fin (D + 1)).castSucc) h = {Finset.univ} := by
      intro h
      rfl
    rw [hrowA, hcolA]
    unfold PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Iadmiss
    dsimp only []
    by_cases hD : ((0 : ℕ) = D)
    · simp only [if_pos hD, dif_pos hD]
      have hM : p (↑(⟨0, hkn⟩ : Fin (D + 1)).succ) = 1 := by
        have h1 : (↑(⟨0, hkn⟩ : Fin (D + 1)).succ) = Nat.succ 0 := rfl
        have h2 : Nat.succ 0 = D + 1 := by omega
        rw [h1, h2, hout]
      refine hlast hM (R.W ⟨0, hkn⟩) (R.b ⟨0, hkn⟩) ?_ ?_ ?_ ?_ ?_ ?_
      · exact ⟨Finset.univ, by simp [Fin.cases]⟩
      · intro I
        first
          | exact Finset.mem_singleton
          | exact Set.mem_singleton_iff
      · intro J
        first
          | exact Finset.mem_singleton.symm
          | exact Set.mem_singleton_iff.symm
    · simp only [if_neg hD, dif_neg hD]
      refine congrArg sSup ?_
      ext v
      constructor
      · rintro ⟨I, hI, J, hJ, rfl⟩
        exact ⟨I, by simpa [Iota] using hI, J, by simpa using hJ,
          hreindex _ _ (R.W ⟨0, hkn⟩) I J⟩
      · rintro ⟨I, hI, J, hJ, rfl⟩
        exact ⟨I, by simpa [Iota] using hI, J, by simpa using hJ,
          (hreindex _ _ (R.W ⟨0, hkn⟩) I J).symm⟩
  · unfold ReluNet.ssnpFactor ReluNet.levelIdx
    unfold ssnp
    unfold PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.ssnp
    unfold PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Ifam
    have hrowB : ∀ (h : ↑(⟨Nat.succ j, hkn⟩ : Fin (D + 1)).succ ≤ D + 1),
        PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.IfamAux
            D p R (↑(⟨Nat.succ j, hkn⟩ : Fin (D + 1)).succ) h
          = (if h' : Nat.succ j = D then {Finset.univ}
              else PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Iadmiss
                (R.W ⟨Nat.succ j, Nat.lt_of_succ_le (show Nat.succ (Nat.succ j) ≤ D + 1 from h)⟩)
                (R.b ⟨Nat.succ j, Nat.lt_of_succ_le (show Nat.succ (Nat.succ j) ≤ D + 1 from h)⟩)) := by
      intro h
      rfl
    have hcolB : ∀ (h : ↑(⟨Nat.succ j, hkn⟩ : Fin (D + 1)).castSucc ≤ D + 1),
        PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.IfamAux
            D p R (↑(⟨Nat.succ j, hkn⟩ : Fin (D + 1)).castSucc) h
          = (if h' : j = D then {Finset.univ}
              else PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Iadmiss
                (R.W ⟨j, Nat.lt_of_succ_le (show Nat.succ j ≤ D + 1 from h)⟩)
                (R.b ⟨j, Nat.lt_of_succ_le (show Nat.succ j ≤ D + 1 from h)⟩)) := by
      intro h
      rfl
    rw [hrowB, hcolB]
    unfold PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Iadmiss
    dsimp only []
    have hjn : ¬(j = D) := by omega
    simp only [if_neg hjn, dif_neg hjn]
    by_cases hD : (Nat.succ j = D)
    · simp only [if_pos hD, dif_pos hD]
      have hM : p (↑(⟨Nat.succ j, hkn⟩ : Fin (D + 1)).succ) = 1 := by
        have h1 : (↑(⟨Nat.succ j, hkn⟩ : Fin (D + 1)).succ) = Nat.succ (Nat.succ j) := rfl
        have h2 : Nat.succ (Nat.succ j) = D + 1 := by omega
        rw [h1, h2, hout]
      refine hlast hM (R.W ⟨Nat.succ j, hkn⟩) (R.b ⟨Nat.succ j, hkn⟩) ?_
        (Iota (R.W (⟨j, Nat.lt_of_succ_le (by omega : Nat.succ j ≤ D + 1)⟩ : Fin (D + 1)))
          (R.b (⟨j, Nat.lt_of_succ_le (by omega : Nat.succ j ≤ D + 1)⟩ : Fin (D + 1))))
        (PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Iadmiss
          (R.W ⟨j, Nat.lt_of_succ_le (by omega : Nat.succ j ≤ D + 1)⟩)
          (R.b ⟨j, Nat.lt_of_succ_le (by omega : Nat.succ j ≤ D + 1)⟩)) ?_ ?_ ?_
      · exact ⟨∅, by simp [Iota]⟩
      · intro I
        first
          | exact Finset.mem_singleton
          | exact Set.mem_singleton_iff
      · intro J
        simp [Iota,
          PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP.Iadmiss,
          Finset.mem_filter, Finset.mem_powerset]
    · simp only [if_neg hD, dif_neg hD]
      refine congrArg sSup ?_
      ext v
      constructor
      · rintro ⟨I, hI, J, hJ, rfl⟩
        exact ⟨I, by simpa [Iota] using hI, J, by simpa [Iota] using hJ,
          hreindex _ _ (R.W ⟨Nat.succ j, hkn⟩) I J⟩
      · rintro ⟨I, hI, J, hJ, rfl⟩
        exact ⟨I, by simpa [Iota] using hI, J, by simpa [Iota] using hJ,
          (hreindex _ _ (R.W ⟨Nat.succ j, hkn⟩) I J).symm⟩
  /- @proof-region region.target-node.session.498fe3473914fd06 end -/

end

end Statlib.Imported

