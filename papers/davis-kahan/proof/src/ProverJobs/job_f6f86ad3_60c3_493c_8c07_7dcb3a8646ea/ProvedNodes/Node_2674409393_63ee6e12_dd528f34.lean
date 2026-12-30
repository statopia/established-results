import Lean
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Vocabulary
import ProverJobs.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Base

namespace PaperProofTasks.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Statlib.HighDim.MatrixAnalysis (frobeniusNorm singularValues)

set_option autoImplicit false in
theorem population_complement_63ee6e12 : ∀ {p r s : ℕ}
    (Sigma : Matrix (Fin p) (Fin p) ℝ) (hSigma : Sigma.IsHermitian)
    (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ p)
    (hgap : 0 < davisKahanGap (davisKahanEigenvalues hSigma) r s hr hrs hs)
    (hgapFinite : davisKahanGap (davisKahanEigenvalues hSigma) r s hr hrs hs < ⊤)
    (V : Matrix (Fin p) (Fin (s - r + 1)) ℝ)
    (hV : V.transpose * V = 1)
    (hEig : ∀ j : Fin (s - r + 1),
      Sigma.mulVec (V.col j) =
        davisKahanEigenvalues hSigma (davisKahanBlockIndex hr hrs hs j) • V.col j),
    let J : Type := {i : Fin p // i.val < r - 1 ∨ s ≤ i.val}
    let delta : ℝ := (davisKahanGap (davisKahanEigenvalues hSigma) r s hr hrs hs).toReal
    ∃ W : Matrix (Fin p) J ℝ,
      W.transpose * W = 1 ∧
      V * V.transpose + W * W.transpose = 1 ∧
      Sigma * W = W * Matrix.diagonal (fun i : J => davisKahanEigenvalues hSigma i.val) ∧
      ∀ (i : J) (j : Fin (s - r + 1)),
        delta ≤ |davisKahanEigenvalues hSigma (davisKahanBlockIndex hr hrs hs j) -
          davisKahanEigenvalues hSigma i.val| := by
  /- @proof-region region.target-node.session.de1547c135877cd5 begin -/
  classical
  intro p r s Sigma hSigma hr hrs hs hgap hgapFinite V hV hEig
  dsimp only
  let J := {i : Fin p // i.val < r - 1 ∨ s ≤ i.val}
  let lam := davisKahanEigenvalues hSigma
  let g := davisKahanGap lam r s hr hrs hs
  let delta := g.toReal
  have hδ : 0 < delta := EReal.toReal_pos hgap hgapFinite.ne
  have hmono : Antitone lam := by
    intro i j hij
    exact hSigma.eigenvalues₀_antitone (show (Fin.cast (Fintype.card_fin p).symm i) ≤
      (Fin.cast (Fintype.card_fin p).symm j) from hij)
  have hbound (x : ℝ) (hx : g ≤ (x : EReal)) : delta ≤ x := by
    exact EReal.toReal_le_toReal hx (ne_of_gt (lt_of_le_of_lt bot_le hgap)) (by simp)
  have hsep (i : J) (j : Fin (s - r + 1)) :
      delta ≤ |lam (davisKahanBlockIndex hr hrs hs j) - lam i.val| := by
    let k := davisKahanBlockIndex hr hrs hs j
    have hj := j.isLt
    have hk : k.val = r - 1 + j.val := rfl
    have hi := i.val.isLt
    rcases i.property with hiL | hiR
    · have hl : 1 < r := by omega
      let a : Fin p := ⟨r - 2, by omega⟩
      let b : Fin p := ⟨r - 1, by omega⟩
      have hab : delta ≤ lam a - lam b := by
        apply hbound
        unfold g davisKahanGap
        exact (min_le_left _ _).trans_eq (by rw [dif_pos hl])
      have hia : i.val ≤ a := by change i.val.val ≤ r - 2; omega
      have hbk : b ≤ k := by change r - 1 ≤ k.val; omega
      change delta ≤ |lam k - lam i.val|
      have hdiff : delta ≤ lam i.val - lam k := by linarith [hmono hia, hmono hbk]
      rw [← abs_neg, neg_sub]
      exact hdiff.trans (le_abs_self _)
    · have hh : s < p := by omega
      let a : Fin p := ⟨s - 1, by omega⟩
      let b : Fin p := ⟨s, hh⟩
      have hab : delta ≤ lam a - lam b := by
        apply hbound
        unfold g davisKahanGap
        exact (min_le_right _ _).trans_eq (by rw [dif_pos hh])
      have hka : k ≤ a := by change k.val ≤ s - 1; omega
      have hbi : b ≤ i.val := hiR
      change delta ≤ |lam k - lam i.val|
      have hdiff : delta ≤ lam k - lam i.val := by linarith [hmono hka, hmono hbi]
      exact hdiff.trans (le_abs_self _)
  let U : Matrix (Fin p) (Fin p) ℝ := ↑hSigma.eigenvectorUnitary
  let f₀ : Fin (Fintype.card (Fin p)) ≃ Fin p := Fintype.equivOfCardEq (by simp)
  let e : Fin p ≃ Fin p := (Fin.castOrderIso (Fintype.card_fin p).symm).toEquiv.trans f₀
  have helam (i : Fin p) : hSigma.eigenvalues (e i) = lam i := by
    change hSigma.eigenvalues₀ (f₀.symm (f₀ (Fin.cast (Fintype.card_fin p).symm i))) =
      hSigma.eigenvalues₀ (Fin.cast (Fintype.card_fin p).symm i)
    rw [Equiv.symm_apply_apply]
  have hU : U.transpose * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hSigma.eigenvectorUnitary.property
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  let W : Matrix (Fin p) J ℝ := fun a i => U a (e i.val)
  have hW : W.transpose * W = 1 := by
    apply Matrix.ext
    intro i j
    have h := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M (e i.val) (e j.val)) hU
    change (U.transpose * U) (e i.val) (e j.val) = (1 : Matrix (Fin p) (Fin p) ℝ) _ _ at h
    rw [Matrix.mul_apply, Matrix.one_apply] at h ⊢
    have hij : e i.val = e j.val ↔ i = j := ⟨fun h => Subtype.ext (e.injective h), fun h => congrArg (fun k : J => e k.val) h⟩
    rw [if_congr hij rfl rfl] at h
    exact h
  have hWcol (i : J) : Sigma.mulVec (W.col i) = lam i.val • W.col i := by
    change Sigma.mulVec (U.col (e i.val)) = lam i.val • U.col (e i.val)
    rw [show U.col (e i.val) = (hSigma.eigenvectorBasis (e i.val)).ofLp from
      hSigma.eigenvectorUnitary_col_eq (e i.val), hSigma.mulVec_eigenvectorBasis, helam]
  have hWeig : Sigma * W = W * Matrix.diagonal (fun i : J => lam i.val) := by
    apply Matrix.ext
    intro a i
    rw [Matrix.mul_diagonal]
    have h := congrFun (hWcol i) a
    change (Sigma * W) a i = lam i.val * W a i at h
    exact h.trans (mul_comm _ _)
  refine ⟨W, hW, ?_, hWeig, hsep⟩
  have hSym : Sigma.transpose = Sigma := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hSigma.eq
  have hcross (j : Fin (s - r + 1)) (i : J) : dotProduct (V.col j) (W.col i) = 0 := by
    have h := Matrix.dotProduct_mulVec (V.col j) Sigma (W.col i)
    have hv : Matrix.vecMul (V.col j) Sigma = Sigma.mulVec (V.col j) := by
      calc
        _ = Matrix.vecMul (V.col j) Sigma.transpose := congrArg _ hSym.symm
        _ = _ := Matrix.vecMul_transpose Sigma (V.col j)
    rw [hv, hWcol, hEig, dotProduct_smul, smul_dotProduct] at h
    have hs' := hsep i j
    have hne : lam i.val ≠ lam (davisKahanBlockIndex hr hrs hs j) := by
      intro heq
      rw [heq, sub_self, abs_zero] at hs'
      exact (not_lt_of_ge hs') hδ
    change lam i.val * dotProduct (V.col j) (W.col i) =
      lam (davisKahanBlockIndex hr hrs hs j) * dotProduct (V.col j) (W.col i) at h
    exact (mul_left_cancel₀ (mt sub_eq_zero.mp hne) (show
      (lam i.val - lam (davisKahanBlockIndex hr hrs hs j)) * dotProduct (V.col j) (W.col i) =
      (lam i.val - lam (davisKahanBlockIndex hr hrs hs j)) * 0 by rw [sub_mul, h, sub_self, mul_zero]))
  let D := Fin (s - r + 1)
  let idx : D ⊕ J → Fin p := Sum.elim (davisKahanBlockIndex hr hrs hs) Subtype.val
  have hidx : Function.Bijective idx := by
    constructor
    · intro x y hxy
      rcases x with j | i <;> rcases y with k | l
      · congr 1
        apply Fin.ext
        have h := congrArg Fin.val hxy
        change r - 1 + j.val = r - 1 + k.val at h
        omega
      · change davisKahanBlockIndex hr hrs hs j = l.val at hxy
        have h := congrArg Fin.val hxy
        change r - 1 + j.val = l.val.val at h
        have hj := j.isLt
        rcases l.property with hl | hl <;> omega
      · change i.val = davisKahanBlockIndex hr hrs hs k at hxy
        have h := congrArg Fin.val hxy
        change i.val.val = r - 1 + k.val at h
        have hk := k.isLt
        rcases i.property with hi | hi <;> omega
      · congr 1
        exact Subtype.ext hxy
    · intro i
      by_cases hi : i.val < r - 1 ∨ s ≤ i.val
      · exact ⟨Sum.inr ⟨i, hi⟩, rfl⟩
      · have hj : i.val - (r - 1) < s - r + 1 := by omega
        refine ⟨Sum.inl ⟨i.val - (r - 1), hj⟩, Fin.ext ?_⟩
        change r - 1 + (i.val - (r - 1)) = i.val
        omega
  let f : D ⊕ J ≃ Fin p := Equiv.ofBijective idx hidx
  let C : Matrix (Fin p) (D ⊕ J) ℝ := fun a => Sum.elim (V a) (W a)
  have hC : C.transpose * C = 1 := by
    apply Matrix.ext
    intro x y
    rcases x with j | i <;> rcases y with k | l
    · simpa [Matrix.mul_apply, Matrix.one_apply, C] using
        congrArg (fun M : Matrix D D ℝ => M j k) hV
    · have hn : (Sum.inl j : D ⊕ J) ≠ Sum.inr l := by intro h; cases h
      rw [Matrix.mul_apply, Matrix.one_apply, if_neg hn]
      exact hcross j l
    · have hn : (Sum.inr i : D ⊕ J) ≠ Sum.inl k := by intro h; cases h
      rw [Matrix.mul_apply, Matrix.one_apply, if_neg hn]
      exact (dotProduct_comm (W.col i) (V.col k)).trans (hcross k i)
    · simpa [Matrix.mul_apply, Matrix.one_apply, C] using
        congrArg (fun M : Matrix J J ℝ => M i l) hW
  let B : Matrix (Fin p) (Fin p) ℝ := fun a k => C a (f.symm k)
  have hB : B.transpose * B = 1 := by
    apply Matrix.ext
    intro a b
    have h := congrArg (fun M : Matrix (D ⊕ J) (D ⊕ J) ℝ => M (f.symm a) (f.symm b)) hC
    change (C.transpose * C) (f.symm a) (f.symm b) = (1 : Matrix (D ⊕ J) (D ⊕ J) ℝ) _ _ at h
    rw [Matrix.mul_apply, Matrix.one_apply] at h ⊢
    have hab : f.symm a = f.symm b ↔ a = b := ⟨fun h' => f.symm.injective h', congrArg f.symm⟩
    rw [if_congr hab rfl rfl] at h
    exact h
  have hBB : B * B.transpose = 1 := mul_eq_one_comm.mp hB
  apply Matrix.ext
  intro a b
  calc
    (V * V.transpose + W * W.transpose) a b = (B * B.transpose) a b := by
      have hsum := Fintype.sum_equiv f (fun k => C a k * C b k) (fun k => B a k * B b k) (by
        intro k
        simp [B])
      rw [Fintype.sum_sum_type] at hsum
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
      exact hsum
    _ = (1 : Matrix (Fin p) (Fin p) ℝ) a b := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M a b) hBB
  /- @proof-region region.target-node.session.de1547c135877cd5 end -/

end Statlib.Imported

