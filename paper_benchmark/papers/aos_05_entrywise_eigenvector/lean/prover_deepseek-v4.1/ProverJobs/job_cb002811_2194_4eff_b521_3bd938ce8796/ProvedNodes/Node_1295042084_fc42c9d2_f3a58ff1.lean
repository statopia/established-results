import Lean
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Vocabulary
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Base
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ExternalNodes.Node_88335ef1f5214b9f876d

namespace PaperProofTasks.job_cb002811_2194_4eff_b521_3bd938ce8796

open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_cb002811_2194_4eff_b521_3bd938ce8796.Statlib.Imported

open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

set_option autoImplicit false in
theorem selected_eigenblock_projection_eq_fc42c9d2 : ∀ (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (M : Matrix (Fin n) (Fin n) ℝ) (h : M.IsHermitian)
    (hleft : ∀ (_hs : 0 < s),
      sortedEigenvalues M h ⟨s - 1, by omega⟩ >
        sortedEigenvalues M h ⟨s, by omega⟩)
    (hright : ∀ (hlt : s + r < n),
      sortedEigenvalues M h ⟨s + r - 1, by omega⟩ >
        sortedEigenvalues M h ⟨s + r, hlt⟩)
    (U : Matrix (Fin n) (Fin r) ℝ)
    (hUorth : U.transpose * U = 1)
    (hMU : M * U = U * eigenBlockDiag (sortedEigenvalues M h) hsr),
    U * U.transpose =
      eigenBlock M h hsr * (eigenBlock M h hsr).transpose := by
  /- @proof-region region.target-node.session.95bf1df1393d373c begin -/
  intro n r s hr hsr M h hleft hright U hUorth hMU
  let b := sortedEigenvectorBasis M h
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (b j).ofLp i
  have hQleft : Q.transpose * Q = 1 := by
    ext i j
    have hsum : (∑ k, Q k i * Q k j) = inner ℝ (b j) (b i) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [Q, dotProduct, mul_comm]
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    rw [hsum, (orthonormal_iff_ite.mp b.orthonormal) j i, Matrix.one_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  have hQright : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQleft
  have hMQ : M * Q = Q * Matrix.diagonal (sortedEigenvalues M h) := by
    ext i j
    have hvec : M.mulVec (fun k => Q k j) =
        sortedEigenvalues M h j • (fun k => Q k j) := by
      simpa [Q, b, sortedEigenvalues, sortedEigenvectorBasis,
        OrthonormalBasis.reindex_apply] using
        h.mulVec_eigenvectorBasis (eigenOrderPerm M h j)
    calc
      (M * Q) i j = (M.mulVec (fun k => Q k j)) i := rfl
      _ = (sortedEigenvalues M h j • (fun k => Q k j)) i := by
        rw [hvec]
      _ = Q i j * sortedEigenvalues M h j := by
        simp [Pi.smul_apply, mul_comm]
      _ = (Q * Matrix.diagonal (sortedEigenvalues M h)) i j := by
        rw [Matrix.mul_apply]
        simp [Matrix.diagonal_apply]
  have hQTM : Q.transpose * M =
      Matrix.diagonal (sortedEigenvalues M h) * Q.transpose := by
    calc
      Q.transpose * M = Q.transpose * M * (Q * Q.transpose) := by
        rw [hQright, Matrix.mul_one]
      _ = Q.transpose * (M * Q) * Q.transpose := by
        simp only [Matrix.mul_assoc]
      _ = Q.transpose * (Q * Matrix.diagonal (sortedEigenvalues M h)) *
            Q.transpose := by rw [hMQ]
      _ = (Q.transpose * Q) * Matrix.diagonal (sortedEigenvalues M h) *
            Q.transpose := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (sortedEigenvalues M h) * Q.transpose := by
        rw [hQleft, Matrix.one_mul]
  let W : Matrix (Fin n) (Fin r) ℝ := Q.transpose * U
  let Dsel : Matrix (Fin r) (Fin r) ℝ :=
    eigenBlockDiag (sortedEigenvalues M h) hsr
  have hWorth : W.transpose * W = 1 := by
    dsimp only [W]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Q.transpose U, hQright, Matrix.one_mul, hUorth]
  have hDNW : Matrix.diagonal (sortedEigenvalues M h) * W = W * Dsel := by
    calc
      Matrix.diagonal (sortedEigenvalues M h) * W =
          (Matrix.diagonal (sortedEigenvalues M h) * Q.transpose) * U := by
        simp only [W, Matrix.mul_assoc]
      _ = (Q.transpose * M) * U := by rw [← hQTM]
      _ = Q.transpose * (M * U) := by rw [Matrix.mul_assoc]
      _ = Q.transpose * (U * Dsel) := by rw [hMU]
      _ = (Q.transpose * U) * Dsel := by rw [Matrix.mul_assoc]
      _ = W * Dsel := by simp only [W]
  have hmono : Antitone (sortedEigenvalues M h) := by
    intro i j hij
    have hsort := Tuple.monotone_sort (fun t : Fin n => -h.eigenvalues t) hij
    change -h.eigenvalues (eigenOrderPerm M h i) ≤
      -h.eigenvalues (eigenOrderPerm M h j) at hsort
    change h.eigenvalues (eigenOrderPerm M h j) ≤
      h.eigenvalues (eigenOrderPerm M h i)
    linarith
  let sel : Fin r → Fin n := fun k => ⟨s + k.val, by have hk := k.2; omega⟩
  have hWzero : ∀ (i : Fin n) (k : Fin r),
      (i.val < s ∨ s + r ≤ i.val) → W i k = 0 := by
    intro i k hcases
    have hentry := congr_fun (congr_fun hDNW i) k
    have hlamEq : sortedEigenvalues M h i * W i k =
        W i k * sortedEigenvalues M h (sel k) := by
      simpa [Dsel, eigenBlockDiag, Matrix.mul_apply, Matrix.diagonal_apply,
        sel] using hentry
    have hne : sortedEigenvalues M h i ≠ sortedEigenvalues M h (sel k) := by
      rcases hcases with hi | hi
      · have hs0 : 0 < s := by omega
        have hgap := hleft hs0
        have h1 : sortedEigenvalues M h ⟨s - 1, by omega⟩ ≤
            sortedEigenvalues M h i :=
          hmono (Fin.mk_le_mk.mpr (by omega))
        have h2 : sortedEigenvalues M h (sel k) ≤
            sortedEigenvalues M h ⟨s, by omega⟩ :=
          hmono (Fin.mk_le_mk.mpr (by have hk := k.2; omega))
        intro heq
        linarith
      · have hlt : s + r < n := by omega
        have hgap := hright hlt
        have h1 : sortedEigenvalues M h ⟨s + r - 1, by omega⟩ ≤
            sortedEigenvalues M h (sel k) :=
          hmono (Fin.mk_le_mk.mpr (by have hk := k.2; omega))
        have h2 : sortedEigenvalues M h i ≤
            sortedEigenvalues M h ⟨s + r, hlt⟩ :=
          hmono (Fin.mk_le_mk.mpr (by omega))
        intro heq
        linarith
    have hmul : (sortedEigenvalues M h i -
        sortedEigenvalues M h (sel k)) * W i k = 0 := by
      calc
        (sortedEigenvalues M h i - sortedEigenvalues M h (sel k)) * W i k =
            sortedEigenvalues M h i * W i k -
              sortedEigenvalues M h (sel k) * W i k := by ring
        _ = W i k * sortedEigenvalues M h (sel k) -
              sortedEigenvalues M h (sel k) * W i k := by rw [hlamEq]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  have hselInj : Function.Injective sel := by
    intro k l hkl
    apply Fin.ext
    have hv : s + k.val = s + l.val := congrArg Fin.val hkl
    omega
  let E : Matrix (Fin n) (Fin r) ℝ :=
    fun i k => if i = sel k then 1 else 0
  let Wsel : Matrix (Fin r) (Fin r) ℝ := W.submatrix sel id
  have hWfactor : W = E * Wsel := by
    ext i l
    rw [Matrix.mul_apply]
    by_cases hi : ∃ k : Fin r, i = sel k
    · rcases hi with ⟨k, hk⟩
      subst i
      rw [Finset.sum_eq_single k]
      · simp [E, Wsel]
      · intro p _ hpk
        have hne : sel k ≠ sel p := by
          intro hboth
          exact hpk (hselInj hboth).symm
        simp [E, hne]
      · intro hknot
        exact absurd (Finset.mem_univ k) hknot
    · have hout : i.val < s ∨ s + r ≤ i.val := by
        by_contra hnot
        push_neg at hnot
        let p : Fin r := ⟨i.val - s, by omega⟩
        have hp : sel p = i := by
          apply Fin.ext
          simp [sel, p]
          omega
        exact hi ⟨p, hp.symm⟩
      rw [hWzero i l hout]
      symm
      apply Finset.sum_eq_zero
      intro p _
      have hne : i ≠ sel p := by
        intro hsame
        exact hi ⟨p, hsame⟩
      simp [E, hne]
  have hEorth : E.transpose * E = 1 := by
    ext k l
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.one_apply]
    by_cases hkl : k = l
    · subst l
      simp [E]
    · have hne : sel l ≠ sel k := fun hboth =>
        hkl (hselInj hboth).symm
      simp [E, hne, hkl]
  have hWselOrth : Wsel.transpose * Wsel = 1 := by
    have hEW : (E * Wsel).transpose * (E * Wsel) =
        Wsel.transpose * Wsel := by
      rw [Matrix.transpose_mul]
      calc
        Wsel.transpose * E.transpose * (E * Wsel) =
            Wsel.transpose * (E.transpose * E) * Wsel := by
          simp only [Matrix.mul_assoc]
        _ = Wsel.transpose * 1 * Wsel := by rw [hEorth]
        _ = Wsel.transpose * Wsel := by rw [Matrix.mul_one]
    rw [← hEW, ← hWfactor]
    exact hWorth
  have hWselOrthRight : Wsel * Wsel.transpose = 1 :=
    mul_eq_one_comm.mp hWselOrth
  have hWWt : W * W.transpose = E * E.transpose := by
    calc
      W * W.transpose = (E * Wsel) * (E * Wsel).transpose := by
        rw [hWfactor]
      _ = E * (Wsel * Wsel.transpose) * E.transpose := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = E * E.transpose := by
        rw [hWselOrthRight, Matrix.mul_one]
  have hUQW : U = Q * W := by
    calc
      U = (Q * Q.transpose) * U := by rw [hQright, Matrix.one_mul]
      _ = Q * (Q.transpose * U) := by rw [Matrix.mul_assoc]
      _ = Q * W := by simp only [W]
  have hQE : Q * E = eigenBlock M h hsr := by
    ext i k
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (sel k)]
    · simp [Q, E, b, sel, eigenBlock]
    · intro p _ hpk
      have hne : p ≠ sel k := hpk
      simp [E, hne]
    · intro hknot
      exact absurd (Finset.mem_univ (sel k)) hknot
  calc
    U * U.transpose = (Q * W) * (Q * W).transpose := by rw [hUQW]
    _ = Q * (W * W.transpose) * Q.transpose := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = Q * (E * E.transpose) * Q.transpose := by rw [hWWt]
    _ = (Q * E) * (Q * E).transpose := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = eigenBlock M h hsr * (eigenBlock M h hsr).transpose := by rw [hQE]
  /- @proof-region region.target-node.session.95bf1df1393d373c end -/

end Statlib.Imported

