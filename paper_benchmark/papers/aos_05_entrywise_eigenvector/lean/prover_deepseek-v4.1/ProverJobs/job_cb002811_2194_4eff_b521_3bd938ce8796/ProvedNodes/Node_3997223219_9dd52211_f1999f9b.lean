import Lean
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Vocabulary
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Base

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
theorem eigenblock_projector_unique_perturbed_9dd52211 : ∀ (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (hsep : 0 < Statlib.Imported.deltaStar
      (Statlib.Imported.sortedEigenvalues Astar hAstar) hr hsr)
    (hpert : Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) ≤
      Statlib.Imported.deltaStar
        (Statlib.Imported.sortedEigenvalues Astar hAstar) hr hsr / (4 : ℝ))
    (U : Matrix (Fin n) (Fin r) ℝ)
    (hUorth : U.transpose * U = (1 : Matrix (Fin r) (Fin r) ℝ))
    (hUeig : A * U =
      U * Statlib.Imported.eigenBlockDiag
        (Statlib.Imported.sortedEigenvalues A hA) hsr),
    U * U.transpose =
      Statlib.Imported.eigenBlock A hA hsr *
        (Statlib.Imported.eigenBlock A hA hsr).transpose := by
  /- @proof-region region.target-node.session.9e06684fb252d245 begin -/
  intro n r s hr hsr A Astar hA hAstar hsep hpert U hUorth hUeig
  classical
  let lamA := Statlib.Imported.sortedEigenvalues A hA
  let lamS := Statlib.Imported.sortedEigenvalues Astar hAstar
  let Δ := Statlib.Imported.deltaStar lamS hr hsr
  have hop : Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) = ‖A - Astar‖ := by
    rfl
  have hΔpos : 0 < Δ := by simpa [Δ, lamS] using hsep
  have hεle : ‖A - Astar‖ ≤ Δ / 4 := by
    simpa [Δ, lamS, hop] using hpert
  have hsorted_reverse : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) (i : Fin n),
      Statlib.Imported.sortedEigenvalues B hB i =
        Statlib.HighDim.Vocabulary.sortedEigenvalues B hB (Fin.revPerm i) := by
    intro B hB i
    let f : Fin n → ℝ := hB.eigenvalues
    let p : Equiv.Perm (Fin n) := Tuple.sort f
    let σ : Equiv.Perm (Fin n) := Fin.revPerm.trans p
    have hanti : Antitone (fun a => f (p (Fin.revPerm a))) := by
      intro a b hab
      have hrev : Fin.revPerm b ≤ Fin.revPerm a := by
        change (Fin.rev b).val ≤ (Fin.rev a).val
        have hab' : a.val ≤ b.val := hab
        simp [Fin.rev]
        omega
      exact Tuple.monotone_sort f hrev
    have hmon : Monotone ((-f) ∘ σ) := by
      intro a b hab
      exact neg_le_neg (hanti hab)
    have hcomp := (Tuple.comp_sort_eq_comp_iff_monotone
      (f := -f) (σ := σ)).mpr hmon
    have hval : ((-f) ∘ σ) i = ((-f) ∘ Tuple.sort (-f)) i :=
      congr_fun hcomp i
    have hfv : f (Tuple.sort (-f) i) = f (σ i) := by
      change -f (σ i) = -f (Tuple.sort (-f) i) at hval
      linarith
    simpa [Statlib.Imported.sortedEigenvalues,
      Statlib.HighDim.Vocabulary.sortedEigenvalues,
      Statlib.Imported.eigenOrderPerm, f, p, σ, Equiv.trans_apply] using hfv
  have hWeyl : ∀ k : Fin n,
      |lamA k - lamS k| ≤ ‖A - Astar‖ := by
    intro k
    have hsum : (Astar + (A - Astar)).IsHermitian := by
      rw [show Astar + (A - Astar) = A by abel]
      exact hA
    have h := Statlib.HighDim.SpectralPerturbation.weyl_sorted
      Astar (A - Astar) hAstar hsum (Fin.revPerm k)
    have h' : |Statlib.HighDim.Vocabulary.sortedEigenvalues A hA (Fin.revPerm k) -
        Statlib.HighDim.Vocabulary.sortedEigenvalues Astar hAstar (Fin.revPerm k)| ≤
        ‖A - Astar‖ := by
      simpa [show Astar + (A - Astar) = A by abel] using h
    dsimp [lamA, lamS]
    rw [hsorted_reverse A hA k, hsorted_reverse Astar hAstar k]
    exact h'
  have hΔ_prev : s ≠ 0 →
      Δ ≤ lamS ⟨s - 1, by omega⟩ - lamS ⟨s, by omega⟩ := by
    intro hs0
    dsimp [Δ]
    unfold Statlib.Imported.deltaStar
    simp only [dif_neg hs0]
    by_cases hlast : s + r = n
    · simp only [dif_pos hlast]
      exact min_le_right _ _
    · simp only [dif_neg hlast]
      exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hlam_lower : ∀ i : Fin n, lamS i - ‖A - Astar‖ ≤ lamA i := by
    intro i
    have h := (abs_le.mp (hWeyl i)).1
    linarith
  have hlam_upper : ∀ i : Fin n, lamA i ≤ lamS i + ‖A - Astar‖ := by
    intro i
    have h := (abs_le.mp (hWeyl i)).2
    linarith
  have hgap_prev_A : s ≠ 0 →
      0 < lamA ⟨s - 1, by omega⟩ - lamA ⟨s, by omega⟩ := by
    intro hs0
    have hgap := hΔ_prev hs0
    have hlow := hlam_lower ⟨s - 1, by omega⟩
    have hup := hlam_upper ⟨s, by omega⟩
    linarith [hgap, hlow, hup, hεle, hΔpos]
  have hlamA_anti : Antitone lamA := by
    intro i j hij
    have h := Tuple.monotone_sort (fun k : Fin n => -hA.eigenvalues k) hij
    dsimp [lamA, Statlib.Imported.sortedEigenvalues,
      Statlib.Imported.eigenOrderPerm] at h ⊢
    linarith
  have houtside_before : ∀ (j : Fin n) (k : Fin r), j.val < s →
      lamA j ≠ lamA ⟨s + k.val, by have hk := k.2; omega⟩ := by
    intro j k hj
    have hs0 : s ≠ 0 := by omega
    have hgap := hgap_prev_A hs0
    let sel : Fin n := ⟨s + k.val, by have hk := k.2; omega⟩
    let ip : Fin n := ⟨s - 1, by omega⟩
    let iq : Fin n := ⟨s, by omega⟩
    have hjle : j ≤ ip := by
      rw [Fin.le_def]
      dsimp [ip]
      omega
    have hselge : iq ≤ sel := by
      rw [Fin.le_def]
      dsimp [iq, sel]
      omega
    have h1 : lamA ip ≤ lamA j := hlamA_anti hjle
    have h2 : lamA sel ≤ lamA iq := hlamA_anti hselge
    have hlt : lamA sel < lamA j := by
      dsimp [ip, iq] at hgap h1 h2
      linarith
    exact ne_of_gt hlt
  have houtside_after : ∀ (j : Fin n) (k : Fin r), s + r ≤ j.val →
      lamA j ≠ lamA ⟨s + k.val, by have hk := k.2; omega⟩ := by
    intro j k hj
    have hnext : s + r < n := by
      have hjlt := j.2
      omega
    have hnext_ne : s + r ≠ n := by omega
    let sel : Fin n := ⟨s + k.val, by have hk := k.2; omega⟩
    let ip : Fin n := ⟨s + r - 1, by omega⟩
    let iq : Fin n := ⟨s + r, by omega⟩
    have hΔgap : Δ ≤ lamS ip - lamS iq := by
      dsimp [Δ, ip, iq]
      unfold Statlib.Imported.deltaStar
      by_cases hs0 : s = 0
      · simp only [dif_pos hs0, dif_neg hnext_ne]
        exact min_le_right _ _
      · simp only [dif_neg hs0, dif_neg hnext_ne]
        exact min_le_right _ _
    have hlow := hlam_lower ip
    have hup := hlam_upper iq
    have hgap : 0 < lamA ip - lamA iq := by
      linarith [hΔgap, hlow, hup, hεle, hΔpos]
    have hiqj : iq ≤ j := by
      rw [Fin.le_def]
      dsimp [iq]
      omega
    have hselip : sel ≤ ip := by
      rw [Fin.le_def]
      dsimp [sel, ip]
      have hk := k.2
      omega
    have h1 : lamA j ≤ lamA iq := hlamA_anti hiqj
    have h2 : lamA ip ≤ lamA sel := hlamA_anti hselip
    have hlt : lamA j < lamA sel := by
      dsimp [ip, iq] at hgap h1 h2
      linarith
    exact ne_of_lt hlt
  let sel : Fin r → Fin n := fun k =>
    ⟨s + k.val, by have hk := k.2; omega⟩
  let b := Statlib.Imported.sortedEigenvectorBasis A hA
  have hb_eig : ∀ j : Fin n,
      A.mulVec (b j).ofLp = lamA j • (b j).ofLp := by
    intro j
    have h := hA.mulVec_eigenvectorBasis (Statlib.Imported.eigenOrderPerm A hA j)
    simpa [b, lamA, Statlib.Imported.sortedEigenvectorBasis,
      Statlib.Imported.sortedEigenvalues,
      OrthonormalBasis.reindex_apply] using h
  have hUcol_eig : ∀ k : Fin r,
      A.mulVec (fun i => U i k) = lamA (sel k) • (fun i => U i k) := by
    intro k
    funext i
    have h := congr_fun (congr_fun hUeig i) k
    simpa [Matrix.mul_apply, Statlib.Imported.eigenBlockDiag,
      sel, Matrix.diagonal, mul_comm, mul_left_comm, mul_assoc] using h
  have hAsymm : ∀ i j : Fin n, A i j = A j i := by
    intro i j
    have h := congr_fun (congr_fun hA.eq i) j
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hinner_symm : ∀ x y : Fin n → ℝ,
      inner ℝ (WithLp.toLp 2 (A.mulVec x)) (WithLp.toLp 2 y) =
        inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 (A.mulVec y)) := by
    intro x y
    rw [EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp]
    simp only [star_trivial]
    calc
      y ⬝ᵥ A.mulVec x = ∑ i, ∑ j, y i * (A i j * x j) := by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ = ∑ j, ∑ i, y i * (A i j * x j) := Finset.sum_comm
      _ = ∑ j, ∑ i, x j * (A j i * y i) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [hAsymm i j]
        ring
      _ = A.mulVec y ⬝ᵥ x := by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum,
          Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc]
  have hcoef_zero : ∀ (k : Fin r) (j : Fin n),
      lamA j ≠ lamA (sel k) → inner ℝ (b j) (WithLp.toLp 2 (fun i => U i k)) = 0 := by
    intro k j hne
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => U i k)
    let c : ℝ := inner ℝ (b j) u
    have hsym := hinner_symm (b j).ofLp (fun i => U i k)
    have hsym' : inner ℝ (lamA j • b j) (WithLp.toLp 2 (fun i => U i k)) =
        inner ℝ (b j) (lamA (sel k) • WithLp.toLp 2 (fun i => U i k)) := by
      simpa [hb_eig j, hUcol_eig k] using hsym
    rw [real_inner_smul_left, real_inner_smul_right] at hsym'
    have hscaled : lamA j * c = lamA (sel k) * c := by
      dsimp [c, u]
      exact hsym'
    have hmul : (lamA j - lamA (sel k)) * c = 0 := by
      calc
        (lamA j - lamA (sel k)) * c = lamA j * c - lamA (sel k) * c := by ring
        _ = 0 := by rw [hscaled]; ring
    have hc : c = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
    simpa [c, u] using hc
  have hsel_inj : Function.Injective sel := by
    intro l1 l2 h
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp [sel] at hv
    omega
  let V := Statlib.Imported.eigenBlock A hA hsr
  have hVorth : V.transpose * V = (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext k l
    have horth := (orthonormal_iff_ite.mp (b.orthonormal)) (sel k) (sel l)
    have hite : (if sel k = sel l then (1 : ℝ) else 0) = if k = l then 1 else 0 := by
      by_cases hkl : k = l
      · subst hkl
        simp
      · have hne : sel k ≠ sel l := fun h => hkl (hsel_inj h)
        simp [hkl, hne]
    rw [Matrix.mul_apply]
    calc
      ∑ i : Fin n, V.transpose k i * V i l = ∑ i : Fin n, V i k * V i l := by
        simp [Matrix.transpose_apply]
      _ = inner ℝ (b (sel k)) (b (sel l)) := by
        simp [PiLp.inner_apply, V, b, sel, Statlib.Imported.eigenBlock, mul_comm]
      _ = if sel k = sel l then (1 : ℝ) else 0 := horth
      _ = if k = l then (1 : ℝ) else 0 := hite
      _ = (1 : Matrix (Fin r) (Fin r) ℝ) k l := by simp [Matrix.one_apply]
  have hexpand : ∀ k : Fin r,
      WithLp.toLp 2 (fun i => U i k) =
        ∑ l : Fin r,
          inner ℝ (b (sel l)) (WithLp.toLp 2 (fun i => U i k)) • b (sel l) := by
    intro k
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => U i k)
    let c : Fin n → ℝ := fun j => inner ℝ (b j) u
    have hsum : (∑ j : Fin n, c j • b j) = u := by
      have h := b.sum_repr u
      simpa [c, OrthonormalBasis.repr_apply_apply] using h
    have hzero : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        j ∉ (Finset.univ : Finset (Fin r)).image sel → c j • b j = 0 := by
      intro j _ hjnot
      have hnot : ¬ (s ≤ j.val ∧ j.val < s + r) := by
        intro hmem
        apply hjnot
        apply Finset.mem_image.mpr
        have hdiff : j.val - s < r := by omega
        refine ⟨⟨j.val - s, hdiff⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        dsimp [sel]
        omega
      have hcases : j.val < s ∨ s + r ≤ j.val := by omega
      cases hcases with
      | inl hlt =>
          have hc : c j = 0 := by
            dsimp [c, u]
            exact hcoef_zero k j (houtside_before j k hlt)
          simp [hc]
      | inr hge =>
          have hc : c j = 0 := by
            dsimp [c, u]
            exact hcoef_zero k j (houtside_after j k hge)
          simp [hc]
    have hsub : (∑ j ∈ (Finset.univ : Finset (Fin r)).image sel, c j • b j) =
        ∑ j : Fin n, c j • b j :=
      Finset.sum_subset (by simp) hzero
    have himg : (∑ j ∈ (Finset.univ : Finset (Fin r)).image sel, c j • b j) =
        ∑ l : Fin r, c (sel l) • b (sel l) := by
      exact Finset.sum_image (s := (Finset.univ : Finset (Fin r)))
        (f := fun j => c j • b j) (g := sel)
        (fun x _ y _ h => hsel_inj h)
    have hall : (∑ l : Fin r, c (sel l) • b (sel l)) = u := by
      rw [← himg, hsub, hsum]
    dsimp [u, c] at hall
    exact hall.symm
  let S : Matrix (Fin r) (Fin r) ℝ := fun l k =>
    inner ℝ (b (sel l)) (WithLp.toLp 2 (fun i => U i k))
  have hU_VS : U = V * S := by
    ext i k
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v.ofLp i) (hexpand k)
    simpa [S, V, b, sel, Statlib.Imported.eigenBlock, Matrix.mul_apply,
      Finset.sum_apply, mul_comm] using h
  have hStS : S.transpose * S = (1 : Matrix (Fin r) (Fin r) ℝ) := by
    have h1 : (S.transpose * V.transpose) * (V * S) = 1 := by
      simpa [hU_VS, Matrix.transpose_mul] using hUorth
    calc
      S.transpose * S = S.transpose * ((1 : Matrix (Fin r) (Fin r) ℝ) * S) := by
        rw [Matrix.one_mul]
      _ = S.transpose * ((V.transpose * V) * S) := by rw [hVorth]
      _ = S.transpose * (V.transpose * (V * S)) := by rw [Matrix.mul_assoc]
      _ = (S.transpose * V.transpose) * (V * S) := by
        rw [← Matrix.mul_assoc]
      _ = 1 := h1
  have hSS : S * S.transpose = (1 : Matrix (Fin r) (Fin r) ℝ) :=
    (mul_eq_one_comm).mp hStS
  have hproj : (V * S) * (V * S).transpose = V * V.transpose := by
    rw [Matrix.transpose_mul]
    calc
      (V * S) * (S.transpose * V.transpose) =
          V * (S * S.transpose) * V.transpose := by
        simp only [Matrix.mul_assoc]
      _ = V * (1 : Matrix (Fin r) (Fin r) ℝ) * V.transpose := by rw [hSS]
      _ = V * V.transpose := by rw [Matrix.mul_one]
  rw [hU_VS]
  exact hproj
  /- @proof-region region.target-node.session.9e06684fb252d245 end -/

end Statlib.Imported

