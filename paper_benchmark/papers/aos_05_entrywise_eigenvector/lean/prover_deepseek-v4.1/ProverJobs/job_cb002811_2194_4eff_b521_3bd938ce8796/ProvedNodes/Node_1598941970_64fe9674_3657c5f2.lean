import Lean
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Vocabulary
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Base
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ProvedNodes.Node_3997223219_9dd52211_f1999f9b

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
theorem eigenblock_projector_continuity_on_ball_64fe9674 : ∀ (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (hsep : 0 < Statlib.Imported.deltaStar
      (Statlib.Imported.sortedEigenvalues Astar hAstar) hr hsr)
    (i j : Fin n),
    Continuous (fun M : {M : Matrix (Fin n) (Fin n) ℝ //
        M.IsHermitian ∧
        Statlib.HighDim.MatrixAnalysis.opNorm (M - Astar) ≤
          Statlib.Imported.deltaStar
            (Statlib.Imported.sortedEigenvalues Astar hAstar) hr hsr / (4 : ℝ)} =>
      (Statlib.Imported.eigenBlock (r := r) (s := s) M.1 M.2.1 hsr *
        (Statlib.Imported.eigenBlock (r := r) (s := s) M.1 M.2.1 hsr).transpose) i j) := by
  /- @proof-region region.target-node.session.b37b1f1e60b4e06b begin -/
  intro n r s hr hsr Astar hAstar hsep i j
  classical
  let lamStar : Fin n → ℝ := Statlib.Imported.sortedEigenvalues Astar hAstar
  let Δ : ℝ := Statlib.Imported.deltaStar lamStar hr hsr
  let K := {M : Matrix (Fin n) (Fin n) ℝ //
    M.IsHermitian ∧
      Statlib.HighDim.MatrixAnalysis.opNorm (M - Astar) ≤ Δ / (4 : ℝ)}
  have hΔpos : 0 < Δ := by simpa [Δ, lamStar] using hsep
  have hsorted_reverse : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) (k : Fin n),
      Statlib.Imported.sortedEigenvalues B hB k =
        Statlib.HighDim.Vocabulary.sortedEigenvalues B hB (Fin.revPerm k) := by
    intro B hB k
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
    have hval : ((-f) ∘ σ) k = ((-f) ∘ Tuple.sort (-f)) k :=
      congr_fun hcomp k
    have hfv : f (Tuple.sort (-f) k) = f (σ k) := by
      change -f (σ k) = -f (Tuple.sort (-f) k) at hval
      linarith
    simpa [Statlib.Imported.sortedEigenvalues,
      Statlib.HighDim.Vocabulary.sortedEigenvalues,
      Statlib.Imported.eigenOrderPerm, f, p, σ, Equiv.trans_apply] using hfv
  have hlam_anti : ∀ (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian),
      Antitone (Statlib.Imported.sortedEigenvalues B hB) := by
    intro B hB a b hab
    have h := Tuple.monotone_sort (fun k : Fin n => -hB.eigenvalues k) hab
    dsimp [Statlib.Imported.sortedEigenvalues,
      Statlib.Imported.eigenOrderPerm] at h ⊢
    linarith
  have hWeyl : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (k : Fin n),
      |Statlib.Imported.sortedEigenvalues A hA k - lamStar k| ≤ ‖A - Astar‖ := by
    intro A hA k
    have hsum : (Astar + (A - Astar)).IsHermitian := by
      rw [show Astar + (A - Astar) = A by abel]
      exact hA
    have h := Statlib.HighDim.SpectralPerturbation.weyl_sorted
      Astar (A - Astar) hAstar hsum (Fin.revPerm k)
    have h' : |Statlib.HighDim.Vocabulary.sortedEigenvalues A hA (Fin.revPerm k) -
        Statlib.HighDim.Vocabulary.sortedEigenvalues Astar hAstar (Fin.revPerm k)| ≤
        ‖A - Astar‖ := by
      simpa [show Astar + (A - Astar) = A by abel] using h
    dsimp [lamStar]
    rw [hsorted_reverse A hA k, hsorted_reverse Astar hAstar k]
    exact h'
  have hop : ∀ (A : Matrix (Fin n) (Fin n) ℝ),
      Statlib.HighDim.MatrixAnalysis.opNorm A = ‖A‖ := by
    intro A
    rfl
  have hΔ_prev : s ≠ 0 →
      Δ ≤ lamStar ⟨s - 1, by omega⟩ - lamStar ⟨s, by omega⟩ := by
    intro hs0
    dsimp [Δ]
    unfold Statlib.Imported.deltaStar
    simp only [dif_neg hs0]
    by_cases hlast : s + r = n
    · simp only [dif_pos hlast]
      exact min_le_right _ _
    · simp only [dif_neg hlast]
      exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hΔ_next (hlt : s + r < n) :
      Δ ≤ lamStar ⟨s + r - 1, by omega⟩ - lamStar ⟨s + r, by omega⟩ := by
    have hne : s + r ≠ n := by omega
    dsimp [Δ]
    unfold Statlib.Imported.deltaStar
    by_cases hs0 : s = 0
    · simp only [dif_pos hs0, dif_neg hne]
      exact min_le_right _ _
    · simp only [dif_neg hs0, dif_neg hne]
      exact min_le_right _ _
  let sel : Fin r → Fin n := fun k =>
    ⟨s + k.val, by have hk := k.2; omega⟩
  have hsel_inj : Function.Injective sel := by
    intro a b hab
    apply Fin.ext
    have hv := congrArg Fin.val hab
    dsimp [sel] at hv
    omega
  have hMnorm : ∀ M : K, ‖M.1 - Astar‖ ≤ Δ / 4 := by
    intro M
    have h := M.2.2
    simpa [Δ, lamStar, hop] using h
  let firstIdx : Fin n := ⟨s, by omega⟩
  let lastIdx : Fin n := ⟨s + r - 1, by omega⟩
  let upper : ℝ := if hs0 : s = 0 then lamStar firstIdx + Δ / 2
    else (lamStar ⟨s - 1, by omega⟩ + lamStar firstIdx) / 2
  let lower : ℝ := if hlast : s + r = n then lamStar lastIdx - Δ / 2
    else (lamStar lastIdx + lamStar ⟨s + r, by omega⟩) / 2
  let η : ℝ := Δ / 8
  let a : ℝ := lower + η
  let b : ℝ := upper - η
  have hηpos : 0 < η := by dsimp [η]; linarith
  have hfirst_mem : ∀ M : K, Statlib.Imported.sortedEigenvalues M.1 M.2.1 firstIdx ≤
      upper - Δ / 4 := by
    intro M
    have hup := (abs_le.mp (hWeyl M.1 M.2.1 firstIdx)).2
    have hε := hMnorm M
    have hup' : Statlib.Imported.sortedEigenvalues M.1 M.2.1 firstIdx ≤
        lamStar firstIdx + Δ / 4 := by linarith
    dsimp [upper]
    split_ifs with hs0
    · linarith
    · have hgap := hΔ_prev hs0
      dsimp [firstIdx] at hup' hgap ⊢
      linarith
  have hlast_mem : ∀ M : K, lower + Δ / 4 ≤
      Statlib.Imported.sortedEigenvalues M.1 M.2.1 lastIdx := by
    intro M
    have hlow := (abs_le.mp (hWeyl M.1 M.2.1 lastIdx)).1
    have hε := hMnorm M
    have hlow' : lamStar lastIdx - Δ / 4 ≤
        Statlib.Imported.sortedEigenvalues M.1 M.2.1 lastIdx := by linarith
    dsimp [lower]
    split_ifs with hlast
    · linarith
    · have hnext : s + r < n := by omega
      have hgap := hΔ_next hnext
      dsimp [lastIdx] at hlow' hgap ⊢
      linarith
  have hcomp_before : ∀ (M : K) (j : Fin n), j.val < s →
      upper + Δ / 4 ≤ Statlib.Imported.sortedEigenvalues M.1 M.2.1 j := by
    intro M j hj
    have hs0 : s ≠ 0 := by omega
    let prevIdx : Fin n := ⟨s - 1, by omega⟩
    have hj_le_prev : j ≤ prevIdx := by
      rw [Fin.le_def]
      exact Nat.le_sub_one_of_lt hj
    have hanti := hlam_anti M.1 M.2.1 hj_le_prev
    have hlow := (abs_le.mp (hWeyl M.1 M.2.1 prevIdx)).1
    have hε := hMnorm M
    have hlow' : lamStar prevIdx - Δ / 4 ≤
        Statlib.Imported.sortedEigenvalues M.1 M.2.1 prevIdx := by linarith
    dsimp [upper]
    split_ifs with hs0'
    · omega
    · have hgap := hΔ_prev hs0'
      dsimp [prevIdx] at hlow' hgap ⊢
      linarith
  have hcomp_after : ∀ (M : K) (j : Fin n), s + r ≤ j.val →
      Statlib.Imported.sortedEigenvalues M.1 M.2.1 j ≤ lower - Δ / 4 := by
    intro M j hj
    have hnext : s + r < n := by
      have hjlt := j.2
      omega
    let nextIdx : Fin n := ⟨s + r, by omega⟩
    have hnext_le : nextIdx ≤ j := by
      rw [Fin.le_def]
      dsimp [nextIdx]
      omega
    have hanti := hlam_anti M.1 M.2.1 hnext_le
    have hup := (abs_le.mp (hWeyl M.1 M.2.1 nextIdx)).2
    have hε := hMnorm M
    have hup' : Statlib.Imported.sortedEigenvalues M.1 M.2.1 nextIdx ≤
        lamStar nextIdx + Δ / 4 := by linarith
    dsimp [lower]
    have hne : s + r ≠ n := by omega
    simp only [dif_neg hne]
    have hgap := hΔ_next hnext
    dsimp [nextIdx] at hup' hgap ⊢
    linarith
  have hsel_bounds : ∀ (M : K) (k : Fin r),
      a ≤ Statlib.Imported.sortedEigenvalues M.1 M.2.1 (sel k) ∧
      Statlib.Imported.sortedEigenvalues M.1 M.2.1 (sel k) ≤ b := by
    intro M k
    have hanti := hlam_anti M.1 M.2.1
    have hfirst_le : firstIdx ≤ sel k := by
      rw [Fin.le_def]
      dsimp [firstIdx, sel]
      omega
    have hlast_ge : sel k ≤ lastIdx := by
      rw [Fin.le_def]
      dsimp [lastIdx, sel]
      have hk := k.2
      omega
    have hle1 := hanti hfirst_le
    have hle2 := hanti hlast_ge
    have hf := hfirst_mem M
    have hl := hlast_mem M
    dsimp [a, b, η]
    constructor <;> linarith
  have hcomp_bounds : ∀ (M : K) (j : Fin n),
      (∀ k : Fin r, j ≠ sel k) →
      Statlib.Imported.sortedEigenvalues M.1 M.2.1 j ≤ a - η ∨
      b + η ≤ Statlib.Imported.sortedEigenvalues M.1 M.2.1 j := by
    intro M j hnot
    have hcases : j.val < s ∨ s + r ≤ j.val := by
      by_contra hc
      push_neg at hc
      let k : Fin r := ⟨j.val - s, by omega⟩
      exact hnot k (by
        apply Fin.ext
        dsimp [sel, k]
        exact (Nat.add_sub_of_le (by omega : s ≤ j.val)).symm)
    cases hcases with
    | inl hlt =>
        right
        have h := hcomp_before M j hlt
        dsimp [a, b, η]
        linarith
    | inr hge =>
        left
        have h := hcomp_after M j hge
        dsimp [a, b, η]
        linarith
  let B : ℝ := (∑ k : Fin n, |lamStar k|) + Δ / 4 + 1
  have hB_nonneg : 0 ≤ B := by
    have hsum : 0 ≤ ∑ k : Fin n, |lamStar k| :=
      Finset.sum_nonneg (fun k _ => abs_nonneg (lamStar k))
    dsimp [B]
    linarith [hΔpos]
  have hlam_B : ∀ (M : K) (k : Fin n),
      |Statlib.Imported.sortedEigenvalues M.1 M.2.1 k| ≤ B := by
    intro M k
    have hw := hWeyl M.1 M.2.1 k
    have hε := hMnorm M
    have hterm : |lamStar k| ≤ ∑ l : Fin n, |lamStar l| := by
      exact Finset.single_le_sum (s := Finset.univ) (f := fun l : Fin n => |lamStar l|)
        (fun l _ => abs_nonneg (lamStar l)) (Finset.mem_univ k)
    have htri : |Statlib.Imported.sortedEigenvalues M.1 M.2.1 k| ≤
        |Statlib.Imported.sortedEigenvalues M.1 M.2.1 k - lamStar k| + |lamStar k| := by
      simpa using abs_add_le (Statlib.Imported.sortedEigenvalues M.1 M.2.1 k - lamStar k) (lamStar k)
    dsimp [B]
    linarith
  have hBmem : ∀ (M : K) (k : Fin n),
      -B ≤ Statlib.Imported.sortedEigenvalues M.1 M.2.1 k ∧
      Statlib.Imported.sortedEigenvalues M.1 M.2.1 k ≤ B := by
    intro M k
    exact abs_le.mp (hlam_B M k)
  have hf_exists : ∃ f : ℝ → ℝ, Continuous f ∧
      (∀ x ∈ Set.Icc a b, f x = 1) ∧
      (∀ x, x ≤ a - η ∨ b + η ≤ x → f x = 0) ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) := by
    have hdisj : Disjoint (Set.Icc a b) (Set.Iic (a - η) ∪ Set.Ici (b + η)) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rcases hx2 with hxle | hxge
      · have hxa : a ≤ x := hx1.1
        have hxle' : x ≤ a - η := hxle
        linarith [hηpos]
      · have hxb : x ≤ b := hx1.2
        have hxge' : b + η ≤ x := hxge
        linarith [hηpos]
    have hclosed : IsClosed (Set.Iic (a - η) ∪ Set.Ici (b + η)) :=
      isClosed_Iic.union isClosed_Ici
    obtain ⟨f, hf0, hf1, hfr⟩ :=
      exists_continuous_zero_one_of_isCompact' (isCompact_Icc : IsCompact (Set.Icc a b))
        hclosed hdisj
    refine ⟨f, f.continuous, ?_, ?_, hfr⟩
    · intro x hx
      exact hf1 hx
    · intro x hx
      exact hf0 (by rcases hx with h | h; exact Or.inl h; exact Or.inr h)
  obtain ⟨f, hf_cont, hf_one, hf_zero, hf_range⟩ := hf_exists
  have hf_selected : ∀ (M : K) (k : Fin r),
      f (Statlib.Imported.sortedEigenvalues M.1 M.2.1 (sel k)) = 1 := by
    intro M k
    exact hf_one _ (Set.mem_Icc.mpr (hsel_bounds M k))
  have hf_complement : ∀ (M : K) (j : Fin n), (∀ k : Fin r, j ≠ sel k) →
      f (Statlib.Imported.sortedEigenvalues M.1 M.2.1 j) = 0 := by
    intro M j hnot
    exact hf_zero _ (hcomp_bounds M j hnot)
  have heig_vec : ∀ (M : K) (l : Fin n),
      M.1.mulVec (Statlib.Imported.sortedEigenvectorBasis M.1 M.2.1 l).ofLp =
        Statlib.Imported.sortedEigenvalues M.1 M.2.1 l •
          (Statlib.Imported.sortedEigenvectorBasis M.1 M.2.1 l).ofLp := by
    intro M l
    have h := M.2.1.mulVec_eigenvectorBasis
      (Statlib.Imported.eigenOrderPerm M.1 M.2.1 l)
    simpa [Statlib.Imported.sortedEigenvectorBasis,
      Statlib.Imported.sortedEigenvalues, OrthonormalBasis.reindex_apply] using h
  have hpow_action : ∀ (M : K) (l : Fin n) (d : ℕ),
      (M.1 ^ d).mulVec (Statlib.Imported.sortedEigenvectorBasis M.1 M.2.1 l).ofLp =
        (Statlib.Imported.sortedEigenvalues M.1 M.2.1 l ^ d) •
          (Statlib.Imported.sortedEigenvectorBasis M.1 M.2.1 l).ofLp := by
    intro M l d
    induction d with
    | zero => simp
    | succ d ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec]
        rw [heig_vec M l, Matrix.mulVec_smul, ih, smul_smul]
        rw [show Statlib.Imported.sortedEigenvalues M.1 M.2.1 l *
            Statlib.Imported.sortedEigenvalues M.1 M.2.1 l ^ d =
          Statlib.Imported.sortedEigenvalues M.1 M.2.1 l ^ (d + 1) by rw [pow_succ']]
  have haeval_action : ∀ (M : K) (l : Fin n) (p : Polynomial ℝ),
      (Polynomial.aeval M.1 p).mulVec
          (Statlib.Imported.sortedEigenvectorBasis M.1 M.2.1 l).ofLp =
        Polynomial.eval (Statlib.Imported.sortedEigenvalues M.1 M.2.1 l) p •
          (Statlib.Imported.sortedEigenvectorBasis M.1 M.2.1 l).ofLp := by
    intro M l p
    rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range]
    rw [Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec, hpow_action M l, smul_smul, ← Finset.sum_smul]
  have hpoly_entry : ∀ (M : K) (p : Polynomial ℝ) (i j : Fin n),
      (Polynomial.aeval M.1 p) i j =
        ∑ l : Fin n,
          Polynomial.eval (Statlib.Imported.sortedEigenvalues M.1 M.2.1 l) p *
            (Statlib.Imported.sortedEigenvectorBasis M.1 M.2.1 l).ofLp i *
            (Statlib.Imported.sortedEigenvectorBasis M.1 M.2.1 l).ofLp j := by
    intro M p i j
    let b := Statlib.Imported.sortedEigenvectorBasis M.1 M.2.1
    let W : Matrix (Fin n) (Fin n) ℝ := fun i l => (b l).ofLp i
    let d : Fin n → ℝ := fun l =>
      Polynomial.eval (Statlib.Imported.sortedEigenvalues M.1 M.2.1 l) p
    have hWorth : W.transpose * W = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext l m
      rw [Matrix.mul_apply]
      calc
        ∑ k : Fin n, W.transpose l k * W k m = ∑ k : Fin n, W k l * W k m := by
          simp [Matrix.transpose_apply]
        _ = inner ℝ (b l) (b m) := by
          simp [W, b, PiLp.inner_apply, mul_comm]
        _ = if l = m then (1 : ℝ) else 0 :=
          (orthonormal_iff_ite.mp b.orthonormal) l m
        _ = (1 : Matrix (Fin n) (Fin n) ℝ) l m := by simp [Matrix.one_apply]
    have hWW : W * W.transpose = (1 : Matrix (Fin n) (Fin n) ℝ) :=
      (mul_eq_one_comm).mp hWorth
    have hqW : Polynomial.aeval M.1 p * W = W * Matrix.diagonal d := by
      ext i l
      rw [Matrix.mul_apply, Matrix.mul_diagonal]
      have h := congr_fun (haeval_action M l p) i
      simp [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
      dsimp [W, d]
      rw [h]
      ring
    have hqeq : Polynomial.aeval M.1 p = W * Matrix.diagonal d * W.transpose := by
      calc
        Polynomial.aeval M.1 p = Polynomial.aeval M.1 p * 1 :=
          (Matrix.mul_one _).symm
        _ = Polynomial.aeval M.1 p * (W * W.transpose) := by rw [hWW]
        _ = (Polynomial.aeval M.1 p * W) * W.transpose := by rw [Matrix.mul_assoc]
        _ = (W * Matrix.diagonal d) * W.transpose := by rw [hqW]
    calc
      (Polynomial.aeval M.1 p) i j =
          (W * Matrix.diagonal d * W.transpose) i j := by rw [hqeq]
      _ = ∑ l : Fin n, d l * W i l * W j l := by
        rw [Matrix.mul_apply]
        simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = ∑ l : Fin n,
          Polynomial.eval (Statlib.Imported.sortedEigenvalues M.1 M.2.1 l) p *
            (Statlib.Imported.sortedEigenvectorBasis M.1 M.2.1 l).ofLp i *
            (Statlib.Imported.sortedEigenvectorBasis M.1 M.2.1 l).ofLp j := by
        rfl
  have hcoord_le_one : ∀ (M : K) (i l : Fin n),
      |(Statlib.Imported.sortedEigenvectorBasis M.1 M.2.1 l).ofLp i| ≤ 1 := by
    intro M i l
    let b := Statlib.Imported.sortedEigenvectorBasis M.1 M.2.1
    let W : Matrix (Fin n) (Fin n) ℝ := fun i l => (b l).ofLp i
    have hWorth : W.transpose * W = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext l m
      rw [Matrix.mul_apply]
      calc
        ∑ k : Fin n, W.transpose l k * W k m = ∑ k : Fin n, W k l * W k m := by
          simp [Matrix.transpose_apply]
        _ = inner ℝ (b l) (b m) := by
          simp [W, b, PiLp.inner_apply, mul_comm]
        _ = if l = m then (1 : ℝ) else 0 :=
          (orthonormal_iff_ite.mp b.orthonormal) l m
        _ = (1 : Matrix (Fin n) (Fin n) ℝ) l m := by simp [Matrix.one_apply]
    have hWW : W * W.transpose = (1 : Matrix (Fin n) (Fin n) ℝ) :=
      (mul_eq_one_comm).mp hWorth
    have hdiag := congr_fun (congr_fun hWW i) i
    have hsum : ∑ k : Fin n, W i k * W i k = 1 := by
      simpa [W, Matrix.mul_apply, Matrix.transpose_apply] using hdiag
    have hterm : W i l * W i l ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun k _ => mul_self_nonneg (W i k)) (Finset.mem_univ l)
    have hsquare : (W i l) ^ 2 ≤ 1 := by
      simpa [pow_two] using hterm
    have hle1 : W i l ≤ 1 := by
      by_contra h
      push_neg at h
      nlinarith [hsquare, h]
    have hge : -1 ≤ W i l := by
      by_contra h
      push_neg at h
      nlinarith [hsquare, h]
    exact abs_le.mpr ⟨hge, hle1⟩
  have haeval_entry_cont : ∀ (p : Polynomial ℝ),
      Continuous (fun M : K => (Polynomial.aeval M.1 p) i j) := by
    intro p
    have hpow_cont : ∀ d : ℕ,
        Continuous (fun M : K => M.1 ^ d) := by
      intro d
      induction d with
      | zero =>
          simpa using continuous_const (y := (1 : Matrix (Fin n) (Fin n) ℝ))
      | succ d ih =>
          have hval : Continuous (fun M : K => M.1) := continuous_subtype_val
          simpa [pow_succ'] using Continuous.matrix_mul hval ih
    have hpow_entry_cont : ∀ d : ℕ,
        Continuous (fun M : K => (M.1 ^ d) i j) := by
      intro d
      exact (continuous_apply j).comp ((continuous_apply i).comp (hpow_cont d))
    have hrewrite : (fun M : K => (Polynomial.aeval M.1 p) i j) =
        fun M : K => ∑ d ∈ Finset.range (p.natDegree + 1),
          p.coeff d * (M.1 ^ d) i j := by
      funext M
      rw [Polynomial.aeval_eq_sum_range]
      simp [Matrix.sum_apply, Matrix.smul_apply]
    rw [hrewrite]
    let s := Finset.range (p.natDegree + 1)
    change Continuous (fun M : K => ∑ d ∈ s, p.coeff d * (M.1 ^ d) i j)
    induction s using Finset.induction_on with
    | empty =>
        simpa using continuous_const (y := (0 : ℝ))
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (continuous_const.mul (hpow_entry_cont a)).add ih
  change Continuous (fun M : K =>
    (Statlib.Imported.eigenBlock (r := r) (s := s) M.1 M.2.1 hsr *
      (Statlib.Imported.eigenBlock (r := r) (s := s) M.1 M.2.1 hsr).transpose) i j)
  rw [Metric.continuous_iff]
  intro M0 ε hε
  let δp : ℝ := ε / (3 * ((n : ℝ) + 1))
  have hδpos : 0 < δp := by
    dsimp [δp]
    exact div_pos hε (by positivity)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-B) B f
    hf_cont.continuousOn δp hδpos
  have hP_approx : ∀ M : K,
      |(Statlib.Imported.eigenBlock (r := r) (s := s) M.1 M.2.1 hsr *
          (Statlib.Imported.eigenBlock (r := r) (s := s) M.1 M.2.1 hsr).transpose) i j -
        (Polynomial.aeval M.1 p) i j| ≤ ε / 3 := by
    intro M
    let b := Statlib.Imported.sortedEigenvectorBasis M.1 M.2.1
    let lamM := Statlib.Imported.sortedEigenvalues M.1 M.2.1
    let g : Fin n → ℝ := fun l => (b l).ofLp i * (b l).ofLp j
    let S : Finset (Fin n) := Finset.univ.image sel
    have hP_entry :
        (Statlib.Imported.eigenBlock (r := r) (s := s) M.1 M.2.1 hsr *
            (Statlib.Imported.eigenBlock (r := r) (s := s) M.1 M.2.1 hsr).transpose) i j =
          ∑ k : Fin r, (b (sel k)).ofLp i * (b (sel k)).ofLp j := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      simp [Statlib.Imported.eigenBlock, b, sel, Matrix.transpose_apply]
    have houtside : ∀ l ∈ (Finset.univ : Finset (Fin n)), l ∉ S →
        f (lamM l) * g l = 0 := by
      intro l _ hl
      have hnot : ∀ k : Fin r, l ≠ sel k := by
        intro k hkl
        apply hl
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hkl.symm⟩
      dsimp [g, lamM]
      rw [hf_complement M l hnot, zero_mul]
    have hsubset : (∑ l ∈ S, f (lamM l) * g l) =
        ∑ l : Fin n, f (lamM l) * g l := by
      exact Finset.sum_subset (s₁ := S) (s₂ := Finset.univ) (by simp)
        (by
          intro l hl hnot
          exact houtside l hl hnot)
    have himage : (∑ l ∈ S, f (lamM l) * g l) =
        ∑ k : Fin r, f (lamM (sel k)) * g (sel k) := by
      exact Finset.sum_image (s := Finset.univ)
        (f := fun l => f (lamM l) * g l) (g := sel)
        (fun x _ y _ h => hsel_inj h)
    have hr_eq_P :
        (∑ l : Fin n, f (lamM l) * g l) =
          (Statlib.Imported.eigenBlock (r := r) (s := s) M.1 M.2.1 hsr *
            (Statlib.Imported.eigenBlock (r := r) (s := s) M.1 M.2.1 hsr).transpose) i j := by
      rw [← hsubset, himage]
      calc
        ∑ k : Fin r, f (lamM (sel k)) * g (sel k) =
            ∑ k : Fin r, g (sel k) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [hf_selected M k]
          ring
        _ = ∑ k : Fin r, (b (sel k)).ofLp i * (b (sel k)).ofLp j := rfl
        _ = (Statlib.Imported.eigenBlock (r := r) (s := s) M.1 M.2.1 hsr *
            (Statlib.Imported.eigenBlock (r := r) (s := s) M.1 M.2.1 hsr).transpose) i j :=
          hP_entry.symm
    have hdiff :
        (Polynomial.aeval M.1 p) i j -
          (Statlib.Imported.eigenBlock (r := r) (s := s) M.1 M.2.1 hsr *
            (Statlib.Imported.eigenBlock (r := r) (s := s) M.1 M.2.1 hsr).transpose) i j =
          ∑ l : Fin n,
            (Polynomial.eval (lamM l) p - f (lamM l)) * g l := by
      rw [hpoly_entry M p i j, ← hr_eq_P]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l _
      dsimp [g, b, lamM]
      ring
    have habs :
        |(Polynomial.aeval M.1 p) i j -
          (Statlib.Imported.eigenBlock (r := r) (s := s) M.1 M.2.1 hsr *
            (Statlib.Imported.eigenBlock (r := r) (s := s) M.1 M.2.1 hsr).transpose) i j| ≤
          (n : ℝ) * δp := by
      rw [hdiff]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ l : Fin n,
            |(Polynomial.eval (lamM l) p - f (lamM l)) * g l| ≤
            ∑ _l : Fin n, δp := by
          apply Finset.sum_le_sum
          intro l _
          have hclose := hp (lamM l) (Set.mem_Icc.mpr (hBmem M l))
          have hvi := hcoord_le_one M i l
          have hvj := hcoord_le_one M j l
          have hprod_abs :
              |(Polynomial.eval (lamM l) p - f (lamM l)) * g l| =
                |Polynomial.eval (lamM l) p - f (lamM l)| *
                  |(b l).ofLp i| * |(b l).ofLp j| := by
            dsimp [g]
            rw [abs_mul, abs_mul]
            ring
          rw [hprod_abs]
          calc
            |Polynomial.eval (lamM l) p - f (lamM l)| *
                |(b l).ofLp i| * |(b l).ofLp j| ≤
                δp * 1 * 1 := by
              gcongr
            _ = δp := by ring
        _ = (n : ℝ) * δp := by
          simp [Finset.sum_const, mul_comm]
    have hcard_le : (n : ℝ) * δp ≤ ε / 3 := by
      dsimp [δp]
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hε.ne', hn1.ne', (by norm_num : (3 : ℝ) ≠ 0)]
      nlinarith
    rw [abs_sub_comm]
    exact habs.trans hcard_le
  have hq_cont : Continuous (fun M : K => (Polynomial.aeval M.1 p) i j) :=
    haeval_entry_cont p
  obtain ⟨η0, hη0pos, hη0⟩ :=
    (Metric.continuous_iff.mp hq_cont) M0 (ε / 3) (by linarith)
  refine ⟨η0, hη0pos, ?_⟩
  intro M hMdist
  let qM : ℝ := (Polynomial.aeval M.1 p) i j
  let qM0 : ℝ := (Polynomial.aeval M0.1 p) i j
  let PM : ℝ :=
    (Statlib.Imported.eigenBlock (r := r) (s := s) M.1 M.2.1 hsr *
      (Statlib.Imported.eigenBlock (r := r) (s := s) M.1 M.2.1 hsr).transpose) i j
  let PM0 : ℝ :=
    (Statlib.Imported.eigenBlock (r := r) (s := s) M0.1 M0.2.1 hsr *
      (Statlib.Imported.eigenBlock (r := r) (s := s) M0.1 M0.2.1 hsr).transpose) i j
  change dist PM PM0 < ε
  rw [Real.dist_eq]
  have hmid : |qM - qM0| < ε / 3 := by
    have h := hη0 M hMdist
    simpa [qM, qM0, Real.dist_eq] using h
  have h1 : |PM - qM| ≤ ε / 3 := by
    simpa [PM, qM] using hP_approx M
  have h2 : |PM0 - qM0| ≤ ε / 3 := by
    simpa [PM0, qM0] using hP_approx M0
  have h2' : |qM0 - PM0| ≤ ε / 3 := by
    simpa [abs_sub_comm] using h2
  have htri : |PM - PM0| ≤ |PM - qM| + |qM - qM0| + |qM0 - PM0| := by
    have hrew : PM - PM0 = (PM - qM) + (qM - qM0) + (qM0 - PM0) := by ring
    calc
      |PM - PM0| = |(PM - qM) + (qM - qM0) + (qM0 - PM0)| := by rw [hrew]
      _ ≤ |(PM - qM) + (qM - qM0)| + |qM0 - PM0| :=
        abs_add_le _ _
      _ ≤ (|PM - qM| + |qM - qM0|) + |qM0 - PM0| := by
        have h := abs_add_le (PM - qM) (qM - qM0)
        linarith
      _ = |PM - qM| + |qM - qM0| + |qM0 - PM0| := by ring
  linarith
  /- @proof-region region.target-node.session.b37b1f1e60b4e06b end -/

end Statlib.Imported

