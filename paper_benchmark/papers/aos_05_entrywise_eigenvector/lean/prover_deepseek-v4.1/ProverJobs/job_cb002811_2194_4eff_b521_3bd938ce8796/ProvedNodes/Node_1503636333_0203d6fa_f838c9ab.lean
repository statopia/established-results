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
theorem leave_one_out_boundary_gap_persistence_0203d6fa : ∀ (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (gamma : ℝ) (hgamma : 0 ≤ gamma)
    (hdStar : 0 < deltaStar (sortedEigenvalues Astar hAstar) hr hsr)
    (hnormStar : twoToInfNorm Astar ≤
      gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr)
    (hsmall : 32 * kappaOf (sortedEigenvalues Astar hAstar) hr hsr * gamma ≤ 1)
    (hop : Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) ≤
      gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr)
    (m : Fin n)
    (Am : Matrix (Fin n) (Fin n) ℝ)
    (hAm : ∀ i j : Fin n, Am i j = if i = m ∨ j = m then 0 else A i j)
    (h : Am.IsHermitian),
    (∀ (_ : 0 < s),
      sortedEigenvalues Am h ⟨s - 1, by omega⟩ >
        sortedEigenvalues Am h ⟨s, by omega⟩) ∧
    (∀ (hright : s + r < n),
      sortedEigenvalues Am h ⟨s + r - 1, by omega⟩ >
        sortedEigenvalues Am h ⟨s + r, hright⟩) := by
  /- @proof-region region.target-node.session.bb02345b4135389e begin -/
  intro n r s hr hsr A Astar hA hAstar gamma hgamma hdStar hnormStar hsmall hop m Am hAm h
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hDelta_le_absMin :
      deltaStar (sortedEigenvalues Astar hAstar) hr hsr ≤
        absEigMin (sortedEigenvalues Astar hAstar) hsr := by
    unfold deltaStar
    split_ifs with h0 hN
    · exact le_rfl
    · exact min_le_left _ _
    · exact min_le_left _ _
    · exact le_trans (min_le_left _ _) (min_le_left _ _)
  have habsMin_pos : 0 < absEigMin (sortedEigenvalues Astar hAstar) hsr := by
    linarith
  have hmin_le_max :
      absEigMin (sortedEigenvalues Astar hAstar) hsr ≤
        absEigMax (sortedEigenvalues Astar hAstar) hsr := by
    let k0 : Fin r := ⟨0, by omega⟩
    let f : Fin r → ℝ := fun k =>
      |sortedEigenvalues Astar hAstar
        ⟨s + k.1, by have hk := k.2; omega⟩|
    have h1 :
        absEigMin (sortedEigenvalues Astar hAstar) hsr ≤ f k0 :=
      ciInf_le (f := f) (Set.finite_range f).bddBelow k0
    have h2 :
        f k0 ≤ absEigMax (sortedEigenvalues Astar hAstar) hsr :=
      le_ciSup (f := f) (Set.finite_range f).bddAbove k0
    exact le_trans h1 h2
  have hkappa_ge : 1 ≤ kappaOf (sortedEigenvalues Astar hAstar) hr hsr := by
    rw [kappaOf, one_le_div hdStar]
    exact le_trans hDelta_le_absMin hmin_le_max
  have hgamma_le : gamma ≤ 1 / 32 := by
    have h32κ : (32 : ℝ) ≤ 32 * kappaOf (sortedEigenvalues Astar hAstar) hr hsr := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right h32κ hgamma
    linarith
  have hrow_l2_norm : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n),
      l2VecNorm (fun j : Fin n => M i j) =
        ‖Statlib.HighDim.Vocabulary.matrixRowVec M i‖ := by
    intro M i
    have hsq := Statlib.HighDim.Concentration.matrixRowVec_norm_sq M i
    unfold l2VecNorm
    have hl2 :
        Statlib.HighDim.Vocabulary.l2NormSq (fun j : Fin n => M i j) =
          ∑ j : Fin n, (M i j) ^ 2 := by rfl
    rw [hl2, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hrow_le_norm : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n),
      ‖Statlib.HighDim.Vocabulary.matrixRowVec M i‖ ≤ ‖M‖ := by
    intro M i
    let r : EuclideanSpace ℝ (Fin n) := Statlib.HighDim.Vocabulary.matrixRowVec M i
    let f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) M
    have hf : ‖f‖ = ‖M‖ := by
      have h := Statlib.StatFoundation.Convergence.matrix_toEuclideanCLM_norm_eq_l2_opNorm_real M
      simpa [f] using h
    have habs : |(f r).ofLp i| ≤ ‖f r‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (f r) i
    have hcoord : (f r).ofLp i = ‖r‖ ^ 2 := by
      have happ : (f r).ofLp = M.mulVec r.ofLp := by
        simpa [f] using Matrix.ofLp_toEuclideanCLM M r
      rw [congrFun happ i]
      calc
        (M.mulVec r.ofLp) i = ∑ j : Fin n, M i j * M i j := by
          change (∑ j : Fin n, M i j * r.ofLp j) =
            ∑ j : Fin n, M i j * M i j
          apply Finset.sum_congr rfl
          intro j _
          rw [show r.ofLp j = M i j from
            Statlib.HighDim.Concentration.matrixRowVec_apply M i j]
        _ = ∑ j : Fin n, (M i j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = ‖r‖ ^ 2 := (Statlib.HighDim.Concentration.matrixRowVec_norm_sq M i).symm
    rw [hcoord, abs_of_nonneg (sq_nonneg _)] at habs
    have hbound := ContinuousLinearMap.le_opNorm f r
    rw [hf] at hbound
    have hineq : ‖r‖ ^ 2 ≤ ‖M‖ * ‖r‖ := by
      linarith
    by_cases hr0 : ‖r‖ = 0
    · rw [hr0]
      exact norm_nonneg M
    · have hrpos : 0 < ‖r‖ :=
        lt_of_le_of_ne (norm_nonneg r) (Ne.symm hr0)
      have hineq' : ‖r‖ * ‖r‖ ≤ ‖M‖ * ‖r‖ := by
        nlinarith
      exact le_of_mul_le_mul_right hineq' hrpos
  have htwo_le_norm : ∀ (M : Matrix (Fin n) (Fin n) ℝ),
      twoToInfNorm M ≤ ‖M‖ := by
    intro M
    unfold twoToInfNorm
    exact ciSup_le (fun i => by
      rw [hrow_l2_norm M i]
      exact hrow_le_norm M i)
  have htwo_sub :
      twoToInfNorm A ≤ twoToInfNorm Astar + twoToInfNorm (A - Astar) := by
    unfold twoToInfNorm
    apply ciSup_le
    intro i
    rw [hrow_l2_norm A i]
    have hvec :
        Statlib.HighDim.Vocabulary.matrixRowVec A i =
          Statlib.HighDim.Vocabulary.matrixRowVec Astar i +
            Statlib.HighDim.Vocabulary.matrixRowVec (A - Astar) i := by
      ext j
      simp [Statlib.HighDim.Concentration.matrixRowVec_apply]
    rw [hvec]
    calc
      ‖Statlib.HighDim.Vocabulary.matrixRowVec Astar i +
          Statlib.HighDim.Vocabulary.matrixRowVec (A - Astar) i‖ ≤
          ‖Statlib.HighDim.Vocabulary.matrixRowVec Astar i‖ +
            ‖Statlib.HighDim.Vocabulary.matrixRowVec (A - Astar) i‖ :=
        norm_add_le _ _
      _ ≤ (⨆ k : Fin n, l2VecNorm (fun j : Fin n => Astar k j)) +
            (⨆ k : Fin n, l2VecNorm (fun j : Fin n => (A - Astar) k j)) := by
        apply add_le_add
        · rw [← hrow_l2_norm Astar i]
          exact le_ciSup
            (f := fun k : Fin n => l2VecNorm (fun j : Fin n => Astar k j))
            (Set.finite_range _).bddAbove i
        · rw [← hrow_l2_norm (A - Astar) i]
          exact le_ciSup
            (f := fun k : Fin n => l2VecNorm (fun j : Fin n => (A - Astar) k j))
            (Set.finite_range _).bddAbove i
  have htwoA : twoToInfNorm A ≤ 2 * gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr := by
    have hdiff :
        twoToInfNorm (A - Astar) ≤
          gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr := by
      have hnorm : ‖A - Astar‖ ≤
          gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr := by
        rw [← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
        exact hop
      exact le_trans (htwo_le_norm (A - Astar)) hnorm
    linarith
  have hopAmA : Statlib.HighDim.MatrixAnalysis.opNorm (A - Am) ≤
      6 * gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr := by
    let r : ℝ := twoToInfNorm A
    let D : Matrix (Fin n) (Fin n) ℝ := A - Am
    let f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) D
    have hrow_norm_le : ‖Statlib.HighDim.Vocabulary.matrixRowVec A m‖ ≤ r := by
      rw [← hrow_l2_norm A m]
      dsimp [r, twoToInfNorm]
      exact le_ciSup
        (f := fun k : Fin n => l2VecNorm (fun j : Fin n => A k j))
        (Set.finite_range _).bddAbove m
    have hr_nonneg : 0 ≤ r :=
      le_trans (norm_nonneg _) hrow_norm_le
    have hsym : ∀ j : Fin n, A j m = A m j := by
      intro j
      simpa using hA.apply m j
    have hDentry : ∀ i j : Fin n,
        D i j = if i = m ∨ j = m then A i j else 0 := by
      intro i j
      dsimp [D]
      by_cases hc : i = m ∨ j = m <;> simp [hAm, hc]
    have hpoint : ∀ x : EuclideanSpace ℝ (Fin n),
        ‖f x‖ ≤ (6 * gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr) * ‖x‖ := by
      intro x
      let xm : ℝ := x.ofLp m
      let s : ℝ := ∑ j : Fin n, A m j * x.ofLp j
      let v1 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single m s
      let v2 : EuclideanSpace ℝ (Fin n) :=
        xm • Statlib.HighDim.Vocabulary.matrixRowVec A m
      let v3 : EuclideanSpace ℝ (Fin n) :=
        EuclideanSpace.single m (A m m * xm)
      have hdecomp : f x = v1 + v2 - v3 := by
        ext j
        have hfx : (f x).ofLp = D.mulVec x.ofLp := by
          simpa [f] using Matrix.ofLp_toEuclideanCLM D x
        rw [congrFun hfx j]
        by_cases hj : j = m
        · subst j
          change (∑ k : Fin n, D m k * x.ofLp k) = _
          simp [hDentry, v1, v2, v3, xm, s,
            Statlib.HighDim.Concentration.matrixRowVec_apply,
            EuclideanSpace.ofLp_single]
          try ring
        · change (∑ k : Fin n, D j k * x.ofLp k) = _
          have hsj : A j m = A m j := hsym j
          simp [hDentry, hj, hsj, v1, v2, v3, xm, s,
            Statlib.HighDim.Concentration.matrixRowVec_apply,
            EuclideanSpace.ofLp_single]
          try ring
      have hsinner : s = inner ℝ x (Statlib.HighDim.Vocabulary.matrixRowVec A m) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [s, dotProduct,
          Statlib.HighDim.Concentration.matrixRowVec_apply]
      have hxcoord : |xm| ≤ ‖x‖ := by
        have h := PiLp.norm_apply_le x m
        simpa [xm, Real.norm_eq_abs] using h
      have hrowcoord :
          |A m m| ≤ ‖Statlib.HighDim.Vocabulary.matrixRowVec A m‖ := by
        have h := PiLp.norm_apply_le
          (Statlib.HighDim.Vocabulary.matrixRowVec A m) m
        simpa [Real.norm_eq_abs,
          Statlib.HighDim.Concentration.matrixRowVec_apply] using h
      have hv1 : ‖v1‖ ≤ r * ‖x‖ := by
        have hnorm1 : ‖v1‖ = |s| := by
          have hs := EuclideanSpace.norm_single (𝕜 := ℝ) m s
          simpa [v1, Real.norm_eq_abs] using hs
        rw [hnorm1, hsinner]
        have hcs := abs_real_inner_le_norm x
          (Statlib.HighDim.Vocabulary.matrixRowVec A m)
        have hxn : 0 ≤ ‖x‖ := norm_nonneg x
        have hmul := mul_le_mul_of_nonneg_left hrow_norm_le hxn
        nlinarith [hcs, hmul]
      have hv2 : ‖v2‖ ≤ r * ‖x‖ := by
        have hnorm2 :
            ‖v2‖ = |xm| * ‖Statlib.HighDim.Vocabulary.matrixRowVec A m‖ := by
          simp [v2, norm_smul, Real.norm_eq_abs]
        rw [hnorm2]
        have hmul := mul_le_mul hxcoord hrow_norm_le (norm_nonneg _) (norm_nonneg x)
        nlinarith [hmul]
      have hv3 : ‖v3‖ ≤ r * ‖x‖ := by
        have hnorm3 : ‖v3‖ = |A m m * xm| := by
          have hs := EuclideanSpace.norm_single (𝕜 := ℝ) m (A m m * xm)
          simpa [v3, Real.norm_eq_abs] using hs
        rw [hnorm3, abs_mul]
        have hmm := le_trans hrowcoord hrow_norm_le
        have hmul := mul_le_mul hmm hxcoord (abs_nonneg xm) hr_nonneg
        nlinarith [hmul]
      have htri : ‖f x‖ ≤ 3 * (r * ‖x‖) := by
        rw [hdecomp]
        calc
          ‖v1 + v2 - v3‖ ≤ ‖v1 + v2‖ + ‖v3‖ := norm_sub_le _ _
          _ ≤ (‖v1‖ + ‖v2‖) + ‖v3‖ := by
            exact add_le_add (norm_add_le v1 v2) (le_refl ‖v3‖)
          _ ≤ (r * ‖x‖ + r * ‖x‖) + r * ‖x‖ := by
            exact add_le_add (add_le_add hv1 hv2) hv3
          _ = 3 * (r * ‖x‖) := by ring
      have hrbound : r ≤
          2 * gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr := by
        simpa [r] using htwoA
      have hmul := mul_le_mul_of_nonneg_right hrbound (norm_nonneg x)
      linarith
    have hCnonneg :
        0 ≤ 6 * gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr := by
      have hmul := mul_nonneg hgamma (le_of_lt hdStar)
      nlinarith
    have hfop : ‖f‖ ≤
        6 * gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr :=
      ContinuousLinearMap.opNorm_le_bound f hCnonneg hpoint
    have hnormD : ‖A - Am‖ ≤
        6 * gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr := by
      have hclm := Statlib.StatFoundation.Convergence.matrix_toEuclideanCLM_norm_eq_l2_opNorm_real
        (A - Am)
      rw [← hclm]
      simpa [f, D] using hfop
    rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
    exact hnormD
  have hopAmStar : Statlib.HighDim.MatrixAnalysis.opNorm (Am - Astar) ≤
      7 * gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr := by
    have hdiff_eq : Am - Astar = (A - Astar) - (A - Am) := by abel
    rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2, hdiff_eq]
    have h1 : ‖A - Astar‖ ≤
        gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr := by
      rw [← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
      exact hop
    have h2 : ‖A - Am‖ ≤
        6 * gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr := by
      rw [← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
      exact hopAmA
    calc
      ‖(A - Astar) - (A - Am)‖ ≤ ‖A - Astar‖ + ‖A - Am‖ := norm_sub_le _ _
      _ ≤ gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr +
            6 * gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr :=
        add_le_add h1 h2
      _ = 7 * gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr := by ring
  have hsort_desc_asc :
      ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) (i : Fin n),
        sortedEigenvalues M hM i =
          Statlib.HighDim.Vocabulary.sortedEigenvalues M hM (Fin.rev i) := by
    intro M hM i
    let f : Fin n → ℝ := hM.eigenvalues
    let σd : Equiv.Perm (Fin n) := Tuple.sort (fun j => -f j)
    let σa : Equiv.Perm (Fin n) := Tuple.sort f
    have hanti : Antitone (fun j => f (σd j)) := by
      intro a b hab
      have h := Tuple.monotone_sort (fun j : Fin n => -f j) hab
      dsimp [Function.comp] at h
      dsimp [σd]
      linarith
    have hrev_le : ∀ {a b : Fin n}, a ≤ b → Fin.rev b ≤ Fin.rev a := by
      intro a b hab
      simp only [Fin.le_def, Fin.rev] at hab ⊢
      omega
    have hmono : Monotone (fun j => f (σd (Fin.rev j))) := by
      intro a b hab
      exact hanti (hrev_le hab)
    let σ : Equiv.Perm (Fin n) := Fin.revPerm.trans σd
    have hmonoσ : Monotone (f ∘ ⇑σ) := by
      simpa [σ, Fin.revPerm] using hmono
    have hcomp :=
      (Tuple.comp_sort_eq_comp_iff_monotone (f := f) (σ := σ)).mpr hmonoσ
    have hval : f (σd i) = f (σa (Fin.rev i)) := by
      simpa [σ, σa, Fin.revPerm, Fin.rev_rev] using
        congrFun hcomp (Fin.rev i)
    change f (σd i) = f (σa (Fin.rev i))
    exact hval
  have hweyl : ∀ i : Fin n,
      |sortedEigenvalues Am h i - sortedEigenvalues Astar hAstar i| ≤
        7 * gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr := by
    intro i
    let j : Fin n := Fin.rev i
    have hmat : Astar + (Am - Astar) = Am := by abel
    have hAE : (Astar + (Am - Astar)).IsHermitian := by
      rw [hmat]
      exact h
    have hw := Statlib.HighDim.SpectralPerturbation.weyl_sorted
      Astar (Am - Astar) hAstar hAE j
    have hsort_matrix :
        ∀ {M N : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (hN : N.IsHermitian),
          M = N →
            Statlib.HighDim.Vocabulary.sortedEigenvalues M hM j =
              Statlib.HighDim.Vocabulary.sortedEigenvalues N hN j := by
      intro M N hM hN hMN
      cases hMN
      exact congrArg
        (fun hp : M.IsHermitian =>
          Statlib.HighDim.Vocabulary.sortedEigenvalues M hp j)
        (Subsingleton.elim hM hN)
    have hsortV :
        Statlib.HighDim.Vocabulary.sortedEigenvalues (Astar + (Am - Astar)) hAE j =
          Statlib.HighDim.Vocabulary.sortedEigenvalues Am h j :=
      hsort_matrix hAE h hmat
    have hdescAm := hsort_desc_asc Am h i
    have hdescStar := hsort_desc_asc Astar hAstar i
    have hw' :
        |sortedEigenvalues Am h i - sortedEigenvalues Astar hAstar i| ≤
          ‖Am - Astar‖ := by
      rw [hdescAm, hdescStar]
      change |Statlib.HighDim.Vocabulary.sortedEigenvalues Am h j -
          Statlib.HighDim.Vocabulary.sortedEigenvalues Astar hAstar j| ≤
        ‖Am - Astar‖
      rw [← hsortV]
      exact hw
    have hnorm : ‖Am - Astar‖ ≤
        7 * gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr := by
      rw [← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
      exact hopAmStar
    exact le_trans hw' hnorm
  have hB :
      7 * gamma * deltaStar (sortedEigenvalues Astar hAstar) hr hsr ≤
        (7 / 32) * deltaStar (sortedEigenvalues Astar hAstar) hr hsr := by
    have hm := mul_le_mul_of_nonneg_right hgamma_le (le_of_lt hdStar)
    nlinarith
  constructor
  · intro hs_pos
    have hs0 : s ≠ 0 := by omega
    have hDelta_gap :
        deltaStar (sortedEigenvalues Astar hAstar) hr hsr ≤
          sortedEigenvalues Astar hAstar ⟨s - 1, by omega⟩ -
            sortedEigenvalues Astar hAstar ⟨s, by omega⟩ := by
      by_cases hN : s + r = n
      · have hmin := min_le_right
          (absEigMin (sortedEigenvalues Astar hAstar) hsr)
          (sortedEigenvalues Astar hAstar ⟨s - 1, by omega⟩ -
            sortedEigenvalues Astar hAstar ⟨s, by omega⟩)
        simpa [deltaStar, hs0, hN] using hmin
      · have h1 :
            min (absEigMin (sortedEigenvalues Astar hAstar) hsr)
                (sortedEigenvalues Astar hAstar ⟨s - 1, by omega⟩ -
                  sortedEigenvalues Astar hAstar ⟨s, by omega⟩) ≤
              sortedEigenvalues Astar hAstar ⟨s - 1, by omega⟩ -
                sortedEigenvalues Astar hAstar ⟨s, by omega⟩ :=
          min_le_right _ _
        have h2 :
            min (min (absEigMin (sortedEigenvalues Astar hAstar) hsr)
                (sortedEigenvalues Astar hAstar ⟨s - 1, by omega⟩ -
                  sortedEigenvalues Astar hAstar ⟨s, by omega⟩))
                (sortedEigenvalues Astar hAstar
                    ⟨s + r - 1, by omega⟩ -
                  sortedEigenvalues Astar hAstar ⟨s + r, by omega⟩) ≤
              min (absEigMin (sortedEigenvalues Astar hAstar) hsr)
                (sortedEigenvalues Astar hAstar ⟨s - 1, by omega⟩ -
                  sortedEigenvalues Astar hAstar ⟨s, by omega⟩) :=
          min_le_left _ _
        have h := le_trans h2 h1
        simpa [deltaStar, hs0, hN] using h
    have hlow := (abs_le.mp (hweyl ⟨s - 1, by omega⟩)).1
    have hhigh := (abs_le.mp (hweyl ⟨s, by omega⟩)).2
    linarith
  · intro hright
    have hN : s + r ≠ n := by omega
    have hDelta_gap :
        deltaStar (sortedEigenvalues Astar hAstar) hr hsr ≤
          sortedEigenvalues Astar hAstar ⟨s + r - 1, by omega⟩ -
            sortedEigenvalues Astar hAstar ⟨s + r, hright⟩ := by
      by_cases hs0 : s = 0
      · have hrN : r ≠ n := by omega
        have hmin := min_le_right
          (absEigMin (sortedEigenvalues Astar hAstar) hsr)
          (sortedEigenvalues Astar hAstar ⟨s + r - 1, by omega⟩ -
            sortedEigenvalues Astar hAstar ⟨s + r, hright⟩)
        simpa [deltaStar, hs0, hrN] using hmin
      · have hmin := min_le_right
          (min (absEigMin (sortedEigenvalues Astar hAstar) hsr)
            (sortedEigenvalues Astar hAstar ⟨s - 1, by omega⟩ -
              sortedEigenvalues Astar hAstar ⟨s, by omega⟩))
          (sortedEigenvalues Astar hAstar ⟨s + r - 1, by omega⟩ -
            sortedEigenvalues Astar hAstar ⟨s + r, hright⟩)
        simpa [deltaStar, hs0, hN] using hmin
    have hlow := (abs_le.mp (hweyl ⟨s + r - 1, by omega⟩)).1
    have hhigh := (abs_le.mp (hweyl ⟨s + r, hright⟩)).2
    linarith
  /- @proof-region region.target-node.session.bb02345b4135389e end -/

end Statlib.Imported

