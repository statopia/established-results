import Lean
import ProverJobs.job_paper_01725069aa64418d833e0b5ace065c5c.Vocabulary
import ProverJobs.job_paper_01725069aa64418d833e0b5ace065c5c.Base
import ProverJobs.job_paper_01725069aa64418d833e0b5ace065c5c.ExternalNodes.Node_36eb2b2eca0e4261bcdb
import ProverJobs.job_paper_01725069aa64418d833e0b5ace065c5c.ExternalNodes.Node_52606ee3d56e97e42e90

namespace PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem leave_one_out_projection_reduction_9c8d9bad : ∀ (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (Astar : Matrix (Fin n) (Fin n) ℝ) (hAstar : Astar.IsHermitian)
    (gamma : ℝ),
    let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
    let lam : Fin n → ℝ := sortedEigenvalues A hA
    let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
    let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock A hA hsr
    let dStar : ℝ := deltaStar lamStar hr hsr
    let d : ℝ := deltaStar lam hr hsr
    let kappa : ℝ := kappaOf lamStar hr hsr
    let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
    let Lam : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal (fun k : Fin r => lam ⟨s + k.1, by have hk := k.2; omega⟩)
    let Um : Fin n → Matrix (Fin n) (Fin r) ℝ :=
      fun m => eigenBlock (leaveOneOut A m) (leaveOneOut_isHermitian A hA m) hsr
    (0 < dStar) →
    (twoToInfNorm Astar ≤ gamma * dStar) →
    (32 * kappa * gamma ≤ 1) →
    (Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) ≤ gamma * dStar) →
    (gamma ≤ 1 / 32) ∧
    (0 < d ∧ (1 - 2 * gamma) * dStar ≤ d) ∧
    (∃ Hinv : Matrix (Fin r) (Fin r) ℝ,
      H * Hinv = 1 ∧ Hinv * H = 1 ∧
        Statlib.HighDim.MatrixAnalysis.opNorm Hinv ≤ 1 / (1 - 2 * gamma)) ∧
    (Statlib.HighDim.MatrixAnalysis.opNorm (Lam * H - H * Lam) ≤ 2 * gamma * dStar ∧
      twoToInfNorm A ≤ 2 * gamma * dStar) ∧
    (dStar ≤ absEigMax lamStar hsr) ∧
    (∀ m : Fin n,
      Statlib.HighDim.MatrixAnalysis.opNorm
          (U * U.transpose - Um m * (Um m).transpose) ≤
        ((23 : ℝ) / 10) *
          Statlib.HighDim.MatrixAnalysis.opNorm ((A - leaveOneOut A m) * U * H) / dStar) := by
  /- @proof-region region.target-node.session.c6598ea977d49e86 begin -/
  intro n r s hr hsr A hA Astar hAstar gamma
  dsimp only
  intro hdStar hrow hcond hE
  let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
  let lam : Fin n → ℝ := sortedEigenvalues A hA
  let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
  let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock A hA hsr
  let dStar : ℝ := deltaStar lamStar hr hsr
  let d : ℝ := deltaStar lam hr hsr
  let kappa : ℝ := kappaOf lamStar hr hsr
  let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
  let Lam : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.diagonal (fun k : Fin r => lam ⟨s + k.1, by have hk := k.2; omega⟩)
  let Um : Fin n → Matrix (Fin n) (Fin r) ℝ :=
    fun m => eigenBlock (leaveOneOut A m) (leaveOneOut_isHermitian A hA m) hsr
  change 0 < dStar at hdStar
  change twoToInfNorm Astar ≤ gamma * dStar at hrow
  change 32 * kappa * gamma ≤ 1 at hcond
  change Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) ≤ gamma * dStar at hE
  have hgamma0 : 0 ≤ gamma := by
    have h0 : 0 ≤ Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) :=
      Statlib.HighDim.MatrixAnalysis.opNorm_nonneg _
    have h1 : 0 ≤ gamma * dStar := le_trans h0 hE
    nlinarith
  have hmin_le_max : absEigMin lamStar hsr ≤ absEigMax lamStar hsr := by
    let k0 : Fin r := ⟨0, by omega⟩
    let f : Fin r → ℝ := fun k => |lamStar ⟨s + k.1, by have hk := k.2; omega⟩|
    change sInf (Set.range f) ≤ sSup (Set.range f)
    have hB : BddBelow (Set.range f) := (Set.finite_range f).bddBelow
    have hA : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
    exact le_trans (csInf_le hB (Set.mem_range_self k0))
      (le_csSup hA (Set.mem_range_self k0))
  have hdelta_le_min : dStar ≤ absEigMin lamStar hsr := by
    unfold dStar deltaStar
    split_ifs <;> simp [min_le_left, min_le_right]
  have hmax : dStar ≤ absEigMax lamStar hsr := le_trans hdelta_le_min hmin_le_max
  have hkappa1 : 1 ≤ kappaOf lamStar hr hsr := by
    unfold kappaOf
    rw [le_div_iff₀ hdStar]
    simpa using hmax
  have hgamma_le : gamma ≤ 1 / 32 := by
    let kap : ℝ := kappaOf lamStar hr hsr
    have hkap1 : 1 ≤ kap := hkappa1
    have hkg : gamma ≤ kap * gamma := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hkap1) hgamma0]
    have h32 : 32 * gamma ≤ 32 * (kap * gamma) :=
      mul_le_mul_of_nonneg_left hkg (by norm_num)
    have hring : 32 * (kap * gamma) = 32 * kap * gamma := by ring
    have hbound : 32 * gamma ≤ 1 := by linarith
    nlinarith
  let barGamma : ℝ :=
    Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) / dStar
  have hbar0 : 0 ≤ barGamma := by
    unfold barGamma
    exact div_nonneg (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg _) (le_of_lt hdStar)
  have hbar_le_gamma : barGamma ≤ gamma := by
    unfold barGamma
    rwa [div_le_iff₀ hdStar]
  have hbar_lt_half : barGamma < 1 / 2 := by linarith
  have hbar_lt_one : barGamma < 1 := by linarith
  have hspec :=
    PaperProofTasks.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Statlib.Imported.paper_99fddf7cdaad4b2ba4272d2cb97513ec
      n r s hr hsr A Astar hA hAstar hdStar
  dsimp only at hspec
  have hl2_eq : ∀ {d : ℕ} (v : Fin d → ℝ),
      l2VecNorm v = ‖Statlib.HighDim.Vocabulary.toEuclidean v‖ := by
    intro d v
    unfold l2VecNorm
    have h0 : Statlib.HighDim.Vocabulary.toEuclidean (fun _ : Fin d => (0 : ℝ)) = 0 := by
      ext i
      simp [Statlib.HighDim.Vocabulary.toEuclidean]
    have h := Statlib.HighDim.Geometry.l2NormSq_sub_toEuclidean_eq_norm_sq v
      (fun _ : Fin d => (0 : ℝ))
    have hs : Statlib.HighDim.Vocabulary.l2NormSq v =
        ‖Statlib.HighDim.Vocabulary.toEuclidean v‖ ^ 2 := by
      simpa [h0] using h
    rw [hs, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hUstarOrth : Ustar.transpose * Ustar = 1 := by
    let idx : Fin r → Fin n := fun k => ⟨s + k.1, by have hk := k.2; omega⟩
    let vb := sortedEigenvectorBasis Astar hAstar
    have horth := orthonormal_iff_ite.mp vb.orthonormal
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    have hinner := horth (idx k) (idx l)
    have hsum : (∑ i : Fin n, Ustar i k * Ustar i l) =
        inner ℝ (vb (idx k)) (vb (idx l)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [TrivialStar.star_trivial]
      apply Finset.sum_congr rfl
      intro i _
      simp [Ustar, eigenBlock, vb, idx]
      ring
    rw [hsum, hinner]
    by_cases hkl : k = l
    · subst l
      simp [idx]
    · have hidx : idx k ≠ idx l := by
        intro hEq
        apply hkl
        apply Fin.ext
        have hv := congrArg Fin.val hEq
        simp [idx] at hv
        omega
      simp [hkl, hidx]
  have hproj_le :
      Statlib.HighDim.MatrixAnalysis.opNorm
          (U * U.transpose - Ustar * Ustar.transpose) ≤
        barGamma / (1 - barGamma) := by
    have h1 := (hspec.2.1 hbar_lt_one).2.1
    have h2 := (hspec.2.1 hbar_lt_one).2.2.1
    exact le_trans h1 h2
  have hratio_lt_one : barGamma / (1 - barGamma) < 1 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hproj_lt_one :
      Statlib.HighDim.MatrixAnalysis.opNorm
        (U * U.transpose - Ustar * Ustar.transpose) < 1 :=
    lt_of_le_of_lt hproj_le hratio_lt_one
  have hmulVec_inj : ∀ v : Fin r → ℝ, H.mulVec v = 0 → v = 0 := by
    intro v hv
    let y : Fin n → ℝ := Ustar.mulVec v
    have hTy : Ustar.transpose.mulVec y = v := by
      dsimp [y]
      rw [Matrix.mulVec_mulVec, hUstarOrth]
      simp
    have hUty : U.transpose.mulVec y = 0 := by
      have hv' : (U.transpose * Ustar).mulVec v = 0 := hv
      rw [← Matrix.mulVec_mulVec] at hv'
      exact hv'
    have hPy : (U * U.transpose - Ustar * Ustar.transpose).mulVec y = -y := by
      have h1 : (U * U.transpose).mulVec y = 0 := by
        rw [← Matrix.mulVec_mulVec, hUty]
        simp
      have h2 : (Ustar * Ustar.transpose).mulVec y = y := by
        rw [← Matrix.mulVec_mulVec, hTy]
      rw [Matrix.sub_mulVec, h1, h2]
      simp
    have htoEuc_neg : Statlib.HighDim.Vocabulary.toEuclidean (-y) =
        -Statlib.HighDim.Vocabulary.toEuclidean y := by
      ext i
      simp [Statlib.HighDim.Vocabulary.toEuclidean]
    have hnorm_le : ‖Statlib.HighDim.Vocabulary.toEuclidean y‖ ≤
        Statlib.HighDim.MatrixAnalysis.opNorm
            (U * U.transpose - Ustar * Ustar.transpose) *
          ‖Statlib.HighDim.Vocabulary.toEuclidean y‖ := by
      have h := Statlib.HighDim.MatrixAnalysis.opNorm_vec_le
        (U * U.transpose - Ustar * Ustar.transpose)
        (Statlib.HighDim.Vocabulary.toEuclidean y)
      have hlin : (Matrix.toEuclideanLin
            (U * U.transpose - Ustar * Ustar.transpose))
            (Statlib.HighDim.Vocabulary.toEuclidean y) =
          Statlib.HighDim.Vocabulary.toEuclidean
            ((U * U.transpose - Ustar * Ustar.transpose).mulVec y) := by
        rw [Matrix.toEuclideanLin_apply]
        ext i
        simp [Matrix.mulVec, Statlib.HighDim.Vocabulary.toEuclidean]
      rw [hlin, hPy, htoEuc_neg] at h
      simpa using h
    have hy0 : y = 0 := by
      by_contra hyne
      have hto_ne : Statlib.HighDim.Vocabulary.toEuclidean y ≠ 0 := by
        intro hz
        apply hyne
        funext i
        have hcoord := congrArg
          (fun z : EuclideanSpace ℝ (Fin n) => z.ofLp i) hz
        simpa [Statlib.HighDim.Vocabulary.toEuclidean] using hcoord
      have hpos : 0 < ‖Statlib.HighDim.Vocabulary.toEuclidean y‖ :=
        norm_pos_iff.mpr hto_ne
      have hge : 1 ≤ Statlib.HighDim.MatrixAnalysis.opNorm
          (U * U.transpose - Ustar * Ustar.transpose) := by
        nlinarith
      linarith
    rw [← hTy, hy0]
    simp
  have hdet : H.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hvne (hmulVec_inj v hv0)
  have hunit : IsUnit H.det := isUnit_iff_ne_zero.mpr hdet
  have hHmul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hunit
  have hHmul' : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hunit
  have hHinv_norm :
      Statlib.HighDim.MatrixAnalysis.opNorm H⁻¹ ≤ 1 / (1 - 2 * gamma) := by
    have hraw := (hspec.2.2 hbar_lt_half).1
    have hratio : (1 - barGamma) ^ 2 / (1 - 2 * barGamma) ≤
        1 / (1 - 2 * gamma) := by
      have hnum_le : (1 - barGamma) ^ 2 ≤ 1 := by
        nlinarith [hbar0, hbar_lt_half]
      have hd_b : 0 < 1 - 2 * barGamma := by linarith
      have hd_g : 0 < 1 - 2 * gamma := by linarith
      calc
        (1 - barGamma) ^ 2 / (1 - 2 * barGamma) ≤
            1 / (1 - 2 * barGamma) := by
          gcongr
        _ ≤ 1 / (1 - 2 * gamma) := by
          gcongr
    exact le_trans hraw hratio
  have hdelta_lower : (1 - 2 * gamma) * dStar ≤ d := by
    let t : ℝ := Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar)
    have ht0 : 0 ≤ t := Statlib.HighDim.MatrixAnalysis.opNorm_nonneg _
    have ht_le : t ≤ gamma * dStar := hE
    haveI : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
    have hweyl : ∀ i : Fin n, |lam i - lamStar i| ≤ t := by
      intro i
      exact ExternalRevision_80e64ad74f1c77e2536f659915cac3ea6ecb527306adc3026c0331ea61603608.citation
        n (by omega) A hA Astar hAstar i
    let isel : Fin r → Fin n := fun k => ⟨s + k.1, by have hk := k.2; omega⟩
    have hAbsTerm : ∀ k : Fin r, dStar - t ≤ |lam (isel k)| := by
      intro k
      have hw := hweyl (isel k)
      have hstar_min : dStar ≤ |lamStar (isel k)| := by
        have hmem : |lamStar (isel k)| ∈
            Set.range (fun j : Fin r => |lamStar (isel j)|) := Set.mem_range_self k
        have hB : BddBelow (Set.range (fun j : Fin r => |lamStar (isel j)|)) :=
          (Set.finite_range _).bddBelow
        exact le_trans hdelta_le_min (by
          change sInf (Set.range (fun j : Fin r => |lamStar (isel j)|)) ≤ _
          exact csInf_le hB hmem)
      have htri : |lamStar (isel k)| ≤ |lam (isel k)| + |lamStar (isel k) - lam (isel k)| := by
        calc
          |lamStar (isel k)| = |(lamStar (isel k) - lam (isel k)) + lam (isel k)| := by
            rw [sub_add_cancel]
          _ ≤ |lamStar (isel k) - lam (isel k)| + |lam (isel k)| :=
            abs_add_le _ _
          _ = |lam (isel k)| + |lamStar (isel k) - lam (isel k)| := by rw [add_comm]
      have hdiff : |lamStar (isel k) - lam (isel k)| ≤ t := by
        rwa [abs_sub_comm]
      linarith
    have hAbsMin : dStar - t ≤ absEigMin lam hsr := by
      change dStar - t ≤ sInf (Set.range (fun j : Fin r => |lam (isel j)|))
      apply le_csInf
      · exact Set.range_nonempty _
      · rintro y ⟨k, rfl⟩
        exact hAbsTerm k
    have hGapLeft : (hs0' : s ≠ 0) →
        (lamStar ⟨s - 1, by omega⟩ - lamStar ⟨s, by omega⟩) - 2 * t ≤
          lam ⟨s - 1, by omega⟩ - lam ⟨s, by omega⟩ := by
      intro hs0'
      have hp := hweyl ⟨s - 1, by omega⟩
      have hq := hweyl ⟨s, by omega⟩
      have hp1 : lamStar ⟨s - 1, by omega⟩ - t ≤ lam ⟨s - 1, by omega⟩ := by
        have := (abs_le.mp hp).1
        linarith
      have hq1 : lam ⟨s, by omega⟩ ≤ lamStar ⟨s, by omega⟩ + t := by
        have := (abs_le.mp hq).2
        linarith
      linarith
    have hGapRight : (hsrN' : s + r ≠ n) →
        (lamStar ⟨s + r - 1, by omega⟩ - lamStar ⟨s + r, by omega⟩) - 2 * t ≤
          lam ⟨s + r - 1, by omega⟩ - lam ⟨s + r, by omega⟩ := by
      intro hsrN'
      have hp := hweyl ⟨s + r - 1, by omega⟩
      have hq := hweyl ⟨s + r, by omega⟩
      have hp1 : lamStar ⟨s + r - 1, by omega⟩ - t ≤ lam ⟨s + r - 1, by omega⟩ := by
        have := (abs_le.mp hp).1
        linarith
      have hq1 : lam ⟨s + r, by omega⟩ ≤ lamStar ⟨s + r, by omega⟩ + t := by
        have := (abs_le.mp hq).2
        linarith
      linarith
    have hdelta_ge_2t : dStar - 2 * t ≤ d := by
      by_cases hs0 : s = 0
      · by_cases hsrN : s + r = n
        · have hdStarEq : dStar = absEigMin lamStar hsr := by
            dsimp [dStar]
            unfold deltaStar
            rw [dif_pos hs0, dif_pos hsrN]
          have hdEq : d = absEigMin lam hsr := by
            dsimp [d]
            unfold deltaStar
            rw [dif_pos hs0, dif_pos hsrN]
          rw [hdEq]
          have hAbs2 : dStar - 2 * t ≤ absEigMin lam hsr := by linarith
          exact hAbs2
        · have hdStarEq : dStar =
              min (absEigMin lamStar hsr)
                (lamStar ⟨s + r - 1, by omega⟩ - lamStar ⟨s + r, by omega⟩) := by
            dsimp [dStar]
            unfold deltaStar
            rw [dif_pos hs0, dif_neg hsrN]
          have hdEq : d =
              min (absEigMin lam hsr)
                (lam ⟨s + r - 1, by omega⟩ - lam ⟨s + r, by omega⟩) := by
            dsimp [d]
            unfold deltaStar
            rw [dif_pos hs0, dif_neg hsrN]
          rw [hdEq]
          apply le_min
          · have : dStar ≤ absEigMin lamStar hsr := by
              rw [hdStarEq]; exact min_le_left _ _
            linarith
          · have hgstar : dStar ≤
                lamStar ⟨s + r - 1, by omega⟩ - lamStar ⟨s + r, by omega⟩ := by
              rw [hdStarEq]; exact min_le_right _ _
            have hgA := hGapRight hsrN
            linarith
      · by_cases hsrN : s + r = n
        · have hdStarEq : dStar = min (absEigMin lamStar hsr)
              (lamStar ⟨s - 1, by omega⟩ - lamStar ⟨s, by omega⟩) := by
            dsimp [dStar]
            unfold deltaStar
            rw [dif_neg hs0, dif_pos hsrN]
          have hdEq : d = min (absEigMin lam hsr)
              (lam ⟨s - 1, by omega⟩ - lam ⟨s, by omega⟩) := by
            dsimp [d]
            unfold deltaStar
            rw [dif_neg hs0, dif_pos hsrN]
          rw [hdEq]
          apply le_min
          · have : dStar ≤ absEigMin lamStar hsr := by
              rw [hdStarEq]; exact min_le_left _ _
            linarith
          · have hgstar : dStar ≤
                lamStar ⟨s - 1, by omega⟩ - lamStar ⟨s, by omega⟩ := by
              rw [hdStarEq]; exact min_le_right _ _
            have hgA := hGapLeft hs0
            linarith
        · have hdStarEq : dStar =
              min (min (absEigMin lamStar hsr)
                    (lamStar ⟨s - 1, by omega⟩ - lamStar ⟨s, by omega⟩))
                (lamStar ⟨s + r - 1, by omega⟩ - lamStar ⟨s + r, by omega⟩) := by
            dsimp [dStar]
            unfold deltaStar
            rw [dif_neg hs0, dif_neg hsrN]
          have hdEq : d =
              min (min (absEigMin lam hsr)
                    (lam ⟨s - 1, by omega⟩ - lam ⟨s, by omega⟩))
                (lam ⟨s + r - 1, by omega⟩ - lam ⟨s + r, by omega⟩) := by
            dsimp [d]
            unfold deltaStar
            rw [dif_neg hs0, dif_neg hsrN]
          rw [hdEq]
          apply le_min
          · apply le_min
            · have : dStar ≤ absEigMin lamStar hsr := by
                rw [hdStarEq]; exact le_trans (min_le_left _ _) (min_le_left _ _)
              linarith
            · have hgstar : dStar ≤
                  lamStar ⟨s - 1, by omega⟩ - lamStar ⟨s, by omega⟩ := by
                rw [hdStarEq]
                exact le_trans (min_le_left _ _) (min_le_right _ _)
              have hgA := hGapLeft hs0
              linarith
          · have hgstar : dStar ≤
                lamStar ⟨s + r - 1, by omega⟩ - lamStar ⟨s + r, by omega⟩ := by
              rw [hdStarEq]; exact min_le_right _ _
            have hgA := hGapRight hsrN
            linarith
    nlinarith
  have hdpos : 0 < d := by
    have hcoef : 0 < 1 - 2 * gamma := by linarith
    have hmul : 0 < (1 - 2 * gamma) * dStar := mul_pos hcoef hdStar
    linarith
  have htwoA : twoToInfNorm A ≤ 2 * gamma * dStar := by
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hrow_le : ∀ {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) (i : Fin m),
        l2VecNorm (fun j : Fin d => M i j) ≤
          Statlib.HighDim.MatrixAnalysis.opNorm M := by
      intro m d M i
      have hval : (Matrix.toEuclideanLin M.transpose) (EuclideanSpace.single i 1) =
          Statlib.HighDim.Vocabulary.toEuclidean (fun j : Fin d => M i j) := by
        rw [Matrix.toEuclideanLin_apply]
        ext j
        simp [Matrix.mulVec, dotProduct, Statlib.HighDim.Vocabulary.toEuclidean]
      calc
        l2VecNorm (fun j : Fin d => M i j) =
            ‖Statlib.HighDim.Vocabulary.toEuclidean (fun j : Fin d => M i j)‖ :=
          hl2_eq _
        _ = ‖(Matrix.toEuclideanLin M.transpose) (EuclideanSpace.single i 1)‖ := by
          rw [hval]
        _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm M.transpose *
              ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin m))‖ :=
          Statlib.HighDim.MatrixAnalysis.opNorm_vec_le _ _
        _ = Statlib.HighDim.MatrixAnalysis.opNorm M := by
          rw [Statlib.HighDim.MatrixAnalysis.opNorm_transpose]
          have hsingle : ‖(EuclideanSpace.single i (1 : ℝ) :
              EuclideanSpace ℝ (Fin m))‖ = 1 := by simp
          rw [hsingle, mul_one]
    have htoEuc_add : ∀ (x y : Fin n → ℝ),
        Statlib.HighDim.Vocabulary.toEuclidean (fun j : Fin n => x j + y j) =
          Statlib.HighDim.Vocabulary.toEuclidean x +
            Statlib.HighDim.Vocabulary.toEuclidean y := by
      intro x y
      ext j
      simp [Statlib.HighDim.Vocabulary.toEuclidean]
    have hstar_row_le : ∀ i : Fin n,
        l2VecNorm (fun j : Fin n => Astar i j) ≤ twoToInfNorm Astar := by
      intro i
      unfold twoToInfNorm
      change l2VecNorm (fun j : Fin n => Astar i j) ≤
        sSup (Set.range (fun r : Fin n => l2VecNorm (fun j : Fin n => Astar r j)))
      exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)
    have hrow_bound : ∀ i : Fin n,
        l2VecNorm (fun j : Fin n => A i j) ≤
          Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) + twoToInfNorm Astar := by
      intro i
      have hrowsum : (fun j : Fin n => A i j) =
          fun j : Fin n => (A - Astar) i j + Astar i j := by
        ext j
        simp
      calc
        l2VecNorm (fun j : Fin n => A i j) =
            ‖Statlib.HighDim.Vocabulary.toEuclidean (fun j : Fin n => A i j)‖ :=
          hl2_eq _
        _ = ‖Statlib.HighDim.Vocabulary.toEuclidean
                (fun j : Fin n => (A - Astar) i j + Astar i j)‖ := by rw [hrowsum]
        _ = ‖Statlib.HighDim.Vocabulary.toEuclidean (fun j : Fin n => (A - Astar) i j) +
              Statlib.HighDim.Vocabulary.toEuclidean (fun j : Fin n => Astar i j)‖ := by
          rw [htoEuc_add]
        _ ≤ ‖Statlib.HighDim.Vocabulary.toEuclidean
                (fun j : Fin n => (A - Astar) i j)‖ +
              ‖Statlib.HighDim.Vocabulary.toEuclidean (fun j : Fin n => Astar i j)‖ :=
          norm_add_le _ _
        _ = l2VecNorm (fun j : Fin n => (A - Astar) i j) +
              l2VecNorm (fun j : Fin n => Astar i j) := by
          rw [hl2_eq, hl2_eq]
        _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) + twoToInfNorm Astar :=
          add_le_add (hrow_le (A - Astar) i) (hstar_row_le i)
    have hsup : twoToInfNorm A ≤
        Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) + twoToInfNorm Astar := by
      unfold twoToInfNorm
      change sSup (Set.range (fun i : Fin n => l2VecNorm (fun j : Fin n => A i j))) ≤ _
      apply csSup_le
      · exact Set.range_nonempty _
      · rintro y ⟨i, rfl⟩
        exact hrow_bound i
    calc
      twoToInfNorm A ≤ Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) + twoToInfNorm Astar :=
        hsup
      _ ≤ gamma * dStar + gamma * dStar := add_le_add hE hrow
      _ = 2 * gamma * dStar := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hgamma_le
  · exact ⟨hdpos, hdelta_lower⟩
  · exact ⟨H⁻¹, hHmul, hHmul', hHinv_norm⟩
  · refine ⟨?_, ?_⟩
    · have hcomm := (hspec.2.1 hbar_lt_one).2.2.2
      calc
        Statlib.HighDim.MatrixAnalysis.opNorm (Lam * H - H * Lam)
            ≤ 2 * Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) := hcomm
        _ ≤ 2 * (gamma * dStar) := by nlinarith [hE]
        _ = 2 * gamma * dStar := by ring
    · exact htwoA
  · exact hmax
  · intro m
    let M : Matrix (Fin n) (Fin n) ℝ := A - leaveOneOut A m
    let rvec : Fin n → ℝ := fun j => A m j
    let rnorm : ℝ := l2VecNorm rvec
    have hrnorm0 : 0 ≤ rnorm := by
      dsimp [rnorm]
      rw [hl2_eq]
      exact norm_nonneg _
    have hcoord : ∀ (y : EuclideanSpace ℝ (Fin n)) (i : Fin n),
        |y.ofLp i| ≤ ‖y‖ := by
      intro y i
      have hi := abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) y
      rw [EuclideanSpace.inner_single_left, EuclideanSpace.norm_single] at hi
      simpa using hi
    have hrow_le_sup : rnorm ≤ twoToInfNorm A := by
      dsimp [rnorm, rvec]
      unfold twoToInfNorm
      change l2VecNorm (fun j : Fin n => A m j) ≤
        sSup (Set.range (fun r : Fin n => l2VecNorm (fun j : Fin n => A r j)))
      exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self m)
    have hMnorm_aux : ∀ xE : EuclideanSpace ℝ (Fin n),
        ‖(Matrix.toEuclideanLin M) xE‖ ≤ (3 * rnorm) * ‖xE‖ := by
      intro xE
      let rowE : EuclideanSpace ℝ (Fin n) :=
        Statlib.HighDim.Vocabulary.toEuclidean rvec
      let q : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single m (1 : ℝ)
      let rowdot : ℝ := ∑ j : Fin n, rvec j * xE.ofLp j
      let xm : ℝ := xE.ofLp m
      have hrow : (M.mulVec xE.ofLp) m = rowdot := by
        simp only [Matrix.mulVec, dotProduct]
        apply Finset.sum_congr rfl
        intro j _
        simp [M, leaveOneOut, rvec, rowdot]
      have hM_decomp : (Matrix.toEuclideanLin M) xE =
          rowdot • q + xm • rowE - (A m m * xm) • q := by
        rw [Matrix.toEuclideanLin_apply]
        ext i
        by_cases him : i = m
        · subst i
          simp [hrow, q, rowE, xm, rvec, rowdot,
            Statlib.HighDim.Vocabulary.toEuclidean]
          ring
        · have hsymm : A i m = A m i := by
            have h' : A m i = A i m := by
              simpa using hA.apply i m
            exact h'.symm
          have hcol : (M.mulVec xE.ofLp) i = A i m * xm := by
            simp only [Matrix.mulVec, dotProduct]
            rw [Finset.sum_eq_single m]
            · simp [M, leaveOneOut, him, xm]
            · intro j _ hjm
              simp [M, leaveOneOut, him, hjm]
            · intro hnot
              simp at hnot
          simp [hcol, q, rowE, xm, him, rvec,
            Statlib.HighDim.Vocabulary.toEuclidean]
          rw [hsymm]
          ring
      have hqnorm : ‖q‖ = 1 := by
        simp [q, EuclideanSpace.norm_single]
      have hrowE_norm : ‖rowE‖ = rnorm := by
        simpa [rowE, rnorm] using (hl2_eq rvec).symm
      have hrowdot_le : |rowdot| ≤ ‖rowE‖ * ‖xE‖ := by
        have hinner_eq : |rowdot| = |inner ℝ rowE xE| := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [TrivialStar.star_trivial, dotProduct]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          simp [rowdot, rowE, rvec, Statlib.HighDim.Vocabulary.toEuclidean]
          ring
        rw [hinner_eq]
        exact abs_real_inner_le_norm rowE xE
      have hxm_le : |xm| ≤ ‖xE‖ := by
        simpa [xm] using hcoord xE m
      have hdiag_le : |A m m| ≤ ‖rowE‖ := by
        have hc := hcoord rowE m
        simpa [rowE, rvec, Statlib.HighDim.Vocabulary.toEuclidean] using hc
      have hprod_le : |A m m * xm| ≤ ‖rowE‖ * ‖xE‖ := by
        rw [abs_mul]
        exact mul_le_mul hdiag_le hxm_le (abs_nonneg _) (norm_nonneg _)
      calc
        ‖(Matrix.toEuclideanLin M) xE‖ =
            ‖rowdot • q + xm • rowE - (A m m * xm) • q‖ := by rw [hM_decomp]
        _ ≤ ‖rowdot • q + xm • rowE‖ + ‖(A m m * xm) • q‖ := norm_sub_le _ _
        _ ≤ (‖rowdot • q‖ + ‖xm • rowE‖) + ‖(A m m * xm) • q‖ := by
          have h := norm_add_le (rowdot • q) (xm • rowE)
          linarith
        _ = |rowdot| + |xm| * ‖rowE‖ + |A m m * xm| := by
          simp [norm_smul, Real.norm_eq_abs, hqnorm]
        _ ≤ (3 * rnorm) * ‖xE‖ := by
          have h2 : |xm| * ‖rowE‖ ≤ ‖xE‖ * ‖rowE‖ :=
            mul_le_mul_of_nonneg_right hxm_le (norm_nonneg _)
          rw [hrowE_norm] at hrowdot_le hdiag_le h2 hprod_le
          rw [hrowE_norm]
          have h2' : |xm| * rnorm ≤ rnorm * ‖xE‖ := by
            rwa [mul_comm ‖xE‖ rnorm] at h2
          have hsum_le : |rowdot| + |xm| * rnorm + |A m m * xm| ≤
              rnorm * ‖xE‖ + rnorm * ‖xE‖ + rnorm * ‖xE‖ := by
            linarith
          calc
            |rowdot| + |xm| * rnorm + |A m m * xm|
                ≤ rnorm * ‖xE‖ + rnorm * ‖xE‖ + rnorm * ‖xE‖ := hsum_le
            _ = (3 * rnorm) * ‖xE‖ := by ring
    have hMnorm_3r : Statlib.HighDim.MatrixAnalysis.opNorm M ≤ 3 * rnorm := by
      rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2, Matrix.l2_opNorm_def]
      change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ ≤ 3 * rnorm
      rw [ContinuousLinearMap.opNorm_le_iff (by nlinarith)]
      intro xE
      exact hMnorm_aux xE
    have hM_le_6 : Statlib.HighDim.MatrixAnalysis.opNorm M ≤ 6 * gamma * dStar := by
      nlinarith [hMnorm_3r, hrow_le_sup, htwoA]
    let δ : ℝ :=
      Statlib.HighDim.MatrixAnalysis.opNorm ((leaveOneOut A m) - A) / d
    have hnorm_sub_eq :
        Statlib.HighDim.MatrixAnalysis.opNorm ((leaveOneOut A m) - A) =
          Statlib.HighDim.MatrixAnalysis.opNorm M := by
      rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2,
        Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
      exact norm_sub_rev (leaveOneOut A m) A
    have hdelta_le_half : δ ≤ 1 / 2 := by
      dsimp [δ]
      rw [div_le_iff₀ hdpos, hnorm_sub_eq]
      have hcoef : 6 * gamma ≤ (1 - 2 * gamma) / 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef (le_of_lt hdStar)
      nlinarith [hM_le_6, hdelta_lower]
    have hdelta_lt_one : δ < 1 := by linarith
    have hspec_m :=
      PaperProofTasks.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Statlib.Imported.paper_99fddf7cdaad4b2ba4272d2cb97513ec
        n r s hr hsr (leaveOneOut A m) A (leaveOneOut_isHermitian A hA m) hA hdpos
    dsimp only at hspec_m
    have hproj_raw := (hspec_m.2.1 hdelta_lt_one).2.1
    have hproj_swap :
        Statlib.HighDim.MatrixAnalysis.opNorm
            (U * U.transpose - Um m * (Um m).transpose) =
          Statlib.HighDim.MatrixAnalysis.opNorm
            (Um m * (Um m).transpose - U * U.transpose) := by
      rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2,
        Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
      exact norm_sub_rev _ _
    have hmat_neg : ((leaveOneOut A m) - A) * U = -(M * U) := by
      dsimp [M]
      rw [Matrix.sub_mul, Matrix.sub_mul]
      abel
    have hop_neg : ∀ {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℝ),
        Statlib.HighDim.MatrixAnalysis.opNorm (-X) =
          Statlib.HighDim.MatrixAnalysis.opNorm X := by
      intro p q X
      rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2,
        Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2,
        Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
      have hmap :
          (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (-X) =
            -((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) X) := by
        simp
      rw [hmap]
      exact norm_neg _
    have hEU_eq :
        Statlib.HighDim.MatrixAnalysis.opNorm (((leaveOneOut A m) - A) * U) =
          Statlib.HighDim.MatrixAnalysis.opNorm (M * U) := by
      rw [hmat_neg, hop_neg]
    have hproj_to_mu :
        Statlib.HighDim.MatrixAnalysis.opNorm
            (Um m * (Um m).transpose - U * U.transpose) ≤
          2 * Statlib.HighDim.MatrixAnalysis.opNorm (M * U) / d := by
      refine le_trans hproj_raw ?_
      change Statlib.HighDim.MatrixAnalysis.opNorm (((leaveOneOut A m) - A) * U) /
          ((1 - δ) * d) ≤
        2 * Statlib.HighDim.MatrixAnalysis.opNorm (M * U) / d
      rw [hEU_eq]
      have hden : 0 < (1 - δ) * d := mul_pos (by linarith) hdpos
      rw [div_le_iff₀ hden]
      have hrhs : (2 * Statlib.HighDim.MatrixAnalysis.opNorm (M * U) / d) *
            ((1 - δ) * d) =
          2 * Statlib.HighDim.MatrixAnalysis.opNorm (M * U) * (1 - δ) := by
        field_simp [ne_of_gt hdpos]
      rw [hrhs]
      have hA0 : 0 ≤ Statlib.HighDim.MatrixAnalysis.opNorm (M * U) :=
        Statlib.HighDim.MatrixAnalysis.opNorm_nonneg _
      have hcoef : (1 : ℝ) ≤ 2 * (1 - δ) := by linarith
      calc
        Statlib.HighDim.MatrixAnalysis.opNorm (M * U) =
            Statlib.HighDim.MatrixAnalysis.opNorm (M * U) * 1 := by rw [mul_one]
        _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm (M * U) * (2 * (1 - δ)) :=
          mul_le_mul_of_nonneg_left hcoef hA0
        _ = 2 * Statlib.HighDim.MatrixAnalysis.opNorm (M * U) * (1 - δ) := by ring
    have hproj_mu :
        Statlib.HighDim.MatrixAnalysis.opNorm
            (U * U.transpose - Um m * (Um m).transpose) ≤
          2 * Statlib.HighDim.MatrixAnalysis.opNorm (M * U) / d := by
      rw [hproj_swap]
      exact hproj_to_mu
    have hMU_eq : M * U = (M * U * H) * H⁻¹ := by
      rw [Matrix.mul_assoc (M * U) H H⁻¹, hHmul, Matrix.mul_one]
    have hMU_norm_le :
        Statlib.HighDim.MatrixAnalysis.opNorm (M * U) ≤
          Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) *
            Statlib.HighDim.MatrixAnalysis.opNorm H⁻¹ := by
      calc
        Statlib.HighDim.MatrixAnalysis.opNorm (M * U) =
            Statlib.HighDim.MatrixAnalysis.opNorm ((M * U * H) * H⁻¹) :=
          congrArg Statlib.HighDim.MatrixAnalysis.opNorm hMU_eq
        _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) *
              Statlib.HighDim.MatrixAnalysis.opNorm H⁻¹ := by
          rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2,
            Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2,
            Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
          exact Matrix.l2_opNorm_mul (M * U * H) H⁻¹
    have hAop_le :
        Statlib.HighDim.MatrixAnalysis.opNorm (M * U) ≤
          Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) *
            (1 / (1 - 2 * gamma)) := by
      have hB0 : 0 ≤ Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) :=
        Statlib.HighDim.MatrixAnalysis.opNorm_nonneg _
      exact le_trans hMU_norm_le (mul_le_mul_of_nonneg_left hHinv_norm hB0)
    have hden_g : 0 < 1 - 2 * gamma := by linarith
    have hA_div :
        Statlib.HighDim.MatrixAnalysis.opNorm (M * U) / d ≤
          Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) /
            ((1 - 2 * gamma) * d) := by
      calc
        Statlib.HighDim.MatrixAnalysis.opNorm (M * U) / d ≤
            (Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) *
                (1 / (1 - 2 * gamma))) / d := by
          gcongr
        _ = Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) /
              ((1 - 2 * gamma) * d) := by
          field_simp [ne_of_gt hden_g, ne_of_gt hdpos]
    have hproj_step2 :
        Statlib.HighDim.MatrixAnalysis.opNorm
            (U * U.transpose - Um m * (Um m).transpose) ≤
          2 * Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) /
            ((1 - 2 * gamma) * d) := by
      refine le_trans hproj_mu ?_
      have hden : 0 < (1 - 2 * gamma) * d := mul_pos hden_g hdpos
      have heq1 : 2 * Statlib.HighDim.MatrixAnalysis.opNorm (M * U) / d =
          2 * (Statlib.HighDim.MatrixAnalysis.opNorm (M * U) / d) := by
        field_simp [ne_of_gt hdpos]
      have heq2 : 2 * Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) /
            ((1 - 2 * gamma) * d) =
          2 * (Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) /
            ((1 - 2 * gamma) * d)) := by
        field_simp [ne_of_gt hden]
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_left hA_div (by norm_num)
    have hscale : (1 - 2 * gamma) ^ 2 * dStar ≤ (1 - 2 * gamma) * d := by
      calc
        (1 - 2 * gamma) ^ 2 * dStar =
            (1 - 2 * gamma) * ((1 - 2 * gamma) * dStar) := by ring
        _ ≤ (1 - 2 * gamma) * d :=
          mul_le_mul_of_nonneg_left hdelta_lower (le_of_lt hden_g)
    have hden2_pos : 0 < (1 - 2 * gamma) ^ 2 * dStar :=
      mul_pos (sq_pos_of_pos hden_g) hdStar
    have hfrac_den :
        2 * Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) /
            ((1 - 2 * gamma) * d) ≤
          2 * Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) /
            ((1 - 2 * gamma) ^ 2 * dStar) := by
      have hden1_pos : 0 < (1 - 2 * gamma) * d := mul_pos hden_g hdpos
      rw [div_le_div_iff₀ hden1_pos hden2_pos]
      have hprod_nonneg : 0 ≤
          2 * Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) :=
        mul_nonneg (by norm_num) (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg _)
      exact mul_le_mul_of_nonneg_left hscale hprod_nonneg
    have hconst : 2 / (1 - 2 * gamma) ^ 2 ≤ (23 : ℝ) / 10 := by
      have hsq : (15 / 16 : ℝ) ^ 2 ≤ (1 - 2 * gamma) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 2
      rw [div_le_iff₀ (sq_pos_of_pos hden_g)]
      norm_num
      nlinarith
    have hB0 : 0 ≤ Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) :=
      Statlib.HighDim.MatrixAnalysis.opNorm_nonneg _
    have hfrac_const :
        2 * Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) /
            ((1 - 2 * gamma) ^ 2 * dStar) ≤
          (2 / (1 - 2 * gamma) ^ 2) *
            (Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) / dStar) := by
      refine le_of_eq ?_
      field_simp [ne_of_gt hden_g, ne_of_gt hdStar]
    have hfinal_rhs :
        (2 / (1 - 2 * gamma) ^ 2) *
            (Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) / dStar) ≤
          ((23 : ℝ) / 10) *
            Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) / dStar := by
      have hnonneg_div : 0 ≤ Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) / dStar :=
        div_nonneg hB0 (le_of_lt hdStar)
      have hstep := mul_le_mul_of_nonneg_right hconst hnonneg_div
      calc
        (2 / (1 - 2 * gamma) ^ 2) *
              (Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) / dStar) ≤
            ((23 : ℝ) / 10) *
              (Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) / dStar) := hstep
        _ = ((23 : ℝ) / 10) *
              Statlib.HighDim.MatrixAnalysis.opNorm (M * U * H) / dStar := by ring
    exact le_trans hproj_step2 (le_trans hfrac_den (le_trans hfrac_const hfinal_rhs))
  /- @proof-region region.target-node.session.c6598ea977d49e86 end -/

end Statlib.Imported

