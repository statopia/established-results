import Lean
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Vocabulary
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Base
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ProvedNodes.Node_3823451629_be5b594a_efeaedc4
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ExternalNodes.Node_88335ef1f5214b9f876d
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ExternalNodes.Node_9fd2d23e1bf84b98bac4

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
theorem two_to_inf_norm_eigenblock_bound_c68136fd : ∀ (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (gamma : ℝ) (hgamma : 0 ≤ gamma)
    (phi : ℝ → ℝ)
    (hphi_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ phi x)
    (hphi_mono : MonotoneOn phi (Set.Ici (0 : ℝ)))
    (Uleave : Fin n → Matrix (Fin n) (Fin r) ℝ),
    let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
    let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
    let dStar : ℝ := deltaStar lamStar hr hsr
    let kappa : ℝ := kappaOf lamStar hr hsr
    let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock A hA hsr
    let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
    let W : Matrix (Fin n) (Fin r) ℝ := U * H
    (0 < dStar) →
    (twoToInfNorm Astar ≤ gamma * dStar) →
    (32 * kappa * max gamma (phi gamma) ≤ 1) →
    (Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) ≤ gamma * dStar) →
    (twoToInfNorm ((A - Astar) * Ustar) ≤ dStar * phi 1 * twoToInfNorm Ustar) →
    (∀ m : Fin n,
      (Uleave m).transpose * (Uleave m) = 1 ∧
        let Am : Matrix (Fin n) (Fin n) ℝ :=
          Matrix.of (fun i j : Fin n => if i = m ∨ j = m then (0 : ℝ) else A i j)
        ∃ hAm : Am.IsHermitian,
          Am * Uleave m =
            Uleave m * eigenBlockDiag (sortedEigenvalues Am hAm) hsr) →
    (∀ m : Fin n,
      l2VecNorm (fun k : Fin r =>
        ∑ i : Fin n,
          A i m * (((Uleave m * (Uleave m).transpose * Ustar) - Ustar) i k)) ≤
        6 * gamma * twoToInfNorm Astar +
          dStar * phi gamma * (4 * kappa * twoToInfNorm W + 6 * twoToInfNorm Ustar)) →
    twoToInfNorm U ≤
      128 * ((kappa + phi 1) * twoToInfNorm Ustar + gamma * twoToInfNorm Astar / dStar) := by
  /- @proof-region region.target-node.session.796b48eec6bbf465 begin -/
  intro n r s hr hsr A Astar hA hAstar gamma hgamma phi hphi_nonneg hphi_mono Uleave
  intro lamStar Ustar dStar kappa U H W hd hAstarNorm hsmall hEop hEUstar hUleave hRow
  let f : Fin r → ℝ := fun k => |lamStar ⟨s + k.1, by have hk := k.2; omega⟩|
  have hf_nonneg : ∀ k : Fin r, 0 ≤ f k := fun k => abs_nonneg _
  have habsMax_nonneg : 0 ≤ absEigMax lamStar hsr := by
    change 0 ≤ ⨆ k : Fin r, f k
    exact Real.iSup_nonneg hf_nonneg
  have habsMin_le_absMax : absEigMin lamStar hsr ≤ absEigMax lamStar hsr := by
    change (⨅ k : Fin r, f k) ≤ (⨆ k : Fin r, f k)
    let k0 : Fin r := ⟨0, by omega⟩
    calc
      (⨅ k : Fin r, f k) ≤ f k0 := ciInf_le (Set.finite_range f).bddBelow k0
      _ ≤ (⨆ k : Fin r, f k) := le_ciSup (Set.finite_range f).bddAbove k0
  have hdStar_le_absMin : dStar ≤ absEigMin lamStar hsr := by
    change deltaStar lamStar hr hsr ≤ absEigMin lamStar hsr
    unfold deltaStar
    dsimp only
    split_ifs <;> simp
  have hk_nonneg : 0 ≤ kappa := by
    change 0 ≤ kappaOf lamStar hr hsr
    rw [kappaOf]
    exact div_nonneg habsMax_nonneg (le_of_lt hd)
  have h32kg : 32 * kappa * gamma ≤ 1 := by
    have hmax_ge : gamma ≤ max gamma (phi gamma) := le_max_left _ _
    have hmul : 32 * kappa * gamma ≤ 32 * kappa * max gamma (phi gamma) := by
      exact mul_le_mul_of_nonneg_left hmax_ge (mul_nonneg (by norm_num) hk_nonneg)
    exact le_trans hmul hsmall
  have hkappa_ge_one : 1 ≤ kappa := by
    change 1 ≤ kappaOf lamStar hr hsr
    rw [kappaOf, le_div_iff₀ hd]
    have hle : deltaStar lamStar hr hsr ≤ absEigMax lamStar hsr :=
      le_trans hdStar_le_absMin habsMin_le_absMax
    simpa using hle
  have hgamma_le : gamma ≤ 1 / 32 := by
    have hkg_ge : gamma ≤ kappa * gamma := by
      have := mul_le_mul_of_nonneg_right hkappa_ge_one hgamma
      simpa using this
    nlinarith [h32kg, hkg_ge]
  have hp_nonneg : 0 ≤ phi 1 := hphi_nonneg 1 zero_le_one
  have hq_nonneg : 0 ≤ phi gamma := hphi_nonneg gamma hgamma
  have hq_le_p : phi gamma ≤ phi 1 := by
    exact hphi_mono (Set.mem_Ici.mpr hgamma) (Set.mem_Ici.mpr zero_le_one) (by linarith)
  have hn : 0 < n := by omega
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have htwo_nonneg : ∀ M : Matrix (Fin n) (Fin r) ℝ, 0 ≤ twoToInfNorm M := by
    intro M
    change 0 ≤ ⨆ i : Fin n, l2VecNorm (fun j : Fin r => M i j)
    exact Real.iSup_nonneg (fun i => Real.sqrt_nonneg _)
  have hB_nonneg : 0 ≤ twoToInfNorm Astar := by
    change 0 ≤ ⨆ i : Fin n, l2VecNorm (fun j : Fin n => Astar i j)
    exact Real.iSup_nonneg (fun i => Real.sqrt_nonneg _)
  have l2VecNorm_eq_norm : ∀ {d : ℕ} (v : Fin d → ℝ),
      l2VecNorm v = ‖(EuclideanSpace.equiv (Fin d) ℝ).symm v‖ := by
    intro d v
    rw [l2VecNorm, EuclideanSpace.norm_eq]
    congr 1
    simp [Statlib.HighDim.Vocabulary.l2NormSq]
  have l2VecNorm_add_le : ∀ {d : ℕ} (u v : Fin d → ℝ),
      l2VecNorm (fun i => u i + v i) ≤ l2VecNorm u + l2VecNorm v := by
    intro d u v
    rw [l2VecNorm_eq_norm, l2VecNorm_eq_norm, l2VecNorm_eq_norm]
    simpa using norm_add_le
      (a := (EuclideanSpace.equiv (Fin d) ℝ).symm u)
      (b := (EuclideanSpace.equiv (Fin d) ℝ).symm v)
  have l2VecNorm_sub_le : ∀ {d : ℕ} (u v : Fin d → ℝ),
      l2VecNorm (fun i => u i - v i) ≤ l2VecNorm u + l2VecNorm v := by
    intro d u v
    rw [l2VecNorm_eq_norm, l2VecNorm_eq_norm, l2VecNorm_eq_norm]
    simpa using norm_sub_le
      (a := (EuclideanSpace.equiv (Fin d) ℝ).symm u)
      (b := (EuclideanSpace.equiv (Fin d) ℝ).symm v)
  have l2VecNorm_smul : ∀ {d : ℕ} (c : ℝ) (v : Fin d → ℝ),
      l2VecNorm (fun i => c * v i) = |c| * l2VecNorm v := by
    intro d c v
    rw [l2VecNorm_eq_norm, l2VecNorm_eq_norm]
    have hvec : (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => c * v i) =
        c • (EuclideanSpace.equiv (Fin d) ℝ).symm v := by
      ext i
      simp
    rw [hvec, norm_smul, Real.norm_eq_abs]
  have htwo_add_le : ∀ M N : Matrix (Fin n) (Fin r) ℝ,
      twoToInfNorm (M + N) ≤ twoToInfNorm M + twoToInfNorm N := by
    intro M N
    change (⨆ i : Fin n, l2VecNorm (fun j : Fin r => (M + N) i j)) ≤ _
    apply ciSup_le
    intro i
    have hrow := l2VecNorm_add_le (fun j : Fin r => M i j) (fun j : Fin r => N i j)
    have hM : l2VecNorm (fun j : Fin r => M i j) ≤ twoToInfNorm M := by
      change l2VecNorm (fun j : Fin r => M i j) ≤
        ⨆ i : Fin n, l2VecNorm (fun j : Fin r => M i j)
      exact le_ciSup (Set.finite_range (fun i : Fin n => l2VecNorm (fun j : Fin r => M i j))).bddAbove i
    have hN : l2VecNorm (fun j : Fin r => N i j) ≤ twoToInfNorm N := by
      change l2VecNorm (fun j : Fin r => N i j) ≤
        ⨆ i : Fin n, l2VecNorm (fun j : Fin r => N i j)
      exact le_ciSup (Set.finite_range (fun i : Fin n => l2VecNorm (fun j : Fin r => N i j))).bddAbove i
    exact le_trans hrow (add_le_add hM hN)
  have eigenBlock_transpose_mul : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian),
      (eigenBlock M hM hsr).transpose * eigenBlock M hM hsr = 1 := by
    intro M hM
    ext k l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, eigenBlock, Matrix.of_apply]
    let ik : Fin n := ⟨s + k.1, by have hk := k.2; omega⟩
    let il : Fin n := ⟨s + l.1, by have hl := l.2; omega⟩
    have horth := (orthonormal_iff_ite.mp ((sortedEigenvectorBasis M hM).orthonormal)) ik il
    have hinner : inner ℝ (sortedEigenvectorBasis M hM ik)
        (sortedEigenvectorBasis M hM il) =
        ∑ i : Fin n, (sortedEigenvectorBasis M hM ik).ofLp i *
          (sortedEigenvectorBasis M hM il).ofLp i := by
      rw [PiLp.inner_apply]
      simp [mul_comm]
    rw [← hinner, horth]
    by_cases hkl : k = l
    · subst hkl
      simp [ik, il]
    · have hne : ik ≠ il := by
        intro h
        apply hkl
        apply Fin.ext
        have hv := congrArg Fin.val h
        simp [ik, il] at hv
        omega
      rw [if_neg hne, if_neg hkl]
  have hUstar_orth : Ustar.transpose * Ustar = 1 := by
    change (eigenBlock Astar hAstar hsr).transpose * eigenBlock Astar hAstar hsr = 1
    exact eigenBlock_transpose_mul Astar hAstar
  have hU_orth : U.transpose * U = 1 := by
    change (eigenBlock A hA hsr).transpose * eigenBlock A hA hsr = 1
    exact eigenBlock_transpose_mul A hA
  have hAstar_mul : Astar * Ustar = Ustar * eigenBlockDiag lamStar hsr := by
    have hmulvec : ∀ idx : Fin n,
        Astar.mulVec (sortedEigenvectorBasis Astar hAstar idx).ofLp =
          lamStar idx • (sortedEigenvectorBasis Astar hAstar idx).ofLp := by
      intro idx
      have h := hAstar.mulVec_eigenvectorBasis (eigenOrderPerm Astar hAstar idx)
      simpa [sortedEigenvectorBasis, sortedEigenvalues, OrthonormalBasis.reindex_apply] using h
    ext i k
    let idx : Fin n := ⟨s + k.1, by have hk := k.2; omega⟩
    have hentry := congrFun (hmulvec idx) i
    simp only [Matrix.mul_apply, Ustar, eigenBlock, eigenBlockDiag, Matrix.diagonal_apply,
      Matrix.of_apply]
    have hentry' : (∑ x : Fin n, Astar i x *
        (sortedEigenvectorBasis Astar hAstar idx).ofLp x) =
        lamStar idx * (sortedEigenvectorBasis Astar hAstar idx).ofLp i := by
      simpa [Matrix.mulVec, Pi.smul_apply, smul_eq_mul] using hentry
    rw [hentry']
    simp [Matrix.diagonal_apply, idx]
    ring
  have l2VecNorm_mul_abs_le : ∀ {d : ℕ} (a v : Fin d → ℝ) (C : ℝ),
      0 ≤ C → (∀ k : Fin d, |a k| ≤ C) →
      l2VecNorm (fun k : Fin d => a k * v k) ≤ C * l2VecNorm v := by
    intro d a v C hC hb
    have hsum : (∑ k : Fin d, (a k * v k) ^ 2) ≤ ∑ k : Fin d, (C * v k) ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      have h1 : (|a k|) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hb k) 2
      have h2 : (a k) ^ 2 ≤ C ^ 2 := by simpa [sq_abs] using h1
      calc
        (a k * v k) ^ 2 = (a k) ^ 2 * (v k) ^ 2 := by ring
        _ ≤ C ^ 2 * (v k) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = (C * v k) ^ 2 := by ring
    have hsqrt := Real.sqrt_le_sqrt hsum
    have hC2sum : (∑ k : Fin d, (C * v k) ^ 2) = C ^ 2 * ∑ k : Fin d, v k ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hlhs : l2VecNorm (fun k : Fin d => a k * v k) =
        Real.sqrt (∑ k : Fin d, (a k * v k) ^ 2) := by
      simp [l2VecNorm, Statlib.HighDim.Vocabulary.l2NormSq]
    have hrhs : l2VecNorm v = Real.sqrt (∑ k : Fin d, v k ^ 2) := by
      simp [l2VecNorm, Statlib.HighDim.Vocabulary.l2NormSq]
    rw [hlhs, hrhs]
    refine le_trans hsqrt ?_
    rw [hC2sum, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq_eq_abs, abs_of_nonneg hC]
  have hAstarUstar_bound : twoToInfNorm (Astar * Ustar) ≤
      absEigMax lamStar hsr * twoToInfNorm Ustar := by
    change (⨆ i : Fin n, l2VecNorm (fun k : Fin r => (Astar * Ustar) i k)) ≤ _
    apply ciSup_le
    intro i
    have hrow : (fun k : Fin r => (Astar * Ustar) i k) =
        fun k : Fin r => lamStar ⟨s + k.1, by have hk := k.2; omega⟩ *
          (fun k : Fin r => Ustar i k) k := by
      funext k
      have h := congrFun (congrFun hAstar_mul i) k
      rw [h]
      simp [Matrix.mul_apply, eigenBlockDiag, Matrix.diagonal_apply]
      ring
    have hscale := l2VecNorm_mul_abs_le
      (a := fun k : Fin r => lamStar ⟨s + k.1, by have hk := k.2; omega⟩)
      (v := fun k : Fin r => Ustar i k)
      (C := absEigMax lamStar hsr) habsMax_nonneg (by
        intro k
        change f k ≤ absEigMax lamStar hsr
        change f k ≤ ⨆ j : Fin r, f j
        exact le_ciSup (Set.finite_range f).bddAbove k)
    rw [hrow]
    refine le_trans hscale ?_
    have hrow_le : l2VecNorm (fun k : Fin r => Ustar i k) ≤ twoToInfNorm Ustar := by
      change l2VecNorm (fun k : Fin r => Ustar i k) ≤
        ⨆ j : Fin n, l2VecNorm (fun k : Fin r => Ustar j k)
      exact le_ciSup (Set.finite_range
        (fun j : Fin n => l2VecNorm (fun k : Fin r => Ustar j k))).bddAbove i
    exact mul_le_mul_of_nonneg_left hrow_le habsMax_nonneg
  have hAUstar_bound : twoToInfNorm (A * Ustar) ≤
      dStar * (kappa + phi 1) * twoToInfNorm Ustar := by
    have hdecomp : A * Ustar = Astar * Ustar + (A - Astar) * Ustar := by
      rw [← Matrix.add_mul]
      have hAeq : Astar + (A - Astar) = A := by
        ext i j
        simp
      rw [hAeq]
    rw [hdecomp]
    have habsMax_eq : absEigMax lamStar hsr = kappa * dStar := by
      change absEigMax lamStar hsr = (absEigMax lamStar hsr / dStar) * dStar
      exact (div_mul_cancel₀ _ (ne_of_gt hd)).symm
    calc
      twoToInfNorm (Astar * Ustar + (A - Astar) * Ustar)
          ≤ twoToInfNorm (Astar * Ustar) + twoToInfNorm ((A - Astar) * Ustar) :=
            htwo_add_le _ _
      _ ≤ absEigMax lamStar hsr * twoToInfNorm Ustar +
            dStar * phi 1 * twoToInfNorm Ustar :=
            add_le_add hAstarUstar_bound hEUstar
      _ = dStar * (kappa + phi 1) * twoToInfNorm Ustar := by
            rw [habsMax_eq]
            ring
  have l2VecNorm_vecMul_le : ∀ (B : Matrix (Fin n) (Fin r) ℝ) (x : Fin n → ℝ),
      l2VecNorm (fun k : Fin r => ∑ i : Fin n, x i * B i k) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm B * l2VecNorm x := by
    intro B x
    have hvec := Statlib.HighDim.MatrixAnalysis.opNorm_vec_le B.transpose
      ((EuclideanSpace.equiv (Fin n) ℝ).symm x)
    rw [l2VecNorm_eq_norm, l2VecNorm_eq_norm]
    have hleft : (Matrix.toEuclideanLin B.transpose)
        ((EuclideanSpace.equiv (Fin n) ℝ).symm x) =
        (EuclideanSpace.equiv (Fin r) ℝ).symm
          (fun k : Fin r => ∑ i : Fin n, x i * B i k) := by
      ext k
      simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, Matrix.transpose_apply, mul_comm]
      change (∑ i : Fin n, B i k * x i) = ∑ i : Fin n, B i k * x i
      rfl
    rw [hleft] at hvec
    simpa [Statlib.HighDim.MatrixAnalysis.opNorm_transpose] using hvec
  have hmain := PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported.paper_01725069aa64418d833e0b5ace065c5c
    n r s hr hsr A hA Astar hAstar gamma hd hAstarNorm h32kg hEop
  have hB11 := hmain.2.2.1
  have hrowBound : ∀ m : Fin n,
      l2VecNorm (fun k : Fin r => W m k) ≤
        (4 / dStar) *
          (twoToInfNorm (A * Ustar) + (6 * gamma * twoToInfNorm Astar +
            dStar * phi gamma * (4 * kappa * twoToInfNorm W +
              6 * twoToInfNorm Ustar))) := by
    intro m
    obtain ⟨horth, hAm, heqAm⟩ := hUleave m
    let Am : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j : Fin n => if i = m ∨ j = m then (0 : ℝ) else A i j
    let Um : Matrix (Fin n) (Fin r) ℝ := eigenBlock Am hAm hsr
    let Hm : Matrix (Fin r) (Fin r) ℝ := Um.transpose * Ustar
    have hproj := leave_one_out_eigenprojection_eq_be5b594a
      n r s hr hsr A Astar hA hAstar gamma hgamma hd hAstarNorm h32kg hEop m
      (Uleave m) horth ⟨hAm, heqAm⟩ hAm
    have hmB11 := hB11 m
    have hmB11' :
        l2VecNorm (fun k : Fin r => (U * H) m k) ≤
          (4 / dStar) *
            (l2VecNorm (fun k : Fin r => ∑ i : Fin n, A m i * Ustar i k) +
              l2VecNorm (fun k : Fin r => ∑ i : Fin n, A m i *
                ((Um * Hm - Ustar) i k))) := by
      change l2VecNorm (fun k : Fin r => (U * H) m k) ≤
        (4 / dStar) *
          (l2VecNorm (fun k : Fin r => ∑ i : Fin n, A m i * Ustar i k) +
            l2VecNorm (fun k : Fin r => ∑ i : Fin n, A m i *
              ((eigenBlock Am hAm hsr * ((eigenBlock Am hAm hsr).transpose * Ustar) - Ustar) i k)))
      exact hmB11
    have hRow_m1 : l2VecNorm (fun k : Fin r => ∑ i : Fin n, A i m *
        (((Um * Um.transpose * Ustar) - Ustar) i k)) ≤
        6 * gamma * twoToInfNorm Astar +
          dStar * phi gamma * (4 * kappa * twoToInfNorm W + 6 * twoToInfNorm Ustar) := by
      simpa [Um, hproj] using hRow m
    have hRow_m2 : l2VecNorm (fun k : Fin r => ∑ i : Fin n, A i m *
        ((Um * Hm - Ustar) i k)) ≤
        6 * gamma * twoToInfNorm Astar +
          dStar * phi gamma * (4 * kappa * twoToInfNorm W + 6 * twoToInfNorm Ustar) := by
      simpa [Hm, Matrix.mul_assoc] using hRow_m1
    have hsym : ∀ i : Fin n, A i m = A m i := by
      intro i
      simpa using (hA.apply m i)
    have hRow_mV : l2VecNorm (fun k : Fin r => ∑ i : Fin n, A m i *
        ((Um * Hm - Ustar) i k)) ≤
        6 * gamma * twoToInfNorm Astar +
          dStar * phi gamma * (4 * kappa * twoToInfNorm W + 6 * twoToInfNorm Ustar) := by
      have hcongr : (fun k : Fin r => ∑ i : Fin n, A i m *
          ((Um * Hm - Ustar) i k)) =
          (fun k : Fin r => ∑ i : Fin n, A m i * ((Um * Hm - Ustar) i k)) := by
        funext k
        apply Finset.sum_congr rfl
        intro i _
        rw [hsym i]
      rwa [hcongr] at hRow_m2
    have hrowAU : l2VecNorm (fun k : Fin r => ∑ i : Fin n, A m i * Ustar i k) ≤
        twoToInfNorm (A * Ustar) := by
      change l2VecNorm (fun k : Fin r => (A * Ustar) m k) ≤ twoToInfNorm (A * Ustar)
      change l2VecNorm (fun k : Fin r => (A * Ustar) m k) ≤
        ⨆ j : Fin n, l2VecNorm (fun k : Fin r => (A * Ustar) j k)
      exact le_ciSup (Set.finite_range
        (fun j : Fin n => l2VecNorm (fun k : Fin r => (A * Ustar) j k))).bddAbove m
    have hinner : l2VecNorm (fun k : Fin r => ∑ i : Fin n, A m i * Ustar i k) +
        l2VecNorm (fun k : Fin r => ∑ i : Fin n, A m i *
          ((Um * Hm - Ustar) i k)) ≤
        twoToInfNorm (A * Ustar) + (6 * gamma * twoToInfNorm Astar +
          dStar * phi gamma * (4 * kappa * twoToInfNorm W + 6 * twoToInfNorm Ustar)) :=
      add_le_add hrowAU hRow_mV
    have hstep := le_trans hmB11'
      (mul_le_mul_of_nonneg_left hinner (div_nonneg (by norm_num) (le_of_lt hd)))
    simpa [W] using hstep
  let R : ℝ := 6 * gamma * twoToInfNorm Astar +
    dStar * phi gamma * (4 * kappa * twoToInfNorm W + 6 * twoToInfNorm Ustar)
  have hM_sup : twoToInfNorm W ≤
      (4 / dStar) * (twoToInfNorm (A * Ustar) + R) := by
    change (⨆ i : Fin n, l2VecNorm (fun k : Fin r => W i k)) ≤ _
    apply ciSup_le
    intro m
    simpa [R] using hrowBound m
  have hinside : twoToInfNorm (A * Ustar) + R ≤
      dStar * (kappa + phi 1) * twoToInfNorm Ustar + R :=
    add_le_add hAUstar_bound (le_refl R)
  have hM_raw : twoToInfNorm W ≤
      (4 / dStar) * (dStar * (kappa + phi 1) * twoToInfNorm Ustar + R) :=
    le_trans hM_sup (mul_le_mul_of_nonneg_left hinside (div_nonneg (by norm_num) (le_of_lt hd)))
  have hM_expanded : twoToInfNorm W ≤
      4 * (kappa + phi 1) * twoToInfNorm Ustar +
        24 * gamma * twoToInfNorm Astar / dStar +
        16 * kappa * phi gamma * twoToInfNorm W +
        24 * phi gamma * twoToInfNorm Ustar := by
    have heq : (4 / dStar) *
        (dStar * (kappa + phi 1) * twoToInfNorm Ustar + R) =
        4 * (kappa + phi 1) * twoToInfNorm Ustar +
          24 * gamma * twoToInfNorm Astar / dStar +
          16 * kappa * phi gamma * twoToInfNorm W +
          24 * phi gamma * twoToInfNorm Ustar := by
      simp [R]
      field_simp [ne_of_gt hd]
      ring
    rwa [heq] at hM_raw
  have h32kq : 32 * kappa * phi gamma ≤ 1 := by
    have hmax_ge : phi gamma ≤ max gamma (phi gamma) := le_max_right _ _
    have hmul : 32 * kappa * phi gamma ≤ 32 * kappa * max gamma (phi gamma) :=
      mul_le_mul_of_nonneg_left hmax_ge (mul_nonneg (by norm_num) hk_nonneg)
    exact le_trans hmul hsmall
  have h16kq : 16 * kappa * phi gamma ≤ 1 / 2 := by linarith
  have hM_bound1 : twoToInfNorm W ≤
      8 * (kappa + phi 1) * twoToInfNorm Ustar +
        48 * gamma * twoToInfNorm Astar / dStar +
        48 * phi gamma * twoToInfNorm Ustar := by
    let r : ℝ := 16 * kappa * phi gamma
    have hMexp : twoToInfNorm W ≤
        4 * (kappa + phi 1) * twoToInfNorm Ustar +
          24 * gamma * twoToInfNorm Astar / dStar +
          24 * phi gamma * twoToInfNorm Ustar + r * twoToInfNorm W := by
      have h := hM_expanded
      dsimp [r]
      linarith [h]
    have h1 : (1 - r) * twoToInfNorm W ≤
        4 * (kappa + phi 1) * twoToInfNorm Ustar +
          24 * gamma * twoToInfNorm Astar / dStar +
          24 * phi gamma * twoToInfNorm Ustar := by
      linarith [hMexp]
    have hr : r ≤ 1 / 2 := by
      dsimp [r]
      linarith [h16kq]
    have hhalf : (1 / 2 : ℝ) ≤ 1 - r := by linarith
    have h2 : (1 / 2 : ℝ) * twoToInfNorm W ≤ (1 - r) * twoToInfNorm W :=
      mul_le_mul_of_nonneg_right hhalf (htwo_nonneg W)
    have h3 : (1 / 2 : ℝ) * twoToInfNorm W ≤
        4 * (kappa + phi 1) * twoToInfNorm Ustar +
          24 * gamma * twoToInfNorm Astar / dStar +
          24 * phi gamma * twoToInfNorm Ustar :=
      le_trans h2 h1
    calc
      twoToInfNorm W = 2 * ((1 / 2 : ℝ) * twoToInfNorm W) := by ring
      _ ≤ 2 * (4 * (kappa + phi 1) * twoToInfNorm Ustar +
          24 * gamma * twoToInfNorm Astar / dStar +
          24 * phi gamma * twoToInfNorm Ustar) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = 8 * (kappa + phi 1) * twoToInfNorm Ustar +
          48 * gamma * twoToInfNorm Astar / dStar +
          48 * phi gamma * twoToInfNorm Ustar := by ring
  have hK_ge_q : phi gamma ≤ kappa + phi 1 := by linarith
  have hS_nonneg : 0 ≤ twoToInfNorm Ustar := htwo_nonneg Ustar
  have hM_bound2 : twoToInfNorm W ≤
      56 * (kappa + phi 1) * twoToInfNorm Ustar +
        48 * gamma * twoToInfNorm Astar / dStar := by
    have hqS : phi gamma * twoToInfNorm Ustar ≤
        (kappa + phi 1) * twoToInfNorm Ustar :=
      mul_le_mul_of_nonneg_right hK_ge_q hS_nonneg
    have hqterm : 48 * (phi gamma * twoToInfNorm Ustar) ≤
        48 * ((kappa + phi 1) * twoToInfNorm Ustar) :=
      mul_le_mul_of_nonneg_left hqS (by norm_num)
    have hqterm' : 48 * phi gamma * twoToInfNorm Ustar ≤
        48 * (kappa + phi 1) * twoToInfNorm Ustar := by
      simpa [mul_assoc] using hqterm
    linarith
  let barGamma : ℝ := Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) / dStar
  have hbar_nonneg : 0 ≤ barGamma := by
    dsimp [barGamma]
    exact div_nonneg (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg _) (le_of_lt hd)
  have hbar_le_gamma : barGamma ≤ gamma := by
    dsimp [barGamma]
    rw [div_le_iff₀ hd]
    exact hEop
  have hbar_lt_half : barGamma < 1 / 2 := by linarith
  have hbar_lt_one : barGamma < 1 := by linarith
  have hdet := PaperProofTasks.job_paper_99fddf7cdaad4b2ba4272d2cb97513ec.Statlib.Imported.paper_99fddf7cdaad4b2ba4272d2cb97513ec
    n r s hr hsr A Astar hA hAstar hd
  have hHinv_bound : Statlib.HighDim.MatrixAnalysis.opNorm H⁻¹ ≤
      (1 - barGamma) ^ 2 / (1 - 2 * barGamma) :=
    (hdet.2.2 hbar_lt_half).1
  have hden_pos : 0 < 1 - 2 * barGamma := by linarith
  have hHinv_le_two : Statlib.HighDim.MatrixAnalysis.opNorm H⁻¹ ≤ 2 := by
    refine le_trans hHinv_bound ?_
    rw [div_le_iff₀ hden_pos]
    have hsquare_le_one : (1 - barGamma) ^ 2 ≤ 1 := by
      nlinarith [hbar_nonneg, hbar_le_gamma, hgamma_le]
    nlinarith [hsquare_le_one, hbar_nonneg, hbar_le_gamma, hgamma_le]
  let P : Matrix (Fin n) (Fin n) ℝ :=
    U * U.transpose - Ustar * Ustar.transpose
  have hP_le_quot : Statlib.HighDim.MatrixAnalysis.opNorm P ≤
      Statlib.HighDim.MatrixAnalysis.opNorm ((A - Astar) * Ustar) /
        ((1 - barGamma) * dStar) := by
    change Statlib.HighDim.MatrixAnalysis.opNorm
      (U * U.transpose - Ustar * Ustar.transpose) ≤ _
    exact (hdet.2.1 hbar_lt_one).2.1
  have hquot_le_ratio :
      Statlib.HighDim.MatrixAnalysis.opNorm ((A - Astar) * Ustar) /
          ((1 - barGamma) * dStar) ≤ barGamma / (1 - barGamma) :=
    (hdet.2.1 hbar_lt_one).2.2.1
  have hratio_lt_one : barGamma / (1 - barGamma) < 1 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hP_lt_one : Statlib.HighDim.MatrixAnalysis.opNorm P < 1 :=
    lt_of_le_of_lt (le_trans hP_le_quot hquot_le_ratio) hratio_lt_one
  have hkernel : ∀ z : Fin r → ℝ, H.mulVec z = 0 → z = 0 := by
    intro z hHz
    let y : Fin n → ℝ := Ustar.mulVec z
    have hUT_y : U.transpose.mulVec y = 0 := by
      dsimp [y]
      rw [Matrix.mulVec_mulVec]
      exact hHz
    have hUTstar_y : Ustar.transpose.mulVec y = z := by
      dsimp [y]
      rw [Matrix.mulVec_mulVec, hUstar_orth]
      simp
    have hP_y : P.mulVec y = fun i : Fin n => - y i := by
      dsimp [P]
      rw [Matrix.sub_mulVec]
      have h1 : (U * U.transpose).mulVec y = 0 := by
        rw [← Matrix.mulVec_mulVec, hUT_y]
        simp
      have h2 : (Ustar * Ustar.transpose).mulVec y = y := by
        rw [← Matrix.mulVec_mulVec, hUTstar_y]
      rw [h1, h2]
      funext i
      simp
    have hPnorm : l2VecNorm (P.mulVec y) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm P * l2VecNorm y := by
      rw [l2VecNorm_eq_norm, l2VecNorm_eq_norm]
      have hvec := Statlib.HighDim.MatrixAnalysis.opNorm_vec_le P
        ((EuclideanSpace.equiv (Fin n) ℝ).symm y)
      have hleft : (Matrix.toEuclideanLin P)
          ((EuclideanSpace.equiv (Fin n) ℝ).symm y) =
          (EuclideanSpace.equiv (Fin n) ℝ).symm (P.mulVec y) := by
        ext i
        simp [Matrix.toEuclideanLin_apply, Matrix.mulVec]
      rw [hleft] at hvec
      exact hvec
    have hnorm_eq : l2VecNorm (P.mulVec y) = l2VecNorm y := by
      rw [hP_y]
      simp [l2VecNorm, Statlib.HighDim.Vocabulary.l2NormSq]
    have hy_norm_bound : l2VecNorm y ≤
        Statlib.HighDim.MatrixAnalysis.opNorm P * l2VecNorm y := by
      rwa [hnorm_eq] at hPnorm
    have hy_norm_zero : l2VecNorm y = 0 := by
      have h0 : 0 ≤ l2VecNorm y := Real.sqrt_nonneg _
      nlinarith [hy_norm_bound, hP_lt_one, h0]
    have hy_zero : y = 0 := by
      have hE : (EuclideanSpace.equiv (Fin n) ℝ).symm y = 0 := by
        apply norm_eq_zero.mp
        rw [← l2VecNorm_eq_norm]
        exact hy_norm_zero
      have := congrArg (EuclideanSpace.equiv (Fin n) ℝ) hE
      simpa using this
    have hz : Ustar.transpose.mulVec y = 0 := by rw [hy_zero]; simp
    rwa [hUTstar_y] at hz
  have hHinj : Function.Injective H.mulVec := by
    intro z1 z2 hz
    have hsub : H.mulVec (z1 - z2) = 0 := by
      rw [Matrix.mulVec_sub, hz, sub_self]
    exact sub_eq_zero.mp (hkernel (z1 - z2) hsub)
  have hHdet_ne : H.det ≠ 0 := by
    intro hdet0
    obtain ⟨z, hzne, hz0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hzne (hkernel z hz0)
  have hH_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr hHdet_ne
  have hH_mul_inv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH_unit
  have hU_eq : U = W * H⁻¹ := by
    dsimp [W]
    rw [Matrix.mul_assoc, hH_mul_inv, Matrix.mul_one]
  have l2VecNorm_vecMul_le_r : ∀ (B : Matrix (Fin r) (Fin r) ℝ) (x : Fin r → ℝ),
      l2VecNorm (fun l : Fin r => ∑ k : Fin r, x k * B k l) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm B * l2VecNorm x := by
    intro B x
    have hvec := Statlib.HighDim.MatrixAnalysis.opNorm_vec_le B.transpose
      ((EuclideanSpace.equiv (Fin r) ℝ).symm x)
    rw [l2VecNorm_eq_norm, l2VecNorm_eq_norm]
    have hleft : (Matrix.toEuclideanLin B.transpose)
        ((EuclideanSpace.equiv (Fin r) ℝ).symm x) =
        (EuclideanSpace.equiv (Fin r) ℝ).symm
          (fun l : Fin r => ∑ k : Fin r, x k * B k l) := by
      ext l
      simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, Matrix.transpose_apply, mul_comm]
      change (∑ k : Fin r, B k l * x k) = ∑ k : Fin r, B k l * x k
      rfl
    rw [hleft] at hvec
    simpa [Statlib.HighDim.MatrixAnalysis.opNorm_transpose] using hvec
  have hU_from_M : twoToInfNorm U ≤
      Statlib.HighDim.MatrixAnalysis.opNorm H⁻¹ * twoToInfNorm W := by
    change (⨆ m : Fin n, l2VecNorm (fun l : Fin r => U m l)) ≤ _
    apply ciSup_le
    intro m
    have hentry : (fun l : Fin r => U m l) =
        (fun l : Fin r => ∑ k : Fin r, W m k * H⁻¹ k l) := by
      funext l
      rw [hU_eq]
      simp [Matrix.mul_apply]
    rw [hentry]
    have hle := l2VecNorm_vecMul_le_r H⁻¹ (fun k : Fin r => W m k)
    refine le_trans hle ?_
    have hrowW : l2VecNorm (fun k : Fin r => W m k) ≤ twoToInfNorm W := by
      change l2VecNorm (fun k : Fin r => W m k) ≤
        ⨆ j : Fin n, l2VecNorm (fun k : Fin r => W j k)
      exact le_ciSup (Set.finite_range
        (fun j : Fin n => l2VecNorm (fun k : Fin r => W j k))).bddAbove m
    exact mul_le_mul_of_nonneg_left hrowW
      (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg H⁻¹)
  have hU_le_twoM : twoToInfNorm U ≤ 2 * twoToInfNorm W := by
    refine le_trans hU_from_M ?_
    exact mul_le_mul_of_nonneg_right hHinv_le_two (htwo_nonneg W)
  have hKS_nonneg : 0 ≤ (kappa + phi 1) * twoToInfNorm Ustar :=
    mul_nonneg (by linarith [hk_nonneg, hp_nonneg]) (htwo_nonneg Ustar)
  have hsecond_nonneg : 0 ≤ gamma * twoToInfNorm Astar / dStar :=
    div_nonneg (mul_nonneg hgamma hB_nonneg) (le_of_lt hd)
  have htwoM_bound : 2 * twoToInfNorm W ≤
      128 * ((kappa + phi 1) * twoToInfNorm Ustar +
        gamma * twoToInfNorm Astar / dStar) := by
    have htwice : 2 * twoToInfNorm W ≤
        2 * (56 * (kappa + phi 1) * twoToInfNorm Ustar +
          48 * gamma * twoToInfNorm Astar / dStar) :=
      mul_le_mul_of_nonneg_left hM_bound2 (by norm_num)
    have h1 : 112 * ((kappa + phi 1) * twoToInfNorm Ustar) ≤
        128 * ((kappa + phi 1) * twoToInfNorm Ustar) :=
      mul_le_mul_of_nonneg_right (by norm_num) hKS_nonneg
    have h2 : 96 * (gamma * twoToInfNorm Astar / dStar) ≤
        128 * (gamma * twoToInfNorm Astar / dStar) :=
      mul_le_mul_of_nonneg_right (by norm_num) hsecond_nonneg
    calc
      2 * twoToInfNorm W
          ≤ 2 * (56 * (kappa + phi 1) * twoToInfNorm Ustar +
              48 * gamma * twoToInfNorm Astar / dStar) := htwice
      _ = 112 * ((kappa + phi 1) * twoToInfNorm Ustar) +
            96 * (gamma * twoToInfNorm Astar / dStar) := by ring
      _ ≤ 128 * ((kappa + phi 1) * twoToInfNorm Ustar) +
            128 * (gamma * twoToInfNorm Astar / dStar) := add_le_add h1 h2
      _ = 128 * ((kappa + phi 1) * twoToInfNorm Ustar +
            gamma * twoToInfNorm Astar / dStar) := by ring
  exact le_trans hU_le_twoM htwoM_bound
  /- @proof-region region.target-node.session.796b48eec6bbf465 end -/

end Statlib.Imported

