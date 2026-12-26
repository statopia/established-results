import Lean
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Vocabulary
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Base
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ProvedNodes.Node_1892922766_c31bb23c_1e7bb05f
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ExternalNodes.Node_a8c7da3af12346af9990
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
theorem q_uh_first_order_bound_8c9752a0 : ∀ (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A Astar : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hAstar : Astar.IsHermitian)
    (gamma : ℝ) (hgamma : 0 ≤ gamma)
    (phi : ℝ → ℝ)
    (hphi_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ phi x)
    (hphi_mono : MonotoneOn phi (Set.Ici (0 : ℝ))),
    let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
    let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
    let LamStar : Matrix (Fin r) (Fin r) ℝ := eigenBlockDiag lamStar hsr
    let Delta : ℝ := deltaStar lamStar hr hsr
    let kappa : ℝ := kappaOf lamStar hr hsr
    let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock A hA hsr
    let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
    let firstOrder : Matrix (Fin n) (Fin r) ℝ := A * Ustar * (LamStar)⁻¹
    let B : ℝ := twoToInfNorm Astar
    let S : ℝ := twoToInfNorm Ustar
    let p : ℝ := phi 1
    let q : ℝ := phi gamma
    let M : ℝ := twoToInfNorm (U * H)
    0 < Delta →
    B ≤ gamma * Delta →
    32 * kappa * max gamma q ≤ 1 →
    Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) ≤ gamma * Delta →
    twoToInfNorm ((A - Astar) * Ustar) ≤ Delta * p * S →
    (∀ (m : Fin n),
      let Am : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun i j : Fin n => if i = m ∨ j = m then (0 : ℝ) else A i j
      ∃ (Um : Matrix (Fin n) (Fin r) ℝ) (hm : Am.IsHermitian),
        Um.transpose * Um = (1 : Matrix (Fin r) (Fin r) ℝ) ∧
        Am * Um = Um * eigenBlockDiag (sortedEigenvalues Am hm) hsr ∧
        l2VecNorm (fun k : Fin r => ∑ i : Fin n,
          A i m * (Um * (Um.transpose * Ustar) - Ustar) i k) ≤
          6 * gamma * B + Delta * q * (4 * kappa * M + 6 * S)) →
    twoToInfNorm (U * H - firstOrder) ≤
      690 * kappa * (kappa + p) * (gamma + q) * S + 48 * gamma * B / Delta := by
  /- @proof-region region.target-node.session.082d7d44fbdcbafb begin -/
  intro n r s hr hsr A Astar hA hAstar gamma hgamma phi hphi_nonneg hphi_mono
  dsimp only
  intro hDelta hBle hsmall hEop hEUle hpoint
  set lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
  set Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
  set LamStar : Matrix (Fin r) (Fin r) ℝ := eigenBlockDiag lamStar hsr
  set Delta : ℝ := deltaStar lamStar hr hsr
  set kappa : ℝ := kappaOf lamStar hr hsr
  set U : Matrix (Fin n) (Fin r) ℝ := eigenBlock A hA hsr
  set H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
  set firstOrder : Matrix (Fin n) (Fin r) ℝ := A * Ustar * LamStar⁻¹
  set B : ℝ := twoToInfNorm Astar
  set S : ℝ := twoToInfNorm Ustar
  set p : ℝ := phi 1
  set q : ℝ := phi gamma
  set M : ℝ := twoToInfNorm (U * H)
  have hDelta' : 0 < Delta := hDelta
  have hBle' : B ≤ gamma * Delta := hBle
  have hsmall' : 32 * kappa * max gamma q ≤ 1 := hsmall
  have hEop' : Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) ≤ gamma * Delta := hEop
  have hEUle' : twoToInfNorm ((A - Astar) * Ustar) ≤ Delta * p * S := hEUle
  let k0 : Fin r := ⟨0, by omega⟩
  have hDelta_le_absMin : Delta ≤ absEigMin lamStar hsr := by
    unfold Delta deltaStar
    dsimp only
    split_ifs with hs0 hsrN hsrN
    · exact le_rfl
    · exact min_le_left _ _
    · exact min_le_left _ _
    · exact le_trans (min_le_left _ _) (min_le_left _ _)
  let fAbs : Fin r → ℝ := fun k => |lamStar ⟨s + k.1, by have hk := k.2; omega⟩|
  have hfAbs_nonneg : ∀ k : Fin r, 0 ≤ fAbs k := fun k => abs_nonneg _
  have hfAbs_bddBelow : BddBelow (Set.range fAbs) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact hfAbs_nonneg k⟩
  have hfAbs_bddAbove : BddAbove (Set.range fAbs) := by
    refine ⟨∑ k : Fin r, fAbs k, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact Finset.single_le_sum (fun i _ => hfAbs_nonneg i) (Finset.mem_univ k)
  have hAbsMin_le_absMax : absEigMin lamStar hsr ≤ absEigMax lamStar hsr := by
    have h1 : absEigMin lamStar hsr ≤ fAbs k0 := by
      simpa [absEigMin, fAbs] using ciInf_le hfAbs_bddBelow k0
    have h2 : fAbs k0 ≤ absEigMax lamStar hsr := by
      simpa [absEigMax, fAbs] using le_ciSup hfAbs_bddAbove k0
    exact le_trans h1 h2
  have hDelta_le_absMax : Delta ≤ absEigMax lamStar hsr :=
    le_trans hDelta_le_absMin hAbsMin_le_absMax
  have hAbsMax_nonneg : 0 ≤ absEigMax lamStar hsr := by
    have h2 : fAbs k0 ≤ absEigMax lamStar hsr := by
      simpa [absEigMax, fAbs] using le_ciSup hfAbs_bddAbove k0
    exact le_trans (hfAbs_nonneg k0) h2
  have hkappa_ge_one : 1 ≤ kappa := by
    change 1 ≤ absEigMax lamStar hsr / deltaStar lamStar hr hsr
    rw [le_div_iff₀ (by simpa [Delta] using hDelta')]
    have hDelta_abs : deltaStar lamStar hr hsr ≤ absEigMax lamStar hsr := by
      simpa [Delta] using hDelta_le_absMax
    linarith
  have hkappa_nonneg : 0 ≤ kappa := by linarith
  have hp_nonneg : 0 ≤ p := by
    exact hphi_nonneg 1 (by norm_num)
  have hq_nonneg : 0 ≤ q := by
    exact hphi_nonneg gamma hgamma
  have hgamma_le_max : gamma ≤ max gamma q := le_max_left _ _
  have hmax_nonneg : 0 ≤ max gamma q := le_trans hgamma hgamma_le_max
  have hkgamma_le : kappa * gamma ≤ 1 / 32 := by
    have h1 : kappa * gamma ≤ kappa * max gamma q :=
      mul_le_mul_of_nonneg_left hgamma_le_max hkappa_nonneg
    nlinarith
  have hkq_le : kappa * q ≤ 1 / 32 := by
    have h1 : kappa * q ≤ kappa * max gamma q :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hkappa_nonneg
    nlinarith
  have h32kgamma : 32 * kappa * gamma ≤ 1 := by linarith
  have hgamma_le_half : gamma ≤ 1 / 2 := by
    have hκγ_ge : gamma ≤ kappa * gamma := by
      nlinarith [mul_nonneg hgamma (sub_nonneg.mpr hkappa_ge_one)]
    linarith
  have hgamma_le_one : gamma ≤ 1 := by linarith
  have hq_le_p : q ≤ p := by
    have hmemγ : gamma ∈ Set.Ici (0 : ℝ) := hgamma
    have hmem1 : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
    exact hphi_mono hmemγ hmem1 hgamma_le_one
  have hK_ge_one : 1 ≤ kappa + p := by linarith
  have hkappa_p_nonneg : 0 ≤ kappa + p := by linarith
  have hkgq_le : kappa * (gamma + q) ≤ 1 / 16 := by
    nlinarith
  have hmax_le : max gamma q ≤ 1 / 32 := by
    have hκm_ge : max gamma q ≤ kappa * max gamma q := by
      nlinarith [mul_nonneg hmax_nonneg (sub_nonneg.mpr hkappa_ge_one)]
    nlinarith
  have hgamma_le_32 : gamma ≤ 1 / 32 := le_trans hgamma_le_max hmax_le
  have hq_le_32 : q ≤ 1 / 32 := le_trans (le_max_right _ _) hmax_le
  have hl2NormSq_nonneg : ∀ {d : ℕ} (v : Fin d → ℝ),
      0 ≤ Statlib.HighDim.Vocabulary.l2NormSq v := by
    intro d v
    simp only [Statlib.HighDim.Vocabulary.l2NormSq]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hl2_nonneg : ∀ {d : ℕ} (v : Fin d → ℝ), 0 ≤ l2VecNorm v := by
    intro d v
    exact Real.sqrt_nonneg _
  have hl2_sq : ∀ {d : ℕ} (v : Fin d → ℝ),
      (l2VecNorm v) ^ 2 = Statlib.HighDim.Vocabulary.l2NormSq v := by
    intro d v
    unfold l2VecNorm
    exact Real.sq_sqrt (hl2NormSq_nonneg v)
  have hl2_le_of_sq : ∀ {d : ℕ} (v : Fin d → ℝ) {c : ℝ}, 0 ≤ c →
      Statlib.HighDim.Vocabulary.l2NormSq v ≤ c ^ 2 → l2VecNorm v ≤ c := by
    intro d v c hc hsq
    unfold l2VecNorm
    calc Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq v) ≤ Real.sqrt (c ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = c := Real.sqrt_sq hc
  have hl2_mul : ∀ {d : ℕ} (c : ℝ) (hc : 0 ≤ c) (v : Fin d → ℝ),
      l2VecNorm (fun i => c * v i) = c * l2VecNorm v := by
    intro d c hc v
    unfold l2VecNorm
    have hsq : Statlib.HighDim.Vocabulary.l2NormSq (fun i => c * v i) =
        c ^ 2 * Statlib.HighDim.Vocabulary.l2NormSq v := by
      simp only [Statlib.HighDim.Vocabulary.l2NormSq, mul_pow]
      rw [Finset.mul_sum]
    rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have hl2_neg : ∀ {d : ℕ} (v : Fin d → ℝ),
      l2VecNorm (fun i => -v i) = l2VecNorm v := by
    intro d v
    unfold l2VecNorm
    congr 1
    simp only [Statlib.HighDim.Vocabulary.l2NormSq]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hl2_add_le : ∀ {d : ℕ} (v w : Fin d → ℝ),
      l2VecNorm (fun i => v i + w i) ≤ l2VecNorm v + l2VecNorm w := by
    intro d v w
    apply hl2_le_of_sq _ (add_nonneg (hl2_nonneg v) (hl2_nonneg w))
    have hsumprod : (∑ i : Fin d, v i * w i) ^ 2 ≤
        Statlib.HighDim.Vocabulary.l2NormSq v *
        Statlib.HighDim.Vocabulary.l2NormSq w := by
      simpa [Statlib.HighDim.Vocabulary.l2NormSq] using
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w)
    have hsum_le : (∑ i : Fin d, v i * w i) ≤ l2VecNorm v * l2VecNorm w := by
      by_cases hs : 0 ≤ ∑ i : Fin d, v i * w i
      · have hsqrt := Real.sqrt_le_sqrt hsumprod
        rw [Real.sqrt_sq hs] at hsqrt
        have hmul : Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq v *
              Statlib.HighDim.Vocabulary.l2NormSq w) =
            l2VecNorm v * l2VecNorm w := by
          rw [Real.sqrt_mul (hl2NormSq_nonneg v)]
          rfl
        rwa [hmul] at hsqrt
      · have hnn : 0 ≤ l2VecNorm v * l2VecNorm w :=
          mul_nonneg (hl2_nonneg v) (hl2_nonneg w)
        linarith
    have hexp : Statlib.HighDim.Vocabulary.l2NormSq (fun i => v i + w i) =
        Statlib.HighDim.Vocabulary.l2NormSq v +
          2 * (∑ i : Fin d, v i * w i) +
          Statlib.HighDim.Vocabulary.l2NormSq w := by
      calc Statlib.HighDim.Vocabulary.l2NormSq (fun i => v i + w i)
          = ∑ i : Fin d, (v i + w i) ^ 2 := rfl
        _ = ∑ i : Fin d, ((v i) ^ 2 + 2 * (v i * w i) + (w i) ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
        _ = (∑ i : Fin d, (v i) ^ 2) +
              (∑ i : Fin d, 2 * (v i * w i)) +
              (∑ i : Fin d, (w i) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = Statlib.HighDim.Vocabulary.l2NormSq v +
              2 * (∑ i : Fin d, v i * w i) +
              Statlib.HighDim.Vocabulary.l2NormSq w := by
            rw [← Finset.mul_sum]
            rfl
    rw [hexp]
    have hv := hl2_sq v
    have hw := hl2_sq w
    nlinarith [hsum_le, hl2_nonneg v, hl2_nonneg w]
  have hl2_sub_le : ∀ {d : ℕ} (v w : Fin d → ℝ),
      l2VecNorm (fun i => v i - w i) ≤ l2VecNorm v + l2VecNorm w := by
    intro d v w
    have h := hl2_add_le v (fun i => -w i)
    have hneg := hl2_neg w
    have hfun : (fun i => v i + (-w i)) = (fun i => v i - w i) := by
      funext i; ring
    rw [hfun, hneg] at h
    exact h
  have hl2_diag_le : ∀ {d : ℕ} (lam v : Fin d → ℝ) {C : ℝ}, 0 ≤ C →
      (∀ i : Fin d, |lam i| ≤ C) →
      l2VecNorm (fun i => lam i * v i) ≤ C * l2VecNorm v := by
    intro d lam v C hC hlam
    apply hl2_le_of_sq _ (mul_nonneg hC (hl2_nonneg v))
    have hterm : ∀ i : Fin d,
        (lam i * v i) ^ 2 ≤ C ^ 2 * (v i) ^ 2 := by
      intro i
      have hsq : (lam i) ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs (lam i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hlam i) 2
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
    have hleft : Statlib.HighDim.Vocabulary.l2NormSq (fun i => lam i * v i) ≤
        C ^ 2 * Statlib.HighDim.Vocabulary.l2NormSq v := by
      simp only [Statlib.HighDim.Vocabulary.l2NormSq]
      rw [Finset.mul_sum]
      exact hsum
    have hright : (C * l2VecNorm v) ^ 2 =
        C ^ 2 * Statlib.HighDim.Vocabulary.l2NormSq v := by
      rw [mul_pow, hl2_sq]
    rwa [hright]
  have htoE_norm : ∀ (v : Fin n → ℝ),
      l2VecNorm v = ‖Statlib.HighDim.Vocabulary.toEuclidean v‖ := by
    intro v
    have h := Statlib.HighDim.Geometry.l2NormSq_sub_toEuclidean_eq_norm_sq
      v (0 : Fin n → ℝ)
    have hnormSq : Statlib.HighDim.Vocabulary.l2NormSq v =
        ‖Statlib.HighDim.Vocabulary.toEuclidean v‖ ^ 2 := by
      simpa [Statlib.HighDim.Vocabulary.toEuclidean] using h
    unfold l2VecNorm
    rw [hnormSq, Real.sqrt_sq (norm_nonneg _)]
  have hn_pos : 0 < n := by omega
  haveI hfin_nonempty : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have hcol_le_norm : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n),
      l2VecNorm (fun i => M i j) ≤ ‖M‖ := by
    intro M j
    rw [htoE_norm]
    let ej : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.basisFun (Fin n) ℝ) j
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) |>.toFun M
    have hej_norm : ‖ej‖ = 1 := by
      dsimp only [ej]
      rw [EuclideanSpace.basisFun_apply]
      simp
    have hop := ContinuousLinearMap.le_opNorm L ej
    have hclm : ‖L‖ = ‖M‖ := by
      dsimp only [L]
      exact Statlib.StatFoundation.Convergence.matrix_toEuclideanCLM_norm_eq_l2_opNorm_real M
    rw [hej_norm, mul_one, hclm] at hop
    have heq : L ej =
        Statlib.HighDim.Vocabulary.toEuclidean (fun i => M i j) := by
      change (Matrix.toEuclideanLin M) ej = WithLp.toLp 2 (fun i => M i j)
      rw [Matrix.toEuclideanLin_apply]
      congr 1
      funext i
      simp [Matrix.mulVec, ej, EuclideanSpace.basisFun_apply]
    rwa [heq] at hop
  have hrow_le_opNorm : ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.IsHermitian → ∀ i : Fin n,
      l2VecNorm (fun j => M i j) ≤ Statlib.HighDim.MatrixAnalysis.opNorm M := by
    intro M hM i
    have hMt : M.transpose = M := by
      ext a b
      exact hM.apply a b
    have hcol := hcol_le_norm M.transpose i
    have hleft : (fun a => M.transpose a i) = (fun j => M i j) := rfl
    rw [hleft] at hcol
    have hnorm : ‖M.transpose‖ = ‖M‖ := by rw [hMt]
    rw [hnorm] at hcol
    rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2 M]
    exact hcol
  have hrow_le_two : ∀ {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) (i : Fin a),
      l2VecNorm (fun j => X i j) ≤ twoToInfNorm X := by
    intro a b X i
    unfold twoToInfNorm
    have hbdd : BddAbove (Set.range
        (fun t : Fin a => l2VecNorm (fun j : Fin b => X t j))) := by
      refine ⟨∑ t : Fin a, l2VecNorm (fun j : Fin b => X t j), ?_⟩
      rintro _ ⟨t, rfl⟩
      exact Finset.single_le_sum
        (fun u _ => hl2_nonneg (fun j : Fin b => X u j)) (Finset.mem_univ t)
    exact le_ciSup hbdd i
  have htwo_le : ∀ {b : ℕ} (X : Matrix (Fin n) (Fin b) ℝ) {c : ℝ},
      (∀ i : Fin n, l2VecNorm (fun j => X i j) ≤ c) → twoToInfNorm X ≤ c := by
    intro b X c h
    unfold twoToInfNorm
    exact ciSup_le (fun i => h i)
  have htwo_add_le : ∀ {b : ℕ} (X Y : Matrix (Fin n) (Fin b) ℝ),
      twoToInfNorm (X + Y) ≤ twoToInfNorm X + twoToInfNorm Y := by
    intro b X Y
    apply htwo_le
    intro i
    calc l2VecNorm (fun j => (X + Y) i j)
        = l2VecNorm (fun j => X i j + Y i j) := by
          simp only [Matrix.add_apply]
      _ ≤ l2VecNorm (fun j => X i j) + l2VecNorm (fun j => Y i j) :=
          hl2_add_le _ _
      _ ≤ twoToInfNorm X + twoToInfNorm Y :=
          add_le_add (hrow_le_two X i) (hrow_le_two Y i)
  have htwo_nonneg_of_pos : ∀ {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ),
      0 < a → 0 ≤ twoToInfNorm X := by
    intro a b X ha
    let i : Fin a := ⟨0, ha⟩
    exact le_trans (hl2_nonneg (fun j : Fin b => X i j)) (hrow_le_two X i)
  have hB_nonneg : 0 ≤ B := by
    simpa [B] using htwo_nonneg_of_pos Astar hn_pos
  have hS_nonneg : 0 ≤ S := by
    simpa [S] using htwo_nonneg_of_pos Ustar hn_pos
  have hM_nonneg : 0 ≤ M := by
    simpa [M] using htwo_nonneg_of_pos (U * H) hn_pos
  have hAminus : (A - Astar).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    have h1 : A j i = A i j := by simpa using hA.apply i j
    have h2 : Astar j i = Astar i j := by simpa using hAstar.apply i j
    simp [Matrix.sub_apply, h1, h2]
  have hAstarUstar : Astar * Ustar = Ustar * LamStar := by
    ext i k
    let j : Fin n := ⟨s + k.1, by have hk := k.2; omega⟩
    have hb : hAstar.eigenvectorBasis (eigenOrderPerm Astar hAstar j) =
        sortedEigenvectorBasis Astar hAstar j := by
      dsimp only [sortedEigenvectorBasis]
      rw [OrthonormalBasis.reindex_apply]
      simp
    have heig : Astar.mulVec
          (fun t => (sortedEigenvectorBasis Astar hAstar j).ofLp t) =
        sortedEigenvalues Astar hAstar j •
          (fun t => (sortedEigenvectorBasis Astar hAstar j).ofLp t) := by
      have h := hAstar.mulVec_eigenvectorBasis (eigenOrderPerm Astar hAstar j)
      rw [hb] at h
      simpa [sortedEigenvalues] using h
    calc (Astar * Ustar) i k
        = (Astar.mulVec
            (fun t => (sortedEigenvectorBasis Astar hAstar j).ofLp t)) i := by
          simp [Ustar, eigenBlock, j, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      _ = (sortedEigenvalues Astar hAstar j *
            (sortedEigenvectorBasis Astar hAstar j).ofLp i) := by
          rw [heig]
          rfl
      _ = sortedEigenvalues Astar hAstar j * Ustar i k := by
          simp [Ustar, eigenBlock, j]
      _ = (Ustar * LamStar) i k := by
          rw [Matrix.mul_apply, Finset.sum_eq_single k]
          · simp [LamStar, eigenBlockDiag, Matrix.diagonal, lamStar, j, mul_comm]
          · intro t _ htk
            simp [LamStar, eigenBlockDiag, Matrix.diagonal, htk]
          · intro hk
            simp at hk
  have hAbsMax_eq : absEigMax lamStar hsr = kappa * Delta := by
    have hD : deltaStar lamStar hr hsr ≠ 0 := by
      simpa [Delta] using ne_of_gt hDelta'
    change absEigMax lamStar hsr =
      (absEigMax lamStar hsr / deltaStar lamStar hr hsr) * deltaStar lamStar hr hsr
    rw [div_mul_cancel₀ _ hD]
  have hAstarUstar_row : ∀ m : Fin n,
      l2VecNorm (fun k => (Astar * Ustar) m k) ≤ kappa * Delta * S := by
    intro m
    have hfun : (fun k : Fin r => (Astar * Ustar) m k) =
        (fun k : Fin r =>
          (fun q : Fin r => lamStar ⟨s + q.1, by have hq := q.2; omega⟩) k *
            Ustar m k) := by
      funext k
      have hEq := congrFun (congrFun hAstarUstar m) k
      rw [hEq, Matrix.mul_apply, Finset.sum_eq_single k]
      · simp [LamStar, eigenBlockDiag, Matrix.diagonal, mul_comm]
      · intro t _ htk
        simp [LamStar, eigenBlockDiag, Matrix.diagonal, htk]
      · intro hk
        simp at hk
    rw [hfun]
    have hC : 0 ≤ kappa * Delta := mul_nonneg hkappa_nonneg (le_of_lt hDelta')
    have hlam : ∀ k : Fin r,
        |(fun q : Fin r => lamStar ⟨s + q.1, by have hq := q.2; omega⟩) k| ≤
          kappa * Delta := by
      intro k
      have hk : fAbs k ≤ absEigMax lamStar hsr := le_ciSup hfAbs_bddAbove k
      simpa [fAbs, hAbsMax_eq] using hk
    calc l2VecNorm (fun k : Fin r =>
          (fun q : Fin r => lamStar ⟨s + q.1, by have hq := q.2; omega⟩) k *
            Ustar m k)
        ≤ (kappa * Delta) * l2VecNorm (fun k : Fin r => Ustar m k) :=
          hl2_diag_le _ _ hC hlam
      _ ≤ (kappa * Delta) * S :=
          mul_le_mul_of_nonneg_left (hrow_le_two Ustar m) hC
  have hrow_Aminus_le : ∀ m : Fin n,
      l2VecNorm (fun j => (A - Astar) m j) ≤ gamma * Delta := by
    intro m
    exact le_trans (hrow_le_opNorm (A - Astar) hAminus m) hEop'
  have hrow_Astar_le : ∀ m : Fin n,
      l2VecNorm (fun j => Astar m j) ≤ gamma * Delta := by
    intro m
    exact le_trans (hrow_le_two Astar m) hBle'
  have hrow_A_le : ∀ m : Fin n,
      l2VecNorm (fun j => A m j) ≤ 2 * gamma * Delta := by
    intro m
    have hfun : (fun j : Fin n => A m j) =
        (fun j : Fin n => (A - Astar) m j + Astar m j) := by
      funext j
      simp [Matrix.sub_apply]
    rw [hfun]
    calc l2VecNorm (fun j : Fin n => (A - Astar) m j + Astar m j)
        ≤ l2VecNorm (fun j => (A - Astar) m j) + l2VecNorm (fun j => Astar m j) :=
          hl2_add_le _ _
      _ ≤ gamma * Delta + gamma * Delta :=
          add_le_add (hrow_Aminus_le m) (hrow_Astar_le m)
      _ = 2 * gamma * Delta := by ring
  have hA_two_le : twoToInfNorm A ≤ 2 * gamma * Delta :=
    htwo_le A hrow_A_le
  have hAUstar_row : ∀ m : Fin n,
      l2VecNorm (fun k => (A * Ustar) m k) ≤ Delta * (kappa + p) * S := by
    intro m
    have hmat : A * Ustar = Astar * Ustar + (A - Astar) * Ustar := by
      rw [Matrix.sub_mul]
      abel
    have hfun : (fun k : Fin r => (A * Ustar) m k) =
        (fun k : Fin r => (Astar * Ustar) m k +
          ((A - Astar) * Ustar) m k) := by
      funext k
      rw [hmat]
      simp [Matrix.add_apply]
    rw [hfun]
    calc l2VecNorm (fun k : Fin r => (Astar * Ustar) m k +
          ((A - Astar) * Ustar) m k)
        ≤ l2VecNorm (fun k => (Astar * Ustar) m k) +
            l2VecNorm (fun k => ((A - Astar) * Ustar) m k) :=
          hl2_add_le _ _
      _ ≤ kappa * Delta * S + Delta * p * S := by
          refine add_le_add (hAstarUstar_row m) ?_
          exact le_trans (hrow_le_two ((A - Astar) * Ustar) m) hEUle'
      _ = Delta * (kappa + p) * S := by ring
  let Rpt : ℝ := 6 * gamma * B + Delta * q * (4 * kappa * M + 6 * S)
  classical
  choose Um hRest using hpoint
  choose hm hProps using hRest
  let Am0 : Fin n → Matrix (Fin n) (Fin n) ℝ := fun m =>
    PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported.leaveOneOut A m
  let Ucan : ∀ m : Fin n, Matrix (Fin n) (Fin r) ℝ := fun m =>
    eigenBlock (Am0 m) (hm m) hsr
  let Wm : ∀ m : Fin n, Matrix (Fin n) (Fin r) ℝ := fun m =>
    Um m * ((Um m).transpose * Ustar)
  let Wc : ∀ m : Fin n, Matrix (Fin n) (Fin r) ℝ := fun m =>
    Ucan m * ((Ucan m).transpose * Ustar)
  have hId : ∀ m : Fin n,
      Wm m = Wc m ∧ (Um m) * (Um m).transpose = (Ucan m) * (Ucan m).transpose := by
    intro m
    have hUm0 : (Um m).transpose * Um m = (1 : Matrix (Fin r) (Fin r) ℝ) := (hProps m).1
    have hEig0 : Am0 m * Um m =
        Um m * eigenBlockDiag (sortedEigenvalues (Am0 m) (hm m)) hsr := (hProps m).2.1
    have hres := leave_one_out_projection_identification_c31bb23c
      n r s hr hsr A Astar hA hAstar gamma hgamma
      hDelta' hBle' hEop' h32kgamma m (Um m) hUm0 (hm m) hEig0 (hm m)
    simpa [Wm, Wc, Ucan] using hres
  have hCanRow : ∀ m : Fin n,
      l2VecNorm (fun k => (A * (Wc m - Ustar)) m k) ≤ Rpt := by
    intro m
    have hbound : l2VecNorm (fun k : Fin r => ∑ i : Fin n,
        A i m * (Wm m - Ustar) i k) ≤ Rpt := (hProps m).2.2
    have hfun : (fun k : Fin r => (A * (Wc m - Ustar)) m k) =
        (fun k : Fin r => ∑ i : Fin n, A i m * (Wm m - Ustar) i k) := by
      funext k
      rw [← (hId m).1]
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      have hsym : A m i = A i m := by simpa using hA.apply i m
      simp [Matrix.sub_apply, hsym]
    rw [hfun]
    exact hbound
  have hgammaBar_le : Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) /
      deltaStar lamStar hr hsr ≤ 1 / 10 := by
    rw [div_le_iff₀ (by simpa [Delta] using hDelta')]
    have hgam10 : gamma ≤ 1 / 10 := by linarith
    calc Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar)
        ≤ gamma * Delta := hEop'
      _ ≤ (1 / 10) * Delta := mul_le_mul_of_nonneg_right hgam10 (le_of_lt hDelta')
  have hD0 := PaperProofTasks.job_paper_225a90fc335844d5a48ce223131863dc.Statlib.Imported.paper_225a90fc335844d5a48ce223131863dc
    n r s hr hsr A Astar hA hAstar hDelta' hgammaBar_le
  have hD2 := PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported.paper_01725069aa64418d833e0b5ace065c5c
    n r s hr hsr A hA Astar hAstar gamma hDelta' hBle' h32kgamma hEop'
  have hD2B10 : ∀ m : Fin n,
      l2VecNorm (fun k => (A * (U * H - Wc m)) m k) ≤
        3 * kappa * twoToInfNorm A * l2VecNorm (fun k => (U * H) m k) := by
    intro m
    have h := hD2.2.1 m
    simpa [Wc, Ucan, Am0, Matrix.mul_apply,
      PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported.rowMatMul,
      PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported.rowOf] using h
  have hD2B11 : ∀ m : Fin n,
      l2VecNorm (fun k => (U * H) m k) ≤
        (4 / Delta) * (l2VecNorm (fun k => (A * Ustar) m k) +
          l2VecNorm (fun k => (A * (Wc m - Ustar)) m k)) := by
    intro m
    have h := hD2.2.2.1 m
    simpa [Delta, Wc, Ucan, Am0, Matrix.mul_apply,
      PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported.rowMatMul,
      PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported.rowOf] using h
  have hB10row : ∀ m : Fin n,
      l2VecNorm (fun k => (A * (U * H - Wc m)) m k) ≤
        6 * kappa * gamma * Delta * l2VecNorm (fun k => (U * H) m k) := by
    intro m
    have h3k : 0 ≤ 3 * kappa := by linarith
    have hcoef : 3 * kappa * twoToInfNorm A ≤ 6 * kappa * gamma * Delta := by
      calc 3 * kappa * twoToInfNorm A
          ≤ 3 * kappa * (2 * gamma * Delta) :=
            mul_le_mul_of_nonneg_left hA_two_le h3k
        _ = 6 * kappa * gamma * Delta := by ring
    exact le_trans (hD2B10 m)
      (mul_le_mul_of_nonneg_right hcoef (hl2_nonneg _))
  have hAUminus_row : ∀ m : Fin n,
      l2VecNorm (fun k => (A * (U * H - Ustar)) m k) ≤
        6 * kappa * gamma * Delta * l2VecNorm (fun k => (U * H) m k) + Rpt := by
    intro m
    have hsplit : A * (U * H - Ustar) =
        A * (U * H - Wc m) + A * (Wc m - Ustar) := by
      rw [← Matrix.mul_add]
      congr 1
      abel
    have hfun : (fun k : Fin r => (A * (U * H - Ustar)) m k) =
        (fun k : Fin r => (A * (U * H - Wc m)) m k +
          (A * (Wc m - Ustar)) m k) := by
      funext k
      rw [hsplit]
      simp [Matrix.add_apply]
    rw [hfun]
    calc l2VecNorm (fun k : Fin r => (A * (U * H - Wc m)) m k +
          (A * (Wc m - Ustar)) m k)
        ≤ l2VecNorm (fun k => (A * (U * H - Wc m)) m k) +
            l2VecNorm (fun k => (A * (Wc m - Ustar)) m k) :=
          hl2_add_le _ _
      _ ≤ 6 * kappa * gamma * Delta * l2VecNorm (fun k => (U * H) m k) + Rpt :=
          add_le_add (hB10row m) (hCanRow m)
  have hQrow : ∀ m : Fin n,
      l2VecNorm (fun k => (U * H - firstOrder) m k) ≤
        6 * gamma * (kappa + p) * S + 12 * gamma * B / Delta +
          12 * kappa * (gamma + q) * M + 12 * q * S := by
    intro m
    have hDstar : 0 < deltaStar lamStar hr hsr := by simpa [Delta] using hDelta'
    have hgb_le_gam : Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) /
        deltaStar lamStar hr hsr ≤ gamma := by
      rw [div_le_iff₀ hDstar]
      exact hEop'
    have hdiv2 : (Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) /
          deltaStar lamStar hr hsr) / deltaStar lamStar hr hsr ≤ gamma / Delta :=
      div_le_div_of_nonneg_right hgb_le_gam (le_of_lt hDstar)
    have hcoef1 : 6 * (Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) /
          deltaStar lamStar hr hsr) / deltaStar lamStar hr hsr ≤
        6 * gamma / Delta := by
      have h := mul_le_mul_of_nonneg_left hdiv2 (by norm_num : (0 : ℝ) ≤ 6)
      ring_nf at h ⊢
      exact h
    have hc1_nonneg : 0 ≤ 6 * gamma / Delta :=
      div_nonneg (mul_nonneg (by norm_num) hgamma) (le_of_lt hDelta')
    have hterm1 : (6 * (Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) /
          deltaStar lamStar hr hsr) / deltaStar lamStar hr hsr) *
          l2VecNorm (fun k => (A * Ustar) m k) ≤
        6 * gamma * (kappa + p) * S := by
      calc (6 * (Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) /
            deltaStar lamStar hr hsr) / deltaStar lamStar hr hsr) *
            l2VecNorm (fun k => (A * Ustar) m k)
          ≤ (6 * gamma / Delta) * l2VecNorm (fun k => (A * Ustar) m k) :=
            mul_le_mul_of_nonneg_right hcoef1 (hl2_nonneg _)
        _ ≤ (6 * gamma / Delta) * (Delta * (kappa + p) * S) :=
            mul_le_mul_of_nonneg_left (hAUstar_row m) hc1_nonneg
        _ = 6 * gamma * (kappa + p) * S := by
            field_simp [ne_of_gt hDelta']
    have hc2_nonneg : 0 ≤ (2 : ℝ) / Delta :=
      div_nonneg (by norm_num) (le_of_lt hDelta')
    have hterm2base := mul_le_mul_of_nonneg_left (hAUminus_row m) hc2_nonneg
    have hterm2R : ((2 : ℝ) / Delta) *
        (6 * kappa * gamma * Delta * l2VecNorm (fun k => (U * H) m k) + Rpt) =
        12 * kappa * gamma * l2VecNorm (fun k => (U * H) m k) +
          12 * gamma * B / Delta + 8 * kappa * q * M + 12 * q * S := by
      simp only [Rpt]
      field_simp [ne_of_gt hDelta']
      ring
    have hterm2 : ((2 : ℝ) / Delta) *
        l2VecNorm (fun k => (A * (U * H - Ustar)) m k) ≤
        12 * kappa * gamma * l2VecNorm (fun k => (U * H) m k) +
          12 * gamma * B / Delta + 8 * kappa * q * M + 12 * q * S := by
      rw [← hterm2R]
      exact hterm2base
    have hA9 := (hD0 m).2
    have hrowUH_le_M : l2VecNorm (fun k => (U * H) m k) ≤ M :=
      le_trans (hrow_le_two (U * H) m) le_rfl
    have hrowUH_le_M' : l2VecNorm (fun k => (U * H) m k) ≤ M := by
      simpa [M] using hrow_le_two (U * H) m
    have hkg_nonneg : 0 ≤ kappa * gamma := mul_nonneg hkappa_nonneg hgamma
    have hMstep1 : 12 * kappa * gamma * l2VecNorm (fun k => (U * H) m k) ≤
        12 * kappa * gamma * M :=
      mul_le_mul_of_nonneg_left hrowUH_le_M' (by linarith)
    have hMstep2 : 8 * kappa * q * M ≤ 12 * kappa * q * M := by
      have hkq_nonneg : 0 ≤ kappa * q := mul_nonneg hkappa_nonneg hq_nonneg
      nlinarith
    calc l2VecNorm (fun k => (U * H - firstOrder) m k)
        ≤ (6 * (Statlib.HighDim.MatrixAnalysis.opNorm (A - Astar) /
              deltaStar lamStar hr hsr) / deltaStar lamStar hr hsr) *
              l2VecNorm (fun k => (A * Ustar) m k) +
            ((2 : ℝ) / Delta) *
              l2VecNorm (fun k => (A * (U * H - Ustar)) m k) := hA9
      _ ≤ 6 * gamma * (kappa + p) * S +
            12 * kappa * gamma * l2VecNorm (fun k => (U * H) m k) +
            12 * gamma * B / Delta + 8 * kappa * q * M + 12 * q * S := by
            linarith [hterm1, hterm2]
      _ ≤ 6 * gamma * (kappa + p) * S + 12 * gamma * B / Delta +
            12 * kappa * (gamma + q) * M + 12 * q * S := by
            nlinarith [hMstep1, hMstep2]
  have hQ_raw : twoToInfNorm (U * H - firstOrder) ≤
      6 * gamma * (kappa + p) * S + 12 * gamma * B / Delta +
        12 * kappa * (gamma + q) * M + 12 * q * S := by
    apply htwo_le
    exact hQrow
  have hMrow : ∀ m : Fin n,
      l2VecNorm (fun k => (U * H) m k) ≤
        4 * (kappa + p) * S + 24 * gamma * B / Delta +
          16 * kappa * q * M + 24 * q * S := by
    intro m
    have hc4_nonneg : 0 ≤ (4 : ℝ) / Delta :=
      div_nonneg (by norm_num) (le_of_lt hDelta')
    have hsum : l2VecNorm (fun k => (A * Ustar) m k) +
        l2VecNorm (fun k => (A * (Wc m - Ustar)) m k) ≤
        Delta * (kappa + p) * S + Rpt :=
      add_le_add (hAUstar_row m) (hCanRow m)
    have hmul := mul_le_mul_of_nonneg_left hsum hc4_nonneg
    have heq : ((4 : ℝ) / Delta) *
        (Delta * (kappa + p) * S + Rpt) =
        4 * (kappa + p) * S + 24 * gamma * B / Delta +
          16 * kappa * q * M + 24 * q * S := by
      simp only [Rpt]
      field_simp [ne_of_gt hDelta']
      ring
    calc l2VecNorm (fun k => (U * H) m k)
        ≤ ((4 : ℝ) / Delta) * (l2VecNorm (fun k => (A * Ustar) m k) +
            l2VecNorm (fun k => (A * (Wc m - Ustar)) m k)) := hD2B11 m
      _ ≤ ((4 : ℝ) / Delta) * (Delta * (kappa + p) * S + Rpt) := hmul
      _ = 4 * (kappa + p) * S + 24 * gamma * B / Delta +
            16 * kappa * q * M + 24 * q * S := heq
  have hM_raw : M ≤
      4 * (kappa + p) * S + 24 * gamma * B / Delta +
        16 * kappa * q * M + 24 * q * S := by
    apply htwo_le
    exact hMrow
  have hM_final : M ≤ 56 * (kappa + p) * S + 48 * gamma * B / Delta := by
    have hcoef16 : 16 * kappa * q ≤ 1 / 2 := by nlinarith [hkq_le]
    have hmul := mul_le_mul_of_nonneg_right hcoef16 hM_nonneg
    have hM_raw2 : M ≤
        4 * (kappa + p) * S + 24 * gamma * B / Delta +
          (1 / 2) * M + 24 * q * S := by
      calc M ≤ 4 * (kappa + p) * S + 24 * gamma * B / Delta +
            16 * kappa * q * M + 24 * q * S := hM_raw
        _ ≤ 4 * (kappa + p) * S + 24 * gamma * B / Delta +
              (1 / 2) * M + 24 * q * S := by
            gcongr
    have hM_solved : M ≤
        8 * (kappa + p) * S + 48 * gamma * B / Delta + 48 * q * S := by
      have hsub := add_le_add_right hM_raw2 (-((1 / 2) * M))
      ring_nf at hsub
      have hdouble := mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 2)
      ring_nf at hdouble
      convert hdouble using 1 <;> ring
    have hqK : q ≤ kappa + p := by linarith [hq_le_p, hkappa_nonneg]
    have hKS_term : q * S ≤ (kappa + p) * S :=
      mul_le_mul_of_nonneg_right hqK hS_nonneg
    have hqKS : 48 * q * S ≤ 48 * (kappa + p) * S := by
      nlinarith [hKS_term]
    linarith [hM_solved, hqKS]
  have hMcoeff_nonneg : 0 ≤ 12 * kappa * (gamma + q) :=
    mul_nonneg (mul_nonneg (by norm_num) hkappa_nonneg)
      (add_nonneg hgamma hq_nonneg)
  have hMsubst : 12 * kappa * (gamma + q) * M ≤
      672 * kappa * (kappa + p) * (gamma + q) * S +
        576 * kappa * (gamma + q) * (gamma * B / Delta) := by
    have hmul := mul_le_mul_of_nonneg_left hM_final hMcoeff_nonneg
    calc 12 * kappa * (gamma + q) * M
        ≤ 12 * kappa * (gamma + q) *
            (56 * (kappa + p) * S + 48 * gamma * B / Delta) := hmul
      _ = 672 * kappa * (kappa + p) * (gamma + q) * S +
            576 * kappa * (gamma + q) * (gamma * B / Delta) := by ring
  have hgammaBDiv_nonneg : 0 ≤ gamma * B / Delta :=
    div_nonneg (mul_nonneg hgamma hB_nonneg) (le_of_lt hDelta')
  have hBcoef : 576 * kappa * (gamma + q) ≤ 36 := by nlinarith [hkgq_le]
  have hBextra : 576 * kappa * (gamma + q) * (gamma * B / Delta) ≤
      36 * (gamma * B / Delta) :=
    mul_le_mul_of_nonneg_right hBcoef hgammaBDiv_nonneg
  have hKS_nonneg : 0 ≤ (kappa + p) * S :=
    mul_nonneg hkappa_p_nonneg hS_nonneg
  have hgamma_le_kgq : gamma ≤ kappa * (gamma + q) := by
    have hκgq : (1 : ℝ) * (gamma + q) ≤ kappa * (gamma + q) :=
      mul_le_mul_of_nonneg_right hkappa_ge_one (add_nonneg hgamma hq_nonneg)
    nlinarith
  have hSextra1 : 6 * gamma * (kappa + p) * S ≤
      6 * kappa * (kappa + p) * (gamma + q) * S := by
    have h1 := mul_le_mul_of_nonneg_right hgamma_le_kgq hKS_nonneg
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 6)
    convert h2 using 1 <;> ring
  have hprod_ge_one : 1 ≤ kappa * (kappa + p) := by
    have h := mul_le_mul hkappa_ge_one hK_ge_one (by norm_num)
      (by linarith [hkappa_ge_one])
    simpa using h
  have hq_le_prod_gq : q ≤ kappa * (kappa + p) * (gamma + q) := by
    have h1 : gamma + q ≤ (kappa * (kappa + p)) * (gamma + q) := by
      have h := mul_le_mul_of_nonneg_right hprod_ge_one
        (add_nonneg hgamma hq_nonneg)
      simpa using h
    have hqle : q ≤ gamma + q := by linarith
    exact le_trans hqle h1
  have hSextra2 : 12 * q * S ≤
      12 * kappa * (kappa + p) * (gamma + q) * S := by
    have h1 := mul_le_mul_of_nonneg_right hq_le_prod_gq hS_nonneg
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 12)
    convert h2 using 1 <;> ring
  have hBsum : 12 * gamma * B / Delta +
      576 * kappa * (gamma + q) * (gamma * B / Delta) ≤ 48 * gamma * B / Delta := by
    have hstep : 12 * gamma * B / Delta +
        576 * kappa * (gamma + q) * (gamma * B / Delta) ≤
        12 * gamma * B / Delta + 36 * (gamma * B / Delta) :=
      add_le_add (le_refl (12 * gamma * B / Delta)) hBextra
    calc 12 * gamma * B / Delta +
          576 * kappa * (gamma + q) * (gamma * B / Delta)
        ≤ 12 * gamma * B / Delta + 36 * (gamma * B / Delta) := hstep
      _ = 48 * gamma * B / Delta := by ring
  have hcombine :
      6 * gamma * (kappa + p) * S + 12 * gamma * B / Delta +
          12 * kappa * (gamma + q) * M + 12 * q * S ≤
        690 * kappa * (kappa + p) * (gamma + q) * S +
          48 * gamma * B / Delta := by
    let P : ℝ :=
      (6 * kappa * (kappa + p) * (gamma + q) * S + 12 * gamma * B / Delta) +
      (672 * kappa * (kappa + p) * (gamma + q) * S +
        576 * kappa * (gamma + q) * (gamma * B / Delta))
    have h1 := add_le_add
      (add_le_add
        (add_le_add hSextra1 (le_refl (12 * gamma * B / Delta)))
        hMsubst)
      (le_refl (12 * q * S))
    have h2 := add_le_add (le_refl P) hSextra2
    have hP : P + 12 * kappa * (kappa + p) * (gamma + q) * S ≤
        690 * kappa * (kappa + p) * (gamma + q) * S +
          48 * gamma * B / Delta := by
      have hrewrite : P + 12 * kappa * (kappa + p) * (gamma + q) * S =
          690 * kappa * (kappa + p) * (gamma + q) * S +
            (12 * gamma * B / Delta +
              576 * kappa * (gamma + q) * (gamma * B / Delta)) := by
        simp only [P]
        ring
      rw [hrewrite]
      exact add_le_add
        (le_refl (690 * kappa * (kappa + p) * (gamma + q) * S)) hBsum
    calc 6 * gamma * (kappa + p) * S + 12 * gamma * B / Delta +
          12 * kappa * (gamma + q) * M + 12 * q * S
        ≤ 6 * kappa * (kappa + p) * (gamma + q) * S +
            12 * gamma * B / Delta +
            (672 * kappa * (kappa + p) * (gamma + q) * S +
              576 * kappa * (gamma + q) * (gamma * B / Delta)) +
            12 * q * S := by
            simpa [P, add_assoc] using h1
      _ ≤ P + 12 * kappa * (kappa + p) * (gamma + q) * S := by
            simpa [P, add_assoc] using h2
      _ ≤ 690 * kappa * (kappa + p) * (gamma + q) * S +
            48 * gamma * B / Delta := hP
  exact le_trans hQ_raw hcombine
  /- @proof-region region.target-node.session.082d7d44fbdcbafb end -/

end Statlib.Imported

