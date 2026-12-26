import Lean
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Vocabulary
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Base
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ProvedNodes.Node_3076262020_fab5e9c5_f1d88cdb
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ProvedNodes.Node_3997223219_9dd52211_f1999f9b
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
theorem leave_one_out_row_bound_4b9503ba : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A : Ω → Matrix (Fin n) (Fin n) ℝ)
    (hA_sym : ∀ ω, (A ω).IsHermitian)
    (hA_meas : ∀ i j : Fin n, Measurable (fun ω => A ω i j))
    (hA_int : ∀ i j : Fin n, Integrable (fun ω => A ω i j) μ)
    (Aleave : Fin n → Ω → Matrix (Fin n) (Fin n) ℝ)
    (hAleave : ∀ (m : Fin n) (ω : Ω) (i j : Fin n),
      Aleave m ω i j = if i = m ∨ j = m then (0 : ℝ) else A ω i j)
    (Uleave : Fin n → Ω → Matrix (Fin n) (Fin r) ℝ)
    (hUleave_meas : ∀ (m : Fin n) (i : Fin n) (k : Fin r),
      Measurable (fun ω : Ω => Uleave m ω i k))
    (hUleave_eigen : ∀ (m : Fin n) (ω : Ω),
      ∃ hAm : (Aleave m ω).IsHermitian,
        (Uleave m ω).transpose * Uleave m ω = (1 : Matrix (Fin r) (Fin r) ℝ) ∧
        Aleave m ω * Uleave m ω =
          Uleave m ω * eigenBlockDiag (sortedEigenvalues (Aleave m ω) hAm) hsr)
    (gamma : ℝ) (hgamma : 0 ≤ gamma)
    (phi : ℝ → ℝ)
    (hphi_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ phi x)
    (hphi_cont : ContinuousOn phi (Set.Ici (0 : ℝ)))
    (hphi_mono : MonotoneOn phi (Set.Ici (0 : ℝ)))
    (hphi_zero : phi 0 = 0)
    (hphi_ratio : AntitoneOn (fun x : ℝ => phi x / x) (Set.Ioi (0 : ℝ)))
    (delta1 : ℝ) (hdelta1 : 0 < delta1) (hdelta1_lt : delta1 < 1),
    let Astar : Matrix (Fin n) (Fin n) ℝ := matrixExpectation μ A
    let hAstar : Astar.IsHermitian := matrixExpectation_isHermitian μ A hA_sym
    let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
    let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
    let dStar : ℝ := deltaStar lamStar hr hsr
    let kappa : ℝ := kappaOf lamStar hr hsr
    (0 < dStar) →
    (twoToInfNorm Astar ≤ gamma * dStar) →
    rowColIndependence A μ →
    (32 * kappa * gamma ≤ 1) →
    (∀ (m : Fin n) (W : Matrix (Fin n) (Fin r) ℝ), W ≠ 0 →
      μ.real {ω : Ω |
        l2VecNorm (rowVecMul A Astar m W ω) ≤
          dStar * twoToInfNorm W *
            phi (Statlib.HighDim.MatrixAnalysis.frobeniusNorm W /
                 (Real.sqrt (n : ℝ) * twoToInfNorm W))}
        ≥ 1 - delta1 / (n : ℝ)) →
    ∃ R : Set Ω, (1 - delta1 ≤ μ.real R) ∧
      ∀ (ω : Ω), ω ∈ R →
        Statlib.HighDim.MatrixAnalysis.opNorm (A ω - Astar) ≤ gamma * dStar →
        ∀ m : Fin n,
          let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock (A ω) (hA_sym ω) hsr
          let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
          let Hm : Matrix (Fin r) (Fin r) ℝ := (Uleave m ω).transpose * Ustar
          let Vm : Matrix (Fin n) (Fin r) ℝ := Uleave m ω * Hm - Ustar
          l2VecNorm
              (rowVecMul A (0 : Matrix (Fin n) (Fin n) ℝ) m Vm ω) ≤
            6 * gamma * twoToInfNorm Astar +
              dStar * phi gamma *
                (4 * kappa * twoToInfNorm (U * H) +
                 6 * twoToInfNorm Ustar) := by
  /- @proof-region region.target-node.session.ffc1a99d20b61171 begin -/
  intro Ω _instΩ μ _instμ n r s hr hsr A hA_sym hA_meas hA_int
    Aleave hAleave Uleave hUleave_meas hUleave_eigen
    gamma hgamma phi hphi_nonneg hphi_cont hphi_mono hphi_zero hphi_ratio
    delta1 hdelta1 hdelta1_lt
  dsimp only
  intro hdStar hAstar_bound h_indep h_small h_conc
  set Astar : Matrix (Fin n) (Fin n) ℝ := matrixExpectation μ A
  let hAstar : Astar.IsHermitian := matrixExpectation_isHermitian μ A hA_sym
  set lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
  set Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
  set dStar : ℝ := deltaStar lamStar hr hsr
  set kappa : ℝ := kappaOf lamStar hr hsr
  let lo : Fin n → Ω → Matrix (Fin n) (Fin n) ℝ :=
    fun m ω => PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported.leaveOneOut (A ω) m
  have hlo_def : ∀ (m : Fin n) (ω : Ω), lo m ω = Aleave m ω := by
    intro m ω
    ext i j
    simp [lo, PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported.leaveOneOut,
      hAleave]
  have hdef1 : (eigenBlock Astar hAstar hsr : Matrix (Fin n) (Fin r) ℝ) =
      PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported.eigenBlock
        Astar hAstar hsr := rfl
  have hdef2 : twoToInfNorm Ustar =
      PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported.twoToInfNorm
        Ustar := rfl

  have hpertAleave_all : ∀ (ω : Ω),
      Statlib.HighDim.MatrixAnalysis.opNorm (A ω - Astar) ≤ gamma * dStar →
      ∀ m : Fin n,
        Statlib.HighDim.MatrixAnalysis.opNorm (Aleave m ω - Astar) ≤ dStar / 4 := by
      intro ω hE m
      have hMnonneg : 0 ≤ 4 * gamma * dStar := by positivity
      have hkappa_ge_one : 1 ≤ kappa := by
        have hminAbs : dStar ≤ absEigMin lamStar hsr := by
          simp only [dStar]
          unfold deltaStar
          split_ifs with hs0 hend
          · exact le_rfl
          · exact min_le_left _ _
          · exact min_le_left _ _
          · exact le_trans (min_le_left _ _) (min_le_left _ _)
        have hnonempty : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
        have hbddBelow : BddBelow (Set.range (fun k : Fin r =>
            |lamStar ⟨s + k.1, by have hk := k.2; omega⟩|)) :=
          (Set.finite_range _).bddBelow
        have hbddAbove : BddAbove (Set.range (fun k : Fin r =>
            |lamStar ⟨s + k.1, by have hk := k.2; omega⟩|)) :=
          (Set.finite_range _).bddAbove
        obtain ⟨k0⟩ := hnonempty
        have hle : absEigMin lamStar hsr ≤ absEigMax lamStar hsr := by
          have h1 : absEigMin lamStar hsr ≤
              |lamStar ⟨s + k0.1, by have hk := k0.2; omega⟩| := by
            simp only [absEigMin]
            exact ciInf_le hbddBelow k0
          have h2 : |lamStar ⟨s + k0.1, by have hk := k0.2; omega⟩| ≤
              absEigMax lamStar hsr := by
            simp only [absEigMax]
            exact le_ciSup hbddAbove k0
          exact le_trans h1 h2
        have hmax : dStar ≤ absEigMax lamStar hsr := le_trans hminAbs hle
        have hquot : dStar / dStar ≤ absEigMax lamStar hsr / dStar :=
          div_le_div_of_nonneg_right hmax hdStar.le
        simp only [kappa, kappaOf]
        rwa [div_self hdStar.ne'] at hquot
      have hgamma_le : gamma ≤ 1 / 32 := by
        have hkg : gamma ≤ kappa * gamma := by
          calc
            gamma = 1 * gamma := by ring
            _ ≤ kappa * gamma := mul_le_mul_of_nonneg_right hkappa_ge_one hgamma
        nlinarith
      have hMd : 4 * gamma * dStar ≤ dStar / 4 := by nlinarith
      let E : Matrix (Fin n) (Fin n) ℝ := Aleave m ω - Astar
      have hpoint : ∀ x : EuclideanSpace ℝ (Fin n),
          ‖(Matrix.toEuclideanLin E) x‖ ≤ (4 * gamma * dStar) * ‖x‖ := by
        intro x
        let v := x.ofLp
        let y : EuclideanSpace ℝ (Fin n) :=
          WithLp.toLp 2 (fun i : Fin n => if i = m then 0 else v i)
        have hy_norm_le : ‖y‖ ≤ ‖x‖ := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt ?_
          refine Finset.sum_le_sum ?_
          intro i _
          by_cases hi : i = m
          · have hyi : y.ofLp i = 0 := by simp [y, hi]
            rw [hyi, norm_zero]
            simpa using sq_nonneg ‖x.ofLp i‖
          · have hyi : y.ofLp i = v i := by simp [y, hi]
            rw [hyi]
        have hcoord_le : |v m| ≤ ‖x‖ := by
          have hsum : |v m| ^ 2 ≤ ∑ i : Fin n, ‖v i‖ ^ 2 := by
            simpa [Real.norm_eq_abs] using
              (Finset.single_le_sum (s := Finset.univ)
                (f := fun i : Fin n => ‖v i‖ ^ 2) (fun i _ => sq_nonneg ‖v i‖)
                (Finset.mem_univ m))
          have hxnorm : ‖x‖ ^ 2 = ∑ i : Fin n, ‖v i‖ ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg ‖v i‖))]
          have hs : |v m| ^ 2 ≤ ‖x‖ ^ 2 := by rwa [hxnorm]
          have h := Real.sqrt_le_sqrt hs
          simpa [Real.sqrt_sq_eq_abs] using h
        let Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
          fun u => WithLp.toLp 2 (fun i : Fin n => if i = m then 0 else u.ofLp i)
        have hQ_le : ∀ u : EuclideanSpace ℝ (Fin n), ‖Q u‖ ≤ ‖u‖ := by
          intro u
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt ?_
          refine Finset.sum_le_sum ?_
          intro i _
          by_cases hi : i = m
          · have hui : (Q u).ofLp i = 0 := by simp [Q, hi]
            rw [hui, norm_zero]
            simpa using sq_nonneg ‖u.ofLp i‖
          · have hui : (Q u).ofLp i = u.ofLp i := by simp [Q, hi]
            rw [hui]
        have hvec : (Matrix.toEuclideanLin E) x =
            Q ((Matrix.toEuclideanLin (A ω - Astar)) y) +
              (Q ((Matrix.toEuclideanLin Astar) y) - (Matrix.toEuclideanLin Astar) x) := by
          ext i
          change (∑ j : Fin n, (Aleave m ω i j - Astar i j) * v j) =
            (if i = m then 0 else
              ∑ j : Fin n, (A ω - Astar) i j * (if j = m then 0 else v j)) +
              ((if i = m then 0 else
                ∑ j : Fin n, Astar i j * (if j = m then 0 else v j)) -
                ∑ j : Fin n, Astar i j * v j)
          by_cases hi : i = m
          · simp [hi, hAleave]
          · simp only [if_neg hi]
            have hAle : ∀ j : Fin n,
                Aleave m ω i j = if j = m then 0 else A ω i j := by
              intro j
              rw [hAleave]
              simp [hi]
            have hLHSsum : (∑ j : Fin n, (Aleave m ω i j - Astar i j) * v j) =
                (∑ j : Fin n, (if j = m then 0 else A ω i j) * v j) -
                  ∑ j : Fin n, Astar i j * v j := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro j _
              rw [hAle j, sub_mul]
            have hfirst : (∑ j : Fin n, (A ω - Astar) i j * (if j = m then 0 else v j)) =
                (∑ j : Fin n, A ω i j * (if j = m then 0 else v j)) -
                  ∑ j : Fin n, Astar i j * (if j = m then 0 else v j) := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro j _
              rw [Matrix.sub_apply, sub_mul]
            have heqsum : (∑ j : Fin n, (if j = m then 0 else A ω i j) * v j) =
                ∑ j : Fin n, A ω i j * (if j = m then 0 else v j) := by
              apply Finset.sum_congr rfl
              intro j _
              by_cases hj : j = m <;> simp [hj]
            calc
              (∑ j : Fin n, (Aleave m ω i j - Astar i j) * v j) =
                  (∑ j : Fin n, (if j = m then 0 else A ω i j) * v j) -
                    ∑ j : Fin n, Astar i j * v j := hLHSsum
              _ = (∑ j : Fin n, A ω i j * (if j = m then 0 else v j)) -
                    ∑ j : Fin n, Astar i j * v j := by rw [heqsum]
              _ = ((∑ j : Fin n, A ω i j * (if j = m then 0 else v j)) -
                      ∑ j : Fin n, Astar i j * (if j = m then 0 else v j)) +
                    ((∑ j : Fin n, Astar i j * (if j = m then 0 else v j)) -
                      ∑ j : Fin n, Astar i j * v j) := by ring
              _ = (∑ j : Fin n, (A ω - Astar) i j * (if j = m then 0 else v j)) +
                    ((∑ j : Fin n, Astar i j * (if j = m then 0 else v j)) -
                      ∑ j : Fin n, Astar i j * v j) := by rw [← hfirst]
        let rvec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j : Fin n => Astar m j)
        have hrvec_norm : ‖rvec‖ = l2VecNorm (fun j : Fin n => Astar m j) := by
          simp [rvec, l2VecNorm, EuclideanSpace.norm_eq, Statlib.HighDim.Vocabulary.l2NormSq]
        have hrow_le : ‖rvec‖ ≤ twoToInfNorm Astar := by
          rw [hrvec_norm, twoToInfNorm]
          let f : Fin n → ℝ := fun i => l2VecNorm (fun j : Fin n => Astar i j)
          exact le_ciSup (f := f) (Set.finite_range f).bddAbove m
        have hTwo_nonneg : 0 ≤ twoToInfNorm Astar := le_trans (norm_nonneg rvec) hrow_le
        let e : EuclideanSpace ℝ (Fin n) :=
          WithLp.toLp 2 (fun i : Fin n => if i = m then (1 : ℝ) else 0)
        have he_norm : ‖e‖ = 1 := by
          rw [EuclideanSpace.norm_eq]
          norm_num [e]
        have hAstar_tr : Astar.transpose = Astar := by
          simpa [Matrix.IsHermitian] using hAstar
        have hS_e : (Matrix.toEuclideanLin Astar) e = rvec := by
          ext i
          have hsym : Astar i m = Astar m i := by
            exact (congrFun (congrFun hAstar_tr i) m).symm
          have hsum : (∑ j : Fin n, Astar i j * (if j = m then (1 : ℝ) else 0)) =
              Astar i m := by
            rw [Finset.sum_eq_single m]
            · simp
            · intro j _ hj
              simp [hj]
            · intro hm
              exact absurd (Finset.mem_univ m) hm
          rw [Matrix.toEuclideanLin_apply]
          change (∑ j : Fin n, Astar i j * (if j = m then (1 : ℝ) else 0)) = Astar m i
          rw [hsum, hsym]
        have hinner_coord : ((Matrix.toEuclideanLin Astar) y).ofLp m = inner ℝ rvec y := by
          rw [Matrix.toEuclideanLin_apply, PiLp.inner_apply]
          change (∑ j : Fin n, Astar m j * y.ofLp j) =
            ∑ j : Fin n, inner ℝ (Astar m j) (y.ofLp j)
          apply Finset.sum_congr rfl
          intro j _
          rw [RCLike.inner_apply, starRingEnd_apply]
          simp
          try ring
        have hSy_coord_abs : |((Matrix.toEuclideanLin Astar) y).ofLp m| ≤
            twoToInfNorm Astar * ‖y‖ := by
          rw [hinner_coord]
          calc
            |inner ℝ rvec y| ≤ ‖rvec‖ * ‖y‖ := abs_real_inner_le_norm rvec y
            _ ≤ twoToInfNorm Astar * ‖y‖ :=
              mul_le_mul_of_nonneg_right hrow_le (norm_nonneg y)
        have hPSy_vec : (Matrix.toEuclideanLin Astar) y -
            Q ((Matrix.toEuclideanLin Astar) y) =
              (((Matrix.toEuclideanLin Astar) y).ofLp m) • e := by
          ext i
          by_cases hi : i = m <;> simp [Q, e, hi]
        have hPSy_norm : ‖(Matrix.toEuclideanLin Astar) y -
            Q ((Matrix.toEuclideanLin Astar) y)‖ ≤ twoToInfNorm Astar * ‖x‖ := by
          rw [hPSy_vec, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
          calc
            |((Matrix.toEuclideanLin Astar) y).ofLp m| ≤ twoToInfNorm Astar * ‖y‖ := hSy_coord_abs
            _ ≤ twoToInfNorm Astar * ‖x‖ :=
              mul_le_mul_of_nonneg_left hy_norm_le hTwo_nonneg
        have hyx_vec : y - x = (-(v m)) • e := by
          ext i
          by_cases hi : i = m <;> simp [y, e, hi, v]
        have hSyx_norm : ‖(Matrix.toEuclideanLin Astar) y -
            (Matrix.toEuclideanLin Astar) x‖ ≤ twoToInfNorm Astar * ‖x‖ := by
          have hlin : (Matrix.toEuclideanLin Astar) y -
              (Matrix.toEuclideanLin Astar) x = (Matrix.toEuclideanLin Astar) (y - x) := by
            simp
          rw [hlin, hyx_vec, map_smul, norm_smul, Real.norm_eq_abs, hS_e]
          have habs : |-(v m)| = |v m| := by simp
          rw [habs]
          calc
            |v m| * ‖rvec‖ ≤ ‖x‖ * twoToInfNorm Astar :=
              mul_le_mul hcoord_le hrow_le (norm_nonneg rvec) (norm_nonneg x)
            _ = twoToInfNorm Astar * ‖x‖ := by ring
        have hfirst_bound : ‖Q ((Matrix.toEuclideanLin (A ω - Astar)) y)‖ ≤
            (gamma * dStar) * ‖x‖ := by
          have h1 := hQ_le ((Matrix.toEuclideanLin (A ω - Astar)) y)
          have h2 := Statlib.HighDim.MatrixAnalysis.opNorm_vec_le (A ω - Astar) y
          calc
            ‖Q ((Matrix.toEuclideanLin (A ω - Astar)) y)‖ ≤
                ‖(Matrix.toEuclideanLin (A ω - Astar)) y‖ := h1
            _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm (A ω - Astar) * ‖y‖ := h2
            _ ≤ (gamma * dStar) * ‖x‖ := by
              have hgd : 0 ≤ gamma * dStar := mul_nonneg hgamma hdStar.le
              exact le_trans (mul_le_mul_of_nonneg_right hE (norm_nonneg y))
                (mul_le_mul_of_nonneg_left hy_norm_le hgd)
        have hsecond_bound : ‖Q ((Matrix.toEuclideanLin Astar) y) -
            (Matrix.toEuclideanLin Astar) x‖ ≤
              2 * twoToInfNorm Astar * ‖x‖ := by
          have hrewrite : Q ((Matrix.toEuclideanLin Astar) y) -
              (Matrix.toEuclideanLin Astar) x =
              ((Matrix.toEuclideanLin Astar) y - (Matrix.toEuclideanLin Astar) x) -
                ((Matrix.toEuclideanLin Astar) y - Q ((Matrix.toEuclideanLin Astar) y)) := by
            abel
          rw [hrewrite]
          calc
            ‖((Matrix.toEuclideanLin Astar) y - (Matrix.toEuclideanLin Astar) x) -
                ((Matrix.toEuclideanLin Astar) y - Q ((Matrix.toEuclideanLin Astar) y))‖ ≤
                ‖(Matrix.toEuclideanLin Astar) y - (Matrix.toEuclideanLin Astar) x‖ +
                  ‖(Matrix.toEuclideanLin Astar) y - Q ((Matrix.toEuclideanLin Astar) y)‖ :=
              norm_sub_le _ _
            _ ≤ twoToInfNorm Astar * ‖x‖ + twoToInfNorm Astar * ‖x‖ := add_le_add hSyx_norm hPSy_norm
            _ = 2 * twoToInfNorm Astar * ‖x‖ := by ring
        calc
          ‖(Matrix.toEuclideanLin E) x‖ =
              ‖Q ((Matrix.toEuclideanLin (A ω - Astar)) y) +
                (Q ((Matrix.toEuclideanLin Astar) y) -
                  (Matrix.toEuclideanLin Astar) x)‖ := by rw [hvec]
          _ ≤ ‖Q ((Matrix.toEuclideanLin (A ω - Astar)) y)‖ +
                ‖Q ((Matrix.toEuclideanLin Astar) y) -
                  (Matrix.toEuclideanLin Astar) x‖ := norm_add_le _ _
          _ ≤ (gamma * dStar) * ‖x‖ + 2 * twoToInfNorm Astar * ‖x‖ :=
            add_le_add hfirst_bound hsecond_bound
          _ ≤ (gamma * dStar) * ‖x‖ + 2 * (gamma * dStar) * ‖x‖ := by
            apply add_le_add le_rfl
            have hgd : 0 ≤ gamma * dStar := mul_nonneg hgamma hdStar.le
            calc
              2 * twoToInfNorm Astar * ‖x‖ =
                  2 * (twoToInfNorm Astar * ‖x‖) := by ring
              _ ≤ 2 * ((gamma * dStar) * ‖x‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hAstar_bound (norm_nonneg x))
                  (by norm_num)
              _ = 2 * (gamma * dStar) * ‖x‖ := by ring
          _ ≤ (4 * gamma * dStar) * ‖x‖ := by
            have hgd : 0 ≤ gamma * dStar := mul_nonneg hgamma hdStar.le
            have hprod : 0 ≤ (gamma * dStar) * ‖x‖ := mul_nonneg hgd (norm_nonneg x)
            nlinarith
      have hclm : ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) E‖ ≤
          4 * gamma * dStar := by
        refine ContinuousLinearMap.opNorm_le_bound _ hMnonneg ?_
        intro x
        simpa [E] using hpoint x
      calc
        Statlib.HighDim.MatrixAnalysis.opNorm (Aleave m ω - Astar) =
            ‖E‖ := by rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
        _ = ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) E‖ :=
          Matrix.l2_opNorm_def E
        _ ≤ 4 * gamma * dStar := hclm
        _ ≤ dStar / 4 := hMd
  have hDet : ∀ (ω : Ω),
      Statlib.HighDim.MatrixAnalysis.opNorm (A ω - Astar) ≤ gamma * dStar →
      ∀ m : Fin n,
        (Uleave m ω * ((Uleave m ω).transpose * Ustar) - Ustar = 0 ∨
          l2VecNorm (rowVecMul A Astar m
            (Uleave m ω * ((Uleave m ω).transpose * Ustar) - Ustar) ω) ≤
            dStar * twoToInfNorm
              (Uleave m ω * ((Uleave m ω).transpose * Ustar) - Ustar) *
              phi (Statlib.HighDim.MatrixAnalysis.frobeniusNorm
                (Uleave m ω * ((Uleave m ω).transpose * Ustar) - Ustar) /
                (Real.sqrt (n : ℝ) * twoToInfNorm
                  (Uleave m ω * ((Uleave m ω).transpose * Ustar) - Ustar)))) →
        let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock (A ω) (hA_sym ω) hsr
        let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
        let Hm : Matrix (Fin r) (Fin r) ℝ := (Uleave m ω).transpose * Ustar
        let Vm : Matrix (Fin n) (Fin r) ℝ := Uleave m ω * Hm - Ustar
        l2VecNorm
            (rowVecMul A (0 : Matrix (Fin n) (Fin n) ℝ) m Vm ω) ≤
          6 * gamma * twoToInfNorm Astar +
            dStar * phi gamma *
              (4 * kappa * twoToInfNorm (U * H) +
               6 * twoToInfNorm Ustar) := by
    intro ω hE m hgood
    let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock (A ω) (hA_sym ω) hsr
    let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
    have hAlo_sym : (lo m ω).IsHermitian := by
      have hsym := (hUleave_eigen m ω).choose
      simpa [hlo_def m ω] using hsym
    let Um : Fin n → Matrix (Fin n) (Fin r) ℝ := fun k =>
      eigenBlock (lo k ω) (by
        have hsym := (hUleave_eigen k ω).choose
        simpa [hlo_def k ω] using hsym) hsr
    let Hm : Fin n → Matrix (Fin r) (Fin r) ℝ := fun k => (Um k).transpose * Ustar
    have hL := @PaperProofTasks.job_paper_01725069aa64418d833e0b5ace065c5c.Statlib.Imported.paper_01725069aa64418d833e0b5ace065c5c
      n r s hr hsr (A ω) (hA_sym ω) Astar hAstar gamma hdStar hAstar_bound h_small hE
    have hBddOp : BddAbove (Set.range (fun k : Fin n =>
        Statlib.HighDim.MatrixAnalysis.opNorm (Um k * Hm k - Ustar))) :=
      (Set.finite_range _).bddAbove
    have hBddTwo : BddAbove (Set.range (fun k : Fin n =>
        twoToInfNorm (Um k * Hm k - Ustar))) :=
      (Set.finite_range _).bddAbove
    have hOpV : Statlib.HighDim.MatrixAnalysis.opNorm (Um m * Hm m - Ustar) ≤ 6 * gamma :=
      le_trans (le_ciSup hBddOp m) hL.2.2.2.1
    have hTwoV : twoToInfNorm (Um m * Hm m - Ustar) ≤
        4 * kappa * twoToInfNorm (U * H) + twoToInfNorm Ustar :=
      le_trans (le_ciSup hBddTwo m) hL.2.2.2.2
    have hAm : (Aleave m ω).IsHermitian := (hUleave_eigen m ω).choose
    have hpertAleave := hpertAleave_all ω hE m
    have hspec := (hUleave_eigen m ω).choose_spec
    have hProjA : Uleave m ω * (Uleave m ω).transpose =
        eigenBlock (Aleave m ω) hAm hsr *
          (eigenBlock (Aleave m ω) hAm hsr).transpose := by
      refine eigenblock_projector_unique_perturbed_9dd52211
        n r s hr hsr (Aleave m ω) Astar hAm hAstar hdStar hpertAleave
        (Uleave m ω) hspec.1 hspec.2
    have block_congr : ∀ {M N : Matrix (Fin n) (Fin n) ℝ}
        (hMN : M = N) (hM : M.IsHermitian) (hN : N.IsHermitian),
        eigenBlock M hM hsr = eigenBlock N hN hsr := by
      intro M N hMN hM hN
      subst hMN
      rfl
    have hUmEq : Um m = eigenBlock (Aleave m ω) hAm hsr := by
      simp only [Um]
      exact block_congr (hlo_def m ω) _ hAm
    have hProj : Uleave m ω * (Uleave m ω).transpose = Um m * (Um m).transpose := by
      rw [hUmEq]
      exact hProjA
    have hVeq : Uleave m ω * ((Uleave m ω).transpose * Ustar) - Ustar =
        Um m * Hm m - Ustar := by
      have hmul : Uleave m ω * ((Uleave m ω).transpose * Ustar) = Um m * Hm m := by
        calc
          Uleave m ω * ((Uleave m ω).transpose * Ustar) =
              (Uleave m ω * (Uleave m ω).transpose) * Ustar := by
                rw [Matrix.mul_assoc]
          _ = (Um m * (Um m).transpose) * Ustar := by rw [hProj]
          _ = Um m * ((Um m).transpose * Ustar) := by rw [Matrix.mul_assoc]
      rw [hmul]
    let V : Matrix (Fin n) (Fin r) ℝ := Um m * Hm m - Ustar
    have hVnorm : Statlib.HighDim.MatrixAnalysis.opNorm V ≤ 6 * gamma := by
      simpa [V] using hOpV
    have hVtwo : twoToInfNorm V ≤ 4 * kappa * twoToInfNorm (U * H) + twoToInfNorm Ustar := by
      simpa [V] using hTwoV
    have hFdef_probe : Statlib.HighDim.MatrixAnalysis.frobeniusNorm V =
        Real.sqrt (∑ i : Fin n, ∑ j : Fin r, (V i j) ^ 2) := by
      simp [Statlib.HighDim.MatrixAnalysis.frobeniusNorm,
        Statlib.HighDim.Vocabulary.frobeniusNormSq]
    have norm_toLp_l2VecNorm : ∀ {d : ℕ} (z : Fin d → ℝ),
        ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖ = l2VecNorm z := by
      intro d z
      simp [l2VecNorm, EuclideanSpace.norm_eq, Statlib.HighDim.Vocabulary.l2NormSq]
    let aV : ℝ := twoToInfNorm V
    have haV_row_le : ∀ i : Fin n, l2VecNorm (fun j : Fin r => V i j) ≤ aV := by
      intro i
      let f : Fin n → ℝ := fun k => l2VecNorm (fun j : Fin r => V k j)
      exact le_ciSup (f := f) (Set.finite_range f).bddAbove i
    have haV_nonneg : 0 ≤ aV :=
      le_trans (Real.sqrt_nonneg _) (haV_row_le m)
    have hrow_sq : ∀ i : Fin n,
        (l2VecNorm (fun j : Fin r => V i j)) ^ 2 = ∑ j : Fin r, (V i j) ^ 2 := by
      intro i
      rw [l2VecNorm, Real.sq_sqrt]
      · simp [Statlib.HighDim.Vocabulary.l2NormSq]
      · exact Finset.sum_nonneg (fun j _ => sq_nonneg (V i j))
    have hF_le_sqrtn_a : Statlib.HighDim.MatrixAnalysis.frobeniusNorm V ≤
        Real.sqrt (n : ℝ) * aV := by
      rw [hFdef_probe]
      calc
        Real.sqrt (∑ i : Fin n, ∑ j : Fin r, (V i j) ^ 2) ≤
            Real.sqrt (∑ _i : Fin n, aV ^ 2) := by
          apply Real.sqrt_le_sqrt
          apply Finset.sum_le_sum
          intro i _
          rw [← hrow_sq i]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (haV_row_le i) 2
        _ = Real.sqrt ((n : ℝ) * aV ^ 2) := by simp [Finset.sum_const]
        _ = Real.sqrt (n : ℝ) * aV := by
          rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq_eq_abs, abs_of_nonneg haV_nonneg]
    have hV_entry_col_bound : ∀ j : Fin r,
        (∑ i : Fin n, (V i j) ^ 2) ≤
          (Statlib.HighDim.MatrixAnalysis.opNorm V) ^ 2 := by
      intro j
      let ej : EuclideanSpace ℝ (Fin r) :=
        WithLp.toLp 2 (fun l : Fin r => if l = j then (1 : ℝ) else 0)
      have hej_norm : ‖ej‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        norm_num [ej]
      have hcoord : ∀ i : Fin n,
          ((Matrix.toEuclideanLin V) ej).ofLp i = V i j := by
        intro i
        rw [Matrix.toEuclideanLin_apply]
        change (∑ l : Fin r, V i l * (if l = j then (1 : ℝ) else 0)) = V i j
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hl
          simp [hl]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      have hnorm_sq : ‖(Matrix.toEuclideanLin V) ej‖ ^ 2 =
          ∑ i : Fin n, (V i j) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt]
        · simp [hcoord]
        · exact Finset.sum_nonneg (fun i _ => sq_nonneg ‖((Matrix.toEuclideanLin V) ej).ofLp i‖)
      have hle := Statlib.HighDim.MatrixAnalysis.opNorm_vec_le V ej
      have hle' : ‖(Matrix.toEuclideanLin V) ej‖ ≤
          Statlib.HighDim.MatrixAnalysis.opNorm V := by
        simpa [hej_norm] using hle
      rw [← hnorm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hle' 2
    have hF_le_sqrtr_op : Statlib.HighDim.MatrixAnalysis.frobeniusNorm V ≤
        Real.sqrt (r : ℝ) * Statlib.HighDim.MatrixAnalysis.opNorm V := by
      rw [hFdef_probe]
      rw [Finset.sum_comm]
      calc
        Real.sqrt (∑ j : Fin r, ∑ i : Fin n, (V i j) ^ 2) ≤
            Real.sqrt (∑ _j : Fin r,
              (Statlib.HighDim.MatrixAnalysis.opNorm V) ^ 2) := by
          apply Real.sqrt_le_sqrt
          apply Finset.sum_le_sum
          intro j _
          exact hV_entry_col_bound j
        _ = Real.sqrt ((r : ℝ) * (Statlib.HighDim.MatrixAnalysis.opNorm V) ^ 2) := by
          simp [Finset.sum_const]
        _ = Real.sqrt (r : ℝ) * Statlib.HighDim.MatrixAnalysis.opNorm V := by
          rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq_eq_abs,
            abs_of_nonneg (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg V)]
    have hF_le_gamma : Statlib.HighDim.MatrixAnalysis.frobeniusNorm V ≤
        Real.sqrt (r : ℝ) * (6 * gamma) := by
      have hsqrt_nonneg : 0 ≤ Real.sqrt (r : ℝ) := Real.sqrt_nonneg _
      exact le_trans hF_le_sqrtr_op (mul_le_mul_of_nonneg_left hVnorm hsqrt_nonneg)
    have hUstar_orth : Ustar.transpose * Ustar = 1 := by
      ext k l
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.transpose_apply]
      let ik : Fin n := ⟨s + k.1, by have hk := k.2; omega⟩
      let il : Fin n := ⟨s + l.1, by have hl := l.2; omega⟩
      have horth := (orthonormal_iff_ite.mp
        (sortedEigenvectorBasis Astar hAstar).orthonormal) ik il
      rw [PiLp.inner_apply] at horth
      have hsum_eq : (∑ i : Fin n, Ustar i k * Ustar i l) =
          ∑ i : Fin n, inner ℝ
            (((sortedEigenvectorBasis Astar hAstar) ik).ofLp i)
            (((sortedEigenvectorBasis Astar hAstar) il).ofLp i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [Ustar, eigenBlock, RCLike.inner_apply]
        ring
      rw [hsum_eq, horth]
      by_cases hkl : k = l
      · subst l
        have : ik = il := rfl
        simp [this]
      · have hidx : ik ≠ il := by
          intro h
          apply hkl
          apply Fin.ext
          have hv := congrArg Fin.val h
          dsimp [ik, il] at hv
          omega
        simp [hkl, hidx]
    have hUstar_col_sq : ∀ j : Fin r, (∑ i : Fin n, (Ustar i j) ^ 2) = 1 := by
      intro j
      have hdiag := congrFun (congrFun hUstar_orth j) j
      rw [Matrix.mul_apply, Matrix.one_apply] at hdiag
      have hdiag' : (∑ i : Fin n, Ustar i j * Ustar i j) = 1 := by
        simpa using hdiag
      simpa [pow_two] using hdiag'
    have hn_pos : 0 < n := by
      have hrle : r ≤ n := le_trans (Nat.le_add_left r s) hsr
      omega
    let S : ℝ := twoToInfNorm Ustar
    have hS_row_le : ∀ i : Fin n, l2VecNorm (fun j : Fin r => Ustar i j) ≤ S := by
      intro i
      let f : Fin n → ℝ := fun k => l2VecNorm (fun j : Fin r => Ustar k j)
      exact le_ciSup (f := f) (Set.finite_range f).bddAbove i
    have hS_nonneg : 0 ≤ S := le_trans (Real.sqrt_nonneg _) (hS_row_le m)
    have hUstar_row_sq : ∀ i : Fin n,
        (l2VecNorm (fun j : Fin r => Ustar i j)) ^ 2 = ∑ j : Fin r, (Ustar i j) ^ 2 := by
      intro i
      rw [l2VecNorm, Real.sq_sqrt]
      · simp [Statlib.HighDim.Vocabulary.l2NormSq]
      · exact Finset.sum_nonneg (fun j _ => sq_nonneg (Ustar i j))
    have hFrobUstar_sq : (∑ i : Fin n, ∑ j : Fin r, (Ustar i j) ^ 2) = (r : ℝ) := by
      rw [Finset.sum_comm]
      simp [hUstar_col_sq]
    have hr_le_nS2 : (r : ℝ) ≤ (n : ℝ) * S ^ 2 := by
      rw [← hFrobUstar_sq]
      calc
        (∑ i : Fin n, ∑ j : Fin r, (Ustar i j) ^ 2) =
            ∑ i : Fin n, (l2VecNorm (fun j : Fin r => Ustar i j)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          exact (hUstar_row_sq i).symm
        _ ≤ ∑ _i : Fin n, S ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hS_row_le i) 2
        _ = (n : ℝ) * S ^ 2 := by simp [Finset.sum_const]
    have hsqrt_rn_le_S : Real.sqrt ((r : ℝ) / (n : ℝ)) ≤ S := by
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hquot : (r : ℝ) / (n : ℝ) ≤ S ^ 2 := by
        rw [div_le_iff₀ hnR]
        simpa [mul_comm] using hr_le_nS2
      have hsqrt := Real.sqrt_le_sqrt hquot
      simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hS_nonneg] using hsqrt
    let M : ℝ := twoToInfNorm (U * H)
    have hM_row_le : ∀ i : Fin n,
        l2VecNorm (fun j : Fin r => (U * H) i j) ≤ M := by
      intro i
      let f : Fin n → ℝ := fun k => l2VecNorm (fun j : Fin r => (U * H) k j)
      exact le_ciSup (f := f) (Set.finite_range f).bddAbove i
    have hM_nonneg : 0 ≤ M := le_trans (Real.sqrt_nonneg _) (hM_row_le m)
    have hAstar_row_le : ∀ i : Fin n,
        l2VecNorm (fun j : Fin n => Astar i j) ≤ twoToInfNorm Astar := by
      intro i
      let f : Fin n → ℝ := fun k => l2VecNorm (fun j : Fin n => Astar k j)
      exact le_ciSup (f := f) (Set.finite_range f).bddAbove i
    have hAstar_nonneg : 0 ≤ twoToInfNorm Astar :=
      le_trans (Real.sqrt_nonneg _) (hAstar_row_le m)
    have hkappa_nonneg : 0 ≤ kappa := by
      simp only [kappa, kappaOf]
      refine div_nonneg ?_ hdStar.le
      have hnonempty : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
      obtain ⟨k0⟩ := hnonempty
      have hbddAbove : BddAbove (Set.range (fun k : Fin r =>
          |lamStar ⟨s + k.1, by have hk := k.2; omega⟩|)) :=
        (Set.finite_range _).bddAbove
      have hle : |lamStar ⟨s + k0.1, by have hk := k0.2; omega⟩| ≤
          absEigMax lamStar hsr := by
        simp only [absEigMax]
        exact le_ciSup hbddAbove k0
      exact le_trans (abs_nonneg _) hle
    have hphi_gamma_nonneg : 0 ≤ phi gamma := hphi_nonneg gamma hgamma
    have haV_le : aV ≤ 4 * kappa * M + S := by
      simpa [aV, M, S] using hVtwo
    have hF_nonneg : 0 ≤ Statlib.HighDim.MatrixAnalysis.frobeniusNorm V := by
      rw [hFdef_probe]
      exact Real.sqrt_nonneg _
    have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := by
      apply Real.sqrt_pos.mpr
      exact_mod_cast hn_pos
    have hVzero_of_aVzero : aV = 0 → V = 0 := by
      intro ha0
      ext i j
      have hri := haV_row_le i
      have hrow0 : l2VecNorm (fun k : Fin r => V i k) = 0 :=
        le_antisymm (by simpa [ha0] using hri) (Real.sqrt_nonneg _)
      have hsqsum : (∑ k : Fin r, (V i k) ^ 2) = 0 := by
        rw [← hrow_sq i, hrow0]
        simp
      have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin r)), 0 ≤ (V i k) ^ 2 :=
        fun k _ => sq_nonneg _
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsqsum j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hterm
    by_cases ha0 : aV = 0
    · have hVzero : V = 0 := hVzero_of_aVzero ha0
      have hleft0 : l2VecNorm
          (rowVecMul A (0 : Matrix (Fin n) (Fin n) ℝ) m V ω) = 0 := by
        simp [rowVecMul, hVzero, l2VecNorm, Statlib.HighDim.Vocabulary.l2NormSq]
      have hrhs_nonneg : 0 ≤ 6 * gamma * twoToInfNorm Astar +
          dStar * phi gamma * (4 * kappa * M + 6 * S) := by
        have hBgd : 0 ≤ gamma * twoToInfNorm Astar := mul_nonneg hgamma hAstar_nonneg
        have hinner : 0 ≤ 4 * kappa * M + 6 * S := by
          have hkm : 0 ≤ 4 * kappa * M := by positivity
          nlinarith
        have houter : 0 ≤ dStar * phi gamma := mul_nonneg hdStar.le hphi_gamma_nonneg
        have h1 : 0 ≤ 6 * gamma * twoToInfNorm Astar := by nlinarith
        have h2 : 0 ≤ dStar * phi gamma * (4 * kappa * M + 6 * S) := mul_nonneg houter hinner
        linarith
      have hgoal : l2VecNorm
          (rowVecMul A (0 : Matrix (Fin n) (Fin n) ℝ) m
            (Uleave m ω * ((Uleave m ω).transpose * Ustar) - Ustar) ω) ≤
          6 * gamma * twoToInfNorm Astar +
            dStar * phi gamma * (4 * kappa * M + 6 * S) := by
        rw [show Uleave m ω * ((Uleave m ω).transpose * Ustar) - Ustar = V by
          simpa [V] using hVeq]
        rw [hleft0]
        exact hrhs_nonneg
      exact hgoal
    · have ha_pos : 0 < aV := lt_of_le_of_ne haV_nonneg (Ne.symm ha0)
      let rho : ℝ := Statlib.HighDim.MatrixAnalysis.frobeniusNorm V /
        (Real.sqrt (n : ℝ) * aV)
      have hden_pos : 0 < Real.sqrt (n : ℝ) * aV := mul_pos hsqrt_n_pos ha_pos
      have hrho_nonneg : 0 ≤ rho := div_nonneg hF_nonneg hden_pos.le
      have hrho_le_one : rho ≤ 1 := by
        rw [show rho = Statlib.HighDim.MatrixAnalysis.frobeniusNorm V /
          (Real.sqrt (n : ℝ) * aV) from rfl, div_le_one hden_pos]
        exact hF_le_sqrtn_a
      have hphi_bound : aV * phi rho ≤ (4 * kappa * M + 6 * S) * phi gamma := by
        by_cases hργ : rho ≤ gamma
        · have hmono : phi rho ≤ phi gamma :=
            hphi_mono (by exact hrho_nonneg) (by exact hgamma) hργ
          have h1 : aV * phi rho ≤ aV * phi gamma :=
            mul_le_mul_of_nonneg_left hmono ha_pos.le
          have h2 : aV * phi gamma ≤ (4 * kappa * M + S) * phi gamma :=
            mul_le_mul_of_nonneg_right haV_le hphi_gamma_nonneg
          have h3 : (4 * kappa * M + S) * phi gamma ≤
              (4 * kappa * M + 6 * S) * phi gamma := by
            apply mul_le_mul_of_nonneg_right _ hphi_gamma_nonneg
            nlinarith [hS_nonneg]
          exact le_trans h1 (le_trans h2 h3)
        · have hγρ : gamma < rho := lt_of_not_ge hργ
          have hgamma_pos : 0 < gamma := by
            rcases eq_or_lt_of_le hgamma with hg | hg
            · exfalso
              have hop0 : Statlib.HighDim.MatrixAnalysis.opNorm V ≤ 0 := by
                nlinarith [hVnorm, hg]
              have hFzero : Statlib.HighDim.MatrixAnalysis.frobeniusNorm V = 0 := by
                have hle0 : Statlib.HighDim.MatrixAnalysis.frobeniusNorm V ≤ 0 :=
                  le_trans hF_le_sqrtr_op (mul_nonpos_of_nonneg_of_nonpos
                    (Real.sqrt_nonneg _) hop0)
                exact le_antisymm hle0 hF_nonneg
              have hsum0 : (∑ i : Fin n, ∑ j : Fin r, (V i j) ^ 2) = 0 := by
                have hsq : Real.sqrt (∑ i : Fin n, ∑ j : Fin r, (V i j) ^ 2) = 0 := by
                  simpa [hFdef_probe] using hFzero
                have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin r, (V i j) ^ 2 := by positivity
                have := congrArg (fun x : ℝ => x ^ 2) hsq
                simpa [Real.sq_sqrt hnn] using this
              have hVzero : V = 0 := by
                ext i j
                have hnn : ∀ k ∈ (Finset.univ : Finset (Fin n)),
                    0 ≤ ∑ l : Fin r, (V k l) ^ 2 := by
                  intro k _
                  exact Finset.sum_nonneg (fun l _ => sq_nonneg _)
                have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i
                  (Finset.mem_univ i)
                have hterm := (Finset.sum_eq_zero_iff_of_nonneg
                  (fun l _ => sq_nonneg (V i l))).mp hrow0 j (Finset.mem_univ j)
                exact sq_eq_zero_iff.mp hterm
              have ha_zero : aV = 0 := by
                simp [aV, hVzero, twoToInfNorm, l2VecNorm, Statlib.HighDim.Vocabulary.l2NormSq]
              exact ha0 ha_zero
            · exact hg
          have hρpos : 0 < rho := lt_of_lt_of_le hgamma_pos hγρ.le
          have hrat := hphi_ratio (Set.mem_Ioi.mpr hgamma_pos)
            (Set.mem_Ioi.mpr hρpos) hγρ.le
          have hphi_le : phi rho ≤ rho * (phi gamma / gamma) := by
            have hmul := mul_le_mul_of_nonneg_left hrat hρpos.le
            have hcancel : rho * (phi rho / rho) = phi rho := by
              rw [mul_comm, div_mul_cancel₀ _ hρpos.ne']
            rw [hcancel] at hmul
            simpa [mul_comm] using hmul
          have h1 : aV * phi rho ≤ aV * (rho * (phi gamma / gamma)) :=
            mul_le_mul_of_nonneg_left hphi_le ha_pos.le
          have haρ : aV * rho = Statlib.HighDim.MatrixAnalysis.frobeniusNorm V /
              Real.sqrt (n : ℝ) := by
            simp only [rho]
            rw [← mul_div_assoc, mul_comm aV (Statlib.HighDim.MatrixAnalysis.frobeniusNorm V),
              mul_div_mul_right _ _ ha_pos.ne']
          have h2 : aV * (rho * (phi gamma / gamma)) =
              (Statlib.HighDim.MatrixAnalysis.frobeniusNorm V / Real.sqrt (n : ℝ)) *
                (phi gamma / gamma) := by
            rw [← mul_assoc, haρ]
          have hFdiv : Statlib.HighDim.MatrixAnalysis.frobeniusNorm V /
              Real.sqrt (n : ℝ) ≤
                6 * gamma * Real.sqrt ((r : ℝ) / (n : ℝ)) := by
            have hdiv := div_le_div_of_nonneg_right hF_le_gamma hsqrt_n_pos.le
            calc
              Statlib.HighDim.MatrixAnalysis.frobeniusNorm V / Real.sqrt (n : ℝ) ≤
                  (Real.sqrt (r : ℝ) * (6 * gamma)) / Real.sqrt (n : ℝ) := hdiv
              _ = 6 * gamma * (Real.sqrt (r : ℝ) / Real.sqrt (n : ℝ)) := by ring
              _ = 6 * gamma * Real.sqrt ((r : ℝ) / (n : ℝ)) := by
                rw [Real.sqrt_div (Nat.cast_nonneg r) (n : ℝ)]
          have hfrac_nonneg : 0 ≤ phi gamma / gamma :=
            div_nonneg hphi_gamma_nonneg hgamma_pos.le
          have h3 : (Statlib.HighDim.MatrixAnalysis.frobeniusNorm V /
                Real.sqrt (n : ℝ)) * (phi gamma / gamma) ≤
              (6 * gamma * Real.sqrt ((r : ℝ) / (n : ℝ))) *
                (phi gamma / gamma) :=
            mul_le_mul_of_nonneg_right hFdiv hfrac_nonneg
          have h4 : (6 * gamma * Real.sqrt ((r : ℝ) / (n : ℝ))) *
                (phi gamma / gamma) =
              6 * Real.sqrt ((r : ℝ) / (n : ℝ)) * phi gamma := by
            field_simp [hgamma_pos.ne']
          have h5 : 6 * Real.sqrt ((r : ℝ) / (n : ℝ)) * phi gamma ≤
              6 * S * phi gamma := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsqrt_rn_le_S (by norm_num)) hphi_gamma_nonneg
          have h6 : 6 * S * phi gamma ≤ (4 * kappa * M + 6 * S) * phi gamma := by
            apply mul_le_mul_of_nonneg_right _ hphi_gamma_nonneg
            have hkm : 0 ≤ 4 * kappa * M := by positivity
            exact le_add_of_nonneg_left hkm
          calc
            aV * phi rho ≤ aV * (rho * (phi gamma / gamma)) := h1
            _ = (Statlib.HighDim.MatrixAnalysis.frobeniusNorm V / Real.sqrt (n : ℝ)) *
                  (phi gamma / gamma) := h2
            _ ≤ (6 * gamma * Real.sqrt ((r : ℝ) / (n : ℝ))) *
                  (phi gamma / gamma) := h3
            _ = 6 * Real.sqrt ((r : ℝ) / (n : ℝ)) * phi gamma := h4
            _ ≤ 6 * S * phi gamma := h5
            _ ≤ (4 * kappa * M + 6 * S) * phi gamma := h6
      have hVleave_eqV : Uleave m ω * ((Uleave m ω).transpose * Ustar) - Ustar = V := by
        simpa [V] using hVeq
      have hdiff_ineq : l2VecNorm (rowVecMul A Astar m V ω) ≤
          dStar * aV * phi rho := by
        rcases hgood with hzero | hineq
        · have hVzero : V = 0 := by
            rw [← hVleave_eqV]
            exact hzero
          have hleft : l2VecNorm (rowVecMul A Astar m V ω) = 0 := by
            simp [rowVecMul, hVzero, l2VecNorm, Statlib.HighDim.Vocabulary.l2NormSq]
          have hphirho : 0 ≤ phi rho := hphi_nonneg rho hrho_nonneg
          have hright : 0 ≤ dStar * aV * phi rho := by positivity
          rw [hleft]
          exact hright
        · rwa [hVleave_eqV] at hineq
      have hdiff_bound : l2VecNorm (rowVecMul A Astar m V ω) ≤
          dStar * ((4 * kappa * M + 6 * S) * phi gamma) := by
        have hmul := mul_le_mul_of_nonneg_left hphi_bound hdStar.le
        calc
          l2VecNorm (rowVecMul A Astar m V ω) ≤ dStar * aV * phi rho := hdiff_ineq
          _ = dStar * (aV * phi rho) := by ring
          _ ≤ dStar * ((4 * kappa * M + 6 * S) * phi gamma) := hmul
      let l2add : ∀ {d : ℕ} (u v : Fin d → ℝ),
          l2VecNorm (u + v) ≤ l2VecNorm u + l2VecNorm v := by
        intro d u v
        have h := norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))
          (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))
        simpa [norm_toLp_l2VecNorm] using h
      let AstarFun : Ω → Matrix (Fin n) (Fin n) ℝ := fun _ => Astar
      have hsplit : rowVecMul A (0 : Matrix (Fin n) (Fin n) ℝ) m V ω =
          rowVecMul A Astar m V ω + rowVecMul AstarFun (0 : Matrix (Fin n) (Fin n) ℝ) m V ω := by
        funext k
        simp only [rowVecMul, Matrix.zero_apply, sub_zero, AstarFun, Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      have htri := l2add (rowVecMul A Astar m V ω)
        (rowVecMul AstarFun (0 : Matrix (Fin n) (Fin n) ℝ) m V ω)
      have hAstarterm : l2VecNorm
          (rowVecMul AstarFun (0 : Matrix (Fin n) (Fin n) ℝ) m V ω) ≤
          6 * gamma * twoToInfNorm Astar := by
        let cA : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n => Astar i m)
        have hcA : ‖cA‖ ≤ twoToInfNorm Astar := by
          rw [show ‖cA‖ = l2VecNorm (fun i : Fin n => Astar i m) from
            norm_toLp_l2VecNorm (fun i : Fin n => Astar i m)]
          have hAstar_tr2 : Astar.transpose = Astar := by
            simpa [Matrix.IsHermitian] using hAstar
          have hcol_eq : (fun i : Fin n => Astar i m) = fun i : Fin n => Astar m i := by
            funext i
            exact (congrFun (congrFun hAstar_tr2 i) m).symm
          rw [hcol_eq]
          exact hAstar_row_le m
        let vrow : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2
          (fun k : Fin r => rowVecMul AstarFun (0 : Matrix (Fin n) (Fin n) ℝ) m V ω k)
        have hvrow : vrow = (Matrix.toEuclideanLin V.transpose) cA := by
          ext k
          rw [Matrix.toEuclideanLin_apply]
          change rowVecMul AstarFun (0 : Matrix (Fin n) (Fin n) ℝ) m V ω k =
            (∑ i : Fin n, V.transpose k i * cA.ofLp i)
          simp only [AstarFun, Matrix.transpose_apply, rowVecMul, Matrix.zero_apply, sub_zero, cA,
            WithLp.ofLp_toLp]
          apply Finset.sum_congr rfl
          intro i _
          ring
        have hnormvrow : l2VecNorm
            (rowVecMul AstarFun (0 : Matrix (Fin n) (Fin n) ℝ) m V ω) = ‖vrow‖ := by
          rw [← norm_toLp_l2VecNorm (fun k : Fin r =>
            rowVecMul AstarFun (0 : Matrix (Fin n) (Fin n) ℝ) m V ω k)]
        rw [hnormvrow, hvrow]
        have hle := Statlib.HighDim.MatrixAnalysis.opNorm_vec_le V.transpose cA
        have hoptr := Statlib.HighDim.MatrixAnalysis.opNorm_transpose V
        calc
          ‖(Matrix.toEuclideanLin V.transpose) cA‖ ≤
              Statlib.HighDim.MatrixAnalysis.opNorm V.transpose * ‖cA‖ := hle
          _ = Statlib.HighDim.MatrixAnalysis.opNorm V * ‖cA‖ := by rw [hoptr]
          _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm V * twoToInfNorm Astar :=
            mul_le_mul_of_nonneg_left hcA
              (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg V)
          _ ≤ (6 * gamma) * twoToInfNorm Astar :=
            mul_le_mul_of_nonneg_right hVnorm hAstar_nonneg
          _ = 6 * gamma * twoToInfNorm Astar := by ring
      have hfinalV : l2VecNorm
          (rowVecMul A (0 : Matrix (Fin n) (Fin n) ℝ) m V ω) ≤
          6 * gamma * twoToInfNorm Astar +
            dStar * phi gamma * (4 * kappa * M + 6 * S) := by
        rw [hsplit]
        calc
          l2VecNorm (rowVecMul A Astar m V ω +
              rowVecMul AstarFun (0 : Matrix (Fin n) (Fin n) ℝ) m V ω) ≤
              l2VecNorm (rowVecMul A Astar m V ω) +
                l2VecNorm (rowVecMul AstarFun (0 : Matrix (Fin n) (Fin n) ℝ) m V ω) := htri
          _ ≤ dStar * ((4 * kappa * M + 6 * S) * phi gamma) +
                6 * gamma * twoToInfNorm Astar := add_le_add hdiff_bound hAstarterm
          _ = 6 * gamma * twoToInfNorm Astar +
                dStar * phi gamma * (4 * kappa * M + 6 * S) := by ring
      have hgoal : l2VecNorm
          (rowVecMul A (0 : Matrix (Fin n) (Fin n) ℝ) m
            (Uleave m ω * ((Uleave m ω).transpose * Ustar) - Ustar) ω) ≤
          6 * gamma * twoToInfNorm Astar +
            dStar * phi gamma *
              (4 * kappa * twoToInfNorm (U * H) + 6 * twoToInfNorm Ustar) := by
        rw [hVleave_eqV]
        simpa [M, S] using hfinalV
      exact hgoal
  let Vleave : Fin n → Ω → Matrix (Fin n) (Fin r) ℝ :=
    fun m ω => Uleave m ω * ((Uleave m ω).transpose * Ustar) - Ustar
  let bad : Fin n → Set Ω := fun m =>
    {ω | Statlib.HighDim.MatrixAnalysis.opNorm (A ω - Astar) ≤ gamma * dStar ∧
      Vleave m ω ≠ 0 ∧
      ¬ l2VecNorm (rowVecMul A Astar m (Vleave m ω) ω) ≤
          dStar * twoToInfNorm (Vleave m ω) *
            phi (Statlib.HighDim.MatrixAnalysis.frobeniusNorm (Vleave m ω) /
                 (Real.sqrt (n : ℝ) * twoToInfNorm (Vleave m ω)))}
  let R : Set Ω := (⋃ m : Fin n, bad m)ᶜ
  have hbad_each : ∀ m : Fin n, μ.real (bad m) ≤ delta1 / (n : ℝ) := by
    intro m
    let offSpace : Type := OffRowColIndex n m → ℝ
    let offMat : offSpace → Matrix (Fin n) (Fin n) ℝ :=
      fun y i j => if h : i = m ∨ j = m then 0 else y ⟨(i, j), h⟩
    have hoffMat_entry : ∀ i j : Fin n, Measurable (fun y : offSpace => offMat y i j) := by
      intro i j
      by_cases h : i = m ∨ j = m
      · simpa [offMat, h] using
          (measurable_const : Measurable (fun _ : offSpace => (0 : ℝ)))
      · simpa [offMat, h] using
          (measurable_pi_apply (⟨(i, j), h⟩ : OffRowColIndex n m) :
            Measurable (fun y : offSpace => y ⟨(i, j), h⟩))
    have hoffMat_meas : Measurable offMat := by
      rw [measurable_pi_iff]
      intro i
      rw [measurable_pi_iff]
      intro j
      exact hoffMat_entry i j
    have hentry_eq_meas : ∀ i j : Fin n,
        MeasurableSet {y : offSpace | offMat y i j = offMat y j i} := by
      intro i j
      have h := (measurableSet_le (hoffMat_entry i j) (hoffMat_entry j i)).inter
        (measurableSet_le (hoffMat_entry j i) (hoffMat_entry i j))
      have hseteq :
          {y : offSpace | offMat y i j ≤ offMat y j i} ∩
            {y : offSpace | offMat y j i ≤ offMat y i j} =
          {y : offSpace | offMat y i j = offMat y j i} := by
        ext y
        constructor
        · rintro ⟨h1, h2⟩
          exact le_antisymm h1 h2
        · intro h0
          exact ⟨le_of_eq h0, le_of_eq h0.symm⟩
      rw [hseteq] at h
      exact h
    have hHermMeas : MeasurableSet
        {y : offSpace | (offMat y).IsHermitian} := by
      have hset : {y : offSpace | (offMat y).IsHermitian} =
          ⋂ i : Fin n, ⋂ j : Fin n, {y : offSpace | offMat y i j = offMat y j i} := by
        ext y
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
        constructor
        · intro h i j
          have hh : (offMat y).transpose = offMat y := by
            simpa [Matrix.IsHermitian] using h
          exact (congrFun (congrFun hh i) j).symm
        · intro h
          rw [Matrix.IsHermitian]
          ext i j
          exact h j i
      rw [hset]
      exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
        hentry_eq_meas i j))
    have hop_meas : Measurable (fun y : offSpace =>
        Statlib.HighDim.MatrixAnalysis.opNorm (offMat y - Astar)) := by
      rw [show (fun y : offSpace =>
          Statlib.HighDim.MatrixAnalysis.opNorm (offMat y - Astar)) =
            fun y => ‖offMat y - Astar‖ by
        funext y
        exact Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2 (offMat y - Astar)]
      exact (continuous_norm.measurable).comp (hoffMat_meas.sub measurable_const)
    have hcloseMeas : MeasurableSet
        {y : offSpace |
          Statlib.HighDim.MatrixAnalysis.opNorm (offMat y - Astar) ≤ dStar / (4 : ℝ)} :=
      measurableSet_le hop_meas measurable_const
    let Soff : Set offSpace :=
      {y | (offMat y).IsHermitian ∧
        Statlib.HighDim.MatrixAnalysis.opNorm (offMat y - Astar) ≤ dStar / (4 : ℝ)}
    have hSoff : MeasurableSet Soff := hHermMeas.inter hcloseMeas
    let Bmod : offSpace → Matrix (Fin n) (Fin n) ℝ :=
      fun y => if y ∈ Soff then offMat y else Astar
    have hBmod_sym : ∀ y : offSpace, (Bmod y).IsHermitian := by
      intro y
      by_cases hy : y ∈ Soff
      · simpa [Bmod, hy] using hy.1
      · simp [Bmod, hy, hAstar]
    have hBmod_meas : ∀ i j : Fin n, Measurable (fun y : offSpace => Bmod y i j) := by
      intro i j
      have hBmat : Measurable
          (fun y : offSpace => if y ∈ Soff then offMat y else Astar) :=
        Measurable.ite hSoff hoffMat_meas
          (measurable_const : Measurable (fun _ : offSpace => Astar))
      have hrow : Measurable
          (fun y : offSpace => (if y ∈ Soff then offMat y else Astar) i) :=
        (measurable_pi_apply i).comp hBmat
      have hcol : Measurable
          (fun y : offSpace => ((if y ∈ Soff then offMat y else Astar) i) j) :=
        (measurable_pi_apply j).comp hrow
      simpa only [Bmod] using hcol
    have hBmod_close : ∀ y ∈ Soff,
        Statlib.HighDim.MatrixAnalysis.opNorm (Bmod y - Astar) ≤ dStar / (4 : ℝ) := by
      intro y hy
      simpa [Bmod, hy] using hy.2
    have hchild := @canonical_eigenblock_projector_measurable_fab5e9c5
      n r s hr hsr Astar hAstar hdStar offSpace _ Bmod hBmod_sym hBmod_meas
      Soff hSoff hBmod_close
    let Pmat : offSpace → Matrix (Fin n) (Fin n) ℝ := fun y =>
      Matrix.of fun i j => Set.indicator Soff
        (fun z => (eigenBlock (Bmod z) (hBmod_sym z) hsr *
          (eigenBlock (Bmod z) (hBmod_sym z) hsr).transpose) i j) y
    have hPmat_meas : ∀ i j : Fin n, Measurable (fun y : offSpace => Pmat y i j) := by
      intro i j
      exact hchild.1 i j
    let Wfun : offSpace → Matrix (Fin n) (Fin r) ℝ := fun y =>
      Pmat y * Ustar - (if y ∈ Soff then Ustar else 0)
    have hWfun_meas : ∀ i : Fin n, ∀ l : Fin r,
        Measurable (fun y : offSpace => Wfun y i l) := by
      intro i l
      have hmul : Measurable (fun y : offSpace => (Pmat y * Ustar) i l) := by
        simp only [Matrix.mul_apply]
        exact Finset.measurable_sum Finset.univ (fun j _ =>
          (hPmat_meas i j).mul measurable_const)
      have hsub : Measurable (fun y : offSpace =>
          (if y ∈ Soff then Ustar else (0 : Matrix (Fin n) (Fin r) ℝ)) i l) := by
        have hmat : Measurable (fun y : offSpace =>
            (if y ∈ Soff then Ustar else (0 : Matrix (Fin n) (Fin r) ℝ))) :=
          Measurable.ite hSoff
            (measurable_const : Measurable (fun _ : offSpace => Ustar))
            (measurable_const : Measurable (fun _ : offSpace =>
              (0 : Matrix (Fin n) (Fin r) ℝ)))
        exact (measurable_pi_apply l).comp ((measurable_pi_apply i).comp hmat)
      simpa [Wfun] using hmul.sub hsub
    have hOff_meas : Measurable (offRowColPart A m) := by
      rw [measurable_pi_iff]
      intro p
      exact hA_meas p.1.1 p.1.2
    let Z : Ω → Matrix (Fin n) (Fin r) ℝ :=
      fun ω => Wfun (offRowColPart A m ω)
    have hZ_meas : ∀ k l, Measurable (fun ω : Ω => Z ω k l) := by
      intro k l
      exact (hWfun_meas k l).comp hOff_meas
    have hAleave_eq_off : ∀ ω : Ω,
        Aleave m ω = offMat (offRowColPart A m ω) := by
      intro ω
      ext i j
      by_cases h : i = m ∨ j = m
      · simp [offMat, hAleave, h]
      · simp [offMat, hAleave, offRowColPart, h]
    have block_congr2 : ∀ {M N : Matrix (Fin n) (Fin n) ℝ}
        (hMN : M = N) (hM : M.IsHermitian) (hN : N.IsHermitian),
        eigenBlock M hM hsr = eigenBlock N hN hsr := by
      intro M N hMN hM hN
      subst hMN
      rfl
    have hZ_eq_V : ∀ ω : Ω,
        Statlib.HighDim.MatrixAnalysis.opNorm (A ω - Astar) ≤ gamma * dStar →
        Z ω = Vleave m ω := by
      intro ω hE
      let y : offSpace := offRowColPart A m ω
      have hAle : offMat y = Aleave m ω := (hAleave_eq_off ω).symm
      have hAm : (Aleave m ω).IsHermitian := (hUleave_eigen m ω).choose
      have hsymOff : (offMat y).IsHermitian := by
        simpa [hAle] using hAm
      have hcloseOff : Statlib.HighDim.MatrixAnalysis.opNorm (offMat y - Astar) ≤
          dStar / (4 : ℝ) := by
        rw [hAle]
        exact hpertAleave_all ω hE m
      have hySoff : y ∈ Soff := ⟨hsymOff, hcloseOff⟩
      have hBmod_y : Bmod y = offMat y := by simp [Bmod, hySoff]
      have hBmod_eq_Aleave : Bmod y = Aleave m ω := by
        rw [hBmod_y, hAle]
      have hEigenEq : eigenBlock (Bmod y) (hBmod_sym y) hsr =
          eigenBlock (Aleave m ω) hAm hsr :=
        block_congr2 hBmod_eq_Aleave _ _
      have hPmat_eq : Pmat y =
          eigenBlock (Aleave m ω) hAm hsr *
            (eigenBlock (Aleave m ω) hAm hsr).transpose := by
        ext i j
        simp only [Pmat, Matrix.of_apply]
        rw [Set.indicator_of_mem hySoff]
        rw [hEigenEq]
      have hspec := (hUleave_eigen m ω).choose_spec
      have hProjA : Uleave m ω * (Uleave m ω).transpose =
          eigenBlock (Aleave m ω) hAm hsr *
            (eigenBlock (Aleave m ω) hAm hsr).transpose := by
        refine eigenblock_projector_unique_perturbed_9dd52211
          n r s hr hsr (Aleave m ω) Astar hAm hAstar hdStar (hpertAleave_all ω hE m)
          (Uleave m ω) hspec.1 hspec.2
      have hPU : Pmat y * Ustar =
          (Uleave m ω * (Uleave m ω).transpose) * Ustar := by
        rw [hPmat_eq, hProjA]
      have hZ_eval : Z ω = Pmat y * Ustar - Ustar := by
        simp [Z, y, Wfun, hySoff]
      rw [hZ_eval, hPU]
      simp [Vleave, Matrix.mul_assoc]
    let rowSpace : Type := RowColIndex n m → ℝ
    let X : Ω → rowSpace := rowColPart A m
    have hX_meas : Measurable X := by
      rw [measurable_pi_iff]
      intro p
      exact hA_meas p.1.1 p.1.2
    have hWfun_full_meas : Measurable Wfun := by
      rw [measurable_pi_iff]
      intro i
      rw [measurable_pi_iff]
      intro l
      exact hWfun_meas i l
    have hind : IndepFun X Z μ := by
      simpa [X, Z, Function.comp] using
        (h_indep m).comp measurable_id hWfun_full_meas
    let rowMulFrom : rowSpace → Matrix (Fin n) (Fin r) ℝ → Fin r → ℝ :=
      fun x W k => ∑ i : Fin n,
        (x ⟨(i, m), Or.inr rfl⟩ - Astar i m) * W i k
    have hrow_eq : ∀ (ω : Ω) (W : Matrix (Fin n) (Fin r) ℝ),
        rowVecMul A Astar m W ω = rowMulFrom (X ω) W := by
      intro ω W
      funext k
      simp [rowVecMul, rowMulFrom, X, rowColPart]
    let phipos : ℝ → ℝ := fun t => phi (max t 0)
    have hphipos_cont : Continuous phipos := by
      have hmax : Continuous (fun t : ℝ => max t 0) :=
        continuous_id.max continuous_const
      simpa [phipos, Function.comp] using
        hphi_cont.comp_continuous hmax (fun t => le_max_right t 0)
    let pSet : Set (rowSpace × Matrix (Fin n) (Fin r) ℝ) :=
      {q | q.2 = 0 ∨
        l2VecNorm (rowMulFrom q.1 q.2) ≤
          dStar * twoToInfNorm q.2 *
            phipos (Statlib.HighDim.MatrixAnalysis.frobeniusNorm q.2 /
              (Real.sqrt (n : ℝ) * twoToInfNorm q.2))}
    have hl2_cont : ∀ {d : ℕ},
        Continuous (fun v : Fin d → ℝ => l2VecNorm v) := by
      intro d
      have hl2eq : (fun v : Fin d → ℝ => l2VecNorm v) =
          fun v => Real.sqrt (∑ i : Fin d, (v i) ^ 2) := by
        funext v
        simp [l2VecNorm, Statlib.HighDim.Vocabulary.l2NormSq]
      rw [hl2eq]
      apply Real.continuous_sqrt.comp
      apply continuous_finset_sum
      intro i _
      exact (continuous_apply i).pow 2
    have htwo_cont : Continuous
        (fun M : Matrix (Fin n) (Fin r) ℝ => twoToInfNorm M) := by
      have hnpos : 0 < n := by omega
      haveI : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
      have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty
      have heq : (fun M : Matrix (Fin n) (Fin r) ℝ => twoToInfNorm M) =
          fun M => Finset.univ.sup' hne
            (fun i : Fin n => l2VecNorm (fun l : Fin r => M i l)) := by
        funext M
        symm
        apply le_antisymm
        · apply Finset.sup'_le
          intro i hi
          let f : Fin n → ℝ := fun j => l2VecNorm (fun l : Fin r => M j l)
          exact le_ciSup (f := f) (Set.finite_range f).bddAbove i
        · apply ciSup_le
          intro i
          exact Finset.le_sup'
            (f := fun j : Fin n => l2VecNorm (fun l : Fin r => M j l))
            (Finset.mem_univ i)
      rw [heq]
      have hcont : Continuous
          (Finset.univ.sup' hne
            (f := fun (i : Fin n) =>
              fun (M : Matrix (Fin n) (Fin r) ℝ) =>
                l2VecNorm (fun l : Fin r => M i l))) := by
        refine Continuous.finset_sup' hne ?_
        intro i _
        apply hl2_cont.comp
        apply continuous_pi
        intro l
        exact (continuous_apply l).comp (continuous_apply i)
      have happly :
          (Finset.univ.sup' hne
            (f := fun (i : Fin n) =>
              fun (M : Matrix (Fin n) (Fin r) ℝ) =>
                l2VecNorm (fun l : Fin r => M i l))) =
            fun M : Matrix (Fin n) (Fin r) ℝ =>
              Finset.univ.sup' hne
                (fun i : Fin n => l2VecNorm (fun l : Fin r => M i l)) := by
        funext M
        simp only [Finset.sup'_apply]
      rw [← happly]
      exact hcont
    have hfrob_cont : Continuous
        (fun M : Matrix (Fin n) (Fin r) ℝ =>
          Statlib.HighDim.MatrixAnalysis.frobeniusNorm M) := by
      have heq : (fun M : Matrix (Fin n) (Fin r) ℝ =>
          Statlib.HighDim.MatrixAnalysis.frobeniusNorm M) =
          fun M => Real.sqrt (∑ i : Fin n, ∑ j : Fin r, (M i j) ^ 2) := by
        funext M
        simp [Statlib.HighDim.MatrixAnalysis.frobeniusNorm,
          Statlib.HighDim.Vocabulary.frobeniusNormSq]
      rw [heq]
      apply Real.continuous_sqrt.comp
      apply continuous_finset_sum
      intro i _
      apply continuous_finset_sum
      intro j _
      exact (((continuous_apply j).comp (continuous_apply i)).pow 2)
    have hrowmul_meas : Measurable
        (fun q : rowSpace × Matrix (Fin n) (Fin r) ℝ => rowMulFrom q.1 q.2) := by
      rw [measurable_pi_iff]
      intro k
      simp only [rowMulFrom]
      exact Finset.measurable_sum Finset.univ (fun i _ =>
        (((measurable_pi_apply (⟨(i, m), Or.inr rfl⟩ : RowColIndex n m)).comp
          measurable_fst).sub measurable_const).mul
          ((measurable_pi_apply k).comp
            ((measurable_pi_apply i).comp measurable_snd)))
    have hpSet_meas : MeasurableSet pSet := by
      classical
      have hzero : MeasurableSet
          {q : rowSpace × Matrix (Fin n) (Fin r) ℝ | q.2 = 0} :=
        measurable_snd (measurableSet_singleton
          (0 : Matrix (Fin n) (Fin r) ℝ))
      have htwo2_meas : Measurable (fun q : rowSpace × Matrix (Fin n) (Fin r) ℝ =>
          twoToInfNorm q.2) := htwo_cont.measurable.comp measurable_snd
      have hfrob2_meas : Measurable (fun q : rowSpace × Matrix (Fin n) (Fin r) ℝ =>
          Statlib.HighDim.MatrixAnalysis.frobeniusNorm q.2) :=
        hfrob_cont.measurable.comp measurable_snd
      have hratio_meas : Measurable (fun q : rowSpace × Matrix (Fin n) (Fin r) ℝ =>
          Statlib.HighDim.MatrixAnalysis.frobeniusNorm q.2 /
            (Real.sqrt (n : ℝ) * twoToInfNorm q.2)) :=
        hfrob2_meas.div (measurable_const.mul htwo2_meas)
      have hrhs_meas : Measurable (fun q : rowSpace × Matrix (Fin n) (Fin r) ℝ =>
          dStar * twoToInfNorm q.2 *
            phipos (Statlib.HighDim.MatrixAnalysis.frobeniusNorm q.2 /
              (Real.sqrt (n : ℝ) * twoToInfNorm q.2))) :=
        (measurable_const.mul htwo2_meas).mul
          (hphipos_cont.measurable.comp hratio_meas)
      have hlhs_meas : Measurable (fun q : rowSpace × Matrix (Fin n) (Fin r) ℝ =>
          l2VecNorm (rowMulFrom q.1 q.2)) :=
        hl2_cont.measurable.comp hrowmul_meas
      have hle : MeasurableSet
          {q : rowSpace × Matrix (Fin n) (Fin r) ℝ |
            l2VecNorm (rowMulFrom q.1 q.2) ≤
              dStar * twoToInfNorm q.2 *
                phipos (Statlib.HighDim.MatrixAnalysis.frobeniusNorm q.2 /
                  (Real.sqrt (n : ℝ) * twoToInfNorm q.2))} :=
        measurableSet_le hlhs_meas hrhs_meas
      have hpEq : pSet =
          {q : rowSpace × Matrix (Fin n) (Fin r) ℝ | q.2 = 0} ∪
            {q : rowSpace × Matrix (Fin n) (Fin r) ℝ |
              l2VecNorm (rowMulFrom q.1 q.2) ≤
                dStar * twoToInfNorm q.2 *
                  phipos (Statlib.HighDim.MatrixAnalysis.frobeniusNorm q.2 /
                    (Real.sqrt (n : ℝ) * twoToInfNorm q.2))} := by
        ext q
        simp [pSet, Set.mem_union]
      rw [hpEq]
      exact hzero.union hle
    have htwo_nonneg : ∀ M : Matrix (Fin n) (Fin r) ℝ, 0 ≤ twoToInfNorm M := by
      intro M
      have hnpos : 0 < n := by omega
      let i0 : Fin n := ⟨0, hnpos⟩
      let f : Fin n → ℝ := fun i => l2VecNorm (fun l : Fin r => M i l)
      rw [twoToInfNorm]
      exact le_trans (Real.sqrt_nonneg _)
        (le_ciSup (f := f) (Set.finite_range f).bddAbove i0)
    have hfrob_nonneg : ∀ M : Matrix (Fin n) (Fin r) ℝ,
        0 ≤ Statlib.HighDim.MatrixAnalysis.frobeniusNorm M := by
      intro M
      have heq : Statlib.HighDim.MatrixAnalysis.frobeniusNorm M =
          Real.sqrt (∑ i : Fin n, ∑ j : Fin r, (M i j) ^ 2) := by
        simp [Statlib.HighDim.MatrixAnalysis.frobeniusNorm,
          Statlib.HighDim.Vocabulary.frobeniusNormSq]
      rw [heq]
      exact Real.sqrt_nonneg _
    have hbound : ∀ z : Matrix (Fin n) (Fin r) ℝ,
        (μ.map X).real {x : rowSpace | (x, z) ∈ pSet} ≥
          1 - delta1 / (n : ℝ) := by
      intro z
      by_cases hz : z = 0
      · rw [hz]
        have hfull : {x : rowSpace |
            (x, (0 : Matrix (Fin n) (Fin r) ℝ)) ∈ pSet} = Set.univ := by
          ext x
          simp [pSet]
        have hmapuniv : (μ.map X) Set.univ = 1 := by
          rw [Measure.map_apply hX_meas MeasurableSet.univ]
          simp
        rw [hfull, MeasureTheory.measureReal_def, hmapuniv, ENNReal.toReal_one]
        have hc : 0 ≤ delta1 / (n : ℝ) := by positivity
        linarith
      · let t : ℝ := Statlib.HighDim.MatrixAnalysis.frobeniusNorm z /
            (Real.sqrt (n : ℝ) * twoToInfNorm z)
        have ht_nonneg : 0 ≤ t := by
          apply div_nonneg (hfrob_nonneg z)
          exact mul_nonneg (Real.sqrt_nonneg _) (htwo_nonneg z)
        have hphipos_t : phipos t = phi t := by
          simp [phipos, max_eq_left ht_nonneg]
        let S : Set rowSpace := {x : rowSpace | (x, z) ∈ pSet}
        have hSmeas : MeasurableSet S := by
          exact hpSet_meas.preimage
            (measurable_id.prodMk measurable_const)
        have hpre_eq : X ⁻¹' S =
            {ω : Ω |
              l2VecNorm (rowVecMul A Astar m z ω) ≤
                dStar * twoToInfNorm z *
                  phi (Statlib.HighDim.MatrixAnalysis.frobeniusNorm z /
                    (Real.sqrt (n : ℝ) * twoToInfNorm z))} := by
          ext ω
          simp only [Set.mem_preimage, S, pSet, Set.mem_setOf_eq]
          constructor
          · intro h
            rcases h with h0 | hle
            · exact absurd h0 hz
            · rw [← hrow_eq ω z] at hle
              simpa [t, hphipos_t] using hle
          · intro hle
            right
            rw [← hrow_eq ω z]
            simpa [t, hphipos_t] using hle
        calc
          (μ.map X).real S = μ.real (X ⁻¹' S) := by
            rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
              Measure.map_apply hX_meas hSmeas]
          _ = μ.real {ω : Ω |
                l2VecNorm (rowVecMul A Astar m z ω) ≤
                  dStar * twoToInfNorm z *
                    phi (Statlib.HighDim.MatrixAnalysis.frobeniusNorm z /
                      (Real.sqrt (n : ℝ) * twoToInfNorm z))} := by
            rw [hpre_eq]
          _ ≥ 1 - delta1 / (n : ℝ) := h_conc m z hz
    have hZ_full_meas : Measurable Z := by
      rw [measurable_pi_iff]
      intro i
      rw [measurable_pi_iff]
      intro l
      exact hZ_meas i l
    let pairFun : Ω → rowSpace × Matrix (Fin n) (Fin r) ℝ :=
      fun ω => (X ω, Z ω)
    have hpair_meas : Measurable pairFun := hX_meas.prodMk hZ_full_meas
    let μX := μ.map X
    let μZ := μ.map Z
    let μpair := μ.map pairFun
    have hpair_eq : μX.prod μZ = μpair := by
      refine Measure.prod_eq ?_
      intro s t hs ht
      rw [Measure.map_apply hpair_meas (hs.prod ht)]
      have hpre : pairFun ⁻¹' (s ×ˢ t) = X ⁻¹' s ∩ Z ⁻¹' t := by
        ext ω
        simp [pairFun, Set.mem_prod]
      rw [hpre]
      change μ (X ⁻¹' s ∩ Z ⁻¹' t) = (μ.map X) s * (μ.map Z) t
      rw [Measure.map_apply hX_meas hs, Measure.map_apply hZ_full_meas ht]
      exact hind.measure_inter_preimage_eq_mul s t hs ht
    let goodSet : Set Ω := pairFun ⁻¹' pSet
    have hgood_meas : MeasurableSet goodSet := hpSet_meas.preimage hpair_meas
    have hmeasure_good : μ goodSet =
        ∫⁻ z, μX ((fun x => (x, z)) ⁻¹' pSet) ∂μZ := by
      have h1 : μ goodSet = μpair pSet := by
        change μ (pairFun ⁻¹' pSet) = (μ.map pairFun) pSet
        exact (Measure.map_apply hpair_meas hpSet_meas).symm
      rw [h1, ← hpair_eq]
      exact Measure.prod_apply_symm hpSet_meas
    let c : ℝ := delta1 / (n : ℝ)
    have hc_nonneg : 0 ≤ c := by
      dsimp [c]
      positivity
    have hc_lt_one : c < 1 := by
      have hnpos : 0 < n := by omega
      have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
      have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
      dsimp [c]
      rw [div_lt_one hnposR]
      linarith [hdelta1_lt]
    have hc_le_one : 1 - c ≥ 0 := by linarith
    have hsec_enn : ∀ z : Matrix (Fin n) (Fin r) ℝ,
        ENNReal.ofReal (1 - c) ≤ μX {x : rowSpace | (x, z) ∈ pSet} := by
      intro z
      have hsec_meas : MeasurableSet {x : rowSpace | (x, z) ∈ pSet} :=
        hpSet_meas.preimage (measurable_id.prodMk measurable_const)
      have hfin : μX {x : rowSpace | (x, z) ∈ pSet} ≠ ⊤ :=
        measure_ne_top _ _
      have hreal : 1 - c ≤ μX.real {x : rowSpace | (x, z) ∈ pSet} := by
        dsimp [c]
        exact hbound z
      have hreal' : 1 - c ≤ (μX {x : rowSpace | (x, z) ∈ pSet}).toReal := by
        simpa [MeasureTheory.measureReal_def] using hreal
      calc
        ENNReal.ofReal (1 - c) ≤
            ENNReal.ofReal (μX {x : rowSpace | (x, z) ∈ pSet}).toReal :=
          ENNReal.ofReal_le_ofReal hreal'
        _ = μX {x : rowSpace | (x, z) ∈ pSet} :=
          ENNReal.ofReal_toReal hfin
    have hμZuniv : μZ Set.univ = 1 := by
      rw [show μZ = μ.map Z from rfl, Measure.map_apply hZ_full_meas
        MeasurableSet.univ]
      simp
    have hint_ge : ENNReal.ofReal (1 - c) ≤
        ∫⁻ z, μX ((fun x => (x, z)) ⁻¹' pSet) ∂μZ := by
      have hconst : (∫⁻ z, ENNReal.ofReal (1 - c) ∂μZ) =
          ENNReal.ofReal (1 - c) := by
        rw [lintegral_const, hμZuniv, mul_one]
      rw [← hconst]
      exact lintegral_mono (fun z => hsec_enn z)
    have hgood_enn : ENNReal.ofReal (1 - c) ≤ μ goodSet := by
      rw [hmeasure_good]
      exact hint_ge
    have hgood_real : 1 - c ≤ μ.real goodSet := by
      have hto := ENNReal.toReal_mono (measure_ne_top μ goodSet) hgood_enn
      simpa [MeasureTheory.measureReal_def, ENNReal.toReal_ofReal hc_le_one] using hto
    have hbad_subset : bad m ⊆ goodSetᶜ := by
      intro ω hω hgoodmem
      rcases hω with ⟨hE, hVne, hfail⟩
      have hZeq := hZ_eq_V ω hE
      simp only [goodSet, Set.mem_preimage, pairFun] at hgoodmem
      have htnonneg : 0 ≤
          Statlib.HighDim.MatrixAnalysis.frobeniusNorm (Z ω) /
            (Real.sqrt (n : ℝ) * twoToInfNorm (Z ω)) := by
        apply div_nonneg (hfrob_nonneg (Z ω))
        exact mul_nonneg (Real.sqrt_nonneg _) (htwo_nonneg (Z ω))
      have hphipos_z : phipos
          (Statlib.HighDim.MatrixAnalysis.frobeniusNorm (Z ω) /
            (Real.sqrt (n : ℝ) * twoToInfNorm (Z ω))) =
          phi (Statlib.HighDim.MatrixAnalysis.frobeniusNorm (Z ω) /
            (Real.sqrt (n : ℝ) * twoToInfNorm (Z ω))) := by
        simp [phipos, max_eq_left htnonneg]
      have hgood_ineq : l2VecNorm (rowVecMul A Astar m (Vleave m ω) ω) ≤
          dStar * twoToInfNorm (Vleave m ω) *
            phi (Statlib.HighDim.MatrixAnalysis.frobeniusNorm (Vleave m ω) /
              (Real.sqrt (n : ℝ) * twoToInfNorm (Vleave m ω))) := by
        rcases hgoodmem with hz0 | hle
        · exact absurd (hZeq ▸ hz0) hVne
        · rw [← hZeq]
          rw [← hrow_eq ω (Z ω)] at hle
          simpa [hphipos_z] using hle
      exact hfail hgood_ineq
    have hbad_le : μ.real (bad m) ≤ μ.real goodSetᶜ :=
      MeasureTheory.measureReal_mono hbad_subset
    have hgood_compl : μ.real goodSetᶜ = 1 - μ.real goodSet := by
      rw [MeasureTheory.measureReal_compl hgood_meas]
      have huniv : μ.real Set.univ = 1 := by
        rw [MeasureTheory.measureReal_def]
        simp
      rw [huniv]
    calc
      μ.real (bad m) ≤ μ.real goodSetᶜ := hbad_le
      _ = 1 - μ.real goodSet := hgood_compl
      _ ≤ c := by linarith [hgood_real]
      _ = delta1 / (n : ℝ) := rfl
  have hRprob : 1 - delta1 ≤ μ.real R := by
    classical
    have hgen : ∀ s : Finset (Fin n),
        μ.real (⋃ m ∈ s, bad m) ≤ ∑ m ∈ s, μ.real (bad m) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          have hset : (⋃ m ∈ insert a s, bad m) =
              bad a ∪ (⋃ m ∈ s, bad m) := by
            ext ω
            simp [ha]
          rw [hset, Finset.sum_insert ha]
          exact (MeasureTheory.measureReal_union_le _ _).trans
            (add_le_add (le_refl (μ.real (bad a))) ih)
    have hunion_le : μ.real (⋃ m : Fin n, bad m) ≤ delta1 := by
      have h := hgen Finset.univ
      have hsum_le : (∑ m ∈ (Finset.univ : Finset (Fin n)), μ.real (bad m)) ≤ delta1 := by
        calc
          (∑ m ∈ (Finset.univ : Finset (Fin n)), μ.real (bad m)) ≤
              ∑ m : Fin n, delta1 / (n : ℝ) := by
            exact Finset.sum_le_sum (fun m _ => hbad_each m)
          _ = delta1 := by
            simp [Finset.sum_const, Fintype.card_fin]
            have hn : (n : ℝ) ≠ 0 := by
              have hnpos : 0 < n := by omega
              exact_mod_cast (Nat.ne_of_gt hnpos)
            field_simp [hn]
      have hUi : (⋃ m ∈ (Finset.univ : Finset (Fin n)), bad m) =
          ⋃ m : Fin n, bad m := by
        ext ω; simp
      rw [hUi] at h
      exact h.trans hsum_le
    have hcompl : μ.real R = μ.real (⋃ m : Fin n, bad m)ᶜ := rfl
    have hsum : (1 : ℝ) ≤ μ.real (⋃ m : Fin n, bad m) +
        μ.real (⋃ m : Fin n, bad m)ᶜ := by
      have hu : (⋃ m : Fin n, bad m) ∪ (⋃ m : Fin n, bad m)ᶜ = Set.univ := by
        ext ω
        simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ]
        exact iff_true_intro (em (ω ∈ ⋃ m : Fin n, bad m))
      have hle := MeasureTheory.measureReal_union_le (μ := μ)
        (⋃ m : Fin n, bad m) (⋃ m : Fin n, bad m)ᶜ
      rw [hu] at hle
      simpa using hle
    linarith
  refine ⟨R, hRprob, ?_⟩
  intro ω hω hE m
  have hnot : ω ∉ bad m := by
    have h := hω
    simp only [R, Set.mem_compl_iff, Set.mem_iUnion, not_exists] at h
    exact h m
  have hgood : Vleave m ω = 0 ∨
      l2VecNorm (rowVecMul A Astar m (Vleave m ω) ω) ≤
        dStar * twoToInfNorm (Vleave m ω) *
          phi (Statlib.HighDim.MatrixAnalysis.frobeniusNorm (Vleave m ω) /
               (Real.sqrt (n : ℝ) * twoToInfNorm (Vleave m ω))) := by
    by_cases hzero : Vleave m ω = 0
    · exact Or.inl hzero
    · refine Or.inr ?_
      by_contra hfail
      exact hnot ⟨hE, hzero, hfail⟩
  have hres := hDet ω hE m (by simpa [Vleave] using hgood)
  simpa [Vleave] using hres
  /- @proof-region region.target-node.session.ffc1a99d20b61171 end -/

end Statlib.Imported

