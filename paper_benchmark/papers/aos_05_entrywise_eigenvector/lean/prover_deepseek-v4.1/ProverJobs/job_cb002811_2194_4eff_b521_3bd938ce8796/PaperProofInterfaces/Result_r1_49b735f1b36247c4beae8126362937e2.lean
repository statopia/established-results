import Lean
import ProverJobs.job_paper_1b2632fc1aae4221b0671d821fdeebfd.Vocabulary
import ProverJobs.job_paper_1b2632fc1aae4221b0671d821fdeebfd.ProvedNodes
import ProverJobs.job_paper_1b2632fc1aae4221b0671d821fdeebfd.Base

namespace PaperProofTasks.job_paper_1b2632fc1aae4221b0671d821fdeebfd

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
universe u

theorem paper_1b2632fc1aae4221b0671d821fdeebfd
    {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A : Ω → Matrix (Fin n) (Fin n) ℝ)
    (hA_sym : ∀ ω, (A ω).IsHermitian)
    (hA_meas : ∀ i j : Fin n, Measurable (fun ω => A ω i j))
    (hA_int : ∀ i j : Fin n, Integrable (fun ω => A ω i j) μ)
    (phi : ℝ → ℝ)
    (hphi_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ phi x)
    (hphi_cont : ContinuousOn phi (Set.Ici (0 : ℝ)))
    (hphi_mono : MonotoneOn phi (Set.Ici (0 : ℝ)))
    (hphi_zero : phi 0 = 0)
    (hphi_ratio : AntitoneOn (fun x : ℝ => phi x / x) (Set.Ioi (0 : ℝ)))
    (delta1 : ℝ)
    (hdelta1_pos : 0 < delta1) (hdelta1_lt : delta1 < 1) :
    let Astar : Matrix (Fin n) (Fin n) ℝ := matrixExpectation μ A
    let hAstar : Astar.IsHermitian := matrixExpectation_isHermitian μ A hA_sym
    let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
    let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
    let LamStar : Matrix (Fin r) (Fin r) ℝ := eigenBlockDiag lamStar hsr
    let dStar : ℝ := deltaStar lamStar hr hsr
    (0 < dStar) →
    (∀ (m : Fin n) (W : Matrix (Fin n) (Fin r) ℝ),
      μ.real {ω : Ω |
        l2VecNorm (rowVecMul A Astar m W ω) ≤
          dStar * twoToInfNorm W *
            phi (Statlib.HighDim.MatrixAnalysis.frobeniusNorm W /
                 (Real.sqrt (n : ℝ) * twoToInfNorm W))}
        ≥ 1 - delta1 / (n : ℝ)) →
    μ.real {ω : Ω |
      twoToInfNorm ((A ω - Astar) * Ustar) ≤
        dStar * phi 1 * twoToInfNorm Ustar ∧
      twoToInfNorm ((A ω) * Ustar) ≤
        (Statlib.HighDim.MatrixAnalysis.opNorm LamStar + dStar * phi 1) *
          twoToInfNorm Ustar} ≥ 1 - delta1
:= by
  /- @proof-region region.root.db631e6d86ef begin -/
  dsimp only
  intro hdStar hA4
  have hconc :=
    rowwise_deviation_concentration_7bfb8ec6 μ n r s hr hsr A hA_sym hA_meas
      phi hphi_mono delta1 hdelta1_pos hdStar hA4
  let Astar : Matrix (Fin n) (Fin n) ℝ := matrixExpectation μ A
  let hAstar : Astar.IsHermitian := matrixExpectation_isHermitian μ A hA_sym
  let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
  let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
  let LamStar : Matrix (Fin r) (Fin r) ℝ := eigenBlockDiag lamStar hsr
  let dStar : ℝ := deltaStar lamStar hr hsr
  have hnorm_l2 (d : ℕ) (v : Fin d → ℝ) :
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ = l2VecNorm v := by
    rw [EuclideanSpace.norm_eq]
    simp [l2VecNorm, Statlib.HighDim.Vocabulary.l2NormSq]
  have hnorm_ofLp (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
      ‖y‖ = l2VecNorm y.ofLp := by
    simpa using hnorm_l2 d y.ofLp
  have hEigCol (k : Fin r) :
      Astar.mulVec (fun i => Ustar i k) =
        lamStar ⟨s + k.1, by have hk := k.2; omega⟩ •
          (fun i => Ustar i k) := by
    let idx : Fin n := ⟨s + k.1, by have hk := k.2; omega⟩
    let hsym : (Matrix.toEuclideanLin Astar).IsSymmetric :=
      (Matrix.isHermitian_iff_isSymmetric.1 hAstar)
    have hev := LinearMap.IsSymmetric.hasEigenvector_eigenvectorBasis
      hsym finrank_euclideanSpace_fin idx
    have hvec := Module.End.HasEigenvector.apply_eq_smul hev
    rw [Matrix.toEuclideanLin_apply] at hvec
    have hvec' := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x.ofLp) hvec
    change Astar.mulVec
        ((hsym.eigenvectorBasis finrank_euclideanSpace_fin idx).ofLp) =
      (hsym.eigenvalues finrank_euclideanSpace_fin idx) •
        ((hsym.eigenvectorBasis finrank_euclideanSpace_fin idx).ofLp) at hvec'
    exact hvec'
  have hAU : Astar * Ustar = Ustar * LamStar := by
    ext i k
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hcol := congrFun (hEigCol k) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hcol
    simp [LamStar, eigenBlockDiag, Matrix.diagonal]
    rw [hcol]
    exact mul_comm _ _
  have hAstarbound :
      twoToInfNorm (Astar * Ustar) ≤
        Statlib.HighDim.MatrixAnalysis.opNorm LamStar * twoToInfNorm Ustar := by
    rw [hAU, twoToInfNorm]
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine ciSup_le ?_
    intro i
    let x : Fin r → ℝ := fun j => Ustar i j
    let xe : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 x
    have hrow_coord : ((Matrix.toEuclideanLin LamStar) xe).ofLp =
        fun k => (Ustar * LamStar) i k := by
      ext k
      rw [Matrix.toEuclideanLin_apply]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, x]
      simp [LamStar, eigenBlockDiag, Matrix.diagonal]
      exact mul_comm _ _
    have hv := Statlib.HighDim.MatrixAnalysis.opNorm_vec_le LamStar xe
    have hnorm_row : ‖(Matrix.toEuclideanLin LamStar) xe‖ =
        l2VecNorm (fun k => (Ustar * LamStar) i k) := by
      rw [hnorm_ofLp]
      exact congrArg l2VecNorm hrow_coord
    rw [hnorm_row] at hv
    have hxe_norm : ‖xe‖ = l2VecNorm x := hnorm_l2 r x
    have hnormx_le : l2VecNorm x ≤ twoToInfNorm Ustar := by
      rw [twoToInfNorm]
      exact le_ciSup (f := fun j : Fin n => l2VecNorm (fun k => Ustar j k))
        (Set.Finite.bddAbove (Set.finite_range _)) i
    have hop_nonneg : 0 ≤ Statlib.HighDim.MatrixAnalysis.opNorm LamStar :=
      Statlib.HighDim.MatrixAnalysis.opNorm_nonneg LamStar
    calc
      l2VecNorm (fun k => (Ustar * LamStar) i k)
          ≤ Statlib.HighDim.MatrixAnalysis.opNorm LamStar * ‖xe‖ := hv
      _ = Statlib.HighDim.MatrixAnalysis.opNorm LamStar * l2VecNorm x := by
            rw [hxe_norm]
      _ ≤ Statlib.HighDim.MatrixAnalysis.opNorm LamStar * twoToInfNorm Ustar := by
            exact mul_le_mul_of_nonneg_left hnormx_le hop_nonneg
  have hrow_triangle (d : ℕ) (u v : Fin d → ℝ) :
      l2VecNorm (u + v) ≤ l2VecNorm u + l2VecNorm v := by
    have hadd : (WithLp.toLp 2 (u + v) : EuclideanSpace ℝ (Fin d)) =
        (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) +
          (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) := by
      simp
    calc
      l2VecNorm (u + v) = ‖(WithLp.toLp 2 (u + v) : EuclideanSpace ℝ (Fin d))‖ :=
        (hnorm_l2 d (u + v)).symm
      _ = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) +
            (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := by rw [hadd]
      _ ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ +
            ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := norm_add_le _ _
      _ = l2VecNorm u + l2VecNorm v := by
        rw [hnorm_l2 d u, hnorm_l2 d v]
  have hnpos : 0 < n := by omega
  haveI : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
  have htwo_triangle (M N : Matrix (Fin n) (Fin r) ℝ) :
      twoToInfNorm (M + N) ≤ twoToInfNorm M + twoToInfNorm N := by
    rw [twoToInfNorm]
    refine ciSup_le ?_
    intro i
    have hrow := hrow_triangle r (fun k => M i k) (fun k => N i k)
    have hrow' : l2VecNorm (fun k => (M + N) i k) ≤
        l2VecNorm (fun k => M i k) + l2VecNorm (fun k => N i k) := by
      simpa using hrow
    have hM : l2VecNorm (fun k => M i k) ≤ twoToInfNorm M := by
      rw [twoToInfNorm]
      exact le_ciSup (f := fun j : Fin n => l2VecNorm (fun k => M j k))
        (Set.Finite.bddAbove (Set.finite_range _)) i
    have hN : l2VecNorm (fun k => N i k) ≤ twoToInfNorm N := by
      rw [twoToInfNorm]
      exact le_ciSup (f := fun j : Fin n => l2VecNorm (fun k => N j k))
        (Set.Finite.bddAbove (Set.finite_range _)) i
    exact hrow'.trans (add_le_add hM hN)
  have hsubset :
      {ω : Ω | twoToInfNorm ((A ω - Astar) * Ustar) ≤
          dStar * phi 1 * twoToInfNorm Ustar} ⊆
        {ω : Ω |
          twoToInfNorm ((A ω - Astar) * Ustar) ≤
            dStar * phi 1 * twoToInfNorm Ustar ∧
          twoToInfNorm (A ω * Ustar) ≤
            (Statlib.HighDim.MatrixAnalysis.opNorm LamStar + dStar * phi 1) *
              twoToInfNorm Ustar} := by
    intro ω hω
    refine ⟨hω, ?_⟩
    have hsplit : A ω * Ustar =
        (A ω - Astar) * Ustar + Astar * Ustar := by
      ext i j
      simp [Matrix.mul_apply, sub_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
    calc
      twoToInfNorm (A ω * Ustar)
          = twoToInfNorm (((A ω - Astar) * Ustar) + Astar * Ustar) := by rw [hsplit]
      _ ≤ twoToInfNorm ((A ω - Astar) * Ustar) + twoToInfNorm (Astar * Ustar) :=
        htwo_triangle _ _
      _ ≤ dStar * phi 1 * twoToInfNorm Ustar +
            Statlib.HighDim.MatrixAnalysis.opNorm LamStar *
              twoToInfNorm Ustar :=
        add_le_add hω hAstarbound
      _ = (Statlib.HighDim.MatrixAnalysis.opNorm LamStar + dStar * phi 1) *
            twoToInfNorm Ustar := by ring
  have hmono :
      μ.real {ω : Ω | twoToInfNorm ((A ω - Astar) * Ustar) ≤
          dStar * phi 1 * twoToInfNorm Ustar} ≤
        μ.real {ω : Ω |
          twoToInfNorm ((A ω - Astar) * Ustar) ≤
            dStar * phi 1 * twoToInfNorm Ustar ∧
          twoToInfNorm (A ω * Ustar) ≤
            (Statlib.HighDim.MatrixAnalysis.opNorm LamStar + dStar * phi 1) *
              twoToInfNorm Ustar} :=
    MeasureTheory.measureReal_mono hsubset
  linarith
  /- @proof-region region.root.db631e6d86ef end -/

end Statlib.Imported

