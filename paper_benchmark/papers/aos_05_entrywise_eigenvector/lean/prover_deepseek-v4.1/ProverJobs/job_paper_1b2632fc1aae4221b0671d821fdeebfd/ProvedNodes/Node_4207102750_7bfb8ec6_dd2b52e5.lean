import Lean
import ProverJobs.job_paper_1b2632fc1aae4221b0671d821fdeebfd.Vocabulary
import ProverJobs.job_paper_1b2632fc1aae4221b0671d821fdeebfd.Base

namespace PaperProofTasks.job_paper_1b2632fc1aae4221b0671d821fdeebfd

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_1b2632fc1aae4221b0671d821fdeebfd.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
universe u

set_option autoImplicit false in
theorem rowwise_deviation_concentration_7bfb8ec6 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
    (A : Ω → Matrix (Fin n) (Fin n) ℝ)
    (hA_sym : ∀ ω, (A ω).IsHermitian)
    (hA_meas : ∀ i j : Fin n, Measurable (fun ω => A ω i j))
    (phi : ℝ → ℝ)
    (hphi_mono : MonotoneOn phi (Set.Ici (0 : ℝ)))
    (delta1 : ℝ) (hdelta1_pos : 0 < delta1),
    let Astar : Matrix (Fin n) (Fin n) ℝ := matrixExpectation μ A
    let hAstar : Astar.IsHermitian := matrixExpectation_isHermitian μ A hA_sym
    let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
    let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
    let dStar : ℝ := deltaStar lamStar hr hsr
    (0 < dStar) →
    (∀ (m : Fin n) (W : Matrix (Fin n) (Fin r) ℝ),
      μ.real {ω : Ω |
        l2VecNorm (rowVecMul A Astar m W ω) ≤
          dStar * twoToInfNorm W *
            phi (Statlib.HighDim.MatrixAnalysis.frobeniusNorm W /
                 (Real.sqrt (n : ℝ) * twoToInfNorm W))} ≥
        1 - delta1 / (n : ℝ)) →
    μ.real {ω : Ω |
      twoToInfNorm ((A ω - Astar) * Ustar) ≤
        dStar * phi 1 * twoToInfNorm Ustar} ≥ 1 - delta1 := by
  /- @proof-region region.target-node.session.47939fcb8f9da247 begin -/
  classical
  intro Ω _ μ _ n r s hr hsr A hA_sym hA_meas phi hphi_mono delta1 hdelta1_pos
  dsimp only
  intro hd_pos hrow
  let Astar : Matrix (Fin n) (Fin n) ℝ := matrixExpectation μ A
  let hAstar : Astar.IsHermitian := matrixExpectation_isHermitian μ A hA_sym
  let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
  let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
  let dStar : ℝ := deltaStar lamStar hr hsr
  change μ.real {ω : Ω |
      twoToInfNorm ((A ω - Astar) * Ustar) ≤
        dStar * phi 1 * twoToInfNorm Ustar} ≥ 1 - delta1
  let M : ℝ := twoToInfNorm Ustar
  let F : ℝ := Statlib.HighDim.MatrixAnalysis.frobeniusNorm Ustar
  let x : ℝ := F / (Real.sqrt (n : ℝ) * M)
  have hn : 0 < n := by omega
  have hM_nonneg : 0 ≤ M := by
    dsimp [M, twoToInfNorm]
    let i0 : Fin n := ⟨0, hn⟩
    refine le_trans ?_ (le_ciSup
      (f := fun i : Fin n => l2VecNorm (fun j : Fin r => Ustar i j))
      (Finite.bddAbove_range _) i0)
    exact Real.sqrt_nonneg _
  have hF_nonneg : 0 ≤ F := by
    dsimp [F]
    exact Real.sqrt_nonneg _
  have hF_le : F ≤ Real.sqrt (n : ℝ) * M := by
    have hrow_le : ∀ i : Fin n,
        l2VecNorm (fun j : Fin r => Ustar i j) ≤ M := by
      intro i
      dsimp [M, twoToInfNorm]
      exact le_ciSup
        (f := fun i : Fin n => l2VecNorm (fun j : Fin r => Ustar i j))
        (Finite.bddAbove_range _) i
    have hl2_nonneg : ∀ i : Fin n,
        0 ≤ Statlib.HighDim.Vocabulary.l2NormSq
          (fun j : Fin r => Ustar i j) := by
      intro i
      unfold Statlib.HighDim.Vocabulary.l2NormSq
      positivity
    have hsum_le :
        (∑ i : Fin n, Statlib.HighDim.Vocabulary.l2NormSq
          (fun j : Fin r => Ustar i j)) ≤ (n : ℝ) * M ^ 2 := by
      calc
        (∑ i : Fin n, Statlib.HighDim.Vocabulary.l2NormSq
            (fun j : Fin r => Ustar i j))
            = ∑ i : Fin n, (l2VecNorm (fun j : Fin r => Ustar i j)) ^ 2 := by
              apply Finset.sum_congr rfl
              intro i _
              unfold l2VecNorm
              rw [Real.sq_sqrt (hl2_nonneg i)]
        _ ≤ ∑ _i : Fin n, M ^ 2 := by
              apply Finset.sum_le_sum
              intro i _
              exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hrow_le i) 2
        _ = (n : ℝ) * M ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
    have hF_eq : F = Real.sqrt
        (∑ i : Fin n, Statlib.HighDim.Vocabulary.l2NormSq
          (fun j : Fin r => Ustar i j)) := by
      dsimp [F, Statlib.HighDim.MatrixAnalysis.frobeniusNorm,
        Statlib.HighDim.Vocabulary.l2NormSq]
    rw [hF_eq]
    refine le_trans (Real.sqrt_le_sqrt hsum_le) ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hM_nonneg]
  have hden_nonneg : 0 ≤ Real.sqrt (n : ℝ) * M :=
    mul_nonneg (Real.sqrt_nonneg _) hM_nonneg
  have hx_nonneg : 0 ≤ x := div_nonneg hF_nonneg hden_nonneg
  have hx_le_one : x ≤ 1 := by
    by_cases hden : Real.sqrt (n : ℝ) * M = 0
    · dsimp [x]
      rw [hden]
      simp
    · have hden_pos : 0 < Real.sqrt (n : ℝ) * M :=
        lt_of_le_of_ne hden_nonneg (Ne.symm hden)
      dsimp [x]
      rw [div_le_one hden_pos]
      exact hF_le
  have hphi_x : phi x ≤ phi 1 := by
    exact hphi_mono hx_nonneg (by norm_num) hx_le_one
  let Good : Fin n → Set Ω := fun m =>
    {ω : Ω | l2VecNorm (rowVecMul A Astar m Ustar ω) ≤ dStar * phi 1 * M}
  have hGood_ge : ∀ m : Fin n, μ.real (Good m) ≥ 1 - delta1 / (n : ℝ) := by
    intro m
    have hbase := hrow m Ustar
    have hthr : dStar * M * phi x ≤ dStar * phi 1 * M := by
      calc
        dStar * M * phi x ≤ dStar * M * phi 1 :=
          mul_le_mul_of_nonneg_left hphi_x
            (mul_nonneg (le_of_lt hd_pos) hM_nonneg)
        _ = dStar * phi 1 * M := by ring
    have hsub : {ω : Ω |
        l2VecNorm (rowVecMul A Astar m Ustar ω) ≤
          dStar * twoToInfNorm Ustar *
            phi (Statlib.HighDim.MatrixAnalysis.frobeniusNorm Ustar /
              (Real.sqrt (n : ℝ) * twoToInfNorm Ustar))} ⊆ Good m := by
      intro ω hω
      exact le_trans hω hthr
    exact le_trans hbase (measureReal_mono hsub)
  have hGood_meas : ∀ m : Fin n, MeasurableSet (Good m) := by
    intro m
    have hcoord : ∀ k : Fin r, Measurable (fun ω : Ω =>
        rowVecMul A Astar m Ustar ω k) := by
      intro k
      unfold rowVecMul
      apply Finset.measurable_sum
      intro i _
      exact ((hA_meas i m).sub measurable_const).mul measurable_const
    have hrowfun : Measurable (fun ω : Ω =>
        rowVecMul A Astar m Ustar ω) :=
      measurable_pi_iff.mpr hcoord
    have hnorm_cont : Continuous (fun v : Fin r → ℝ => l2VecNorm v) := by
      simp only [l2VecNorm, Statlib.HighDim.Vocabulary.l2NormSq]
      continuity
    have hnorm_meas : Measurable (fun ω : Ω =>
        l2VecNorm (rowVecMul A Astar m Ustar ω)) :=
      hnorm_cont.measurable.comp hrowfun
    dsimp [Good]
    exact measurableSet_le hnorm_meas measurable_const
  have hBad_le : ∀ m : Fin n, μ.real (Good m)ᶜ ≤ delta1 / (n : ℝ) := by
    intro m
    rw [measureReal_compl (hGood_meas m)]
    have huniv : μ.real (Set.univ : Set Ω) = 1 := by simp
    rw [huniv]
    linarith [hGood_ge m]
  have hUnion_le : μ.real (⋃ m : Fin n, (Good m)ᶜ) ≤ delta1 := by
    have h1 := MeasureTheory.measureReal_biUnion_finset_le
      (μ := μ) (s := (Finset.univ : Finset (Fin n)))
      (f := fun m => (Good m)ᶜ)
    have hsum : (∑ m : Fin n, μ.real (Good m)ᶜ) ≤ delta1 := by
      calc
        (∑ m : Fin n, μ.real (Good m)ᶜ)
            ≤ ∑ _m : Fin n, delta1 / (n : ℝ) :=
              Finset.sum_le_sum (fun m _ => hBad_le m)
        _ = (n : ℝ) * (delta1 / (n : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ = delta1 := by
              have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
              field_simp [hnR]
    exact le_trans (by simpa using h1) hsum
  have hInter_ge : μ.real (⋂ m : Fin n, Good m) ≥ 1 - delta1 := by
    have hB_meas : MeasurableSet (⋃ m : Fin n, (Good m)ᶜ) :=
      MeasurableSet.iUnion (fun m => (hGood_meas m).compl)
    have hEq : (⋂ m : Fin n, Good m) =
        (⋃ m : Fin n, (Good m)ᶜ)ᶜ := by
      ext ω
      simp
    rw [hEq, measureReal_compl hB_meas]
    have huniv : μ.real (Set.univ : Set Ω) = 1 := by simp
    rw [huniv]
    linarith
  have hTarget_subset : (⋂ m : Fin n, Good m) ⊆
      {ω : Ω | twoToInfNorm ((A ω - Astar) * Ustar) ≤
        dStar * phi 1 * twoToInfNorm Ustar} := by
    intro ω hω
    have hrow_bound : ∀ m : Fin n,
        l2VecNorm (fun k : Fin r =>
          (((A ω - Astar) * Ustar) m k)) ≤ dStar * phi 1 * M := by
      intro m
      have hm : ω ∈ Good m := (Set.mem_iInter.mp hω) m
      have hrow_eq : rowVecMul A Astar m Ustar ω =
          (fun k : Fin r => (((A ω - Astar) * Ustar) m k)) := by
        funext k
        have hAentry : ∀ i : Fin n, A ω i m = A ω m i := by
          intro i
          simpa using (hA_sym ω).apply m i
        have hAstarEntry : ∀ i : Fin n, Astar i m = Astar m i := by
          intro i
          simpa using hAstar.apply m i
        calc
          rowVecMul A Astar m Ustar ω k
              = ∑ i : Fin n, (A ω i m - Astar i m) * Ustar i k := rfl
          _ = ∑ i : Fin n, (A ω m i - Astar m i) * Ustar i k := by
              apply Finset.sum_congr rfl
              intro i _
              rw [hAentry i, hAstarEntry i]
          _ = (((A ω - Astar) * Ustar) m k) := by
              simp [Matrix.mul_apply, Matrix.sub_apply]
      simpa [Good, hrow_eq] using hm
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hsup : twoToInfNorm ((A ω - Astar) * Ustar) ≤
        dStar * phi 1 * M := by
      change (⨆ m : Fin n, l2VecNorm (fun k : Fin r =>
        (((A ω - Astar) * Ustar) m k))) ≤ dStar * phi 1 * M
      exact ciSup_le hrow_bound
    exact hsup
  have hTarget_ge : μ.real {ω : Ω |
      twoToInfNorm ((A ω - Astar) * Ustar) ≤
        dStar * phi 1 * twoToInfNorm Ustar} ≥ 1 - delta1 :=
    le_trans hInter_ge (measureReal_mono hTarget_subset)
  simpa [M, Ustar, dStar] using hTarget_ge
  /- @proof-region region.target-node.session.47939fcb8f9da247 end -/

end Statlib.Imported

