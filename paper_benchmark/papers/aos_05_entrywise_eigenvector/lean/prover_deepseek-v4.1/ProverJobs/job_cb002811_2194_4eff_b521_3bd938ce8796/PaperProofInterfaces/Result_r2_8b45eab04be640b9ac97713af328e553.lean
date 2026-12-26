import Lean
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ExternalNodes.Node_38e3a4e7285747378976
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ExternalNodes.Node_88335ef1f5214b9f876d
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ExternalNodes.Node_9fd2d23e1bf84b98bac4
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ExternalNodes.Node_a8c7da3af12346af9990
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Vocabulary
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.ProvedNodes
import ProverJobs.job_cb002811_2194_4eff_b521_3bd938ce8796.Base

namespace PaperProofTasks.job_cb002811_2194_4eff_b521_3bd938ce8796

open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

theorem Theorem_2_1 :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n r s : ℕ) (hr : 1 ≤ r) (hsr : s + r ≤ n)
      (A : Ω → Matrix (Fin n) (Fin n) ℝ)
      (hA_sym : ∀ ω, (A ω).IsHermitian)
      (hA_meas : ∀ i j : Fin n, Measurable (fun ω => A ω i j))
      (hA_int : ∀ i j : Fin n, Integrable (fun ω => A ω i j) μ)
      (gamma : ℝ) (hgamma : 0 ≤ gamma)
      (phi : ℝ → ℝ)
      (hphi_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ phi x)
      (hphi_cont : ContinuousOn phi (Set.Ici (0 : ℝ)))
      (hphi_mono : MonotoneOn phi (Set.Ici (0 : ℝ)))
      (hphi_zero : phi 0 = 0)
      (hphi_ratio : AntitoneOn (fun x : ℝ => phi x / x) (Set.Ioi (0 : ℝ)))
      (delta0 delta1 : ℝ)
      (hdelta0 : 0 < delta0) (hdelta0_lt : delta0 < 1)
      (hdelta1 : 0 < delta1) (hdelta1_lt : delta1 < 1),
      let Astar : Matrix (Fin n) (Fin n) ℝ := matrixExpectation μ A
      let hAstar : Astar.IsHermitian := matrixExpectation_isHermitian μ A hA_sym
      let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
      let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
      let LamStar : Matrix (Fin r) (Fin r) ℝ := eigenBlockDiag lamStar hsr
      let dStar : ℝ := deltaStar lamStar hr hsr
      let kappa : ℝ := kappaOf lamStar hr hsr
      (0 < dStar) →
      (twoToInfNorm Astar ≤ gamma * dStar) →
      rowColIndependence A μ →
      (32 * kappa * max gamma (phi gamma) ≤ 1) →
      μ.real {ω : Ω |
        Statlib.HighDim.MatrixAnalysis.opNorm (A ω - Astar) ≤ gamma * dStar}
        ≥ 1 - delta0 →
      (∀ (m : Fin n) (W : Matrix (Fin n) (Fin r) ℝ),
        μ.real {ω : Ω |
          l2VecNorm (rowVecMul A Astar m W ω) ≤
            dStar * twoToInfNorm W *
              phi (Statlib.HighDim.MatrixAnalysis.frobeniusNorm W /
                   (Real.sqrt (n : ℝ) * twoToInfNorm W))}
          ≥ 1 - delta1 / (n : ℝ)) →
      μ.real {ω : Ω |
        let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock (A ω) (hA_sym ω) hsr
        let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
        let sgnH : Matrix (Fin r) (Fin r) ℝ := matrixSign H
        let firstOrder : Matrix (Fin n) (Fin r) ℝ := A ω * Ustar * (LamStar)⁻¹
        (twoToInfNorm U ≤
          C1 * ((kappa + phi 1) * twoToInfNorm Ustar +
            gamma * twoToInfNorm Astar / dStar)) ∧
        (twoToInfNorm (U * sgnH - firstOrder) ≤
          C2 * (kappa * (kappa + phi 1) * (gamma + phi gamma) *
              twoToInfNorm Ustar + gamma * twoToInfNorm Astar / dStar)) ∧
        (twoToInfNorm (U * sgnH - Ustar) ≤
          twoToInfNorm (U * sgnH - firstOrder) + phi 1 * twoToInfNorm Ustar)}
        ≥ 1 - delta0 - 2 * delta1
:= by
  /- @proof-region region.root.eb1751704713 begin -/
  refine ⟨128, 1024, by norm_num, by norm_num, ?_⟩
  intro Ω _ μ _ n r s hr hsr A hA_sym hA_meas hA_int
    gamma hgamma phi hphi_nonneg hphi_cont hphi_mono hphi_zero hphi_ratio
    delta0 delta1 hdelta0 hdelta0_lt hdelta1 hdelta1_lt
  dsimp only
  intro hdStar hAstar_le h_indep h_small hE0 hA4
  let Astar : Matrix (Fin n) (Fin n) ℝ := matrixExpectation μ A
  let hAstar : Astar.IsHermitian := matrixExpectation_isHermitian μ A hA_sym
  let lamStar : Fin n → ℝ := sortedEigenvalues Astar hAstar
  let Ustar : Matrix (Fin n) (Fin r) ℝ := eigenBlock Astar hAstar hsr
  let LamStar : Matrix (Fin r) (Fin r) ℝ := eigenBlockDiag lamStar hsr
  let dStar : ℝ := deltaStar lamStar hr hsr
  let kappa : ℝ := kappaOf lamStar hr hsr
  let Aleave : Fin n → Ω → Matrix (Fin n) (Fin n) ℝ :=
    fun m ω => Matrix.of fun i j => if i = m ∨ j = m then (0 : ℝ) else A ω i j
  have hAleave : ∀ (m : Fin n) (ω : Ω) (i j : Fin n),
      Aleave m ω i j = if i = m ∨ j = m then (0 : ℝ) else A ω i j := by
    intro m ω i j
    rfl
  have hAleave_sym : ∀ m ω, (Aleave m ω).IsHermitian := by
    intro m ω
    unfold Matrix.IsHermitian
    ext i j
    simp only [Matrix.conjTranspose_apply, Aleave, Matrix.of_apply]
    by_cases h : i = m ∨ j = m
    · have h' : j = m ∨ i = m := by tauto
      simp [h, h']
    · have h' : ¬ (j = m ∨ i = m) := by tauto
      simp only [h, h', if_false]
      have hH := hA_sym ω
      unfold Matrix.IsHermitian at hH
      have hij := congrFun (congrFun hH j) i
      simpa [Matrix.conjTranspose_apply] using hij.symm
  have hAleave_meas : ∀ (m : Fin n) (i j : Fin n),
      Measurable (fun ω : Ω => Aleave m ω i j) := by
    intro m i j
    simp only [Aleave, Matrix.of_apply]
    split_ifs
    · exact measurable_const
    · exact hA_meas i j
  have hU_exist : ∀ m : Fin n,
      ∃ U : Ω → Matrix (Fin n) (Fin r) ℝ,
        (∀ (i : Fin n) (k : Fin r), Measurable fun ω : Ω => U ω i k) ∧
        ∀ ω : Ω,
          (U ω).transpose * U ω = (1 : Matrix (Fin r) (Fin r) ℝ) ∧
          Aleave m ω * U ω =
            U ω * eigenBlockDiag (sortedEigenvalues (Aleave m ω) (hAleave_sym m ω)) hsr := by
    intro m
    exact measurable_selected_eigenblock_12168a5f n r s hr hsr (Aleave m)
      (fun ω => hAleave_sym m ω) (fun i j => hAleave_meas m i j)
  choose Uleave hUleave_meas hUleave_prop using hU_exist
  have hUleave_eigen : ∀ (m : Fin n) (ω : Ω),
      ∃ hAm : (Aleave m ω).IsHermitian,
        (Uleave m ω).transpose * Uleave m ω = (1 : Matrix (Fin r) (Fin r) ℝ) ∧
        Aleave m ω * Uleave m ω =
          Uleave m ω * eigenBlockDiag (sortedEigenvalues (Aleave m ω) hAm) hsr := by
    intro m ω
    exact ⟨hAleave_sym m ω, (hUleave_prop m ω).1, (hUleave_prop m ω).2⟩
  have hsmallGamma : 32 * kappa * gamma ≤ 1 := by
    have hfin : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
    have habs_nonneg : 0 ≤ absEigMax lamStar hsr := by
      unfold absEigMax
      let k0 : Fin r := ⟨0, by omega⟩
      have hbdd : BddAbove (Set.range (fun k : Fin r =>
          |lamStar ⟨s + k.1, by have := k.2; omega⟩|)) :=
        (Set.finite_range _).bddAbove
      exact le_trans (abs_nonneg (lamStar ⟨s + k0.1, by have := k0.2; omega⟩))
        (le_ciSup hbdd k0)
    have hkappa_nonneg : 0 ≤ kappa := div_nonneg habs_nonneg (le_of_lt hdStar)
    exact le_trans (mul_le_mul_of_nonneg_left (le_max_left gamma (phi gamma))
      (mul_nonneg (by norm_num) hkappa_nonneg)) h_small
  have hLO := leave_one_out_row_bound_4b9503ba μ n r s hr hsr A hA_sym hA_meas hA_int
    Aleave hAleave Uleave hUleave_meas hUleave_eigen
    gamma hgamma phi hphi_nonneg hphi_cont hphi_mono hphi_zero hphi_ratio
    delta1 hdelta1 hdelta1_lt
    hdStar hAstar_le h_indep hsmallGamma (fun m W _hW => hA4 m W)
  rcases hLO with ⟨R, hRprob, hRbound⟩
  let E0 : Set Ω := {ω : Ω |
    Statlib.HighDim.MatrixAnalysis.opNorm (A ω - Astar) ≤ gamma * dStar}
  have hE0prob : 1 - delta0 ≤ μ.real E0 := by
    simpa [E0, Astar, dStar] using hE0
  have hE0_meas : MeasurableSet E0 := by
    dsimp [E0]
    simp only [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
    measurability
  let E4 : Set Ω := {ω : Ω |
    twoToInfNorm ((A ω - Astar) * Ustar) ≤ dStar * phi 1 * twoToInfNorm Ustar}
  have hE4_meas : MeasurableSet E4 := by
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hrow_bdd : ∀ ω : Ω, BddAbove (Set.range (fun i : Fin n =>
        l2VecNorm (fun j : Fin r => ((A ω - Astar) * Ustar) i j))) :=
      fun ω => (Set.finite_range _).bddAbove
    have hE4_eq : E4 = {ω : Ω | ∀ i : Fin n,
        l2VecNorm (fun j : Fin r => ((A ω - Astar) * Ustar) i j) ≤
            dStar * phi 1 * twoToInfNorm Ustar} := by
      ext ω
      simp only [E4, Set.mem_setOf_eq, twoToInfNorm]
      constructor
      · intro h i
        exact le_trans (le_ciSup (hrow_bdd ω) i) h
      · intro h
        exact ciSup_le h
    have hentry1 : ∀ (i : Fin n) (j : Fin r),
        Measurable (fun ω : Ω => ((A ω - Astar) * Ustar) i j) := by
      intro i j
      simp only [Matrix.mul_apply, Matrix.sub_apply]
      apply Finset.measurable_sum
      intro k _
      exact (hA_meas i k |>.sub measurable_const).mul measurable_const
    have hnorm1 : ∀ i : Fin n,
        Measurable (fun ω : Ω => l2VecNorm (fun j : Fin r =>
          ((A ω - Astar) * Ustar) i j)) := by
      intro i
      unfold l2VecNorm Statlib.HighDim.Vocabulary.l2NormSq
      apply Measurable.sqrt
      apply Finset.measurable_sum
      intro j _
      simpa [pow_two] using (hentry1 i j).mul (hentry1 i j)
    rw [hE4_eq]
    have hset_eq : {ω : Ω | ∀ i : Fin n,
        l2VecNorm (fun j : Fin r => ((A ω - Astar) * Ustar) i j) ≤
            dStar * phi 1 * twoToInfNorm Ustar} =
        ⋂ i : Fin n, {ω : Ω |
          l2VecNorm (fun j : Fin r => ((A ω - Astar) * Ustar) i j) ≤
            dStar * phi 1 * twoToInfNorm Ustar} := by
      ext ω
      simp
    rw [hset_eq]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (hnorm1 i) measurable_const
  let rho : ℝ :=
    Statlib.HighDim.MatrixAnalysis.frobeniusNorm Ustar /
      (Real.sqrt (n : ℝ) * twoToInfNorm Ustar)
  let Fm : Fin n → Set Ω := fun m => {ω : Ω |
    l2VecNorm (rowVecMul A Astar m Ustar ω) ≤
      dStar * twoToInfNorm Ustar * phi rho}
  have hrv_meas : ∀ (m : Fin n) (k : Fin r),
      Measurable (fun ω : Ω => rowVecMul A Astar m Ustar ω k) := by
    intro m k
    unfold rowVecMul
    apply Finset.measurable_sum
    intro i _
    exact (hA_meas i m |>.sub measurable_const).mul measurable_const
  have hrvnorm_meas : ∀ m : Fin n,
      Measurable (fun ω : Ω => l2VecNorm (rowVecMul A Astar m Ustar ω)) := by
    intro m
    unfold l2VecNorm Statlib.HighDim.Vocabulary.l2NormSq
    apply Measurable.sqrt
    apply Finset.measurable_sum
    intro k _
    simpa [pow_two] using (hrv_meas m k).mul (hrv_meas m k)
  have hFm_meas : ∀ m : Fin n, MeasurableSet (Fm m) := by
    intro m
    exact measurableSet_le (hrvnorm_meas m) measurable_const
  have hn_pos_nat : 0 < n := by omega
  have hn_ne_real : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn_pos_nat)
  have hFmc_le : ∀ m : Fin n, μ.real (Fm m)ᶜ ≤ delta1 / (n : ℝ) := by
    intro m
    rw [MeasureTheory.measureReal_compl (hFm_meas m)]
    have huniv : μ.real Set.univ = 1 := by simp
    have hm : 1 - delta1 / (n : ℝ) ≤ μ.real (Fm m) := by
      simpa [Fm, rho] using hA4 m Ustar
    linarith
  let Eall : Set Ω := ⋂ m : Fin n, Fm m
  have hEall_meas : MeasurableSet Eall := by
    apply MeasurableSet.iInter
    intro m
    exact hFm_meas m
  have hEall_prob : 1 - delta1 ≤ μ.real Eall := by
    have hcomp := MeasureTheory.measureReal_compl (μ := μ) hEall_meas
    have huniv : μ.real Set.univ = 1 := by simp
    have hsub : Eallᶜ ⊆ ⋃ m : Fin n, (Fm m)ᶜ := by
      intro ω hω
      simp only [Eall, Set.mem_compl_iff, Set.mem_iInter, Set.mem_iUnion, not_forall, exists_prop] at hω ⊢
      exact hω
    have h1 : μ.real Eallᶜ ≤ μ.real (⋃ m : Fin n, (Fm m)ᶜ) :=
      MeasureTheory.measureReal_mono hsub
    have h2 : μ.real (⋃ m : Fin n, (Fm m)ᶜ) ≤
        ∑ m : Fin n, μ.real (Fm m)ᶜ :=
      MeasureTheory.measureReal_iUnion_fintype_le (μ := μ) (f := fun m => (Fm m)ᶜ)
    have h3 : (∑ m : Fin n, μ.real (Fm m)ᶜ) ≤ ∑ _m : Fin n, delta1 / (n : ℝ) :=
      Finset.sum_le_sum (fun m _ => hFmc_le m)
    have hsum : (∑ _m : Fin n, delta1 / (n : ℝ)) = delta1 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_ne_real]
    have hEallc_le : μ.real Eallᶜ ≤ delta1 := by linarith
    have hEall_eq : μ.real Eall = 1 - μ.real Eallᶜ := by
      rw [hcomp, huniv]
      ring
    linarith
  have hEall_subset_E4 : Eall ⊆ E4 := by
    intro ω hω
    simp only [Eall, Set.mem_iInter, Fm, Set.mem_setOf_eq] at hω
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hAstarHerm := hAstar
    unfold Matrix.IsHermitian at hAstarHerm
    have hAωHerm := hA_sym ω
    unfold Matrix.IsHermitian at hAωHerm
    have hrow_eq : ∀ (m : Fin n) (k : Fin r),
        ((A ω - Astar) * Ustar) m k = rowVecMul A Astar m Ustar ω k := by
      intro m k
      simp only [Matrix.mul_apply, Matrix.sub_apply, rowVecMul]
      apply Finset.sum_congr rfl
      intro i _
      have hAentry : A ω m i = A ω i m := by
        have := congrFun (congrFun hAωHerm m) i
        simpa [Matrix.conjTranspose_apply] using this.symm
      have hAentry' : Astar m i = Astar i m := by
        have := congrFun (congrFun hAstarHerm m) i
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hAentry, hAentry']
    have hcol_sq : ∀ k : Fin r, ∑ i : Fin n, (Ustar i k) ^ 2 = 1 := by
      intro k
      let idx : Fin n := ⟨s + k.1, by have := k.2; omega⟩
      have hnorm : ‖(sortedEigenvectorBasis Astar hAstar) idx‖ = 1 :=
        (sortedEigenvectorBasis Astar hAstar).norm_eq_one idx
      have hsq := EuclideanSpace.norm_sq_eq ((sortedEigenvectorBasis Astar hAstar) idx)
      rw [hnorm] at hsq
      simpa [Ustar, eigenBlock, idx, Real.norm_eq_abs, sq_abs] using hsq.symm
    have htotal_cols : (∑ k : Fin r, ∑ i : Fin n, (Ustar i k) ^ 2) = (r : ℝ) := by
      simp [hcol_sq]
    have htotal_rows : (∑ i : Fin n, ∑ k : Fin r, (Ustar i k) ^ 2) = (r : ℝ) := by
      rw [Finset.sum_comm]
      exact htotal_cols
    have hfrob : Statlib.HighDim.MatrixAnalysis.frobeniusNorm Ustar =
        Real.sqrt (r : ℝ) := by
      unfold Statlib.HighDim.MatrixAnalysis.frobeniusNorm
      rw [htotal_rows]
    have hS_nonneg : 0 ≤ twoToInfNorm Ustar := by
      unfold twoToInfNorm
      let i0 : Fin n := ⟨0, by omega⟩
      have hbdd : BddAbove (Set.range (fun i : Fin n =>
          l2VecNorm (fun j : Fin r => Ustar i j))) :=
        (Set.finite_range _).bddAbove
      exact le_trans (Real.sqrt_nonneg _) (le_ciSup hbdd i0)
    have hS_sq_bound : (r : ℝ) ≤ (n : ℝ) * (twoToInfNorm Ustar) ^ 2 := by
      have hrow_le : ∀ i : Fin n,
          ∑ k : Fin r, (Ustar i k) ^ 2 ≤ (twoToInfNorm Ustar) ^ 2 := by
        intro i
        have hbdd : BddAbove (Set.range (fun i : Fin n =>
            l2VecNorm (fun j : Fin r => Ustar i j))) :=
          (Set.finite_range _).bddAbove
        have hrow_norm_le : l2VecNorm (fun j : Fin r => Ustar i j) ≤ twoToInfNorm Ustar := by
          unfold twoToInfNorm
          exact le_ciSup hbdd i
        have hnorm_nonneg : 0 ≤ l2VecNorm (fun j : Fin r => Ustar i j) := Real.sqrt_nonneg _
        have hsq_le : (l2VecNorm (fun j : Fin r => Ustar i j)) ^ 2 ≤
            (twoToInfNorm Ustar) ^ 2 := by
          nlinarith
        have hl2 : (l2VecNorm (fun j : Fin r => Ustar i j)) ^ 2 =
            ∑ k : Fin r, (Ustar i k) ^ 2 := by
          unfold l2VecNorm Statlib.HighDim.Vocabulary.l2NormSq
          rw [Real.sq_sqrt (Finset.sum_nonneg (fun k _ => sq_nonneg (Ustar i k)))]
        rw [← hl2]
        exact hsq_le
      calc
        (r : ℝ) = ∑ i : Fin n, ∑ k : Fin r, (Ustar i k) ^ 2 := htotal_rows.symm
        _ ≤ ∑ _i : Fin n, (twoToInfNorm Ustar) ^ 2 :=
          Finset.sum_le_sum (fun i _ => hrow_le i)
        _ = (n : ℝ) * (twoToInfNorm Ustar) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hS_pos : 0 < twoToInfNorm Ustar := by
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      by_contra hnot
      have hSle : twoToInfNorm Ustar ≤ 0 := le_of_not_gt hnot
      have hSzero : twoToInfNorm Ustar = 0 := le_antisymm hSle hS_nonneg
      have : (r : ℝ) ≤ 0 := by
        simpa [hSzero] using hS_sq_bound
      linarith
    have hrho_nonneg : 0 ≤ rho := by
      dsimp [rho]
      rw [hfrob]
      exact div_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) hS_nonneg)
    have hrho_le : rho ≤ 1 := by
      dsimp [rho]
      rw [hfrob]
      have hden_pos : 0 < Real.sqrt (n : ℝ) * twoToInfNorm Ustar :=
        mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))) hS_pos
      rw [div_le_one hden_pos]
      have hsqrt_le : Real.sqrt (r : ℝ) ≤ Real.sqrt ((n : ℝ) * (twoToInfNorm Ustar) ^ 2) := by
        apply Real.sqrt_le_sqrt
        exact hS_sq_bound
      have hprod_sqrt : Real.sqrt ((n : ℝ) * (twoToInfNorm Ustar) ^ 2) =
          Real.sqrt (n : ℝ) * twoToInfNorm Ustar := by
        rw [Real.sqrt_mul (by exact_mod_cast (by omega : 0 < n) |>.le)]
        rw [Real.sqrt_sq hS_nonneg]
      linarith
    have hphi_le : phi rho ≤ phi 1 := by
      exact hphi_mono hrho_nonneg (by norm_num) hrho_le
    have hcoef_nonneg : 0 ≤ dStar * twoToInfNorm Ustar :=
      mul_nonneg (le_of_lt hdStar) hS_nonneg
    dsimp [E4]
    apply ciSup_le
    intro m
    have hveceq : (fun k : Fin r => ((A ω - Astar) * Ustar) m k) =
        rowVecMul A Astar m Ustar ω := by
      funext k
      exact hrow_eq m k
    have hrowbound : l2VecNorm (fun k : Fin r => ((A ω - Astar) * Ustar) m k) ≤
        l2VecNorm (rowVecMul A Astar m Ustar ω) := by
      rw [hveceq]
    have h1 := hω m
    have h2 : dStar * twoToInfNorm Ustar * phi rho ≤
        dStar * twoToInfNorm Ustar * phi 1 :=
      mul_le_mul_of_nonneg_left hphi_le hcoef_nonneg
    linarith
  have hE4prob : 1 - delta1 ≤ μ.real E4 := by
    exact le_trans hEall_prob (MeasureTheory.measureReal_mono hEall_subset_E4)
  have hE0c_le : μ.real E0ᶜ ≤ delta0 := by
    rw [MeasureTheory.measureReal_compl hE0_meas]
    have huniv : μ.real Set.univ = 1 := by simp
    linarith
  have hE4c_le : μ.real E4ᶜ ≤ delta1 := by
    rw [MeasureTheory.measureReal_compl hE4_meas]
    have huniv : μ.real Set.univ = 1 := by simp
    linarith
  have hM_meas : MeasurableSet (E0 ∩ E4) := hE0_meas.inter hE4_meas
  have hMc_le : μ.real (E0 ∩ E4)ᶜ ≤ delta0 + delta1 := by
    have hsub : (E0 ∩ E4)ᶜ ⊆ E0ᶜ ∪ E4ᶜ := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union, not_and_or] at hx ⊢
      exact hx
    have h1 : μ.real (E0 ∩ E4)ᶜ ≤ μ.real (E0ᶜ ∪ E4ᶜ) :=
      MeasureTheory.measureReal_mono hsub
    have h2 : μ.real (E0ᶜ ∪ E4ᶜ) ≤ μ.real E0ᶜ + μ.real E4ᶜ :=
      MeasureTheory.measureReal_union_le _ _
    linarith
  have hR_inter_prob : 1 - delta0 - 2 * delta1 ≤ μ.real (R ∩ (E0 ∩ E4)) := by
    have hadd := MeasureTheory.measureReal_inter_add_diff (μ := μ) (s := R) (t := E0 ∩ E4) hM_meas
    have hdiff : μ.real (R \ (E0 ∩ E4)) ≤ μ.real (E0 ∩ E4)ᶜ := by
      refine MeasureTheory.measureReal_mono (μ := μ) (s₁ := R \ (E0 ∩ E4))
        (s₂ := (E0 ∩ E4)ᶜ) ?_ (measure_ne_top μ _)
      intro x hx
      exact hx.2
    linarith
  have hsubset : R ∩ (E0 ∩ E4) ⊆ {ω : Ω |
      let U : Matrix (Fin n) (Fin r) ℝ := eigenBlock (A ω) (hA_sym ω) hsr
      let H : Matrix (Fin r) (Fin r) ℝ := U.transpose * Ustar
      let sgnH : Matrix (Fin r) (Fin r) ℝ := matrixSign H
      let firstOrder : Matrix (Fin n) (Fin r) ℝ := A ω * Ustar * LamStar⁻¹
      (twoToInfNorm U ≤
        128 * ((kappa + phi 1) * twoToInfNorm Ustar +
          gamma * twoToInfNorm Astar / dStar)) ∧
      (twoToInfNorm (U * sgnH - firstOrder) ≤
        1024 * (kappa * (kappa + phi 1) * (gamma + phi gamma) *
            twoToInfNorm Ustar + gamma * twoToInfNorm Astar / dStar)) ∧
      (twoToInfNorm (U * sgnH - Ustar) ≤
        twoToInfNorm (U * sgnH - firstOrder) + phi 1 * twoToInfNorm Ustar)} := by
    intro ω hω
    dsimp only
    exact pointwise_conjunction_on_event_941fa1b1 n r s hr hsr (A ω) Astar
      (hA_sym ω) hAstar gamma hgamma phi hphi_nonneg hphi_cont hphi_mono
      hphi_zero hphi_ratio (fun m => Uleave m ω)
      (fun m => by simpa only [Aleave] using hUleave_eigen m ω)
      hdStar hAstar_le h_small hω.2.1 hω.2.2
      (fun m => by
        have hb := hRbound ω hω.1 hω.2.1 m
        unfold rowVecMul at hb
        simpa [Matrix.sub_apply] using hb)
  exact le_trans hR_inter_prob (MeasureTheory.measureReal_mono hsubset)
  /- @proof-region region.root.eb1751704713 end -/

end Statlib.Imported

-- Paper root revision f69fa2ae-dbc7-4372-81e1-7e0dae0d2b79

