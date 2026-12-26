import Lean
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.ExternalNodes.Node_8e137df9be064c4e9706
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Vocabulary
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.ProvedNodes
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Base

namespace PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Theorem21 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Theorem21))
open _root_.PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Statlib.Imported.Theorem21

theorem Theorem_2_1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (n r s : ℕ) (hr : 0 < r) (hs : s + r ≤ n)
        (A : Ω → Matrix (Fin n) (Fin n) ℝ)
        (Astar : Matrix (Fin n) (Fin n) ℝ)
        (lam : Ω → Fin n → ℝ) (lamStar : Fin n → ℝ)
        (Q : Ω → Matrix (Fin n) (Fin n) ℝ)
        (Qstar : Matrix (Fin n) (Fin n) ℝ)
        (hA : Measurable A) (hlam : Measurable lam) (hQ : Measurable Q)
        (hIntegrable : ∀ i j : Fin n, Integrable (fun ω : Ω => A ω i j) μ)
        (hMean : ∀ i j : Fin n, Astar i j = ∫ ω, A ω i j ∂μ)
        (hEig : ∀ᵐ ω ∂μ, OrderedEigenbasis (A ω) (lam ω) (Q ω))
        (hEigStar : OrderedEigenbasis Astar lamStar Qstar)
        (gamma delta0 delta1 : ℝ) (phi : ℝ → ℝ)
        (hGamma : 0 ≤ gamma) (hDelta0 : delta0 ∈ Set.Ioo (0 : ℝ) 1)
        (hDelta1 : delta1 ∈ Set.Ioo (0 : ℝ) 1),
        let gap : ℝ := eigenGap hr hs lamStar
        let selected : Fin r → ℝ := fun j => lamStar (blockIndex hs j)
        let kappa : ℝ :=
          Finset.univ.sup' (⟨⟨0, hr⟩, Finset.mem_univ _⟩)
            (fun j : Fin r => |selected j|) / gap
        let U : Ω → Matrix (Fin n) (Fin r) ℝ := fun ω i j => Q ω i (blockIndex hs j)
        let Ustar : Matrix (Fin n) (Fin r) ℝ := fun i j => Qstar i (blockIndex hs j)
        
        let invLambdaStar : Matrix (Fin r) (Fin r) ℝ :=
          Matrix.diagonal (fun j : Fin r => (selected j)⁻¹)
        ∀ (hGap : 0 < gap)
          (A1 : twoToInf Astar ≤ gamma * gap)
          (A2 : ∀ m : Fin n, IndepFun
            (fun (ω : Ω) (ij : {p : Fin n × Fin n // p.1 = m ∨ p.2 = m}) =>
              A ω ij.val.1 ij.val.2)
            (fun (ω : Ω) (ij : {p : Fin n × Fin n // p.1 ≠ m ∧ p.2 ≠ m}) =>
              A ω ij.val.1 ij.val.2) μ)
          (A3_small : 32 * kappa * max gamma (phi gamma) ≤ 1)
          (A3_spectral : 1 - delta0 ≤
            μ.real {ω : Ω | ‖A ω - Astar‖ ≤ gamma * gap})
          (A4_nonnegative : Set.MapsTo phi (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)))
          (A4_continuous : ContinuousOn phi (Set.Ici (0 : ℝ)))
          (A4_monotone : MonotoneOn phi (Set.Ici (0 : ℝ)))
          (A4_zero : phi 0 = 0)
          
          (A4_ratio : AntitoneOn (fun x : ℝ => phi x / x) (Set.Ioi (0 : ℝ)))
          
          (A4_row : ∀ (m : Fin n) (W : Matrix (Fin n) (Fin r) ℝ),
            1 - delta1 / (n : ℝ) ≤ μ.real {ω : Ω |
              rowNorm (((A ω - Astar) * W) m) ≤
                gap * twoToInf W * phi
                  (Statlib.HighDim.MatrixAnalysis.frobeniusNorm W /
                    (Real.sqrt (n : ℝ) * twoToInf W))}),
          1 - delta0 - 2 * delta1 ≤ μ.real {ω : Ω |
            let H : Matrix (Fin r) (Fin r) ℝ := (U ω)ᵀ * Ustar
            let aligned : Matrix (Fin n) (Fin r) ℝ := U ω * matrixSign H
            let firstOrder : Matrix (Fin n) (Fin r) ℝ := A ω * Ustar * invLambdaStar
            twoToInf (U ω) ≤
              C * ((kappa + phi 1) * twoToInf Ustar + gamma * twoToInf Astar / gap) ∧
            twoToInf (aligned - firstOrder) ≤
              C * (kappa * (kappa + phi 1) * (gamma + phi gamma) * twoToInf Ustar +
                gamma * twoToInf Astar / gap) ∧
            twoToInf (aligned - Ustar) ≤ twoToInf (aligned - firstOrder) +
              phi 1 * twoToInf Ustar}
:= by
  /- @proof-region region.root.ba569c119b4a begin -/
  classical
  refine ⟨800, by norm_num, ?_⟩
  intro Ω _ μ _ n r s hr hs A Astar lam lamStar Q Qstar hA hlam hQ hIntegrable
    hMean hEig hEigStar gamma delta0 delta1 phi hGamma hDelta0 hDelta1
  intro gap selected kappa U Ustar invLambdaStar
  intro hGap A1 A2 A3_small A3_spectral A4_nonnegative A4_continuous A4_monotone A4_zero A4_ratio A4_row
  have hn : 0 < n := by omega
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  letI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hSelected (j : Fin r) : gap ≤ |selected j| := by
    dsimp [gap, eigenGap, selected]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (by
      apply Finset.inf'_le
      simp))
  have hkappa : 1 ≤ kappa := by
    dsimp [kappa]
    apply (le_div_iff₀ hGap).2
    rw [one_mul]
    exact (hSelected ⟨0, hr⟩).trans (by
      exact Finset.le_sup' (fun j : Fin r => |selected j|)
        (Finset.mem_univ (⟨0, hr⟩ : Fin r)))
  have hk0 : 0 ≤ kappa := by linarith
  have hp0 : 0 ≤ phi gamma := A4_nonnegative hGamma
  have hSmallGamma : 32 * kappa * gamma ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_max_left gamma (phi gamma)) (by positivity)).trans A3_small
  have hSmallPhi : 32 * kappa * phi gamma ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_max_right gamma (phi gamma)) (by positivity)).trans A3_small
  have hGamma32 : gamma ≤ 1 / 32 := by nlinarith [mul_nonneg (sub_nonneg.mpr hkappa) hGamma]
  have hp1 : phi gamma ≤ phi 1 := A4_monotone hGamma (by norm_num) (by linarith)
  have hpAbsorb : 16 * kappa * phi gamma ≤ 1 / 2 := by linarith
  have hEta : kappa * (gamma + phi gamma) ≤ 1 / 16 := by linarith
  have row_nonneg {a : ℕ} (v : Fin a → ℝ) : 0 ≤ rowNorm v := by
    unfold rowNorm
    positivity
  have row_le {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) :
      rowNorm (M i) ≤ twoToInf M := by
    unfold twoToInf
    exact le_ciSup (Finite.bddAbove_range (fun k : Fin a => rowNorm (M k))) i
  have row_sup {a b : ℕ} [Nonempty (Fin a)] (M : Matrix (Fin a) (Fin b) ℝ) (c : ℝ)
      (h : ∀ i, rowNorm (M i) ≤ c) : twoToInf M ≤ c := by
    unfold twoToInf
    exact ciSup_le h
  have Rnonneg {b : ℕ} (M : Matrix (Fin n) (Fin b) ℝ) : 0 ≤ twoToInf M :=
    (row_nonneg _).trans (row_le M ⟨0, hn⟩)
  have hBlockInj : Function.Injective (blockIndex (r := r) hs) := by
    intro i j hij
    have hh := congrArg Fin.val hij
    apply Fin.ext
    change s + i.val = s + j.val at hh
    omega
  let Dstar := Matrix.diagonal selected
  have hGram : Ustarᵀ * Ustar = 1 := by
    ext i j
    have hh := congrFun (congrFun hEigStar.2.1 (blockIndex hs i)) (blockIndex hs j)
    change (∑ k : Fin n, Qstar k (blockIndex hs i) * Qstar k (blockIndex hs j)) = _
    rw [show (∑ k : Fin n, Qstar k (blockIndex hs i) * Qstar k (blockIndex hs j)) =
        (Qstarᵀ * Qstar) (blockIndex hs i) (blockIndex hs j) from rfl, hEigStar.2.1]
    simp [Matrix.one_apply, hBlockInj.eq_iff]
  have hEigen : Astar * Ustar = Ustar * Dstar := by
    have hm : Astar * Qstar = Qstar * Matrix.diagonal lamStar := by
      rw [hEigStar.2.2, Matrix.mul_assoc (Qstar * Matrix.diagonal lamStar),
        hEigStar.2.1, Matrix.mul_one]
    ext i j
    have hij := congrFun (congrFun hm i) (blockIndex hs j)
    dsimp [Dstar]
    simp only [Matrix.mul_diagonal] at hij ⊢
    exact hij
  have hGammaPos : 0 < gamma := by
    by_contra! h
    have hz : gamma = 0 := le_antisymm h hGamma
    have hAz : Astar = 0 := by
      ext i j
      have hrz : rowNorm (Astar i) = 0 := le_antisymm ((row_le Astar i).trans (by simpa [hz] using A1)) (row_nonneg _)
      have hsum : (∑ k : Fin n, Astar i k ^ 2) = 0 := by
        have hh := Real.sq_sqrt (show 0 ≤ ∑ k : Fin n, Astar i k ^ 2 by positivity)
        change Real.sqrt (∑ k : Fin n, Astar i k ^ 2) = 0 at hrz
        rw [hrz] at hh
        linarith
      have hj : Astar i j ^ 2 ≤ ∑ k : Fin n, Astar i k ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (Astar i k)) (Finset.mem_univ j)
      change Astar i j = 0
      rw [hsum] at hj
      nlinarith
    have hD : Dstar = 0 := by
      have hh := congrArg (fun M : Matrix (Fin n) (Fin r) ℝ => Ustarᵀ * M) hEigen
      change Ustarᵀ * (Astar * Ustar) = Ustarᵀ * (Ustar * Dstar) at hh
      rw [hAz, Matrix.zero_mul, Matrix.mul_zero, ← Matrix.mul_assoc, hGram, Matrix.one_mul] at hh
      exact hh.symm
    have hzj := congrFun (congrFun hD ⟨0, hr⟩) ⟨0, hr⟩
    have := hSelected ⟨0, hr⟩
    simp [Dstar] at hzj
    rw [hzj, abs_zero] at this
    linarith
  let E : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω => A ω - Astar
  let Removed (m : Fin n) := {p : Fin n × Fin n // p.1 = m ∨ p.2 = m}
  let Kept (m : Fin n) := {p : Fin n × Fin n // p.1 ≠ m ∧ p.2 ≠ m}
  let removed (m : Fin n) (ω : Ω) (ij : Removed m) := A ω ij.val.1 ij.val.2
  let kept (m : Fin n) (ω : Ω) (ij : Kept m) := A ω ij.val.1 ij.val.2
  let noise (m : Fin n) (a : Removed m → ℝ) : Matrix (Fin 1) (Fin n) ℝ :=
    fun _ j => a ⟨(m,j), Or.inl rfl⟩ - Astar m j
  let fill (m : Fin n) (a : Kept m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => if h : i ≠ m ∧ j ≠ m then a ⟨(i,j), h⟩ else 0
  let F (m : Fin n) (ω : Ω) := noise m (removed m ω)
  let Awithout (m : Fin n) (ω : Ω) := fill m (kept m ω)
  obtain ⟨DL, QL, hDL, hQL, hLoo⟩ := measurable_ordered_basis_e3052390 n hn
  let block (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
    fun i j => M i (blockIndex hs j)
  let UL (m : Fin n) (ω : Ω) := block (QL (Awithout m ω))
  let Z (m : Fin n) (ω : Ω) := UL m ω * ((UL m ω)ᵀ * Ustar)
  let V (m : Fin n) (ω : Ω) := Z m ω - Ustar
  have hnoise (m : Fin n) : Measurable (noise m) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    exact (measurable_pi_apply (⟨(m,j), Or.inl rfl⟩ : Removed m)).sub measurable_const
  have hfill (m : Fin n) : Measurable (fill m) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    by_cases h : i ≠ m ∧ j ≠ m
    · simpa [fill, h] using (measurable_pi_apply (⟨(i,j), h⟩ : Kept m))
    · simpa [fill, h] using (measurable_const : Measurable (fun _ : Kept m → ℝ => (0 : ℝ)))
  have hremoved (m : Fin n) : Measurable (removed m) := by
    apply measurable_pi_lambda
    intro ij
    exact (measurable_pi_apply ij.val.2).comp ((measurable_pi_apply ij.val.1).comp hA)
  have hkept (m : Fin n) : Measurable (kept m) := by
    apply measurable_pi_lambda
    intro ij
    exact (measurable_pi_apply ij.val.2).comp ((measurable_pi_apply ij.val.1).comp hA)
  have hblock : Measurable block := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    exact (measurable_pi_apply (blockIndex hs j)).comp (measurable_pi_apply i)
  have hproject : Measurable (fun M : Matrix (Fin n) (Fin r) ℝ => M * (Mᵀ * Ustar) - Ustar) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    apply Continuous.measurable
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop
  let vmap (m : Fin n) (a : Kept m → ℝ) :=
    let M := block (QL (fill m a))
    M * (Mᵀ * Ustar) - Ustar
  have hvmap (m : Fin n) : Measurable (vmap m) :=
    hproject.comp (hblock.comp (hQL.comp (hfill m)))
  have hF (m : Fin n) : Measurable (F m) := (hnoise m).comp (hremoved m)
  have hV (m : Fin n) : Measurable (V m) := (hvmap m).comp (hkept m)
  have hindep (m : Fin n) : IndepFun (F m) (V m) μ :=
    (A2 m).comp (hnoise m) (hvmap m)
  have hFmul (m : Fin n) (ω : Ω) (W : Matrix (Fin n) (Fin r) ℝ) :
      (F m ω * W) 0 = (E ω * W) m := rfl
  let G1 : Set Ω := {ω | ∀ m : Fin n,
    rowNorm ((F m ω * V m ω) 0) ≤ gap * phi gamma *
      max (twoToInf (V m ω)) (Statlib.HighDim.MatrixAnalysis.frobeniusNorm (V m ω) /
        (Real.sqrt (n : ℝ) * gamma))}
  have hG1 : MeasurableSet G1 ∧ 1 - delta1 ≤ μ.real G1 :=
    independent_random_row_tests_42b277ed μ n r hn hr gap gamma delta1 hGap hGammaPos
      hDelta1 F V hF hV hindep phi A4_nonnegative A4_monotone A4_zero A4_ratio (by
        intro m W _
        simp only [hFmul]
        exact A4_row m W)
  let frob {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :=
    Statlib.HighDim.MatrixAnalysis.frobeniusNorm M
  let u := twoToInf Ustar
  have hu0 : 0 ≤ u := Rnonneg _
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsqrtN : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have frob_rows {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
      frob M = √(∑ i : Fin a, rowNorm (M i) ^ 2) := by
    unfold frob Statlib.HighDim.MatrixAnalysis.frobeniusNorm
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [rowNorm, Real.sq_sqrt (by positivity)]
  have hFrobStar : frob Ustar = √(r : ℝ) := by
    rw [frob_rows]
    congr 1
    simp only [rowNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [Finset.sum_comm]
    have hcol (j : Fin r) : (∑ i : Fin n, Ustar i j ^ 2) = 1 := by
      have hh := congrFun (congrFun hGram j) j
      simpa [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using hh
    simp [hcol]
  have hFrobRow : frob Ustar ≤ √(n : ℝ) * u := by
    rw [frob_rows, ← Real.sqrt_sq hu0, ← Real.sqrt_mul hnR.le]
    apply Real.sqrt_le_sqrt
    calc
      (∑ i : Fin n, rowNorm (Ustar i) ^ 2) ≤ ∑ _ : Fin n, u ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [mul_nonneg (sub_nonneg.mpr (row_le Ustar i))
          (add_nonneg (row_nonneg (Ustar i)) hu0)]
      _ = _ := by simp
  have hu : 0 < u := by
    by_contra! h
    have hz : u = 0 := le_antisymm h hu0
    rw [hz, mul_zero, hFrobStar] at hFrobRow
    have hh : 0 < √(r : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hr)
    linarith
  have hrat : frob Ustar / (√(n : ℝ) * u) ≤ 1 := by
    apply (div_le_iff₀ (mul_pos hsqrtN hu)).2
    simpa using hFrobRow
  have hrat0 : 0 ≤ frob Ustar / (√(n : ℝ) * u) := by
    rw [hFrobStar]
    positivity
  have hphiStar : phi (frob Ustar / (√(n : ℝ) * u)) ≤ phi 1 :=
    A4_monotone hrat0 (by norm_num) hrat
  let Sstar (m : Fin n) : Set Ω := {ω | rowNorm ((E ω * Ustar) m) ≤ gap * phi 1 * u}
  have hSstar (m : Fin n) : MeasurableSet (Sstar m) := by
    apply measurableSet_le _ measurable_const
    have h : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => rowNorm (((M - Astar) * Ustar) m)) := by
      unfold rowNorm
      simp only [Matrix.mul_apply, Matrix.sub_apply]
      fun_prop
    exact h.measurable.comp hA
  have hSstarMass (m : Fin n) : 1 - delta1 / (n : ℝ) ≤ μ.real (Sstar m) := by
    refine (A4_row m Ustar).trans (measureReal_mono ?_)
    intro ω hω
    change rowNorm ((E ω * Ustar) m) ≤ gap * u * phi (frob Ustar / (√(n : ℝ) * u)) at hω
    exact hω.trans (calc
      _ ≤ gap * u * phi 1 := mul_le_mul_of_nonneg_left hphiStar (by positivity)
      _ = gap * phi 1 * u := by ring)
  let Gstar := ⋂ m, Sstar m
  have hGstarMeas : MeasurableSet Gstar := MeasurableSet.iInter hSstar
  have hGstarMass : 1 - delta1 ≤ μ.real Gstar := by
    have hc : ∀ m, μ.real (Sstar m)ᶜ ≤ delta1 / (n : ℝ) := by
      intro m
      rw [measureReal_compl (hSstar m), measureReal_univ_eq_one]
      linarith [hSstarMass m]
    have hEq : Gstarᶜ = ⋃ m, (Sstar m)ᶜ := by
      ext ω
      simp [Gstar]
    have hBound : μ.real Gstarᶜ ≤ delta1 := by
      rw [hEq, measureReal_def]
      calc
        _ ≤ (∑' m, μ (Sstar m)ᶜ).toReal := by
          apply ENNReal.toReal_mono
          · rw [tsum_fintype]
            exact ENNReal.sum_ne_top.mpr (fun _ _ => by finiteness)
          · exact measure_iUnion_le (fun m => (Sstar m)ᶜ)
        _ = ∑ m, μ.real (Sstar m)ᶜ := by
          rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ => by finiteness)]
          rfl
        _ ≤ ∑ _ : Fin n, delta1 / (n : ℝ) := Finset.sum_le_sum fun m _ => hc m
        _ = delta1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hnR.ne']
    rw [measureReal_compl hGstarMeas, measureReal_univ_eq_one] at hBound
    linarith
  let G0 : Set Ω := {ω | ‖E ω‖ ≤ gamma * gap}
  have hG0Meas : MeasurableSet G0 := measurableSet_le (hA.sub measurable_const).norm measurable_const
  let GE : Set Ω := {ω | OrderedEigenbasis (A ω) (lam ω) (Q ω)}
  let G := ((G0 ∩ Gstar) ∩ G1) ∩ GE
  have inter_mass (S T : Set Ω) (hS : MeasurableSet S) (hT : MeasurableSet T) :
      μ.real S + μ.real T - 1 ≤ μ.real (S ∩ T) := by
    have hh := measureReal_union_le (μ := μ) Sᶜ Tᶜ
    rw [← Set.compl_inter, measureReal_compl (hS.inter hT), measureReal_compl hS,
      measureReal_compl hT, measureReal_univ_eq_one] at hh
    linarith
  have hGMass : 1 - delta0 - 2 * delta1 ≤ μ.real G := by
    have h01 := inter_mass G0 Gstar hG0Meas hGstarMeas
    have h012 := inter_mass (G0 ∩ Gstar) G1 (hG0Meas.inter hGstarMeas) hG1.1
    let B := (G0 ∩ Gstar) ∩ G1
    have hBc : μ.real Bᶜ ≤ delta0 + 2 * delta1 := by
      rw [measureReal_compl ((hG0Meas.inter hGstarMeas).inter hG1.1), measureReal_univ_eq_one]
      change 1 - μ.real ((G0 ∩ Gstar) ∩ G1) ≤ _
      change 1 - delta0 ≤ μ.real G0 at A3_spectral
      linarith [hG1.2]
    have hGEc : μ.real GEᶜ = 0 := by
      have hh : μ GEᶜ = 0 := ae_iff.mp hEig
      simp [measureReal_def, hh]
    have hcover : Set.univ ⊆ G ∪ (Bᶜ ∪ GEᶜ) := by
      intro ω _
      change ω ∈ (B ∩ GE) ∪ (Bᶜ ∪ GEᶜ)
      by_cases hB : ω ∈ B <;> by_cases hE : ω ∈ GE <;> simp [hB, hE]
    have htot := measureReal_mono (μ := μ) hcover
    rw [measureReal_univ_eq_one] at htot
    linarith [measureReal_union_le (μ := μ) G (Bᶜ ∪ GEᶜ),
      measureReal_union_le (μ := μ) Bᶜ GEᶜ]
  refine hGMass.trans (measureReal_mono ?_)
  intro ω hω
  rcases hω with ⟨⟨⟨hω0, hωstar⟩, hω1⟩, hωEig⟩
  have hspec : ‖A ω - Astar‖ ≤ gamma * gap := hω0
  have heig : OrderedEigenbasis (A ω) (lam ω) (Q ω) := hωEig
  let t := ‖A ω - Astar‖ / gap
  have ht0 : 0 ≤ t := by positivity
  have htγ : t ≤ gamma := (div_le_iff₀ hGap).2 hspec
  have htSmall : t ≤ 1 / 10 := by linarith
  have hnoiseStar : twoToInf (E ω * Ustar) ≤ gap * phi 1 * u := by
    apply row_sup
    intro m
    exact (Set.mem_iInter.mp hωstar) m
  have hAsymm : (A ω).IsSymm := by
    change (A ω)ᵀ = A ω
    rw [heig.2.2, Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [Matrix.transpose_transpose]
    have hh : (Matrix.diagonal (lam ω))ᵀ = Matrix.diagonal (lam ω) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij, Ne.symm]
    rw [hh, Matrix.mul_assoc]
  have hWithout (m : Fin n) : OrderedEigenbasis (Awithout m ω)
      (DL (Awithout m ω)) (QL (Awithout m ω)) := by
    apply hLoo
    change (Awithout m ω)ᵀ = Awithout m ω
    ext i j
    have hij := congrFun (congrFun hAsymm i) j
    change A ω j i = A ω i j at hij
    by_cases hi : i = m <;> by_cases hj : j = m <;>
      simp [Awithout, fill, kept, hi, hj, hij]
  let H : Matrix (Fin r) (Fin r) ℝ := (U ω)ᵀ * Ustar
  let P := U ω * H
  let T := A ω * Ustar * invLambdaStar
  let US := U ω * matrixSign H
  let X := twoToInf P
  let K := kappa + phi 1
  let b := twoToInf Astar
  let q := gamma * b / gap
  let eta := gamma + phi gamma
  have hK : 1 ≤ K := by
    have hh : 0 ≤ phi 1 := A4_nonnegative (by norm_num)
    dsimp [K]
    linarith
  have hX : 0 ≤ X := Rnonneg _
  have hq : 0 ≤ q := div_nonneg (mul_nonneg hGamma (Rnonneg _)) hGap.le
  have heta0 : 0 ≤ eta := add_nonneg hGamma hp0
  have hpro := projected_first_order_rows_a5051abb n r s hr hs (A ω) Astar
    (lam ω) lamStar (Q ω) Qstar heig hEigStar hGap htSmall
  have hAli : twoToInf (U ω) = twoToInf US ∧
      twoToInf (US - P) ≤ (t ^ 2 / (1 - 2 * t)) * X :=
    spectral_alignment_rows_66aeef67 n r s hr hs (A ω) Astar
      (lam ω) lamStar (Q ω) Qstar heig hEigStar hGap htSmall
  have hL3 := PaperProofTasks.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Statlib.Imported.paper_2b4fb1b5708642ac9acba8b66ac88e15
    n r s hr hs (A ω) Astar (lam ω) lamStar (Q ω) Qstar
    (fun m => DL (Awithout m ω)) (fun m => QL (Awithout m ω)) heig hEigStar (by
      intro m
      have hEq : PaperProofTasks.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Statlib.Imported.EigenvectorLemma3.zeroRowCol (A ω) m = Awithout m ω := by
        ext i j
        by_cases hi : i = m <;> by_cases hj : j = m <;>
          simp [PaperProofTasks.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Statlib.Imported.EigenvectorLemma3.zeroRowCol,
            Awithout, fill, kept, hi, hj]
      rw [hEq]
      exact hWithout m) gamma hGamma hGap A1 hspec hSmallGamma
  have hLOOrows (m : Fin n) :
      rowNorm ((A ω * (P - Z m ω)) m) ≤ 3 * kappa * twoToInf (A ω) * rowNorm (P m) ∧
      rowNorm (P m) ≤ (4 / gap) * (rowNorm ((A ω * Ustar) m) + rowNorm ((A ω * V m ω) m)) :=
    (hL3.1 m).2
  have hVop (m : Fin n) : ‖V m ω‖ ≤ 6 * gamma :=
    (Finite.le_ciSup (fun j : Fin n => ‖V j ω‖) m).trans hL3.2.1
  have hVR (m : Fin n) : twoToInf (V m ω) ≤ 4 * kappa * X + u :=
    (Finite.le_ciSup (fun j : Fin n => twoToInf (V j ω)) m).trans hL3.2.2
  have euclid {a : ℕ} (v : Fin a → ℝ) :
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin a))‖ = rowNorm v := by
    rw [EuclideanSpace.norm_eq, rowNorm]
    simp only [Real.norm_eq_abs, sq_abs]
  have row_add {a : ℕ} (v w : Fin a → ℝ) :
      rowNorm (v + w) ≤ rowNorm v + rowNorm w := by
    simp only [← euclid, WithLp.toLp_add]
    exact norm_add_le _ _
  have Radd {a : ℕ} (M N : Matrix (Fin n) (Fin a) ℝ) :
      twoToInf (M + N) ≤ twoToInf M + twoToInf N := by
    apply row_sup
    intro m
    exact (row_add (M m) (N m)).trans (add_le_add (row_le M m) (row_le N m))
  have op_tr {a c : ℕ} (M : Matrix (Fin a) (Fin c) ℝ) : ‖Mᵀ‖ = ‖M‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  have mulvec_bound {a c : ℕ} (M : Matrix (Fin a) (Fin c) ℝ) (v : Fin c → ℝ) :
      rowNorm (M.mulVec v) ≤ ‖M‖ * rowNorm v := by
    simpa only [euclid] using Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 v)
  have row_mul {a c d : ℕ} (M : Matrix (Fin a) (Fin c) ℝ)
      (N : Matrix (Fin c) (Fin d) ℝ) (m : Fin a) :
      rowNorm ((M * N) m) ≤ rowNorm (M m) * ‖N‖ := by
    have hh := mulvec_bound Nᵀ (M m)
    rw [op_tr, Matrix.mulVec_transpose, mul_comm ‖N‖] at hh
    exact hh
  have Rmul {a c : ℕ} (M : Matrix (Fin n) (Fin a) ℝ) (N : Matrix (Fin a) (Fin c) ℝ) :
      twoToInf (M * N) ≤ twoToInf M * ‖N‖ := by
    apply row_sup
    intro m
    exact (row_mul M N m).trans (mul_le_mul_of_nonneg_right (row_le M m) (norm_nonneg _))
  have col_le {a c : ℕ} (M : Matrix (Fin a) (Fin c) ℝ) (j : Fin c) :
      rowNorm (M.col j) ≤ ‖M‖ := by
    have hh := mulvec_bound M (Pi.single j 1)
    have hsingle : rowNorm (Pi.single j (1 : ℝ)) = 1 := by
      unfold rowNorm
      classical
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single, hij]
      · simp
    simpa [Matrix.mulVec_single, hsingle] using hh
  have RleOp {a : ℕ} (M : Matrix (Fin n) (Fin a) ℝ) : twoToInf M ≤ ‖M‖ := by
    apply row_sup
    intro m
    simpa only [op_tr] using col_le Mᵀ m
  have frob_le_op {a c : ℕ} (M : Matrix (Fin a) (Fin c) ℝ) :
      frob M ≤ √(c : ℝ) * ‖M‖ := by
    have hh : frob M = √(∑ j : Fin c, rowNorm (M.col j) ^ 2) := by
      unfold frob Statlib.HighDim.MatrixAnalysis.frobeniusNorm
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [rowNorm, Real.sq_sqrt (by positivity)]
      rfl
    rw [hh, ← Real.sqrt_sq (norm_nonneg M), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ _ : Fin c, ‖M‖ ^ 2 := Finset.sum_le_sum fun j _ => by
        nlinarith [mul_nonneg (sub_nonneg.mpr (col_le M j))
          (add_nonneg (row_nonneg (M.col j)) (norm_nonneg M))]
      _ = _ := by simp
  have hDnorm : ‖Dstar‖ ≤ kappa * gap := by
    rw [show kappa * gap = Finset.univ.sup' (⟨⟨0, hr⟩, Finset.mem_univ _⟩)
      (fun j : Fin r => |selected j|) by dsimp [kappa]; field_simp]
    rw [show Dstar = Matrix.diagonal selected from rfl, Matrix.l2_opNorm_diagonal]
    have hh (j : Fin r) := Finset.le_sup' (fun j : Fin r => |selected j|) (Finset.mem_univ j)
    exact (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hh ⟨0, hr⟩))).2 (fun j => by
      simpa only [Real.norm_eq_abs] using hh j)
  have hInvNorm : ‖invLambdaStar‖ ≤ 1 / gap := by
    dsimp [invLambdaStar]
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro j
    rw [Real.norm_eq_abs, abs_inv, one_div]
    exact (inv_le_inv₀ (hGap.trans_le (hSelected j)) hGap).2 (hSelected j)
  have hAeq : A ω = Astar + E ω := by dsimp [E]; abel
  have hAR : twoToInf (A ω) ≤ 2 * gamma * gap := by
    calc
      twoToInf (A ω) = twoToInf (Astar + E ω) := congrArg twoToInf hAeq
      _ ≤ twoToInf Astar + twoToInf (E ω) := Radd _ _
      _ ≤ _ := by linarith [RleOp (E ω), (show ‖E ω‖ ≤ gamma * gap from hspec)]
  have hL : twoToInf (A ω * Ustar) ≤ gap * K * u := by
    have hProd : A ω * Ustar = Ustar * Dstar + E ω * Ustar := by
      rw [hAeq, Matrix.add_mul, hEigen]
    rw [hProd]
    calc
      _ ≤ twoToInf (Ustar * Dstar) + twoToInf (E ω * Ustar) := Radd _ _
      _ ≤ u * (kappa * gap) + gap * phi 1 * u :=
        add_le_add ((Rmul _ _).trans (mul_le_mul_of_nonneg_left hDnorm hu0)) hnoiseStar
      _ = _ := by dsimp [K]; ring
  let Bbound := 6 * gamma * b + gap * phi gamma * (4 * kappa * X + 6 * u)
  have hB (m : Fin n) : rowNorm ((A ω * V m ω) m) ≤ Bbound := by
    have hFrobV : frob (V m ω) ≤ (√(n : ℝ) * gamma) * (6 * u) := by
      calc
        _ ≤ √(r : ℝ) * ‖V m ω‖ := frob_le_op _
        _ ≤ √(r : ℝ) * (6 * gamma) := mul_le_mul_of_nonneg_left (hVop m) (by positivity)
        _ ≤ (√(n : ℝ) * u) * (6 * gamma) := mul_le_mul_of_nonneg_right (hFrobStar ▸ hFrobRow) (by positivity)
        _ = _ := by ring
    have hFrac := (div_le_iff₀ (mul_pos hsqrtN hGammaPos)).2
      (show frob (V m ω) ≤ (6 * u) * (√(n : ℝ) * gamma) by simpa only [mul_comm] using hFrobV)
    have hmax : max (twoToInf (V m ω)) (frob (V m ω) / (√(n : ℝ) * gamma)) ≤
        4 * kappa * X + 6 * u := by
      apply max_le
      · linarith [hVR m]
      · linarith [hFrac, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hk0) hX]
    have hnV : rowNorm ((E ω * V m ω) m) ≤ gap * phi gamma * (4 * kappa * X + 6 * u) := by
      have hh := (show ∀ j : Fin n, _ from hω1) m
      rw [hFmul] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
    have haV : rowNorm ((Astar * V m ω) m) ≤ 6 * gamma * b := by
      calc
        _ ≤ rowNorm (Astar m) * ‖V m ω‖ := row_mul _ _ _
        _ ≤ b * (6 * gamma) := mul_le_mul (row_le Astar m) (hVop m) (norm_nonneg _) (Rnonneg _)
        _ = _ := by ring
    have hProd : A ω * V m ω = Astar * V m ω + E ω * V m ω := by
      rw [hAeq, Matrix.add_mul]
    rw [hProd]
    exact (row_add _ _).trans (add_le_add haV hnV)
  have hXinit : X ≤ (4 / gap) * (gap * K * u + Bbound) := by
    apply row_sup
    intro m
    exact (hLOOrows m).2.trans (mul_le_mul_of_nonneg_left
      (add_le_add ((row_le _ m).trans hL) (hB m)) (by positivity))
  have hXabs : X ≤ 56 * (K * u + q) := by
    have hh := (le_div_iff₀ hGap).1 (show X ≤ 4 * (gap * K * u + Bbound) / gap by
      convert hXinit using 1 <;> ring)
    have hraw : X ≤ 4 * K * u + 24 * q + 16 * kappa * phi gamma * X + 24 * phi gamma * u := by
      apply (le_of_mul_le_mul_right _ hGap)
      have hqeq : q * gap = gamma * b := by dsimp [q]; field_simp
      calc
        X * gap ≤ 4 * (gap * K * u + Bbound) := hh
        _ = (4 * K * u + 24 * q + 16 * kappa * phi gamma * X + 24 * phi gamma * u) * gap := by
          dsimp [Bbound]
          linear_combination -24 * hqeq
    have ha := mul_le_mul_of_nonneg_right hpAbsorb hX
    have hb := mul_le_mul_of_nonneg_right (show phi gamma ≤ K by dsimp [K]; linarith) hu0
    linarith
  have hResidual (m : Fin n) : rowNorm ((A ω * (P - Ustar)) m) ≤
      6 * kappa * gamma * gap * X + Bbound := by
    have hSplit : A ω * (P - Ustar) = A ω * (P - Z m ω) + A ω * V m ω := by
      rw [← Matrix.mul_add]
      dsimp [V]
      congr 1
      abel
    rw [hSplit]
    apply (row_add _ _).trans
    apply add_le_add _ (hB m)
    calc
      _ ≤ 3 * kappa * twoToInf (A ω) * rowNorm (P m) := (hLOOrows m).1
      _ ≤ (3 * kappa * (2 * gamma * gap)) * X := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hAR (by positivity)) (row_le P m)
          (row_nonneg _) (by positivity)
      _ = _ := by ring
  let Y := twoToInf (P - T)
  have hYinit : Y ≤ (6 * gamma / gap) * (gap * K * u) +
      (2 / gap) * (6 * kappa * gamma * gap * X + Bbound) := by
    apply row_sup
    intro m
    have hh : rowNorm ((P - T) m) ≤ (6 * t / gap) * rowNorm ((A ω * Ustar) m) +
        (2 / gap) * rowNorm ((A ω * (P - Ustar)) m) := hpro m
    refine hh.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (hResidual m) (by positivity)))
    exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htγ (by norm_num)) hGap.le)
      ((row_le _ m).trans hL) (row_nonneg _) (by positivity)
  have hY : Y ≤ 684 * (kappa * K * eta * u) + 54 * q := by
    have hraw : Y ≤ 6 * gamma * K * u + 12 * kappa * gamma * X +
        12 * q + 8 * kappa * phi gamma * X + 12 * phi gamma * u := by
      refine hYinit.trans_eq ?_
      dsimp [Bbound, q]
      field_simp [hGap.ne']
      <;> ring
    have hmid : Y ≤ 12 * (K * eta * u) + 12 * q + 12 * (kappa * eta) * X := by
      dsimp [eta]
      nlinarith only [hraw,
        mul_nonneg (mul_nonneg hGamma (show 0 ≤ K by linarith)) hu0,
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hK) hp0) hu0,
        mul_nonneg (mul_nonneg hk0 hp0) hX]
    have ha := mul_le_mul_of_nonneg_left hXabs (show 0 ≤ 12 * (kappa * eta) by positivity)
    have hb := mul_le_mul_of_nonneg_right (show kappa * eta ≤ 1 / 16 from hEta) hq
    have hc := mul_nonneg (sub_nonneg.mpr hkappa) (show 0 ≤ K * eta * u by positivity)
    nlinarith only [hmid, ha, hb, hc]
  have hγsq : gamma ^ 2 ≤ 1 := by
    nlinarith only [hGamma32, hGamma, mul_nonneg hGamma (show 0 ≤ 1 - gamma by linarith)]
  have hγsqEta : gamma ^ 2 ≤ kappa * eta := by
    dsimp [eta]
    nlinarith only [mul_nonneg hGamma (show 0 ≤ 1 - gamma by linarith),
      mul_nonneg (sub_nonneg.mpr hkappa) hGamma, mul_nonneg hk0 hp0]
  have hCoeff : t ^ 2 / (1 - 2 * t) ≤ 2 * gamma ^ 2 := by
    have ht : t ≤ 1 / 32 := htγ.trans hGamma32
    apply (div_le_iff₀ (show 0 < 1 - 2 * t by linarith)).2
    have hsq : t ^ 2 ≤ gamma ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr htγ) (add_nonneg hGamma ht0)]
    nlinarith only [hsq, mul_nonneg (sq_nonneg gamma) (show 0 ≤ 1 - 4 * t by linarith)]
  have hCorr : twoToInf (US - P) ≤ 2 * gamma ^ 2 * X :=
    hAli.2.trans (mul_le_mul_of_nonneg_right hCoeff hX)
  have hKU : 0 ≤ K * u := mul_nonneg (by linarith) hu0
  have hCsize : twoToInf (US - P) ≤ 2 * X :=
    hCorr.trans (mul_le_mul_of_nonneg_right (by linarith : 2 * gamma ^ 2 ≤ 2) hX)
  have hCerr : twoToInf (US - P) ≤ 112 * (kappa * K * eta * u) + 112 * q := by
    have ha := mul_le_mul_of_nonneg_left hXabs (show 0 ≤ 2 * gamma ^ 2 by positivity)
    have hb := mul_le_mul_of_nonneg_right hγsqEta hKU
    have hc := mul_le_mul_of_nonneg_right hγsq hq
    nlinarith only [hCorr, ha, hb, hc]
  have hSize : twoToInf (U ω) ≤ 800 * (K * u + q) := by
    rw [hAli.1, show US = (US - P) + P by abel]
    have hh := Radd (US - P) P
    change twoToInf ((US - P) + P) ≤ twoToInf (US - P) + X at hh
    linarith only [hh, hCsize, hXabs, hKU, hq]
  have hErr : twoToInf (US - T) ≤ 800 * (kappa * K * eta * u + q) := by
    rw [show US - T = (US - P) + (P - T) by abel]
    have hh := Radd (US - P) (P - T)
    change twoToInf ((US - P) + (P - T)) ≤ twoToInf (US - P) + Y at hh
    linarith only [hh, hY, hCerr, hq, (show 0 ≤ kappa * K * eta * u by positivity)]
  have hDiagInv : Dstar * invLambdaStar = 1 := by
    dsimp [Dstar, invLambdaStar]
    rw [Matrix.diagonal_mul_diagonal]
    have hj (j : Fin r) : selected j ≠ 0 := by
      intro hz
      have hh := hSelected j
      rw [hz, abs_zero] at hh
      linarith
    simp [mul_inv_cancel₀ (hj _)]
  have hTdiff : T - Ustar = (E ω * Ustar) * invLambdaStar := by
    have hPop : Astar * Ustar * invLambdaStar = Ustar := by
      rw [hEigen, Matrix.mul_assoc, hDiagInv, Matrix.mul_one]
    change A ω * Ustar * invLambdaStar - Ustar = _
    rw [hAeq, Matrix.add_mul, Matrix.add_mul, hPop]
    abel
  have hTnorm : twoToInf (T - Ustar) ≤ phi 1 * u := by
    rw [hTdiff]
    calc
      _ ≤ twoToInf (E ω * Ustar) * ‖invLambdaStar‖ := Rmul _ _
      _ ≤ (gap * phi 1 * u) * (1 / gap) :=
        mul_le_mul hnoiseStar hInvNorm (norm_nonneg _) (by
          have hh : 0 ≤ phi 1 := A4_nonnegative (by norm_num)
          positivity)
      _ = _ := by field_simp [hGap.ne']
  have hLast : twoToInf (US - Ustar) ≤ twoToInf (US - T) + phi 1 * u := by
    calc
      twoToInf (US - Ustar) = twoToInf ((US - T) + (T - Ustar)) := by congr 1; abel
      _ ≤ twoToInf (US - T) + twoToInf (T - Ustar) := Radd _ _
      _ ≤ _ := add_le_add (le_refl _) hTnorm
  exact ⟨hSize, hErr, hLast⟩
  /- @proof-region region.root.ba569c119b4a end -/

end Statlib.Imported

