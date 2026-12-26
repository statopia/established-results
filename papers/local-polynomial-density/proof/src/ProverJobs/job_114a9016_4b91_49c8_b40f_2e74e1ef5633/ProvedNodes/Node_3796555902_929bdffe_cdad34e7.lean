import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Vocabulary
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Base
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.ProvedNodes.Node_1055422161_48f992b1_e9cba6a4
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.ProvedNodes.Node_1217495403_84593b36_0241c8ad
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.ProvedNodes.Node_1430196727_473f0547_b8ae7478
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.ProvedNodes.Node_2416508317_e3e959d2_0f9a9791




open Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

namespace Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

set_option autoImplicit false in
theorem estimator_linearization_929bdffe : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hAC : ν ≪ (volume : Measure ℝ))
    (X : ℕ → Ω → ℝ) (hX : ∀ i : ℕ, Measurable (X i))
    (hIndep : iIndepFun X μ) (hLaw : ∀ i : ℕ, Measure.map (X i) μ = ν)
    (S : Set ℝ) (hSupport : S = ν.support) (hInterval : S.OrdConnected)
    (F f : ℝ → ℝ) (hCDF : F = fun t : ℝ => cdf ν t)
    (xLimit : ℝ) (hxLimit : xLimit ∈ S) (p : ℕ) (hp : 1 ≤ p)
    (hSmooth : ContDiffWithinAt ℝ (↑(p + 1) : WithTop ℕ∞) F S xLimit)
    (hDensityAt : f xLimit = derivWithin F S xLimit) (hDensityPos : 0 < f xLimit)
    (h : ℕ → ℝ) (hhPos : ∀ n : ℕ, 0 < h n)
    (hhZero : Tendsto h atTop (𝓝 0))
    (hRate : Tendsto (fun n : ℕ => (n : ℝ) * h n ^ 2) atTop atTop)
    (hOrder : IsBigO atTop (fun n : ℕ => (n : ℝ) * h n ^ (2 * p + 1))
      (fun _ : ℕ => (1 : ℝ)))
    (xEval : ℕ → ℝ) (hRegime : lpDensityEvaluationRegime S h xEval xLimit)
    (hEvalMem : ∀ᶠ n : ℕ in atTop, xEval n ∈ S)
    (hDensityEval : ∀ᶠ n : ℕ in atTop, f (xEval n) = derivWithin F S (xEval n))
    (K : ℝ → ℝ) (hKNonneg : ∀ u : ℝ, 0 ≤ K u)
    (hKSupport : closure (Function.support K) = Set.Icc (-1 : ℝ) 1)
    (hKCont : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (betaHat : ℕ → Ω → (Fin (p + 1) → ℝ))
    (hBetaMeas : ∀ n : ℕ, 0 < n → Measurable (betaHat n))
    (hBetaMin : ∀ n : ℕ, 0 < n → ∀ ω : Ω,
      IsMinOn (lpDensityLoss (p := p) X K (xEval n) (h n) n ω) Set.univ (betaHat n ω)),
    let A := fun n : ℕ => lpDensityA p S K (f (xEval n)) (xEval n) (h n)
    let a := fun n : ℕ => lpDensitya p S K (f (xEval n))
      (iteratedDerivWithin (p + 1) F S (xEval n)) (xEval n) (h n)
    let B := fun n : ℕ => lpDensityB p S K (f (xEval n)) (xEval n) (h n)
    let e := lpDensitySlopeVector p
    let bias := fun n : ℕ => dotProduct e ((A n)⁻¹.mulVec (a n))
    let variance := fun n : ℕ =>
      dotProduct e ((A n)⁻¹.mulVec ((B n).mulVec ((A n)⁻¹.mulVec e)))
    let uAt := fun (n : ℕ) (s : ℝ) => (s - xEval n) / h n
    let w := fun (n : ℕ) (s : ℝ) => (K (uAt n s) / h n) • lpDensityBasis p (uAt n s)
    let q := fun (n : ℕ) (s y : ℝ) => ((if y ≤ s then (1 : ℝ) else 0) - F s) • w n s
    let lam := fun (n : ℕ) (y : ℝ) => ∫ s : ℝ, q n s y ∂ν
    let L := fun (n : ℕ) (ω : Ω) => (1 / (n : ℝ)) • ∑ j : Fin n, lam n (X j.val ω)
    let scale := fun n : ℕ => Real.sqrt ((1 / ((n : ℝ) * h n)) * variance n)
    let Z := fun (n : ℕ) (ω : Ω) =>
      (dotProduct e (betaHat n ω) - f (xEval n) - h n ^ p * bias n) / scale n
    let Y := fun (n : ℕ) (ω : Ω) =>
      Real.sqrt ((n : ℝ) / h n) * dotProduct e ((A n)⁻¹.mulVec (L n ω)) /
        Real.sqrt (variance n)
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω : Ω | ε < |Z n ω - Y n ω|})
      atTop (𝓝 0) := by
  /- @proof-region region.target-node.session.ca985fe27d3a62fe begin -/
  classical
  intro Ω _ μ _ ν _ hAC X hX hIndep hLaw S hSupport hInterval F f hCDF
    xLimit hxLimit p hp hSmooth hDensityAt hDensityPos h hhPos hhZero hRate
    hOrder xEval hRegime hEvalMem hDensityEval K hKNonneg hKSupport hKCont
    betaHat hBetaMeas hBetaMin A a B e bias variance uAt w q lam L scale Z Y ε hε
  have hsupp : Function.support K ⊆ Set.Icc (-1 : ℝ) 1 := by
    rw [← hKSupport]
    exact subset_closure
  have hKzero : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → K u = 0 := by
    intro u hu
    by_contra hn
    exact hu (hsupp hn)
  have hKm : Measurable K := by
    have hm := hKCont.measurable_piecewise
      (g := fun _ : ℝ => (0 : ℝ)) continuous_const.continuousOn measurableSet_Icc
    convert hm using 1
    funext u
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · simp [Set.piecewise, hu]
    · simp [Set.piecewise, hu, hKzero u hu]
  have hKb : ∃ C : ℝ, ∀ u : ℝ, |K u| ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hKCont
    refine ⟨max C 0, fun u => ?_⟩
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · exact (by simpa only [Real.norm_eq_abs] using hC u hu : |K u| ≤ C) |>.trans (le_max_left _ _)
    · simpa [hKzero u hu] using (le_max_right C (0 : ℝ))
  have hhSmall : ∀ᶠ n in atTop, h n < 1 :=
    (tendsto_order.mp hhZero).2 1 zero_lt_one
  have hRate' : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hRate
    filter_upwards [hhSmall] with n hn
    exact mul_le_mul_of_nonneg_left (by nlinarith [hhPos n]) (Nat.cast_nonneg n)
  have hWin := local_window_calculus_473f0547 ν hAC S hSupport hInterval F f hCDF
    xLimit hxLimit p hp hSmooth hDensityAt hDensityPos h xEval hhPos hhZero
    hRegime hEvalMem hDensityEval
  have hW := weighted_sample_moments_48f992b1 μ ν hAC S hSupport hInterval F f hCDF
    xLimit hxLimit p hp hSmooth hDensityAt hDensityPos h xEval hhPos hhZero
    hRate' hRegime hEvalMem hDensityEval K hKm hKb hsupp X hX hIndep hLaw
  have hEdf := edf_projection_remainder_84593b36 μ ν hAC S hSupport hInterval F f hCDF
    xLimit hxLimit p hp hSmooth hDensityAt hDensityPos h xEval hhPos hhZero
    hRate' hRegime hEvalMem hDensityEval K hKm hKb hsupp X hX hIndep hLaw
  obtain ⟨_, d, b, lo, hi, g, hdb, hJsub, hJzero, hlohi, hIsub, hxI,
    hgCont, hgDeriv, hgBound, hνI, hJtail, hfLim, hJi, hJl, hJr, hDerivBound,
    hgApprox, hTaylor, hEndpoint, hChange⟩ := hWin
  let J := Set.Icc d b
  let M := lpDensityA p J K 1 0 1
  let Γ := lpDensityB p J K 1 0 1
  have hd : -1 ≤ d := (hJsub (show d ∈ J from ⟨le_rfl, hdb.le⟩)).1
  have hb : b ≤ 1 := (hJsub (show b ∈ J from ⟨hdb.le, le_rfl⟩)).2
  have hMom := slope_window_moments_e3e959d2 p hp d b hd hdb hb K hKNonneg hKCont hKSupport
  have hMdet : M.det ≠ 0 := hMom.2.1
  let κ := dotProduct e (M⁻¹.mulVec (Γ.mulVec (M⁻¹.mulVec e)))
  have hκ : 0 < κ := by
    dsimp only [κ, e, M, Γ, J]
    rw [hMom.2.2.2.2.1]
    exact hMom.2.2.2.2.2
  have hRegionMeas (n : ℕ) : MeasurableSet (lpDensityRegion S (xEval n) (h n)) := by
    have hc : Continuous (fun u : ℝ => xEval n + h n * u) := by fun_prop
    exact (IsClosed.preimage hc (hSupport ▸ Measure.isClosed_support)).measurableSet
  have hRestrict (n : ℕ) (hn : J = Set.Icc (-1 : ℝ) 1 ∩ lpDensityRegion S (xEval n) (h n))
      (H : ℝ → ℝ) (hH : ∀ u, u ∉ Set.Icc (-1 : ℝ) 1 → H u = 0) :
      (∫ u in lpDensityRegion S (xEval n) (h n), H u) = ∫ u in J, H u := by
    apply setIntegral_eq_of_subset_of_ae_diff_eq_zero (hRegionMeas n).nullMeasurableSet
    · rw [hn]
      exact fun _ hu => hu.2
    · exact Filter.Eventually.of_forall (fun u hu => hH u (fun h => hu.2 (hn.symm ▸ ⟨h, hu.1⟩)))
  have hRegionJ : lpDensityRegion J 0 1 = J := by
    ext u
    change (0 + 1 * u ∈ J) ↔ u ∈ J
    simp
  let mA : Fin (p + 1) → ℝ := fun i => ∫ u in J, u ^ (p + 1) * lpDensityBasis p u i * K u
  have hFixed : ∀ᶠ n in atTop,
      A n = f (xEval n) • M ∧ B n = f (xEval n) ^ 3 • Γ ∧
        a n = (f (xEval n) * (iteratedDerivWithin (p + 1) F S (xEval n) /
          (Nat.factorial (p + 1) : ℝ))) • mA := by
    filter_upwards [hJtail] with n hn
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      change f (xEval n) * (∫ u in lpDensityRegion S (xEval n) (h n),
        lpDensityBasis p u i * lpDensityBasis p u j * K u) =
          f (xEval n) * (1 * ∫ u in lpDensityRegion J 0 1,
            lpDensityBasis p u i * lpDensityBasis p u j * K u)
      rw [hRegionJ, one_mul, hRestrict n hn.1]
      intro u hu
      rw [hKzero u hu, mul_zero]
    · ext i j
      change f (xEval n) ^ 3 * (∫ u in lpDensityRegion S (xEval n) (h n),
        ∫ v in lpDensityRegion S (xEval n) (h n),
          min u v * lpDensityBasis p u i * lpDensityBasis p v j * K u * K v) =
          f (xEval n) ^ 3 * ((1 : ℝ) ^ 3 * (∫ u in lpDensityRegion J 0 1,
            ∫ v in lpDensityRegion J 0 1,
              min u v * lpDensityBasis p u i * lpDensityBasis p v j * K u * K v))
      rw [hRegionJ, one_pow, one_mul, hRestrict n hn.1]
      · congr 1
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun u => hRestrict n hn.1 _ (by
          intro v hv
          rw [hKzero v hv, mul_zero]))
      · intro u hu
        simp [hKzero u hu]
    · ext i
      change _ * (∫ u in lpDensityRegion S (xEval n) (h n),
        u ^ (p + 1) * lpDensityBasis p u i * K u) = _ * mA i
      rw [hRestrict n hn.1]
      intro u hu
      rw [hKzero u hu, mul_zero]
  have hPop : ∀ᶠ n in atTop, 0 < f (xEval n) ∧
      (A n)⁻¹ = (f (xEval n))⁻¹ • M⁻¹ ∧ variance n = f (xEval n) * κ := by
    have hp' := (tendsto_order.mp hfLim).1 0 hDensityPos
    filter_upwards [hFixed, hp'] with n hn hf
    have hi : (A n)⁻¹ = (f (xEval n))⁻¹ • M⁻¹ := by
      apply Matrix.inv_eq_right_inv
      rw [hn.1, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hMdet), smul_smul,
        mul_inv_cancel₀ hf.ne', one_smul]
    refine ⟨hf, hi, ?_⟩
    change dotProduct e ((A n)⁻¹.mulVec ((B n).mulVec ((A n)⁻¹.mulVec e))) = _
    rw [hi, hn.2.1]
    simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_smul]
    change ((f (xEval n))⁻¹ * f (xEval n) ^ 3 * (f (xEval n))⁻¹) * κ = _
    field_simp [hf.ne'] <;> ring
  let P := fun (n : ℕ) (t : ℝ) => ∑ j ∈ Finset.range (p + 1),
    iteratedDerivWithin j F S (xEval n) * (t - xEval n) ^ j / (Nat.factorial j : ℝ)
  let G : ℕ → Ω → Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := fun n ω j k =>
    (1 / (n : ℝ)) * ∑ i : Fin n, (w n (X i.val ω)) j * lpDensityBasis p (uAt n (X i.val ω)) k
  let BS : ℕ → Ω → (Fin (p + 1) → ℝ) := fun n ω j =>
    (1 / (n : ℝ)) * ∑ i : Fin n, (w n (X i.val ω)) j * (F (X i.val ω) - P n (X i.val ω))
  let H := fun (n : ℕ) (v : Fin (p + 1) → ℝ) (j : Fin (p + 1)) => h n ^ j.val * v j
  let β := fun (n : ℕ) (j : Fin (p + 1)) =>
    iteratedDerivWithin j.val F S (xEval n) / (Nat.factorial j.val : ℝ)
  have hBasis (n : ℕ) (t : ℝ) (j : Fin (p + 1)) :
      lpDensityBasis p (t - xEval n) j = h n ^ j.val * lpDensityBasis p (uAt n t) j := by
    change (t - xEval n) ^ j.val = h n ^ j.val * ((t - xEval n) / h n) ^ j.val
    rw [← mul_pow, mul_div_cancel₀ _ (hhPos n).ne']
  have hFit (n : ℕ) (t : ℝ) (v : Fin (p + 1) → ℝ) :
      dotProduct (lpDensityBasis p (uAt n t)) (H n v) =
        dotProduct (lpDensityBasis p (t - xEval n)) v := by
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro j _
    rw [hBasis]
    dsimp only [H]
    ring
  have hP (n : ℕ) (t : ℝ) : dotProduct (lpDensityBasis p (t - xEval n)) (β n) = P n t := by
    unfold dotProduct
    dsimp only [lpDensityBasis, β, P]
    calc
      (∑ j : Fin (p + 1), (t - xEval n) ^ j.val *
        (iteratedDerivWithin j.val F S (xEval n) / (Nat.factorial j.val : ℝ))) =
          ∑ j : Fin (p + 1), iteratedDerivWithin j.val F S (xEval n) *
            (t - xEval n) ^ j.val / (Nat.factorial j.val : ℝ) := by
              apply Finset.sum_congr rfl
              intro j _
              ring
      _ = _ := Fin.sum_univ_eq_sum_range (fun j => iteratedDerivWithin j F S (xEval n) *
        (t - xEval n) ^ j / (Nat.factorial j : ℝ)) (p + 1)
  have hFirstOrder (n : ℕ) (hn : 0 < n) (ω : Ω) (j : Fin (p + 1)) :
      ∑ i : Fin n,
        (lpDensityEDF X n ω (X i.val ω) -
          dotProduct (lpDensityBasis p (X i.val ω - xEval n)) (betaHat n ω)) *
            lpDensityBasis p (X i.val ω - xEval n) j * K (uAt n (X i.val ω)) = 0 := by
    let r := fun i : Fin n => lpDensityEDF X n ω (X i.val ω) -
      dotProduct (lpDensityBasis p (X i.val ω - xEval n)) (betaHat n ω)
    let v := fun i : Fin n => lpDensityBasis p (X i.val ω - xEval n) j
    let k := fun i : Fin n => K (uAt n (X i.val ω))
    let c := ∑ i : Fin n, r i * v i * k i
    let m := ∑ i : Fin n, v i ^ 2 * k i
    have hm : 0 ≤ m := Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (hKNonneg _))
    have hh (t : ℝ) : 0 ≤ (-2 * t) * c + t ^ 2 * m := by
      let b' : Fin (p + 1) → ℝ := fun l => betaHat n ω l + if l = j then t else 0
      have hb' (s : ℝ) : dotProduct (lpDensityBasis p (s - xEval n)) b' =
          dotProduct (lpDensityBasis p (s - xEval n)) (betaHat n ω) +
            lpDensityBasis p (s - xEval n) j * t := by
        simp [b', dotProduct, mul_add, Finset.sum_add_distrib, mul_ite]
      have hmin := hBetaMin n hn ω (show b' ∈ Set.univ from Set.mem_univ _)
      change lpDensityLoss X K (xEval n) (h n) n ω (betaHat n ω) ≤
        lpDensityLoss X K (xEval n) (h n) n ω b' at hmin
      simp only [lpDensityLoss, hb'] at hmin
      have hs : (∑ i : Fin n, (r i - v i * t) ^ 2 * k i) =
          (∑ i : Fin n, r i ^ 2 * k i) + ((-2 * t) * c + t ^ 2 * m) := by
        simp only [c, m, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      have he : (∑ i : Fin n, r i ^ 2 * k i) ≤ ∑ i : Fin n, (r i - v i * t) ^ 2 * k i := by
        convert hmin using 1
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [r, v, k, uAt]
        ring
      rw [hs] at he
      linarith
    change c = 0
    by_contra hc
    have ht := hh (c / (m + 1))
    have hmul := mul_nonneg ht (sq_nonneg (m + 1))
    have hidentity : ((-2 * (c / (m + 1))) * c + (c / (m + 1)) ^ 2 * m) *
        (m + 1) ^ 2 = -(c ^ 2 * (m + 2)) := by
      field_simp [show m + 1 ≠ 0 by linarith]
      <;> ring
    rw [hidentity] at hmul
    have hpos := mul_pos (sq_pos_of_ne_zero hc) (show 0 < m + 2 by linarith)
    linarith
  let D := fun (n : ℕ) (ω : Ω) =>
    (1 / (n : ℝ) ^ 2) • ∑ i : Fin n, (1 - F (X i.val ω)) • w n (X i.val ω)
  let R := fun (n : ℕ) (ω : Ω) =>
    (1 / (n : ℝ) ^ 2) • ∑ i : Fin n, ∑ j : Fin n,
      if i ≠ j then q n (X i.val ω) (X j.val ω) - lam n (X j.val ω) else 0
  have hNormal (n : ℕ) (hn : 0 < n) (ω : Ω) :
      (G n ω).mulVec (H n (betaHat n ω) - H n (β n)) =
        BS n ω + (D n ω + (1 - 1 / (n : ℝ)) • L n ω + R n ω) := by
    rw [← hEdf.1 n hn ω, Matrix.mulVec_sub]
    have hGvec (v : Fin (p + 1) → ℝ) (j : Fin (p + 1)) :
        (G n ω).mulVec (H n v) j = (1 / (n : ℝ)) * ∑ i : Fin n,
          w n (X i.val ω) j * dotProduct (lpDensityBasis p (X i.val ω - xEval n)) v := by
      simp only [Matrix.mulVec, dotProduct, G, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [← Finset.mul_sum]
      have hfit := hFit n (X i.val ω) v
      unfold dotProduct at hfit
      rw [← hfit]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hRes (j : Fin (p + 1)) :
        ∑ i : Fin n, w n (X i.val ω) j *
          (lpDensityEDF X n ω (X i.val ω) -
            dotProduct (lpDensityBasis p (X i.val ω - xEval n)) (betaHat n ω)) = 0 := by
      have hfo := hFirstOrder n hn ω j
      simp only [hBasis n] at hfo
      have ht : (∑ i : Fin n, (lpDensityEDF X n ω (X i.val ω) -
            dotProduct (lpDensityBasis p (X i.val ω - xEval n)) (betaHat n ω)) *
            (h n ^ j.val * lpDensityBasis p (uAt n (X i.val ω)) j) * K (uAt n (X i.val ω))) =
          (h n ^ j.val * h n) * (∑ i : Fin n, w n (X i.val ω) j *
            (lpDensityEDF X n ω (X i.val ω) -
              dotProduct (lpDensityBasis p (X i.val ω - xEval n)) (betaHat n ω))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        change _ = _ * (K (uAt n (X i.val ω)) / h n * lpDensityBasis p (uAt n (X i.val ω)) j * _)
        field_simp [(hhPos n).ne'] <;> ring
      rw [ht] at hfo
      exact (mul_eq_zero.mp hfo).resolve_left (mul_ne_zero (pow_ne_zero _ (hhPos n).ne') (hhPos n).ne')
    ext j
    simp only [Pi.sub_apply, Pi.add_apply, hGvec, hP, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    change _ = (1 / (n : ℝ)) * (∑ i : Fin n, w n (X i.val ω) j * (F (X i.val ω) - P n (X i.val ω))) +
      (1 / (n : ℝ)) * (∑ i : Fin n, (lpDensityEDF X n ω (X i.val ω) - F (X i.val ω)) *
        w n (X i.val ω) j)
    have hsum : (∑ i : Fin n, w n (X i.val ω) j * lpDensityEDF X n ω (X i.val ω)) =
        ∑ i : Fin n, w n (X i.val ω) j *
          dotProduct (lpDensityBasis p (X i.val ω - xEval n)) (betaHat n ω) := by
      have hr := hRes j
      simp only [mul_sub, Finset.sum_sub_distrib] at hr
      exact sub_eq_zero.mp hr
    rw [← hsum]
    congr 1
    rw [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  let j1 : Fin (p + 1) := ⟨1, by omega⟩
  have heval (v : Fin (p + 1) → ℝ) : dotProduct e v = v j1 := by
    unfold dotProduct
    rw [Finset.sum_eq_single j1]
    · simp [e, lpDensitySlopeVector, j1]
    · intro j _ hj
      have hj' : j.val ≠ 1 := fun he => hj (Fin.ext he)
      simp [e, lpDensitySlopeVector, hj']
    · simp
  have hβ : ∀ᶠ n in atTop, β n j1 = f (xEval n) := by
    filter_upwards [hDensityEval] with n hn
    simpa [β, j1, iteratedDerivWithin_one] using hn.symm
  let T := fun (n : ℕ) (ω : Ω) => H n (betaHat n ω) - H n (β n)
  let c := fun n : ℕ => Real.sqrt ((n : ℝ) / h n)
  let base := fun (n : ℕ) (ω : Ω) => (A n)⁻¹.mulVec (h n ^ (p + 1) • a n + L n ω)
  let err := fun (n : ℕ) (ω : Ω) => c n • (T n ω - base n ω)
  have hStandard : ∀ᶠ n in atTop, ∀ ω, Z n ω - Y n ω = (err n ω j1) / Real.sqrt (variance n) := by
    filter_upwards [hPop, hβ, eventually_gt_atTop (0 : ℕ)] with n hn hβn hn0
    intro ω
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
    have hv : 0 < variance n := hn.2.2 ▸ (mul_pos hn.1 hκ)
    have hdpos : 0 < 1 / ((n : ℝ) * h n) := one_div_pos.mpr (mul_pos hn' (hhPos n))
    have hr : h n * Real.sqrt (1 / ((n : ℝ) * h n)) * c n = 1 := by
      have he : h n * Real.sqrt (1 / ((n : ℝ) * h n)) * c n =
          Real.sqrt (h n ^ 2 * (1 / ((n : ℝ) * h n)) * ((n : ℝ) / h n)) := by
        dsimp only [c]
        rw [Real.sqrt_mul (mul_nonneg (sq_nonneg (h n)) hdpos.le),
          Real.sqrt_mul (sq_nonneg (h n)), Real.sqrt_sq (hhPos n).le]
      rw [he, show h n ^ 2 * (1 / ((n : ℝ) * h n)) * ((n : ℝ) / h n) = 1 by
        field_simp [hn'.ne', (hhPos n).ne'] <;> ring, Real.sqrt_one]
    have hs : scale n * (h n * c n) = Real.sqrt (variance n) := by
      dsimp only [scale]
      rw [Real.sqrt_mul hdpos.le]
      calc
        _ = (h n * Real.sqrt (1 / ((n : ℝ) * h n)) * c n) * Real.sqrt (variance n) := by ring
        _ = _ := by rw [hr, one_mul]
    have hspos : 0 < scale n := Real.sqrt_pos.2 (mul_pos hdpos hv)
    have hvroot : 0 < Real.sqrt (variance n) := Real.sqrt_pos.2 hv
    dsimp only [Z, Y, err, T, base, bias]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    have hH (v : Fin (p + 1) → ℝ) : H n v j1 = h n * v j1 := by simp [H, j1]
    simp only [heval, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hH,
      hβn, pow_succ (h n) p]
    change (_ / scale n) - (c n * _ / Real.sqrt (variance n)) = _
    apply (eq_div_iff hvroot.ne').2
    rw [sub_mul, div_mul_cancel₀ _ hvroot.ne', ← hs, ← mul_assoc, div_mul_cancel₀ _ hspos.ne']
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    ring
  let ι := Fin (p + 1)
  let vSq := fun (v : ι → ℝ) => ∑ j, (v j) ^ 2
  let mSq := fun (C : Matrix ι ι ℝ) => ∑ i, ∑ j, (C i j) ^ 2
  let vN := fun v => Real.sqrt (vSq v)
  let mN := fun C => Real.sqrt (mSq C)
  have hvSq (v : ι → ℝ) : 0 ≤ vSq v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hmSq (C : Matrix ι ι ℝ) : 0 ≤ mSq C := Finset.sum_nonneg (fun _ _ => hvSq _)
  have hvN (v : ι → ℝ) : 0 ≤ vN v := Real.sqrt_nonneg _
  have hmN (C : Matrix ι ι ℝ) : 0 ≤ mN C := Real.sqrt_nonneg _
  have hvNorm (v : ι → ℝ) : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ = vN v := by
    rw [EuclideanSpace.norm_eq]
    simp [vN, vSq, Real.norm_eq_abs, sq_abs]
  have hvAdd (v z : ι → ℝ) : vN (v + z) ≤ vN v + vN z := by
    rw [← hvNorm, WithLp.toLp_add, ← hvNorm v, ← hvNorm z]
    exact norm_add_le _ _
  have hvSmul (k : ℝ) (v : ι → ℝ) : vN (k • v) = |k| * vN v := by
    rw [← hvNorm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, hvNorm]
  have hmNorm (C : Matrix ι ι ℝ) :
      ‖(WithLp.toLp 2 (fun i => WithLp.toLp 2 (C i)) : PiLp 2 (fun _ : ι => EuclideanSpace ℝ ι))‖ = mN C := by
    rw [PiLp.norm_eq_of_L2]
    change Real.sqrt (∑ i : ι, ‖(WithLp.toLp 2 (C i) : EuclideanSpace ℝ ι)‖ ^ 2) = mN C
    simp only [hvNorm, vN, Real.sq_sqrt (hvSq _), mN, mSq, vSq]
  have hmAdd (C E : Matrix ι ι ℝ) : mN (C + E) ≤ mN C + mN E := by
    rw [← hmNorm, ← hmNorm C, ← hmNorm E]
    let u : ι → EuclideanSpace ℝ ι := fun i => WithLp.toLp 2 (C i)
    let v : ι → EuclideanSpace ℝ ι := fun i => WithLp.toLp 2 (E i)
    have he : (fun i => (WithLp.toLp 2 ((C + E) i) : EuclideanSpace ℝ ι)) = u + v := by
      funext i
      exact WithLp.toLp_add 2 (C i) (E i)
    rw [he, WithLp.toLp_add]
    exact norm_add_le _ _
  have hmSmul (k : ℝ) (C : Matrix ι ι ℝ) : mN (k • C) = |k| * mN C := by
    have h : mSq (k • C) = k ^ 2 * mSq C := by
      simp only [mSq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change (k * C i j) ^ 2 = _
      ring
    dsimp only [mN]
    rw [h, Real.sqrt_mul (sq_nonneg k), pow_two k, Real.sqrt_mul_self_eq_abs]
  have hvCoord (v : ι → ℝ) (j : ι) : |v j| ≤ vN v := by
    apply abs_le_of_sq_le_sq _ (hvN v)
    change _ ≤ Real.sqrt (vSq v) ^ 2
    rw [Real.sq_sqrt (hvSq v)]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j)
  have hmulVec (C : Matrix ι ι ℝ) (v : ι → ℝ) : vN (C.mulVec v) ≤ mN C * vN v := by
    have hh : vSq (C.mulVec v) ≤ mSq C * vSq v := by
      simp only [vSq, mSq, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      simpa only [Matrix.mulVec, dotProduct, ← Finset.sum_mul] using
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (C i) v)
    exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_mul (hmSq C) _)
  let meanG : ℕ → Matrix ι ι ℝ := fun n j k => ∫ ω, G n ω j k ∂μ
  let meanBS : ℕ → (ι → ℝ) := fun n j => ∫ ω, BS n ω j ∂μ
  have hwForm (n : ℕ) (t : ℝ) (j : ι) : w n t j =
      lpDensityBasis p (uAt n t) j * K (uAt n t) / h n := by
    change K (uAt n t) / h n * lpDensityBasis p (uAt n t) j = _
    ring
  have hGF : (fun n => mN (meanG n - A n)) =O[atTop] h := by
    simpa only [mN, mSq, meanG, G, hwForm, uAt] using hW.1
  have hGM : (fun n => ∫ ω, mSq (G n ω - meanG n) ∂μ) =O[atTop]
      (fun n => 1 / ((n : ℝ) * h n)) := by
    simpa only [mSq, meanG, G, hwForm, uAt] using hW.2.1
  have hBF : (fun n => vN (meanBS n - h n ^ (p + 1) • a n)) =o[atTop]
      (fun n => h n ^ (p + 1)) := by
    simpa only [vN, vSq, meanBS, BS, hwForm, uAt, P] using hW.2.2.1
  have hBM : (fun n => ∫ ω, vSq (BS n ω - meanBS n) ∂μ) =O[atTop]
      (fun n => h n ^ (2 * p + 2) / ((n : ℝ) * h n)) := by
    simpa only [vSq, meanBS, BS, hwForm, uAt, P] using hW.2.2.2
  have hIntD n (hn : 0 < n) : Integrable (fun ω => vSq (D n ω)) μ :=
    (hEdf.2.2.2.2.1 n hn).1
  have hIntL n (hn : 0 < n) : Integrable (fun ω => vSq (L n ω)) μ :=
    (hEdf.2.2.2.2.1 n hn).2.1
  have hIntR n (hn : 0 < n) : Integrable (fun ω => vSq (R n ω)) μ :=
    (hEdf.2.2.2.2.1 n hn).2.2
  have hDM : (fun n => ∫ ω, vSq (D n ω) ∂μ) =O[atTop] (fun n => 1 / (n : ℝ) ^ 2) :=
    hEdf.2.2.2.2.2.1
  have hLM : (fun n => ∫ ω, vSq (L n ω) ∂μ) =O[atTop] (fun n => 1 / (n : ℝ)) :=
    hEdf.2.2.2.2.2.2.1
  have hRM : (fun n => ∫ ω, vSq (R n ω) ∂μ) =O[atTop] (fun n => 1 / ((n : ℝ) ^ 2 * h n)) :=
    hEdf.2.2.2.2.2.2.2.1
  have hFm : Measurable F := hCDF.symm ▸ (monotone_cdf ν).measurable
  have hFbound (t : ℝ) : |F t| ≤ 1 := by
    rw [hCDF, abs_of_nonneg (cdf_nonneg ν t)]
    exact cdf_le_one ν t
  have hPm (n : ℕ) : Continuous (P n) := by
    dsimp only [P]
    fun_prop
  have hAt (n : ℕ) : Continuous (uAt n) := by
    dsimp only [uAt]
    fun_prop
  have hBack (n : ℕ) (t : ℝ) : xEval n + h n * uAt n t = t := by
    dsimp only [uAt]
    rw [mul_div_cancel₀ _ (hhPos n).ne']
    ring
  have hKQ (n : ℕ) (Q : ℝ → ℝ) (hQ : Continuous Q) :
      ∃ C : ℝ, ∀ t : ℝ, |K (uAt n t) / h n * Q (uAt n t)| ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hKCont.div_const (h n)).mul hQ.continuousOn)
    refine ⟨max C 0, fun t => ?_⟩
    by_cases ht : uAt n t ∈ Set.Icc (-1 : ℝ) 1
    · exact ((by simpa only [Real.norm_eq_abs] using hC (uAt n t) ht :
        |K (uAt n t) / h n * Q (uAt n t)| ≤ C)).trans (le_max_left _ _)
    · simpa [hKzero _ ht] using (le_max_right C (0 : ℝ))
  have hGb (n : ℕ) (j k : ι) : ∃ C : ℝ, ∀ ω, |G n ω j k| ≤ C := by
    obtain ⟨C, hC⟩ := hKQ n (fun u => u ^ j.val * u ^ k.val) (by fun_prop)
    refine ⟨|1 / (n : ℝ)| * ∑ _ : Fin n, C, fun ω => ?_⟩
    dsimp only [G]
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    change |K (uAt n (X i.val ω)) / h n * (uAt n (X i.val ω)) ^ j.val *
      (uAt n (X i.val ω)) ^ k.val| ≤ C
    rw [mul_assoc]
    exact hC _
  have hBSb (n : ℕ) (j : ι) : ∃ C : ℝ, ∀ ω, |BS n ω j| ≤ C := by
    obtain ⟨C, hC⟩ := hKQ n (fun u => u ^ j.val) (by fun_prop)
    obtain ⟨E, hE⟩ := hKQ n (fun u => u ^ j.val * P n (xEval n + h n * u))
      (by have := hPm n; fun_prop)
    refine ⟨|1 / (n : ℝ)| * ∑ _ : Fin n, (C + E), fun ω => ?_⟩
    dsimp only [BS]
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    let t := X i.val ω
    change |K (uAt n t) / h n * (uAt n t) ^ j.val * (F t - P n t)| ≤ C + E
    rw [mul_sub]
    apply (abs_sub _ _).trans
    apply add_le_add
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hFbound t) (abs_nonneg _)).trans (by simpa using hC t)
    · simpa only [hBack, ← mul_assoc] using hE t
  have hGm (n : ℕ) (j k : ι) : Measurable (fun ω => G n ω j k) := by
    have hu (i : Fin n) : Measurable (fun ω => uAt n (X i.val ω)) := (hAt n).measurable.comp (hX i.val)
    have hk (i : Fin n) : Measurable (fun ω => K (uAt n (X i.val ω))) := hKm.comp (hu i)
    change Measurable (fun ω => (1 / (n : ℝ)) * ∑ i : Fin n,
      (K (uAt n (X i.val ω)) / h n * (uAt n (X i.val ω)) ^ j.val) * (uAt n (X i.val ω)) ^ k.val)
    fun_prop
  have hBSm (n : ℕ) (j : ι) : Measurable (fun ω => BS n ω j) := by
    have hu (i : Fin n) : Measurable (fun ω => uAt n (X i.val ω)) := (hAt n).measurable.comp (hX i.val)
    have hk (i : Fin n) : Measurable (fun ω => K (uAt n (X i.val ω))) := hKm.comp (hu i)
    have hpm := (hPm n).measurable
    change Measurable (fun ω => (1 / (n : ℝ)) * ∑ i : Fin n,
      (K (uAt n (X i.val ω)) / h n * (uAt n (X i.val ω)) ^ j.val) * (F (X i.val ω) - P n (X i.val ω)))
    fun_prop
  have hIntG n : Integrable (fun ω => mSq (G n ω - meanG n)) μ := by
    choose C hC using hGb n
    have hm : Measurable (fun ω => ∑ j : ι, ∑ k : ι, (G n ω j k - meanG n j k) ^ 2) := by fun_prop
    refine Integrable.of_bound hm.aestronglyMeasurable (∑ j : ι, ∑ k : ι, (C j k + |meanG n j k|) ^ 2) ?_
    · refine Filter.Eventually.of_forall (fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hmSq _)]
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      have ht := (abs_sub (G n ω j k) (meanG n j k)).trans (add_le_add_left (hC j k ω) _)
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) ht 2)
  have hIntBS n : Integrable (fun ω => vSq (BS n ω - meanBS n)) μ := by
    choose C hC using hBSb n
    have hm : Measurable (fun ω => ∑ j : ι, (BS n ω j - meanBS n j) ^ 2) := by fun_prop
    refine Integrable.of_bound hm.aestronglyMeasurable (∑ j : ι, (C j + |meanBS n j|) ^ 2) ?_
    · refine Filter.Eventually.of_forall (fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hvSq _)]
      apply Finset.sum_le_sum
      intro j _
      have ht := (abs_sub (BS n ω j) (meanBS n j)).trans (add_le_add_left (hC j ω) _)
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) ht 2)
  let s := fun n => Real.sqrt (h n)
  let t := fun n : ℕ => Real.sqrt (n : ℝ)
  have hs0 (n : ℕ) : 0 < s n := Real.sqrt_pos.2 (hhPos n)
  have hsSq (n : ℕ) : s n ^ 2 = h n := Real.sq_sqrt (hhPos n).le
  have hsLim : Tendsto s atTop (𝓝 0) := by
    simpa [s] using Real.continuous_sqrt.continuousAt.tendsto.comp hhZero
  have hcForm (n : ℕ) : c n = t n / s n := Real.sqrt_div (Nat.cast_nonneg n) _
  have hcSq (n : ℕ) : c n ^ 2 = (n : ℝ) / h n :=
    Real.sq_sqrt (div_nonneg (Nat.cast_nonneg n) (hhPos n).le)
  have htsSq (n : ℕ) : t n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  let vmin := Real.sqrt (f xLimit / 2 * κ)
  let Cinv := 1 + (f xLimit / 2)⁻¹ * mN M⁻¹
  have hvmin : 0 < vmin := Real.sqrt_pos.2 (mul_pos (by linarith) hκ)
  have hCinv : 0 < Cinv := by
    have hf : 0 < f xLimit / 2 := by linarith
    dsimp only [Cinv]
    linarith [mul_nonneg (inv_nonneg.mpr hf.le) (hmN M⁻¹)]
  have hDetBounds : ∀ᶠ n in atTop, vmin ≤ Real.sqrt (variance n) ∧
      mN (A n)⁻¹ ≤ Cinv ∧ IsUnit (A n).det := by
    filter_upwards [hPop, hFixed, (tendsto_order.mp hfLim).1 (f xLimit / 2) (by linarith)] with n hn hfix hf
    refine ⟨?_, ?_, ?_⟩
    · rw [hn.2.2]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hf.le hκ.le)
    · rw [hn.2.1, hmSmul, abs_of_pos (inv_pos.mpr hn.1)]
      have hi := (inv_le_inv₀ hn.1 (show 0 < f xLimit / 2 by linarith)).2 hf.le
      exact (mul_le_mul_of_nonneg_right hi (hmN _)).trans (by dsimp only [Cinv]; linarith)
    · rw [hfix.1, Matrix.det_smul]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hn.1.ne') hMdet)
  have hAb : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, vN (a n) ≤ C := by
    obtain ⟨C, hC, hder⟩ := hDerivBound
    let den : ℝ := (Nat.factorial (p + 1) : ℝ)
    have hden : 0 < den := by
      dsimp [den]
      positivity
    have hFpos : 0 < f xLimit + 1 := by linarith
    refine ⟨(f xLimit + 1) * (C / den) * vN mA, mul_nonneg
      (mul_nonneg hFpos.le (div_nonneg hC hden.le)) (hvN _), ?_⟩
    filter_upwards [hder, hFixed, hPop, (tendsto_order.mp hfLim).2 (f xLimit + 1) (by linarith)] with n hd' ha hf hb'
    rw [ha.2.2, hvSmul, abs_mul, abs_of_pos hf.1, abs_div, abs_of_pos hden]
    gcongr
    exact hd' (p + 1) le_rfl
  have hPower : ∀ n, c n ^ 2 * (h n ^ (p + 1)) ^ 2 = (n : ℝ) * h n ^ (2 * p + 1) := by
    intro n
    rw [hcSq, pow_succ (h n) p, show 2 * p + 1 = p + p + 1 by omega,
      pow_succ (h n) (p + p), pow_add]
    field_simp [(hhPos n).ne'] <;> ring
  have hRateBound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, c n * h n ^ (p + 1) ≤ C := by
    obtain ⟨C, hC, hO⟩ := hOrder.exists_nonneg
    refine ⟨Real.sqrt (C + 1), Real.sqrt_pos.2 (by linarith), ?_⟩
    filter_upwards [hO.bound] with n hn
    have hnonneg : 0 ≤ (n : ℝ) * h n ^ (2 * p + 1) := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hhPos n).le _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, norm_one, mul_one] at hn
    have hc : 0 ≤ c n * h n ^ (p + 1) := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (hhPos n).le _)
    apply le_trans (le_abs_self _)
    apply abs_le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by linarith : 0 ≤ C + 1), mul_pow, hPower]
    linarith
  have hInvRate : Tendsto (fun n : ℕ => 1 / ((n : ℝ) * h n ^ 2)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp hRate
  have hInvRate' : Tendsto (fun n : ℕ => 1 / ((n : ℝ) * h n)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp hRate'
  have hInvN : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hTailMoment (U : ℕ → Ω → ℝ) (k r : ℕ → ℝ)
      (hU : ∀ n ω, 0 ≤ U n ω) (hI : ∀ n, 0 < n → Integrable (U n) μ)
      (hr : ∀ n, 0 ≤ r n) (hO : (fun n => ∫ ω, U n ω ∂μ) =O[atTop] r) :
      ∃ C ≥ 0, ∀ᶠ n in atTop, ∀ δ : ℝ, 0 < δ →
        μ.real {ω | δ < k n * Real.sqrt (U n ω)} ≤ C * (k n ^ 2 * r n) / δ ^ 2 := by
    obtain ⟨C, hC, hbig⟩ := hO.exists_nonneg
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbig.bound, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    intro δ hδ
    have hs : {ω | δ < k n * Real.sqrt (U n ω)} ⊆ {ω | δ ^ 2 ≤ k n ^ 2 * U n ω} := by
      intro ω hω
      change δ < k n * Real.sqrt (U n ω) at hω
      change δ ^ 2 ≤ k n ^ 2 * U n ω
      have hp := pow_le_pow_left₀ hδ.le hω.le 2
      rwa [mul_pow, Real.sq_sqrt (hU n ω)] at hp
    have hMark := mul_meas_ge_le_integral_of_nonneg
      (μ := μ) (f := fun ω => k n ^ 2 * U n ω)
      (Filter.Eventually.of_forall (fun ω => mul_nonneg (sq_nonneg _) (hU n ω)))
      ((hI n hn0).const_mul _) (δ ^ 2)
    rw [integral_const_mul] at hMark
    apply (measureReal_mono hs).trans
    apply (le_div_iff₀ (sq_pos_of_ne_zero hδ.ne')).2
    rw [mul_comm _ (δ ^ 2)]
    apply hMark.trans
    rw [mul_left_comm C]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg (k n))
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, abs_of_nonneg (hr n)] using hn)
  have hTailZero (U : ℕ → Ω → ℝ) (k r : ℕ → ℝ)
      (hU : ∀ n ω, 0 ≤ U n ω) (hI : ∀ n, 0 < n → Integrable (U n) μ)
      (hr : ∀ n, 0 ≤ r n) (hO : (fun n => ∫ ω, U n ω ∂μ) =O[atTop] r)
      (hLim : Tendsto (fun n => k n ^ 2 * r n) atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n => μ.real {ω | δ < k n * Real.sqrt (U n ω)}) atTop (𝓝 0) := by
    obtain ⟨C, hC, hbig⟩ := hTailMoment U k r hU hI hr hO
    have hLim' : Tendsto (fun n => C * (k n ^ 2 * r n) / δ ^ 2) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_div] using (hLim.const_mul C).div_const (δ ^ 2)
    apply tendsto_order.2
    refine ⟨fun a ha => Filter.Eventually.of_forall (fun _ => ha.trans_le measureReal_nonneg), ?_⟩
    intro a ha
    filter_upwards [hbig, hLim'.eventually_lt_const ha] with n hn hn'
    exact (hn δ hδ).trans_lt hn'
  have hGTail (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n => μ.real {ω | δ < (s n)⁻¹ * mN (G n ω - meanG n)}) atTop (𝓝 0) := by
    refine hTailZero (fun n ω => mSq (G n ω - meanG n)) (fun n => (s n)⁻¹)
      (fun n => 1 / ((n : ℝ) * h n)) (fun _ _ => hmSq _) (fun n _ => hIntG n)
      (fun n => one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) (hhPos n).le)) hGM ?_ δ hδ
    apply hInvRate.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [inv_pow, hsSq]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [hn', (hhPos n).ne']
  have hBTail (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n => μ.real {ω | δ < c n * vN (BS n ω - meanBS n)}) atTop (𝓝 0) := by
    refine hTailZero (fun n ω => vSq (BS n ω - meanBS n)) c
      (fun n => h n ^ (2 * p + 2) / ((n : ℝ) * h n)) (fun _ _ => hvSq _) (fun n _ => hIntBS n)
      (fun n => div_nonneg (pow_nonneg (hhPos n).le _) (mul_nonneg (Nat.cast_nonneg n) (hhPos n).le)) hBM ?_ δ hδ
    have hLim : Tendsto (fun n => h n ^ (2 * p)) atTop (𝓝 0) := by
      simpa only [zero_pow (show 2 * p ≠ 0 by omega)] using hhZero.pow (2 * p)
    apply hLim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [hcSq, show 2 * p + 2 = 2 * p + 2 by rfl, pow_add]
    field_simp [hn', (hhPos n).ne']
  have hDTail (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n => μ.real {ω | δ < c n * vN (D n ω)}) atTop (𝓝 0) := by
    refine hTailZero (fun n ω => vSq (D n ω)) c (fun n => 1 / (n : ℝ) ^ 2)
      (fun _ _ => hvSq _) hIntD (fun _ => one_div_nonneg.mpr (sq_nonneg _)) hDM ?_ δ hδ
    apply hInvRate'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [hcSq]
    field_simp [hn', (hhPos n).ne']
  have hRTail (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n => μ.real {ω | δ < c n * vN (R n ω)}) atTop (𝓝 0) := by
    refine hTailZero (fun n ω => vSq (R n ω)) c (fun n => 1 / ((n : ℝ) ^ 2 * h n))
      (fun _ _ => hvSq _) hIntR (fun n => one_div_nonneg.mpr (mul_nonneg (sq_nonneg _) (hhPos n).le)) hRM ?_ δ hδ
    apply hInvRate.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [hcSq]
    field_simp [hn', (hhPos n).ne']
  have hLTail : ∃ C ≥ 0, ∀ᶠ n in atTop, ∀ δ : ℝ, 0 < δ →
      μ.real {ω | δ < t n * vN (L n ω)} ≤ C / δ ^ 2 := by
    obtain ⟨C, hC, hT⟩ := hTailMoment (fun n ω => vSq (L n ω)) t (fun n => 1 / (n : ℝ))
      (fun _ _ => hvSq _) hIntL (fun n => one_div_nonneg.mpr (Nat.cast_nonneg n)) hLM
    refine ⟨C, hC, ?_⟩
    filter_upwards [hT, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    intro δ hδ
    simpa only [htsSq, mul_one_div_cancel hn', mul_one] using hn δ hδ
  have hLDefTail (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n => μ.real {ω | δ < (c n / (n : ℝ)) * vN (L n ω)}) atTop (𝓝 0) := by
    refine hTailZero (fun n ω => vSq (L n ω)) (fun n => c n / (n : ℝ)) (fun n => 1 / (n : ℝ))
      (fun _ _ => hvSq _) hIntL (fun n => one_div_nonneg.mpr (Nat.cast_nonneg n)) hLM ?_ δ hδ
    have hLim : Tendsto (fun n : ℕ => (1 / ((n : ℝ) * h n)) * (1 / (n : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hInvRate'.mul hInvN
    apply hLim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [div_pow, hcSq]
    field_simp [hn', (hhPos n).ne']
  let gap := fun n ω => G n ω - A n
  let res := fun (n : ℕ) (ω : Ω) =>
    c n • (BS n ω - h n ^ (p + 1) • a n + D n ω + R n ω - (1 / (n : ℝ)) • L n ω)
  have hEq (n : ℕ) (hn : 0 < n) (hunit : IsUnit (A n).det) (ω : Ω) :
      (A n).mulVec (err n ω) = res n ω - (gap n ω).mulVec (err n ω + c n • base n ω) := by
    have hb : (A n).mulVec (base n ω) = h n ^ (p + 1) • a n + L n ω := by
      dsimp only [base]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have he : err n ω + c n • base n ω = c n • T n ω := by
      dsimp only [err]
      rw [smul_sub, sub_add_cancel]
    have hnormal : (G n ω).mulVec (T n ω) = BS n ω + D n ω + L n ω + R n ω -
        (1 / (n : ℝ)) • L n ω := by
      change (G n ω).mulVec (H n (betaHat n ω) - H n (β n)) = _
      rw [hNormal n hn ω, sub_smul, one_smul]
      abel
    rw [he]
    dsimp only [err, gap, res]
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.sub_mulVec, hnormal, hb,
      ← smul_sub]
    congr 1
    abel
  have hAbsorb (n : ℕ) (hn : 0 < n) (hunit : IsUnit (A n).det) (hInv : mN (A n)⁻¹ ≤ Cinv)
      (ω : Ω) (hgap : Cinv * mN (gap n ω) ≤ 1 / 2) :
      vN (err n ω) ≤ 2 * Cinv * (vN (res n ω) + mN (gap n ω) * vN (c n • base n ω)) := by
    let E := err n ω
    let Q := gap n ω
    let V := c n • base n ω
    let U := res n ω
    have hEq' : E = (A n)⁻¹.mulVec (U + (-1 : ℝ) • Q.mulVec (E + V)) := by
      rw [neg_one_smul, ← sub_eq_add_neg, ← hEq n hn hunit ω, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    have hbound : vN E ≤ Cinv * (vN U + mN Q * (vN E + vN V)) := calc
      vN E ≤ mN (A n)⁻¹ * vN (U + (-1 : ℝ) • Q.mulVec (E + V)) := by
        conv_lhs => rw [hEq']
        exact hmulVec _ _
      _ ≤ Cinv * vN (U + (-1 : ℝ) • Q.mulVec (E + V)) :=
        mul_le_mul_of_nonneg_right hInv (hvN _)
      _ ≤ Cinv * (vN U + vN (Q.mulVec (E + V))) := by
        apply mul_le_mul_of_nonneg_left _ hCinv.le
        simpa only [hvSmul, abs_neg, abs_one, one_mul] using hvAdd U ((-1 : ℝ) • Q.mulVec (E + V))
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hCinv.le
        apply add_le_add_right
        exact (hmulVec Q (E + V)).trans (mul_le_mul_of_nonneg_left (hvAdd E V) (hmN Q))
    have hab := mul_le_mul_of_nonneg_right hgap (hvN E)
    change Cinv * mN Q * vN E ≤ 1 / 2 * vN E at hab
    change vN E ≤ _
    nlinarith only [hbound, hab]
  have hvSub (x y : ι → ℝ) : vN (x - y) ≤ vN x + vN y := by
    rw [sub_eq_add_neg x y]
    have hneg : vN (-y) = vN y := by
      rw [← neg_one_smul ℝ y, hvSmul, abs_neg, abs_one, one_mul]
    simpa only [hneg] using hvAdd x (-y)
  have hResBound (n : ℕ) (ω : Ω) : vN (res n ω) ≤
      c n * vN (BS n ω - meanBS n) + c n * vN (meanBS n - h n ^ (p + 1) • a n) +
        c n * vN (D n ω) + c n * vN (R n ω) + c n / (n : ℝ) * vN (L n ω) := by
    have hc : 0 ≤ c n := Real.sqrt_nonneg _
    have hd : 0 ≤ 1 / (n : ℝ) := one_div_nonneg.mpr (Nat.cast_nonneg n)
    let S₀ := BS n ω - h n ^ (p + 1) • a n
    have hS : vN S₀ ≤ vN (BS n ω - meanBS n) + vN (meanBS n - h n ^ (p + 1) • a n) := by
      have he : S₀ = (BS n ω - meanBS n) + (meanBS n - h n ^ (p + 1) • a n) := by
        dsimp only [S₀]
        abel
      rw [he]
      exact hvAdd _ _
    calc
      vN (res n ω) ≤ c n * (vN (S₀ + D n ω + R n ω) + vN ((1 / (n : ℝ)) • L n ω)) := by
        dsimp only [res, S₀]
        rw [hvSmul, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left (hvSub _ _) hc
      _ ≤ _ := by
        rw [hvSmul, abs_of_nonneg hd]
        have hsum := (hvAdd (S₀ + D n ω) (R n ω)).trans
          (add_le_add_left (hvAdd S₀ (D n ω)) _)
        have hsum' := hsum.trans (add_le_add_left (add_le_add_left hS _) _)
        have hf := mul_le_mul_of_nonneg_left (add_le_add_left hsum' (1 / (n : ℝ) * vN (L n ω))) hc
        convert hf using 1 <;> ring
  have hGapBound (n : ℕ) (ω : Ω) : mN (gap n ω) ≤ mN (G n ω - meanG n) + mN (meanG n - A n) := by
    have he : gap n ω = (G n ω - meanG n) + (meanG n - A n) := by
      dsimp only [gap]
      abel
    rw [he]
    exact hmAdd _ _
  have hBaseBound (n : ℕ) (ω : Ω) : s n * vN (c n • base n ω) ≤
      mN (A n)⁻¹ * (s n * (c n * h n ^ (p + 1)) * vN (a n) + t n * vN (L n ω)) := by
    have hc : 0 ≤ c n := Real.sqrt_nonneg _
    have hpow : 0 ≤ h n ^ (p + 1) := pow_nonneg (hhPos n).le _
    have hst : s n * c n = t n := by
      rw [hcForm, mul_div_cancel₀ _ (hs0 n).ne']
    dsimp only [base]
    rw [hvSmul, abs_of_nonneg hc, ← mul_assoc]
    calc
      _ ≤ (s n * c n) * (mN (A n)⁻¹ * vN (h n ^ (p + 1) • a n + L n ω)) :=
        mul_le_mul_of_nonneg_left (hmulVec _ _) (mul_nonneg (hs0 n).le hc)
      _ ≤ (s n * c n) * (mN (A n)⁻¹ * (h n ^ (p + 1) * vN (a n) + vN (L n ω))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by simpa only [hvSmul, abs_of_nonneg hpow] using hvAdd (h n ^ (p + 1) • a n) (L n ω))
          (hmN _)) (mul_nonneg (hs0 n).le hc)
      _ = _ := by
        rw [← hst]
        ring
  obtain ⟨Cr, hCr, hScaleBound⟩ := hRateBound
  obtain ⟨Ca, hCa, haBound⟩ := hAb
  obtain ⟨CL, hCL, hLBound⟩ := hLTail
  have hMeanG (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, mN (meanG n - A n) ≤ δ * s n := by
    obtain ⟨C, hC, hmean⟩ := hGF.exists_nonneg
    have hlim : Tendsto (fun n => C * s n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hsLim.const_mul C
    filter_upwards [hmean.bound, hlim.eventually_lt_const hδ] with n hn hn'
    rw [Real.norm_eq_abs, abs_of_nonneg (hmN _), Real.norm_eq_abs, abs_of_pos (hhPos n)] at hn
    calc
      mN (meanG n - A n) ≤ C * h n := hn
      _ = (C * s n) * s n := by rw [← hsSq n, pow_two, mul_assoc]
      _ ≤ δ * s n := mul_le_mul_of_nonneg_right hn'.le (hs0 n).le
  have hMeanBS (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop,
      c n * vN (meanBS n - h n ^ (p + 1) • a n) ≤ δ := by
    filter_upwards [hBF.bound (div_pos hδ hCr), hScaleBound] with n hn hc
    rw [Real.norm_eq_abs, abs_of_nonneg (hvN _), Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (hhPos n).le _)] at hn
    calc
      _ ≤ c n * (δ / Cr * h n ^ (p + 1)) := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)
      _ = (δ / Cr) * (c n * h n ^ (p + 1)) := by ring
      _ ≤ (δ / Cr) * Cr := mul_le_mul_of_nonneg_left hc (div_nonneg hδ.le hCr.le)
      _ = δ := div_mul_cancel₀ _ hCr.ne'
  have hReal : Tendsto (fun n => μ.real {ω : Ω | ε < |Z n ω - Y n ω|}) atTop (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun _ hlt => Filter.Eventually.of_forall (fun _ => hlt.trans_le measureReal_nonneg), ?_⟩
    intro η hη
    let W := Real.sqrt (12 * CL / η + 1)
    have hWarg : 0 < 12 * CL / η + 1 := by positivity
    have hWpos : 0 < W := Real.sqrt_pos.2 hWarg
    have hWtail : CL / W ^ 2 < η / 6 := by
      rw [show W ^ 2 = 12 * CL / η + 1 from Real.sq_sqrt hWarg.le]
      apply (div_lt_iff₀ hWarg).2
      have he : η / 6 * (12 * CL / η + 1) = 2 * CL + η / 6 := by
        field_simp [hη.ne'] <;> ring
      rw [he]
      linarith
    let Q := Cinv * (Cr * Ca + W)
    have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
    let δ := min (1 / (4 * Cinv)) (ε * vmin / (2 * Cinv * (5 + 2 * Q)))
    have hden : 0 < 2 * Cinv * (5 + 2 * Q) := by positivity
    have hδ : 0 < δ := lt_min (by positivity) (div_pos (mul_pos hε hvmin) hden)
    have hδinv : Cinv * (2 * δ) ≤ 1 / 2 := by
      have hh : δ ≤ 1 / (4 * Cinv) := min_le_left _ _
      have hh' := (le_div_iff₀ (show 0 < 4 * Cinv by positivity)).1 hh
      nlinarith only [hh']
    have hδerr : 2 * Cinv * (5 * δ + 2 * δ * Q) ≤ ε * vmin := by
      have hh : δ ≤ ε * vmin / (2 * Cinv * (5 + 2 * Q)) := min_le_right _ _
      have hh' := (le_div_iff₀ hden).1 hh
      nlinarith only [hh']
    let E₁ := fun n => {ω : Ω | δ < (s n)⁻¹ * mN (G n ω - meanG n)}
    let E₂ := fun n => {ω : Ω | δ < c n * vN (BS n ω - meanBS n)}
    let E₃ := fun n => {ω : Ω | δ < c n * vN (D n ω)}
    let E₄ := fun n => {ω : Ω | δ < c n * vN (R n ω)}
    let E₅ := fun n => {ω : Ω | δ < c n / (n : ℝ) * vN (L n ω)}
    let E₆ := fun n => {ω : Ω | W < t n * vN (L n ω)}
    have hsub : ∀ᶠ n in atTop, {ω : Ω | ε < |Z n ω - Y n ω|} ⊆
        E₁ n ∪ (E₂ n ∪ (E₃ n ∪ (E₄ n ∪ (E₅ n ∪ E₆ n)))) := by
      filter_upwards [hMeanG δ hδ, hMeanBS δ hδ, hDetBounds, hStandard,
        hScaleBound, haBound, hsLim.eventually_lt_const zero_lt_one,
        eventually_gt_atTop (0 : ℕ)] with n hg hbs hdet hstd hscale hab hs₁ hn
      intro ω hω
      by_contra hbad
      simp only [Set.mem_union, not_or, E₁, E₂, E₃, E₄, E₅, E₆, Set.mem_setOf_eq, not_lt] at hbad
      obtain ⟨hg', hbs', hd', hr', hld', hl'⟩ := hbad
      have hgm : mN (G n ω - meanG n) ≤ δ * s n := by
        calc
          mN (G n ω - meanG n) = ((s n)⁻¹ * mN (G n ω - meanG n)) * s n := by
            field_simp [(hs0 n).ne']
          _ ≤ δ * s n := mul_le_mul_of_nonneg_right hg' (hs0 n).le
      have hgap : mN (gap n ω) ≤ 2 * δ * s n := by
        linarith only [hGapBound n ω, hgm, hg]
      have hgap' : mN (gap n ω) ≤ 2 * δ := hgap.trans
        (mul_le_of_le_one_right (by positivity) hs₁.le)
      have hres : vN (res n ω) ≤ 5 * δ := by
        linarith only [hResBound n ω, hbs, hbs', hd', hr', hld']
      have hbase : s n * vN (c n • base n ω) ≤ Q := by
        have hcs : 0 ≤ c n * h n ^ (p + 1) := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (hhPos n).le _)
        have hprod : s n * (c n * h n ^ (p + 1)) * vN (a n) ≤ Cr * Ca := by
          have h1 : s n * (c n * h n ^ (p + 1)) ≤ Cr :=
            (mul_le_of_le_one_left hcs hs₁.le).trans hscale
          exact mul_le_mul h1 hab (hvN _) hCr.le
        apply (hBaseBound n ω).trans
        apply mul_le_mul hdet.2.1 (add_le_add hprod hl') _ hCinv.le
        have ht : 0 ≤ t n := Real.sqrt_nonneg _
        positivity
      have hgv : mN (gap n ω) * vN (c n • base n ω) ≤ 2 * δ * Q := calc
        _ ≤ (2 * δ * s n) * vN (c n • base n ω) := mul_le_mul_of_nonneg_right hgap (hvN _)
        _ = (2 * δ) * (s n * vN (c n • base n ω)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by positivity)
      have hE := hAbsorb n hn hdet.2.2 hdet.2.1 ω
        ((mul_le_mul_of_nonneg_left hgap' hCinv.le).trans hδinv)
      have hvE : vN (err n ω) ≤ ε * vmin := hE.trans
        ((mul_le_mul_of_nonneg_left (add_le_add hres hgv) (by positivity)).trans hδerr)
      have hpos : 0 < Real.sqrt (variance n) := hvmin.trans_le hdet.1
      have hZ : |Z n ω - Y n ω| ≤ ε := by
        rw [hstd ω, abs_div, abs_of_pos hpos]
        apply (div_le_iff₀ hpos).2
        exact (hvCoord _ _).trans (hvE.trans (mul_le_mul_of_nonneg_left hdet.1 hε.le))
      exact (not_lt_of_ge hZ) hω
    have h₁ := (hGTail δ hδ).eventually_lt_const (show 0 < η / 6 by positivity)
    have h₂ := (hBTail δ hδ).eventually_lt_const (show 0 < η / 6 by positivity)
    have h₃ := (hDTail δ hδ).eventually_lt_const (show 0 < η / 6 by positivity)
    have h₄ := (hRTail δ hδ).eventually_lt_const (show 0 < η / 6 by positivity)
    have h₅ := (hLDefTail δ hδ).eventually_lt_const (show 0 < η / 6 by positivity)
    filter_upwards [hsub, h₁, h₂, h₃, h₄, h₅, hLBound] with n hn hb₁ hb₂ hb₃ hb₄ hb₅ hb₆
    have hmeas := measureReal_mono (μ := μ) hn
    have hu₁ := measureReal_union_le (μ := μ) (E₁ n) (E₂ n ∪ (E₃ n ∪ (E₄ n ∪ (E₅ n ∪ E₆ n))))
    have hu₂ := measureReal_union_le (μ := μ) (E₂ n) (E₃ n ∪ (E₄ n ∪ (E₅ n ∪ E₆ n)))
    have hu₃ := measureReal_union_le (μ := μ) (E₃ n) (E₄ n ∪ (E₅ n ∪ E₆ n))
    have hu₄ := measureReal_union_le (μ := μ) (E₄ n) (E₅ n ∪ E₆ n)
    have hu₅ := measureReal_union_le (μ := μ) (E₅ n) (E₆ n)
    have hb₆' : μ.real (E₆ n) < η / 6 := (hb₆ W hWpos).trans_lt hWtail
    change μ.real (E₁ n) < η / 6 at hb₁
    change μ.real (E₂ n) < η / 6 at hb₂
    change μ.real (E₃ n) < η / 6 at hb₃
    change μ.real (E₄ n) < η / 6 at hb₄
    change μ.real (E₅ n) < η / 6 at hb₅
    linarith only [hmeas, hu₁, hu₂, hu₃, hu₄, hu₅, hb₁, hb₂, hb₃, hb₄, hb₅, hb₆']
  simpa only [ENNReal.ofReal_zero, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)] using
    ENNReal.tendsto_ofReal hReal
  /- @proof-region region.target-node.session.ca985fe27d3a62fe end -/

end Statlib.Imported
