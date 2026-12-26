import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_2362287601_e45af45b_7a104dfd

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem local_minimax_weak_duality_8b25a7ee : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (wstar : Vec d → Vec d)
    (hwstar_meas : Measurable wstar)
    (hwstar_argmax : ∀ z : Vec d, wstar z ∈ Omega ∧
      ∀ w ∈ Omega, eucDot w z ≤ eucDot (wstar z) z)
    (mu : Vec d)
    (n : ℕ) (hn : 0 < n)
    (M : ℝ) (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma),
    sSup { y : ℝ | ∃ tau : Measure (Vec d), Prior M tau ∧
      y = ∫ p : Vec d × Vec d,
        ((supportFunction Omega (localMean n mu p.1) - supportFunction Omega mu -
            eucDot (wstar mu) (localMean n mu p.1 - mu)) -
          (supportFunction Omega (localMean n mu
              ((condExp (posteriorSigma d) (jointMeasure Sigma tau)
                (fun p : Vec d × Vec d => p.1)) p)) -
            supportFunction Omega mu -
            eucDot (wstar mu)
              (localMean n mu
                ((condExp (posteriorSigma d) (jointMeasure Sigma tau)
                  (fun p : Vec d × Vec d => p.1)) p) - mu)))
        ∂(jointMeasure Sigma tau) }
      ≤ R n M Sigma mu Omega := by
  /- @proof-region region.target-node.session.8ceec38d336f88fb begin -/
  intro d Omega hOmega_compact hOmega_convex hOmega_zero wstar hwstar_meas
    hwstar_argmax mu n hn M hM Sigma hSigma_symm
  have hne : { y : ℝ | ∃ tau : Measure (Vec d), Prior M tau ∧
      y = ∫ p : Vec d × Vec d,
        ((supportFunction Omega (localMean n mu p.1) - supportFunction Omega mu -
            eucDot (wstar mu) (localMean n mu p.1 - mu)) -
          (supportFunction Omega (localMean n mu
              ((condExp (posteriorSigma d) (jointMeasure Sigma tau)
                (fun p : Vec d × Vec d => p.1)) p)) -
            supportFunction Omega mu -
            eucDot (wstar mu)
              (localMean n mu
                ((condExp (posteriorSigma d) (jointMeasure Sigma tau)
                  (fun p : Vec d × Vec d => p.1)) p) - mu)))
        ∂(jointMeasure Sigma tau) }.Nonempty := by
    have h0ball : (0 : Vec d) ∈ localBall M := by
      simp [localBall, eucNorm, eucDot, hM.le]
    refine ⟨_, Measure.dirac (0 : Vec d), ?_, rfl⟩
    exact ⟨inferInstance, Measure.dirac_apply_of_mem h0ball⟩
  refine csSup_le hne ?_
  intro y hy
  rcases hy with ⟨tau, htau, rfl⟩
  have hdep := prior_bayes_identity_local_minimax_e45af45b d Omega
    hOmega_compact hOmega_convex hOmega_zero wstar hwstar_meas hwstar_argmax
    mu n hn M hM Sigma hSigma_symm tau htau
  let B : ℝ :=
    sInf { r : ℝ | ∃ π : Policy d n Omega,
      r = ∫ t : Vec d,
        (∫ x : Fin n → Vec d,
          (supportFunction Omega (localMean n mu t) -
            eucDot (π.1 x).1 (localMean n mu t))
          ∂(sampleMeasure n (localMean n mu t) Sigma))
        ∂tau }
  have hBI : B = ∫ p : Vec d × Vec d,
        ((supportFunction Omega (localMean n mu p.1) - supportFunction Omega mu -
            eucDot (wstar mu) (localMean n mu p.1 - mu)) -
          (supportFunction Omega (localMean n mu
              ((condExp (posteriorSigma d) (jointMeasure Sigma tau)
                (fun p : Vec d × Vec d => p.1)) p)) -
            supportFunction Omega mu -
            eucDot (wstar mu)
              (localMean n mu
                ((condExp (posteriorSigma d) (jointMeasure Sigma tau)
                  (fun p : Vec d × Vec d => p.1)) p) - mu)))
        ∂(jointMeasure Sigma tau) := hdep.1
  have hBR : B ≤ R n M Sigma mu Omega := by
    have hG_trans (m : Vec d) :
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma =
        Measure.map (fun z : Vec d => m + z)
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) Sigma) := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      split_ifs with h
      · rw [Measure.map_map]
        · congr 1
          funext y
          simp [Function.comp_def]
        · measurability
        · measurability
      · simp [Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure]
    have hG_sigma (m : Vec d) :
        SigmaFinite (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          m Sigma) := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      split_ifs <;> infer_instance
    have hG_finite (m : Vec d) :
        IsFiniteMeasure (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          m Sigma) := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      split_ifs <;> infer_instance
    have hsample_trans (m : Vec d) :
        sampleMeasure n m Sigma =
          Measure.map (fun x : Fin n → Vec d => fun i => m + x i)
            (sampleMeasure n (0 : Vec d) Sigma) := by
      haveI hmapSig : SigmaFinite
          (Measure.map (fun z : Vec d => m + z)
            (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) Sigma)) := by
        rw [← hG_trans m]
        exact hG_sigma m
      haveI hmapSigAll : ∀ _ : Fin n, SigmaFinite
          (Measure.map (fun z : Vec d => m + z)
            (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) Sigma)) := fun _ => hmapSig
      calc
        sampleMeasure n m Sigma =
            Measure.pi (fun _ : Fin n =>
              Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                m Sigma) := rfl
        _ = Measure.pi (fun _ : Fin n =>
              Measure.map (fun z : Vec d => m + z)
                (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                  (0 : Vec d) Sigma)) := by
          simp only [hG_trans m]
        _ = Measure.map (fun x : Fin n → Vec d => fun i => m + x i)
              (Measure.pi (fun _ : Fin n =>
                Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                  (0 : Vec d) Sigma)) := by
          exact (Measure.pi_map_pi
            (μ := fun _ : Fin n =>
              Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                (0 : Vec d) Sigma)
            (f := fun _ (z : Vec d) => m + z)
            (by
              intro _
              exact (continuous_const.add continuous_id).measurable.aemeasurable)).symm
        _ = Measure.map (fun x : Fin n → Vec d => fun i => m + x i)
              (sampleMeasure n (0 : Vec d) Sigma) := rfl
    have hcontL1 : Continuous (fun w : Vec d => ∑ i : Fin d, |w i|) := by
      fun_prop
    obtain ⟨wmax, hwmax_mem, hwmax⟩ :=
      hOmega_compact.exists_isMaxOn ⟨(0 : Vec d), hOmega_zero⟩ hcontL1.continuousOn
    let C : ℝ := ∑ i : Fin d, |wmax i|
    have hC_nonneg : 0 ≤ C := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have hw_sum_le (w : Vec d) (hw : w ∈ Omega) : ∑ i, |w i| ≤ C := hwmax hw
    have hdot_abs_le (w : Vec d) (hw : w ∈ Omega) (z : Vec d) :
        |eucDot w z| ≤ C * ∑ i, |z i| := by
      calc
        |eucDot w z| = |∑ i, w i * z i| := rfl
        _ ≤ ∑ i, |w i * z i| := by
          simpa using Finset.abs_sum_le_sum_abs
            (s := Finset.univ) (f := fun i : Fin d => w i * z i)
        _ = ∑ i, |w i| * |z i| := by simp
        _ ≤ ∑ i, C * |z i| := by
          apply Finset.sum_le_sum
          intro i _
          have hwi : |w i| ≤ C := by
            calc
              |w i| ≤ ∑ j, |w j| :=
                Finset.single_le_sum (fun j _ => abs_nonneg (w j))
                  (Finset.mem_univ i)
              _ ≤ C := hw_sum_le w hw
          exact mul_le_mul_of_nonneg_right hwi (abs_nonneg (z i))
        _ = C * ∑ i, |z i| := by rw [Finset.mul_sum]
    haveI : Nonempty Omega := ⟨⟨(0 : Vec d), hOmega_zero⟩⟩
    have hSuppBound (z : Vec d) : 0 ≤ supportFunction Omega z ∧
        supportFunction Omega z ≤ C * ∑ i, |z i| := by
      constructor
      · have hBdd : BddAbove (Set.range fun w : Omega => eucDot (w : Vec d) z) := by
          refine ⟨C * ∑ i, |z i|, ?_⟩
          rintro _ ⟨w, rfl⟩
          exact le_trans (le_abs_self _) (hdot_abs_le w w.2 z)
        have hle := le_ciSup hBdd (⟨(0 : Vec d), hOmega_zero⟩ : Omega)
        simpa [eucDot] using hle
      · apply ciSup_le
        intro w
        exact le_trans (le_abs_self _) (hdot_abs_le w w.2 z)
    have hle_support (w : Omega) (z : Vec d) :
        eucDot (w : Vec d) z ≤ supportFunction Omega z := by
      refine le_ciSup (f := fun v : Omega => eucDot (v : Vec d) z) ?_ w
      refine ⟨C * ∑ i, |z i|, ?_⟩
      rintro _ ⟨v, rfl⟩
      exact le_trans (le_abs_self _) (hdot_abs_le v v.2 z)
    have hsupp_diff_le (z z0 : Vec d) :
        supportFunction Omega z ≤
          supportFunction Omega z0 + C * ∑ i, |z i - z0 i| := by
      apply ciSup_le
      intro w
      have hlin : eucDot (w : Vec d) z =
          eucDot (w : Vec d) z0 + eucDot (w : Vec d) (z - z0) := by
        simp only [eucDot]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.sub_apply]
        ring
      calc
        eucDot (w : Vec d) z =
            eucDot (w : Vec d) z0 + eucDot (w : Vec d) (z - z0) := hlin
        _ ≤ supportFunction Omega z0 + |eucDot (w : Vec d) (z - z0)| := by
          exact add_le_add (hle_support w z0) (le_abs_self _)
        _ ≤ supportFunction Omega z0 + C * ∑ i, |(z - z0) i| := by
          linarith [hdot_abs_le (w : Vec d) w.2 (z - z0)]
        _ = supportFunction Omega z0 + C * ∑ i, |z i - z0 i| := rfl
    have hsumdist_le (z z0 : Vec d) :
        ∑ i : Fin d, |z i - z0 i| ≤ (d : ℝ) * dist z z0 := by
      calc
        ∑ i : Fin d, |z i - z0 i| = ∑ i : Fin d, dist (z i) (z0 i) := by
          simp [Real.dist_eq]
        _ ≤ ∑ _i : Fin d, dist z z0 :=
          Finset.sum_le_sum (fun i _ => dist_le_pi_dist z z0 i)
        _ = (d : ℝ) * dist z z0 := by
          simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
    have hsupp_dist_le (z z0 : Vec d) :
        dist (supportFunction Omega z) (supportFunction Omega z0) ≤
          C * ((d : ℝ) * dist z z0) := by
      have hsum_sym : ∑ i : Fin d, |z0 i - z i| = ∑ i, |z i - z0 i| := by
        apply Finset.sum_congr rfl
        intro i _
        exact abs_sub_comm _ _
      have hleft : supportFunction Omega z0 ≤
          supportFunction Omega z + C * ∑ i, |z i - z0 i| := by
        simpa only [hsum_sym] using hsupp_diff_le z0 z
      calc
        dist (supportFunction Omega z) (supportFunction Omega z0) =
            |supportFunction Omega z - supportFunction Omega z0| := by
          rw [Real.dist_eq]
        _ ≤ C * ∑ i, |z i - z0 i| := by
          rw [abs_le]
          constructor <;> linarith [hsupp_diff_le z z0, hleft]
        _ ≤ C * ((d : ℝ) * dist z z0) :=
          mul_le_mul_of_nonneg_left (hsumdist_le z z0) hC_nonneg
    have hsupp_cont : Continuous (supportFunction Omega) := by
      rw [continuous_iff_continuousAt]
      intro z0
      rw [Metric.continuousAt_iff]
      intro ε hε
      let L : ℝ := C * (d : ℝ) + 1
      have hLpos : 0 < L := by
        dsimp [L]
        nlinarith [hC_nonneg, Nat.cast_nonneg (α := ℝ) d]
      refine ⟨ε / L, div_pos hε hLpos, ?_⟩
      intro z hz
      have hdist_nonneg : 0 ≤ dist z z0 := dist_nonneg
      have hle1 : dist (supportFunction Omega z) (supportFunction Omega z0) ≤
          C * ((d : ℝ) * dist z z0) := hsupp_dist_le z z0
      have hle2 : C * ((d : ℝ) * dist z z0) ≤ L * dist z z0 := by
        have hL' : C * (d : ℝ) ≤ L := by dsimp [L]; linarith
        calc
          C * ((d : ℝ) * dist z z0) = (C * (d : ℝ)) * dist z z0 := by ring
          _ ≤ L * dist z z0 := mul_le_mul_of_nonneg_right hL' hdist_nonneg
      have hlt : L * dist z z0 < ε := by
        have hmul := mul_lt_mul_of_pos_left hz hLpos
        calc
          L * dist z z0 < L * (ε / L) := hmul
          _ = ε := by field_simp [ne_of_gt hLpos]
      exact lt_of_le_of_lt (le_trans hle1 hle2) hlt
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hc_nonneg : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := inv_nonneg.mpr hsqrt_pos.le
    have hsqrt_ge_one : 1 ≤ Real.sqrt (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      simpa using Real.sqrt_le_sqrt hn1
    have hc_le_one : (Real.sqrt (n : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hsqrt_ge_one
    have hcoord_le (t : Vec d) (ht : t ∈ localBall M) (i : Fin d) :
        |t i| ≤ M := by
      have hterm : (t i) ^ 2 ≤ ∑ j : Fin d, (t j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (t j)) (Finset.mem_univ i)
      have hsqrt_le := Real.sqrt_le_sqrt hterm
      have ht' : Real.sqrt (∑ j : Fin d, (t j) ^ 2) ≤ M := by
        simpa [localBall, eucNorm, eucDot, pow_two] using ht
      calc
        |t i| = Real.sqrt ((t i) ^ 2) := (Real.sqrt_sq_eq_abs (t i)).symm
        _ ≤ Real.sqrt (∑ j : Fin d, (t j) ^ 2) := hsqrt_le
        _ ≤ M := ht'
    let Sμ : ℝ := ∑ i : Fin d, |mu i|
    let K : ℝ := Sμ + (d : ℝ) * M
    have hSμ_nonneg : 0 ≤ Sμ := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have hK_nonneg : 0 ≤ K := by
      dsimp [K]
      nlinarith [hSμ_nonneg, hM.le, Nat.cast_nonneg (α := ℝ) d]
    have htheta_le (t : Vec d) (ht : t ∈ localBall M) :
        ∑ i : Fin d, |localMean n mu t i| ≤ K := by
      have hrow (i : Fin d) :
          |localMean n mu t i| ≤ |mu i| + |t i| := by
        have hval : localMean n mu t i =
            mu i + (Real.sqrt (n : ℝ))⁻¹ * t i := by
          simp [localMean, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hval]
        calc
          |mu i + (Real.sqrt (n : ℝ))⁻¹ * t i| ≤
              |mu i| + |(Real.sqrt (n : ℝ))⁻¹ * t i| := abs_add_le _ _
          _ = |mu i| + (Real.sqrt (n : ℝ))⁻¹ * |t i| := by
            rw [abs_mul, abs_of_nonneg hc_nonneg]
          _ ≤ |mu i| + 1 * |t i| := by
            gcongr
          _ = |mu i| + |t i| := by ring
      have hsum_t : ∑ i : Fin d, |t i| ≤ (d : ℝ) * M := by
        calc
          ∑ i : Fin d, |t i| ≤ ∑ _i : Fin d, M :=
            Finset.sum_le_sum (fun i _ => hcoord_le t ht i)
          _ = (d : ℝ) * M := by
            simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
      calc
        ∑ i : Fin d, |localMean n mu t i| ≤
            ∑ i : Fin d, (|mu i| + |t i|) :=
          Finset.sum_le_sum (fun i _ => hrow i)
        _ = Sμ + ∑ i : Fin d, |t i| := by
          rw [Finset.sum_add_distrib]
        _ ≤ Sμ + (d : ℝ) * M := by linarith
        _ = K := rfl
    let U : ℝ := 2 * C * K
    have hU_nonneg : 0 ≤ U := by
      dsimp [U]
      nlinarith [hC_nonneg, hK_nonneg]
    have hloss_nonneg (π : Policy d n Omega) (t : Vec d)
        (ht : t ∈ localBall M) (x : Fin n → Vec d) :
        0 ≤ supportFunction Omega (localMean n mu t) -
            eucDot (π.1 x).1 (localMean n mu t) := by
      exact sub_nonneg.mpr (hle_support (π.1 x) (localMean n mu t))
    have hloss_le_U (π : Policy d n Omega) (t : Vec d)
        (ht : t ∈ localBall M) (x : Fin n → Vec d) :
        supportFunction Omega (localMean n mu t) -
            eucDot (π.1 x).1 (localMean n mu t) ≤ U := by
      let Sθ : ℝ := ∑ i : Fin d, |localMean n mu t i|
      have hSθ : Sθ ≤ K := htheta_le t ht
      have hSupp_up : supportFunction Omega (localMean n mu t) ≤ C * Sθ :=
        (hSuppBound (localMean n mu t)).2
      have hdot_lower : -eucDot (π.1 x).1 (localMean n mu t) ≤ C * Sθ := by
        have h1 := hdot_abs_le (π.1 x).1 (π.1 x).2 (localMean n mu t)
        have h2 := neg_le_abs (eucDot (π.1 x).1 (localMean n mu t))
        linarith
      have hCS_le : C * Sθ ≤ C * K :=
        mul_le_mul_of_nonneg_left hSθ hC_nonneg
      calc
        supportFunction Omega (localMean n mu t) -
              eucDot (π.1 x).1 (localMean n mu t)
            = supportFunction Omega (localMean n mu t) +
                (-eucDot (π.1 x).1 (localMean n mu t)) := by ring
        _ ≤ C * Sθ + C * Sθ := add_le_add hSupp_up hdot_lower
        _ = 2 * (C * Sθ) := by ring
        _ ≤ 2 * (C * K) := by nlinarith
        _ = U := by dsimp [U]; ring
    have hshift_meas (m : Vec d) :
        Measurable (fun x : Fin n → Vec d => fun i => m + x i) := by
      exact (by fun_prop : Continuous
        (fun x : Fin n → Vec d => fun i => m + x i)).measurable
    let massν : ℝ := (sampleMeasure n (0 : Vec d) Sigma).real Set.univ
    have hmassν_nonneg : 0 ≤ massν := by
      dsimp [massν]
      exact ENNReal.toReal_nonneg
    have hsample_mass (m : Vec d) :
        (sampleMeasure n m Sigma).real Set.univ = massν := by
      dsimp [massν]
      rw [hsample_trans m]
      simp only [Measure.real, Measure.map_apply (hshift_meas m) MeasurableSet.univ,
        Set.preimage_univ]
    have hloss_meas (π : Policy d n Omega) (t : Vec d) :
        AEStronglyMeasurable (fun x : Fin n → Vec d =>
          supportFunction Omega (localMean n mu t) -
            eucDot (π.1 x).1 (localMean n mu t))
          (sampleMeasure n (localMean n mu t) Sigma) := by
      apply Measurable.aestronglyMeasurable
      have hval_meas : Measurable
          (fun x : Fin n → Vec d => (π.1 x).1) :=
        continuous_subtype_val.measurable.comp π.2
      have hdot_cont : Continuous
          (fun v : Vec d => eucDot v (localMean n mu t)) := by
        unfold eucDot
        fun_prop
      exact measurable_const.sub (hdot_cont.measurable.comp hval_meas)
    have hq_bounds (π : Policy d n Omega) (t : Vec d)
        (ht : t ∈ localBall M) :
        0 ≤ (∫ x : Fin n → Vec d,
          (supportFunction Omega (localMean n mu t) -
            eucDot (π.1 x).1 (localMean n mu t))
          ∂(sampleMeasure n (localMean n mu t) Sigma)) ∧
        (∫ x : Fin n → Vec d,
          (supportFunction Omega (localMean n mu t) -
            eucDot (π.1 x).1 (localMean n mu t))
          ∂(sampleMeasure n (localMean n mu t) Sigma)) ≤ U * massν := by
      let m : Vec d := localMean n mu t
      haveI : IsFiniteMeasure
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma) :=
        hG_finite m
      haveI : ∀ _ : Fin n, IsFiniteMeasure
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma) :=
        fun _ => hG_finite m
      haveI : IsFiniteMeasure (sampleMeasure n m Sigma) := by
        unfold sampleMeasure
        infer_instance
      have hmeas := hloss_meas π t
      have hint : Integrable (fun x : Fin n → Vec d =>
          supportFunction Omega (localMean n mu t) -
            eucDot (π.1 x).1 (localMean n mu t))
          (sampleMeasure n (localMean n mu t) Sigma) := by
        apply Integrable.of_bound hmeas U
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (hloss_nonneg π t ht x)]
        exact hloss_le_U π t ht x
      constructor
      · exact integral_nonneg (fun x => hloss_nonneg π t ht x)
      · calc
          (∫ x : Fin n → Vec d,
            (supportFunction Omega (localMean n mu t) -
              eucDot (π.1 x).1 (localMean n mu t))
            ∂(sampleMeasure n (localMean n mu t) Sigma))
              ≤ ∫ _x : Fin n → Vec d, U
                  ∂(sampleMeasure n (localMean n mu t) Sigma) :=
            integral_mono hint (integrable_const U)
              (fun x => hloss_le_U π t ht x)
          _ = U * (sampleMeasure n (localMean n mu t) Sigma).real Set.univ := by
            rw [integral_const]
            simp [mul_comm]
          _ = U * massν := by rw [hsample_mass]
    have hlocalMean_cont : Continuous (fun t : Vec d => localMean n mu t) := by
      unfold localMean
      fun_prop
    have hsupp_local_meas : Measurable (fun t : Vec d =>
        supportFunction Omega (localMean n mu t)) :=
      hsupp_cont.measurable.comp hlocalMean_cont.measurable
    have hshift_joint_cont : Continuous (fun p : Vec d × (Fin n → Vec d) =>
        fun i => localMean n mu p.1 + p.2 i) := by
      unfold localMean
      fun_prop
    have hshift_joint_meas : Measurable (fun p : Vec d × (Fin n → Vec d) =>
        fun i => localMean n mu p.1 + p.2 i) :=
      hshift_joint_cont.measurable
    have heucDot_cont : Continuous (fun p : Vec d × Vec d => eucDot p.1 p.2) := by
      unfold eucDot
      fun_prop
    have hdot_joint_meas (π : Policy d n Omega) :
        Measurable (fun p : Vec d × (Fin n → Vec d) =>
          eucDot (π.1 (fun i => localMean n mu p.1 + p.2 i)).1
            (localMean n mu p.1)) := by
      have hval : Measurable (fun p : Vec d × (Fin n → Vec d) =>
          (π.1 (fun i => localMean n mu p.1 + p.2 i)).1) :=
        continuous_subtype_val.measurable.comp (π.2.comp hshift_joint_meas)
      have htheta : Measurable (fun p : Vec d × (Fin n → Vec d) =>
          localMean n mu p.1) :=
        hlocalMean_cont.measurable.comp measurable_fst
      have hpair : Measurable (fun p : Vec d × (Fin n → Vec d) =>
          ((π.1 (fun i => localMean n mu p.1 + p.2 i)).1,
            localMean n mu p.1)) := by
        apply Measurable.prod
        · exact hval
        · exact htheta
      exact heucDot_cont.measurable.comp hpair
    have hqν_strong (π : Policy d n Omega) :
        StronglyMeasurable (fun t : Vec d =>
          ∫ x : Fin n → Vec d,
            (supportFunction Omega (localMean n mu t) -
              eucDot (π.1 (fun i => localMean n mu t + x i)).1
                (localMean n mu t))
            ∂(sampleMeasure n (0 : Vec d) Sigma)) := by
      have huncurry_meas : Measurable (Function.uncurry
          (fun (t : Vec d) (x : Fin n → Vec d) =>
            supportFunction Omega (localMean n mu t) -
              eucDot (π.1 (fun i => localMean n mu t + x i)).1
                (localMean n mu t))) :=
        (hsupp_local_meas.comp measurable_fst).sub (hdot_joint_meas π)
      haveI : SigmaFinite (sampleMeasure n (0 : Vec d) Sigma) := by
        unfold sampleMeasure
        haveI : ∀ _ : Fin n,
            SigmaFinite (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              (0 : Vec d) Sigma) := fun _ => hG_sigma 0
        infer_instance
      exact huncurry_meas.stronglyMeasurable.integral_prod_right
    have hq_strong (π : Policy d n Omega) :
        StronglyMeasurable (fun t : Vec d =>
          ∫ x : Fin n → Vec d,
            (supportFunction Omega (localMean n mu t) -
              eucDot (π.1 x).1 (localMean n mu t))
            ∂(sampleMeasure n (localMean n mu t) Sigma)) := by
      have hfun : (fun t : Vec d =>
          ∫ x : Fin n → Vec d,
            (supportFunction Omega (localMean n mu t) -
              eucDot (π.1 x).1 (localMean n mu t))
            ∂(sampleMeasure n (localMean n mu t) Sigma)) =
          (fun t : Vec d =>
            ∫ x : Fin n → Vec d,
              (supportFunction Omega (localMean n mu t) -
                eucDot (π.1 (fun i => localMean n mu t + x i)).1
                  (localMean n mu t))
              ∂(sampleMeasure n (0 : Vec d) Sigma)) := by
        funext t
        rw [hsample_trans (localMean n mu t)]
        have hf_meas : Measurable (fun y : Fin n → Vec d =>
            supportFunction Omega (localMean n mu t) -
              eucDot (π.1 y).1 (localMean n mu t)) := by
          have hval_meas : Measurable (fun y : Fin n → Vec d => (π.1 y).1) :=
            continuous_subtype_val.measurable.comp π.2
          have hdot_cont : Continuous (fun v : Vec d =>
              eucDot v (localMean n mu t)) := by
            unfold eucDot
            fun_prop
          exact measurable_const.sub (hdot_cont.measurable.comp hval_meas)
        exact MeasureTheory.integral_map
          (hshift_meas (localMean n mu t)).aemeasurable
          hf_meas.aestronglyMeasurable
      rw [hfun]
      exact hqν_strong π
    have hzero_ball : (0 : Vec d) ∈ localBall M := by
      simp [localBall, eucNorm, eucDot, hM.le]
    have heucNorm_cont : Continuous (fun t : Vec d => eucNorm t) := by
      unfold eucNorm eucDot
      fun_prop
    have hball_meas : MeasurableSet (localBall (d := d) M) := by
      exact measurableSet_le heucNorm_cont.measurable measurable_const
    haveI htau_prob : IsProbabilityMeasure tau := htau.1
    have hae_ball : ∀ᵐ t ∂tau, t ∈ localBall M := by
      rw [ae_iff]
      have hcompl := MeasureTheory.measure_compl (μ := tau) hball_meas
        (measure_ne_top tau _)
      change tau (localBall (d := d) M)ᶜ = 0
      rw [hcompl, htau.2]
      simp
    have hinner_nonneg (σ : Policy d n Omega) (t : Vec d) :
        0 ≤ ∫ x : Fin n → Vec d,
            (supportFunction Omega (localMean n mu t) -
              eucDot (σ.1 x).1 (localMean n mu t))
            ∂(sampleMeasure n (localMean n mu t) Sigma) := by
      apply integral_nonneg
      intro x
      exact sub_nonneg.mpr (hle_support (σ.1 x) (localMean n mu t))
    have hpolicy_lower (π : Policy d n Omega) :
        B ≤ policyRisk n M Sigma mu Omega π := by
      let qπ : Vec d → ℝ := fun t =>
        ∫ x : Fin n → Vec d,
          (supportFunction Omega (localMean n mu t) -
            eucDot (π.1 x).1 (localMean n mu t))
          ∂(sampleMeasure n (localMean n mu t) Sigma)
      have hB_le_integral : B ≤ ∫ t : Vec d, qπ t ∂tau := by
        dsimp [B]
        refine csInf_le ?_ ?_
        · refine ⟨0, ?_⟩
          rintro r ⟨σ, rfl⟩
          exact integral_nonneg (fun t => hinner_nonneg σ t)
        · exact ⟨π, rfl⟩
      have hq_aestrong : AEStronglyMeasurable qπ tau :=
        (hq_strong π).aestronglyMeasurable
      have hq_int : Integrable qπ tau := by
        apply Integrable.of_bound hq_aestrong (U * massν)
        filter_upwards [hae_ball] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · exact (hq_bounds π t ht).2
        · exact (hq_bounds π t ht).1
      have hrisk_bdd : BddAbove
          {r : ℝ | ∃ t : Vec d, t ∈ localBall M ∧
            r = ∫ x : Fin n → Vec d,
              (supportFunction Omega (localMean n mu t) -
                eucDot (π.1 x).1 (localMean n mu t))
              ∂(sampleMeasure n (localMean n mu t) Sigma)} := by
        refine ⟨U * massν, ?_⟩
        rintro r ⟨t, ht, rfl⟩
        exact (hq_bounds π t ht).2
      have hq_le_risk_ae : ∀ᵐ t ∂tau,
          qπ t ≤ policyRisk n M Sigma mu Omega π := by
        filter_upwards [hae_ball] with t ht
        dsimp [policyRisk]
        exact le_csSup hrisk_bdd ⟨t, ht, rfl⟩
      have hIntegral_le_risk :
          (∫ t : Vec d, qπ t ∂tau) ≤
            policyRisk n M Sigma mu Omega π := by
        calc
          (∫ t : Vec d, qπ t ∂tau) ≤
              ∫ _t : Vec d, policyRisk n M Sigma mu Omega π ∂tau :=
            integral_mono_ae hq_int
              (integrable_const (policyRisk n M Sigma mu Omega π))
              hq_le_risk_ae
          _ = policyRisk n M Sigma mu Omega π := by
            rw [integral_const]
            simp
      exact le_trans hB_le_integral hIntegral_le_risk
    have hR_ne : {r : ℝ | ∃ π : Policy d n Omega,
        r = policyRisk n M Sigma mu Omega π}.Nonempty := by
      refine ⟨policyRisk n M Sigma mu Omega
        ⟨fun _ : Fin n → Vec d => (⟨(0 : Vec d), hOmega_zero⟩ : Omega),
          measurable_const⟩, ?_⟩
      exact ⟨_, rfl⟩
    dsimp [R]
    refine le_csInf hR_ne ?_
    rintro r ⟨π, rfl⟩
    exact hpolicy_lower π
  rw [← hBI]
  exact hBR
  /- @proof-region region.target-node.session.8ceec38d336f88fb end -/

end Statlib.Imported

