import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1667408697_6dfe05ad_675e0536
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3184835802_d680e0e9_3f58cdb0
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_4102786802_edbdfa3c_440507a8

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
theorem singular_psd_fiber_prior_extension_a78b0648 : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (mu : Vec d)
    (n : ℕ) (hn : 1 ≤ n)
    (M : ℝ) (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_psd : Sigma.PosSemidef),
    sSup { r : ℝ | ∃ t : Vec d, t ∈ localBall M ∧
      r = sInf { v : ℝ | ∃ pi : Policy d n Omega,
        v = sSup { y : ℝ | ∃ s : Vec d, s ∈ localBall M ∧
          (∀ w : Vec d, Sigma.mulVec w = 0 →
            eucDot w (localMean n mu t) = eucDot w (localMean n mu s)) ∧
          y = ∫ x : Fin n → Vec d,
            (supportFunction Omega (localMean n mu s) -
              eucDot (pi.1 x).1 (localMean n mu s))
            ∂(sampleMeasure n (localMean n mu s) Sigma) } } }
    ≤ sSup { r : ℝ | ∃ tau : Measure (Vec d), Prior M tau ∧
      r = sInf { v : ℝ | ∃ pi : Policy d n Omega,
        v = ∫ t : Vec d,
          (∫ x : Fin n → Vec d,
            (supportFunction Omega (localMean n mu t) -
              eucDot (pi.1 x).1 (localMean n mu t))
            ∂(sampleMeasure n (localMean n mu t) Sigma)) ∂tau } } := by
  /- @proof-region region.target-node.session.8b6e0db82b9aefbf begin -/
  intro d Omega hOmega_compact hOmega_convex hOmega_zero mu n hn M hM Sigma hSigma_symm hSigma_psd
  let theta : Vec d → Vec d := fun s => localMean n mu s
  let qval : Policy d n Omega → Vec d → ℝ := fun pi s =>
    ∫ x : Fin n → Vec d,
      (supportFunction Omega (theta s) - eucDot (pi.1 x).1 (theta s))
      ∂(sampleMeasure n (theta s) Sigma)
  let Vval : Vec d → ℝ := fun t =>
    sInf { v : ℝ | ∃ pi : Policy d n Omega,
      v = sSup { y : ℝ | ∃ s : Vec d, s ∈ localBall M ∧
        (∀ w : Vec d, Sigma.mulVec w = 0 →
          eucDot w (theta t) = eucDot w (theta s)) ∧
        y = qval pi s } }
  let Bval : Measure (Vec d) → ℝ := fun tau =>
    sInf { v : ℝ | ∃ pi : Policy d n Omega,
      v = ∫ t : Vec d, qval pi t ∂tau }
  change sSup { r : ℝ | ∃ t : Vec d, t ∈ localBall M ∧ r = Vval t }
    ≤ sSup { r : ℝ | ∃ tau : Measure (Vec d), Prior M tau ∧ r = Bval tau }
  have hOmega_nonempty : Omega.Nonempty := ⟨0, hOmega_zero⟩
  haveI hOmega_nonempty_sub : Nonempty Omega := ⟨⟨0, hOmega_zero⟩⟩
  have h0_mem : (0 : Vec d) ∈ localBall M := by
    have h0euc : eucNorm (0 : Vec d) = 0 := by simp [eucNorm, eucDot]
    show eucNorm (0 : Vec d) ≤ M
    rw [h0euc]
    exact hM.le
  have hhalf_psd : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef := by
    have heq : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) = Sigma := by
      rw [hSigma_symm]
      ext i j
      simp [Matrix.add_apply, Matrix.smul_apply]
      ring
    rw [heq]
    exact hSigma_psd
  have hprob : ∀ m : Vec d, IsProbabilityMeasure (sampleMeasure n m Sigma) := by
    intro m
    have hmeas_mul : Measurable (fun y : Vec d => hhalf_psd.sqrt *ᵥ y) := by
      refine measurable_pi_iff.mpr ?_
      intro i
      simp only [Matrix.mulVec]
      exact Finset.measurable_sum _ (fun j _ => measurable_const.mul (measurable_pi_apply j))
    have hmeas_aff : Measurable (fun y : Vec d => m + hhalf_psd.sqrt *ᵥ y) :=
      measurable_const.add hmeas_mul
    have hfactor : IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma) := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [dif_pos hhalf_psd]
      exact Measure.isProbabilityMeasure_map hmeas_aff.aemeasurable
    haveI : ∀ _x : Fin n, IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma) :=
      fun _ => hfactor
    unfold sampleMeasure
    infer_instance
  have hcoord_le_eucNorm : ∀ (x : Vec d) (i : Fin d), |x i| ≤ eucNorm x := by
    intro x i
    have hsq : x i ^ 2 ≤ eucDot x x := by
      have hsum : 0 ≤ ∑ j ∈ (Finset.univ : Finset (Fin d)).erase i, x j * x j :=
        Finset.sum_nonneg (fun j _ => mul_self_nonneg (x j))
      have hrew : eucDot x x =
          x i * x i + ∑ j ∈ (Finset.univ : Finset (Fin d)).erase i, x j * x j := by
        unfold eucDot
        rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin d))
          (fun j : Fin d => x j * x j) (Finset.mem_univ i)]
      rw [hrew]
      have hxi : x i ^ 2 = x i * x i := by ring
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs] at hsqrt
    simpa [eucNorm] using hsqrt
  have hc_abs_le_one : |(Real.sqrt (n : ℝ))⁻¹| ≤ 1 := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : 0 < Real.sqrt (n : ℝ) := by
      apply Real.sqrt_pos.mpr
      linarith
    have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    rw [abs_of_pos (inv_pos.mpr hpos)]
    rw [← one_div, div_le_one hpos]
    exact hsqrt_ge
  obtain ⟨R, hR_nonneg, hRbdd⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ w ∈ Omega, ‖w‖ ≤ R := by
    obtain ⟨w0, hw0⟩ := hOmega_nonempty
    obtain ⟨C0, hC0⟩ := Metric.isBounded_iff.mp hOmega_compact.isBounded
    refine ⟨C0 + ‖w0‖, ?_, ?_⟩
    · have h0C : 0 ≤ C0 := by
        have h := hC0 hw0 hw0
        simpa using h
      linarith [norm_nonneg w0]
    · intro w hw
      have hdist : dist w w0 ≤ C0 := hC0 hw hw0
      calc ‖w‖ = dist w 0 := by rw [dist_zero_right]
        _ ≤ dist w w0 + dist w0 0 := dist_triangle w w0 0
        _ = dist w w0 + ‖w0‖ := by rw [dist_zero_right]
        _ ≤ C0 + ‖w0‖ := by linarith
  let S : ℝ := (∑ i : Fin d, |mu i|) + (d : ℝ) * M
  have hS_nonneg : 0 ≤ S := by
    change 0 ≤ (∑ i : Fin d, |mu i|) + (d : ℝ) * M
    have h1 : 0 ≤ ∑ i : Fin d, |mu i| := Finset.sum_nonneg (fun i _ => abs_nonneg (mu i))
    have h2 : (0 : ℝ) ≤ (d : ℝ) * M := mul_nonneg (Nat.cast_nonneg d) hM.le
    linarith
  have hS_bound : ∀ t : Vec d, t ∈ localBall M →
      ∑ i : Fin d, |theta t i| ≤ S := by
    intro t ht
    have ht_coord : ∀ i : Fin d, |t i| ≤ M := by
      intro i
      exact (hcoord_le_eucNorm t i).trans ht
    change ∑ i : Fin d, |theta t i| ≤ (∑ i : Fin d, |mu i|) + (d : ℝ) * M
    calc
      ∑ i : Fin d, |theta t i|
          = ∑ i : Fin d, |mu i + (Real.sqrt (n : ℝ))⁻¹ * t i| := by
              refine Finset.sum_congr rfl ?_
              intro i _
              change |localMean n mu t i| = _
              rw [localMean]
              simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      _ ≤ ∑ i : Fin d, (|mu i| + M) := by
              refine Finset.sum_le_sum ?_
              intro i _
              calc
                |mu i + (Real.sqrt (n : ℝ))⁻¹ * t i|
                    ≤ |mu i| + |(Real.sqrt (n : ℝ))⁻¹ * t i| := abs_add_le _ _
                _ = |mu i| + |(Real.sqrt (n : ℝ))⁻¹| * |t i| := by rw [abs_mul]
                _ ≤ |mu i| + 1 * M := by
                      have h1 : |(Real.sqrt (n : ℝ))⁻¹| * |t i| ≤ 1 * M := by
                        exact mul_le_mul hc_abs_le_one (ht_coord i) (abs_nonneg (t i)) zero_le_one
                      linarith
                _ = |mu i| + M := by ring
      _ = (∑ i : Fin d, |mu i|) + (d : ℝ) * M := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              simp [nsmul_eq_mul]
  have hcont_eucNorm : Continuous (eucNorm : Vec d → ℝ) := by
    unfold eucNorm eucDot
    apply Real.continuous_sqrt.comp
    exact continuous_finset_sum _ (fun i _ => (continuous_apply i).mul (continuous_apply i))
  have hK_meas : MeasurableSet (localBall (d := d) M) := by
    have hclosed : IsClosed (localBall (d := d) M) := by
      have : localBall (d := d) M = eucNorm ⁻¹' Set.Iic M := by
        ext t
        simp [localBall]
      rw [this]
      exact isClosed_Iic.preimage hcont_eucNorm
    exact hclosed.measurableSet
  have hdot_bound_any : ∀ (w : Vec d), w ∈ Omega → ∀ z : Vec d,
      |eucDot w z| ≤ R * ∑ i : Fin d, |z i| := by
    intro w hw z
    calc
      |eucDot w z|
          ≤ ∑ i : Fin d, |w i| * |z i| := by
              unfold eucDot
              calc
                |∑ i : Fin d, w i * z i|
                    ≤ ∑ i : Fin d, |w i * z i| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ i : Fin d, |w i| * |z i| := by
                      refine Finset.sum_congr rfl ?_
                      intro i _
                      rw [abs_mul]
      _ ≤ ∑ i : Fin d, R * |z i| := by
              refine Finset.sum_le_sum ?_
              intro i _
              have hwi : |w i| ≤ R := by
                have h1 : ‖w i‖ ≤ ‖w‖ := norm_le_pi_norm w i
                have h2 : |w i| = ‖w i‖ := (Real.norm_eq_abs (w i)).symm
                rw [h2]
                exact h1.trans (hRbdd w hw)
              exact mul_le_mul_of_nonneg_right hwi (abs_nonneg _)
      _ = R * ∑ i : Fin d, |z i| := by rw [Finset.mul_sum]
  have hBdd_range : ∀ z : Vec d,
      BddAbove (Set.range (fun w : Omega => eucDot (w : Vec d) z)) := by
    intro z
    refine ⟨R * ∑ i : Fin d, |z i|, ?_⟩
    rintro y ⟨w, rfl⟩
    exact (abs_le.mp (hdot_bound_any w.val w.property z)).2
  have hdot_bound : ∀ (w : Vec d), w ∈ Omega → ∀ (t : Vec d), t ∈ localBall M →
      |eucDot w (theta t)| ≤ R * S := by
    intro w hw t ht
    calc
      |eucDot w (theta t)|
          ≤ ∑ i : Fin d, |w i| * |theta t i| := by
              unfold eucDot
              calc
                |∑ i : Fin d, w i * theta t i|
                    ≤ ∑ i : Fin d, |w i * theta t i| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ i : Fin d, |w i| * |theta t i| := by
                      refine Finset.sum_congr rfl ?_
                      intro i _
                      rw [abs_mul]
      _ ≤ ∑ i : Fin d, R * |theta t i| := by
              refine Finset.sum_le_sum ?_
              intro i _
              have hwi : |w i| ≤ R := by
                have h1 : ‖w i‖ ≤ ‖w‖ := norm_le_pi_norm w i
                have h2 : |w i| = ‖w i‖ := (Real.norm_eq_abs (w i)).symm
                rw [h2]
                exact h1.trans (hRbdd w hw)
              exact mul_le_mul_of_nonneg_right hwi (abs_nonneg _)
      _ = R * ∑ i : Fin d, |theta t i| := by rw [Finset.mul_sum]
      _ ≤ R * S := mul_le_mul_of_nonneg_left (hS_bound t ht) hR_nonneg
  have hsup_bound : ∀ t : Vec d, t ∈ localBall M →
      supportFunction Omega (theta t) ≤ R * S := by
    intro t ht
    unfold supportFunction
    exact ciSup_le (fun w : Omega =>
      (abs_le.mp (hdot_bound w.val w.property t ht)).2)
  have hsup_nonneg : ∀ z : Vec d, 0 ≤ supportFunction Omega z := by
    intro z
    unfold supportFunction
    have h := le_ciSup (hBdd_range z) (⟨0, hOmega_zero⟩ : Omega)
    simpa [eucDot] using h
  have hq_nonneg : ∀ (pi : Policy d n Omega) (s : Vec d), 0 ≤ qval pi s := by
    intro pi s
    change 0 ≤ ∫ x : Fin n → Vec d,
      (supportFunction Omega (theta s) - eucDot (pi.1 x).1 (theta s))
      ∂(sampleMeasure n (theta s) Sigma)
    apply integral_nonneg
    intro x
    unfold supportFunction
    have h := le_ciSup (hBdd_range (theta s)) (pi.1 x)
    exact sub_nonneg.mpr h
  let C : ℝ := 2 * (R * S)
  have hC_nonneg : 0 ≤ C := by
    change 0 ≤ 2 * (R * S)
    have hRS : 0 ≤ R * S := mul_nonneg hR_nonneg hS_nonneg
    linarith
  have hq_le_C : ∀ (pi : Policy d n Omega) (s : Vec d), s ∈ localBall M →
      qval pi s ≤ C := by
    intro pi s hs
    let z : Vec d := theta s
    let mu_s : Measure (Fin n → Vec d) := sampleMeasure n z Sigma
    haveI hprob_s : IsProbabilityMeasure mu_s := hprob z
    let f : (Fin n → Vec d) → ℝ := fun x =>
      supportFunction Omega z - eucDot (pi.1 x).1 z
    have hf_meas : Measurable f := by
      have h1 : Measurable (fun x : Fin n → Vec d => (pi.1 x).1) :=
        continuous_subtype_val.measurable.comp pi.2
      have h2 : Continuous (fun w : Vec d => eucDot w z) := by
        unfold eucDot
        exact continuous_finset_sum _ (fun i _ => (continuous_apply i).mul continuous_const)
      exact measurable_const.sub (h2.measurable.comp h1)
    have hf_bounds : ∀ x, 0 ≤ f x ∧ f x ≤ C := by
      intro x
      constructor
      · unfold f z
        have h := le_ciSup (hBdd_range (theta s)) (pi.1 x)
        unfold supportFunction
        exact sub_nonneg.mpr h
      · unfold f z
        have hsup := hsup_bound s hs
        have hdot_abs := hdot_bound (pi.1 x).val (pi.1 x).property s hs
        have hdot_ge : -(R * S) ≤ eucDot (pi.1 x).val (theta s) := (abs_le.mp hdot_abs).1
        change supportFunction Omega (theta s) - eucDot (pi.1 x).val (theta s) ≤ C
        rw [show C = 2 * (R * S) from rfl]
        linarith
    have hf_int : Integrable f mu_s := by
      apply Integrable.of_bound hf_meas.aestronglyMeasurable C
      refine Filter.Eventually.of_forall ?_
      intro x
      have hx := (hf_bounds x).1
      have hxle := (hf_bounds x).2
      have habs : |f x| = f x := abs_of_nonneg hx
      rw [Real.norm_eq_abs, habs]
      exact hxle
    have hconst_int : Integrable (fun _ : Fin n → Vec d => C) mu_s := integrable_const C
    have hmono : ∫ x, f x ∂mu_s ≤ ∫ _ : Fin n → Vec d, C ∂mu_s :=
      integral_mono hf_int hconst_int (fun x => (hf_bounds x).2)
    have hint_const : ∫ _ : Fin n → Vec d, C ∂mu_s = C := by
      rw [integral_const]
      have hreal : mu_s.real Set.univ = 1 := by
        unfold MeasureTheory.Measure.real
        rw [MeasureTheory.IsProbabilityMeasure.measure_univ]
        norm_num
      rw [hreal]
      simp
    change ∫ x, f x ∂mu_s ≤ C
    exact hmono.trans_eq hint_const
  let pi0 : Policy d n Omega := ⟨fun _ => ⟨0, hOmega_zero⟩, measurable_const⟩
  have hq_pi0 : ∀ z : Vec d, qval pi0 z = supportFunction Omega (theta z) := by
    intro z
    change (∫ x : Fin n → Vec d,
      (supportFunction Omega (theta z) - eucDot (pi0.1 x).1 (theta z))
      ∂(sampleMeasure n (theta z) Sigma)) = supportFunction Omega (theta z)
    haveI hprob_z : IsProbabilityMeasure (sampleMeasure n (theta z) Sigma) := hprob (theta z)
    have hfun : (fun x : Fin n → Vec d =>
        (supportFunction Omega (theta z) - eucDot (pi0.1 x).1 (theta z)))
        = fun _ => supportFunction Omega (theta z) := by
      funext x
      have hzero : (pi0.1 x).1 = (0 : Vec d) := rfl
      rw [hzero]
      simp [eucDot]
    rw [hfun, integral_const]
    have hreal : (sampleMeasure n (theta z) Sigma).real Set.univ = 1 := by
      unfold MeasureTheory.Measure.real
      rw [MeasureTheory.IsProbabilityMeasure.measure_univ]
      norm_num
    rw [hreal]
    simp
  let SR : Set ℝ := { r : ℝ | ∃ tau : Measure (Vec d), Prior M tau ∧ r = Bval tau }
  have hSR_bdd : BddAbove SR := by
    refine ⟨R * S, ?_⟩
    intro r hr
    obtain ⟨tau, htau, rfl⟩ := hr
    haveI hprob_tau : IsProbabilityMeasure tau := htau.1
    let f : Vec d → ℝ := fun t => qval pi0 t
    have hf_eq : f = fun t => supportFunction Omega (theta t) := by
      funext t
      exact hq_pi0 t
    have hf_nonneg : ∀ t, 0 ≤ f t := by
      intro t
      rw [hf_eq]
      exact hsup_nonneg _
    have hBddBelow : BddBelow { v : ℝ | ∃ pi : Policy d n Omega,
        v = ∫ t : Vec d, qval pi t ∂tau } := by
      refine ⟨0, ?_⟩
      intro v hv
      obtain ⟨pi, rfl⟩ := hv
      apply integral_nonneg
      intro t
      exact hq_nonneg pi t
    have hB_le : Bval tau ≤ ∫ t : Vec d, qval pi0 t ∂tau := by
      unfold Bval
      exact csInf_le hBddBelow ⟨pi0, rfl⟩
    have h_ae_mem : ∀ᵐ t ∂tau, t ∈ localBall M := by
      have hcompl : tau (localBall (d := d) M)ᶜ = 0 := by
        have hle : tau (localBall (d := d) M) ≤ tau Set.univ := measure_mono (Set.subset_univ _)
        have huniv : tau Set.univ = 1 := MeasureTheory.IsProbabilityMeasure.measure_univ
        have hK_ne_top : tau (localBall (d := d) M) ≠ ⊤ := by
          rw [huniv] at hle
          exact ne_of_lt (lt_of_le_of_lt hle (by simp))
        rw [show (localBall (d := d) M)ᶜ = Set.univ \ localBall (d := d) M by ext t; simp]
        rw [MeasureTheory.measure_diff (Set.subset_univ _) hK_meas.nullMeasurableSet hK_ne_top]
        rw [huniv, htau.2]
        simp
      rw [MeasureTheory.ae_iff]
      simpa using hcompl
    have hf_le_ae : f ≤ᶠ[MeasureTheory.ae tau] fun _ : Vec d => R * S := by
      filter_upwards [h_ae_mem] with t ht
      rw [hf_eq]
      exact hsup_bound t ht
    have h_int_pi0_le : ∫ t : Vec d, qval pi0 t ∂tau ≤ R * S := by
      change ∫ t : Vec d, f t ∂tau ≤ R * S
      have hRS_nonneg : 0 ≤ R * S := mul_nonneg hR_nonneg hS_nonneg
      by_cases hInt : Integrable f tau
      · have hconst_int : Integrable (fun _ : Vec d => R * S) tau := integrable_const _
        have hmono := integral_mono_ae hInt hconst_int hf_le_ae
        have hconst_val : ∫ _ : Vec d, R * S ∂tau = R * S := by
          rw [integral_const]
          have hreal : tau.real Set.univ = 1 := by
            have hprob_tau : IsProbabilityMeasure tau := htau.1
            unfold MeasureTheory.Measure.real
            rw [MeasureTheory.IsProbabilityMeasure.measure_univ]
            norm_num
          rw [hreal]
          simp
        linarith
      · have hzero : ∫ t : Vec d, f t ∂tau = 0 := integral_undef hInt
        rw [hzero]
        exact hRS_nonneg
    exact hB_le.trans h_int_pi0_le
  have hSR_nonempty : SR.Nonempty := by
    refine ⟨Bval (Measure.dirac (0 : Vec d)), ?_⟩
    refine ⟨Measure.dirac (0 : Vec d), ⟨?_, ?_⟩, rfl⟩
    · infer_instance
    · rw [Measure.dirac_apply]
      simp [Set.indicator, h0_mem]
  have hpoint : ∀ t : Vec d, t ∈ localBall M →
      Vval t ≤ sSup { r : ℝ | ∃ tau : Measure (Vec d), Prior M tau ∧ r = Bval tau } := by
    intro t0 ht0
    let Kt : Set (Vec d) :=
      { s : Vec d | s ∈ localBall M ∧
        ∀ w : Vec d, Sigma.mulVec w = 0 →
          eucDot w (localMean n mu t0) = eucDot w (localMean n mu s) }
    have hchild := singular_sample_measure_fiber_tv_continuity_6dfe05ad
      d n hn Sigma hSigma_symm hSigma_psd mu M hM t0 ht0
    dsimp only at hchild
    obtain ⟨ht0Kt, hKt_ne, hKt_compact, hKt_tv⟩ := hchild
    let T := { s : Vec d // s ∈ Kt }
    haveI hT_nonempty : Nonempty T := ⟨⟨t0, ht0Kt⟩⟩
    haveI hT_compact : CompactSpace T := isCompact_iff_compactSpace.mp hKt_compact
    let eSigma : ((i : Fin n) × Fin d) ≃ Fin (n * d) :=
      (Equiv.sigmaEquivProd (Fin n) (Fin d)).trans
        (finProdFinEquiv : Fin n × Fin d ≃ Fin (n * d))
    let e : (Fin n → Vec d) ≃ᵐ Vec (n * d) :=
      (MeasurableEquiv.piCurry (fun (i : Fin n) (j : Fin d) => ℝ)).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (n * d) => ℝ) eSigma)
    let nu : T → Measure (Vec (n * d)) := fun s =>
      Measure.map e (sampleMeasure n (theta s.val) Sigma)
    have hnu_prob : ∀ s : T, IsProbabilityMeasure (nu s) := by
      intro s
      haveI : IsProbabilityMeasure (sampleMeasure n (theta s.val) Sigma) := hprob (theta s.val)
      change IsProbabilityMeasure (Measure.map e (sampleMeasure n (theta s.val) Sigma))
      exact Measure.isProbabilityMeasure_map e.measurable.aemeasurable
    have hnu_tv : ∀ s0 : T,
        Tendsto
          (fun s : T =>
            sSup { r : ℝ | ∃ A : Set (Vec (n * d)), MeasurableSet A ∧
              r = |((nu s) A).toReal - ((nu s0) A).toReal| })
          (𝓝 s0) (𝓝 (0 : ℝ)) := by
      have hTV_orig_bdd : ∀ (μ0 ν0 : Measure (Fin n → Vec d)),
          IsProbabilityMeasure μ0 → IsProbabilityMeasure ν0 →
          BddAbove { r : ℝ | ∃ B : Set (Fin n → Vec d), MeasurableSet B ∧
            r = |(μ0 B).toReal - (ν0 B).toReal| } := by
        intro μ0 ν0 hμ0 hν0
        haveI : IsProbabilityMeasure μ0 := hμ0
        haveI : IsProbabilityMeasure ν0 := hν0
        refine ⟨1, ?_⟩
        intro r hr
        obtain ⟨B, hB, rfl⟩ := hr
        have hμle : μ0 B ≤ (1 : ENNReal) := by
          rw [← MeasureTheory.IsProbabilityMeasure.measure_univ (μ := μ0)]
          exact measure_mono (Set.subset_univ B)
        have hνle : ν0 B ≤ (1 : ENNReal) := by
          rw [← MeasureTheory.IsProbabilityMeasure.measure_univ (μ := ν0)]
          exact measure_mono (Set.subset_univ B)
        have hμreal_le : (μ0 B).toReal ≤ 1 := by
          have h := ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) hμle
          simpa using h
        have hνreal_le : (ν0 B).toReal ≤ 1 := by
          have h := ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) hνle
          simpa using h
        have hμreal_nonneg : 0 ≤ (μ0 B).toReal := ENNReal.toReal_nonneg
        have hνreal_nonneg : 0 ≤ (ν0 B).toReal := ENNReal.toReal_nonneg
        rw [abs_le]
        constructor <;> linarith
      have hTV_map_le : ∀ (μ0 ν0 : Measure (Fin n → Vec d)),
          IsProbabilityMeasure μ0 → IsProbabilityMeasure ν0 →
          sSup { r : ℝ | ∃ A : Set (Vec (n * d)), MeasurableSet A ∧
            r = |((Measure.map e μ0) A).toReal - ((Measure.map e ν0) A).toReal| }
          ≤ sSup { r : ℝ | ∃ B : Set (Fin n → Vec d), MeasurableSet B ∧
            r = |(μ0 B).toReal - (ν0 B).toReal| } := by
        intro μ0 ν0 hμ0 hν0
        have hbdd := hTV_orig_bdd μ0 ν0 hμ0 hν0
        refine csSup_le ?hne ?hle
        · refine ⟨0, ?_⟩
          refine ⟨∅, MeasurableSet.empty, ?_⟩
          simp
        · intro r hr
          obtain ⟨A, hA, rfl⟩ := hr
          have hpre : MeasurableSet (e ⁻¹' A) := e.measurable hA
          have hmapμ : (Measure.map e μ0) A = μ0 (e ⁻¹' A) := Measure.map_apply e.measurable hA
          have hmapν : (Measure.map e ν0) A = ν0 (e ⁻¹' A) := Measure.map_apply e.measurable hA
          have hmem : |((Measure.map e μ0) A).toReal - ((Measure.map e ν0) A).toReal|
              ∈ { r : ℝ | ∃ B : Set (Fin n → Vec d), MeasurableSet B ∧
                  r = |(μ0 B).toReal - (ν0 B).toReal| } := by
            refine ⟨e ⁻¹' A, hpre, ?_⟩
            rw [hmapμ, hmapν]
          exact le_csSup hbdd hmem
      intro s0
      have hTV_push_nonneg : ∀ s : T,
          0 ≤ sSup { r : ℝ | ∃ A : Set (Vec (n * d)), MeasurableSet A ∧
            r = |((nu s) A).toReal - ((nu s0) A).toReal| } := by
        intro s
        haveI hps : IsProbabilityMeasure (nu s) := hnu_prob s
        haveI hps0 : IsProbabilityMeasure (nu s0) := hnu_prob s0
        have hbdd : BddAbove { r : ℝ | ∃ A : Set (Vec (n * d)), MeasurableSet A ∧
            r = |((nu s) A).toReal - ((nu s0) A).toReal| } := by
          refine ⟨1, ?_⟩
          intro r hr
          obtain ⟨A, hA, rfl⟩ := hr
          have hle1 : nu s A ≤ (1 : ENNReal) := by
            rw [← MeasureTheory.IsProbabilityMeasure.measure_univ (μ := nu s)]
            exact measure_mono (Set.subset_univ A)
          have hle2 : nu s0 A ≤ (1 : ENNReal) := by
            rw [← MeasureTheory.IsProbabilityMeasure.measure_univ (μ := nu s0)]
            exact measure_mono (Set.subset_univ A)
          have h1 : (nu s A).toReal ≤ 1 := by
            have h := ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) hle1
            simpa using h
          have h2 : (nu s0 A).toReal ≤ 1 := by
            have h := ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) hle2
            simpa using h
          have h1n : 0 ≤ (nu s A).toReal := ENNReal.toReal_nonneg
          have h2n : 0 ≤ (nu s0 A).toReal := ENNReal.toReal_nonneg
          rw [abs_le]
          constructor <;> linarith
        refine le_csSup hbdd ?_
        refine ⟨∅, MeasurableSet.empty, ?_⟩
        simp
      have hTV_le : ∀ s : T,
          sSup { r : ℝ | ∃ A : Set (Vec (n * d)), MeasurableSet A ∧
            r = |((nu s) A).toReal - ((nu s0) A).toReal| }
          ≤ sSup { r : ℝ | ∃ B : Set (Fin n → Vec d), MeasurableSet B ∧
            r = |((sampleMeasure n (theta s.val) Sigma) B).toReal -
                  ((sampleMeasure n (theta s0.val) Sigma) B).toReal| } := by
        intro s
        have h1 := hTV_map_le (sampleMeasure n (theta s.val) Sigma)
          (sampleMeasure n (theta s0.val) Sigma) (hprob _) (hprob _)
        simpa [nu] using h1
      have hlim_sub := hKt_tv s0.val s0.property
      have hlim_orig : Tendsto
          (fun s : T => sSup { r : ℝ | ∃ B : Set (Fin n → Vec d), MeasurableSet B ∧
            r = |((sampleMeasure n (theta s.val) Sigma) B).toReal -
                  ((sampleMeasure n (theta s0.val) Sigma) B).toReal| })
          (𝓝 s0) (𝓝 (0 : ℝ)) := by
        have h := (tendsto_nhdsWithin_iff_subtype s0.property
          (fun s : Vec d => sSup { r : ℝ | ∃ A : Set (Fin n → Vec d), MeasurableSet A ∧
            r = |((sampleMeasure n (localMean n mu s) Sigma) A).toReal -
                  ((sampleMeasure n (localMean n mu s0.val) Sigma) A).toReal| }) (𝓝 0)).mp hlim_sub
        simpa [T, theta, Set.restrict_def] using h
      exact squeeze_zero hTV_push_nonneg hTV_le hlim_orig
    have htheta_cont : Continuous theta := by
      change Continuous (fun s : Vec d => mu + (Real.sqrt (n : ℝ))⁻¹ • s)
      exact continuous_const.add (continuous_const.smul continuous_id)
    have hthetaT_cont : Continuous (fun s : T => theta s.val) :=
      htheta_cont.comp continuous_subtype_val
    have hminimax := fiberwise_compact_minimax_d680e0e9
      (T := T) d (n * d) Omega hOmega_nonempty hOmega_compact hOmega_convex
      (fun s : T => theta s.val) hthetaT_cont nu hnu_prob hnu_tv
    let LHSmm : ℝ :=
      sInf { r : ℝ | ∃ pi : Vec (n * d) → Vec d,
        Measurable pi ∧ (∀ x : Vec (n * d), pi x ∈ Omega) ∧
        r = sSup { y : ℝ | ∃ t : T,
          y = supportFunction Omega (theta t.val) -
            ∫ x : Vec (n * d), eucDot (pi x) (theta t.val) ∂(nu t) } }
    let RHSmm : ℝ :=
      sSup { r : ℝ | ∃ tau : Measure T, IsProbabilityMeasure tau ∧
        r = sInf { s : ℝ | ∃ pi : Vec (n * d) → Vec d,
          Measurable pi ∧ (∀ x : Vec (n * d), pi x ∈ Omega) ∧
          s = ∫ t : T,
            (supportFunction Omega (theta t.val) -
              ∫ x : Vec (n * d), eucDot (pi x) (theta t.val) ∂(nu t)) ∂tau } }
    have hminimax_eq : LHSmm = RHSmm := hminimax
    let toFiber : Policy d n Omega → Vec (n * d) → Vec d :=
      fun pi x => (pi.1 (e.symm x)).val
    have htoFiber_meas : ∀ pi : Policy d n Omega, Measurable (toFiber pi) := by
      intro pi
      exact continuous_subtype_val.measurable.comp (pi.2.comp e.symm.measurable)
    have htoFiber_mem : ∀ (pi : Policy d n Omega) (x : Vec (n * d)),
        toFiber pi x ∈ Omega := by
      intro pi x
      exact (pi.1 (e.symm x)).property
    have hofFiber_meas : ∀ (pi' : Vec (n * d) → Vec d) (hmeas : Measurable pi')
        (hmem : ∀ x : Vec (n * d), pi' x ∈ Omega),
        Measurable (fun y : Fin n → Vec d => (⟨pi' (e y), hmem (e y)⟩ : Omega)) := by
      intro pi' hmeas hmem
      exact (hmeas.comp e.measurable).subtype_mk
    let ofFiber : (pi' : Vec (n * d) → Vec d) → Measurable pi' →
        (∀ x : Vec (n * d), pi' x ∈ Omega) → Policy d n Omega :=
      fun pi' hmeas hmem =>
        ⟨fun y => ⟨pi' (e y), hmem (e y)⟩, hofFiber_meas pi' hmeas hmem⟩
    have hq_toFiber : ∀ (pi : Policy d n Omega) (z : Vec d),
        qval pi z = supportFunction Omega (theta z) -
          ∫ x : Vec (n * d), eucDot (toFiber pi x) (theta z)
            ∂(Measure.map e (sampleMeasure n (theta z) Sigma)) := by
      intro pi z
      let μ : Measure (Fin n → Vec d) := sampleMeasure n (theta z) Sigma
      haveI hprob_μ : IsProbabilityMeasure μ := hprob (theta z)
      let F1 : (Fin n → Vec d) → ℝ := fun x => eucDot (pi.1 x).val (theta z)
      let G1 : Vec (n * d) → ℝ := fun y => eucDot (toFiber pi y) (theta z)
      have hF1_meas : Measurable F1 := by
        have h1 : Measurable (fun x : Fin n → Vec d => (pi.1 x).val) :=
          continuous_subtype_val.measurable.comp pi.2
        have h2 : Continuous (fun w : Vec d => eucDot w (theta z)) := by
          unfold eucDot
          exact continuous_finset_sum _ (fun i _ => (continuous_apply i).mul continuous_const)
        exact h2.measurable.comp h1
      have hF1_bound : ∀ x, ‖F1 x‖ ≤ R * ∑ i : Fin d, |theta z i| := by
        intro x
        have hd := hdot_bound_any (pi.1 x).val (pi.1 x).property (theta z)
        simpa [F1, Real.norm_eq_abs] using hd
      have hF1_int : Integrable F1 μ :=
        Integrable.of_bound hF1_meas.aestronglyMeasurable _ (Filter.Eventually.of_forall hF1_bound)
      have hconst_int : Integrable (fun _ : Fin n → Vec d => supportFunction Omega (theta z)) μ :=
        integrable_const _
      have hq_unfold : qval pi z = ∫ x : Fin n → Vec d,
          (supportFunction Omega (theta z) - F1 x) ∂μ := by
        rfl
      have hsub := integral_sub hconst_int hF1_int
      have hconst_val : ∫ x : Fin n → Vec d, supportFunction Omega (theta z) ∂μ =
          supportFunction Omega (theta z) := by
        rw [integral_const]
        have hreal : μ.real Set.univ = 1 := by
          unfold MeasureTheory.Measure.real
          rw [MeasureTheory.IsProbabilityMeasure.measure_univ]
          norm_num
        rw [hreal]
        simp
      have hG1_meas : Measurable G1 := by
        have h2 : Continuous (fun w : Vec d => eucDot w (theta z)) := by
          unfold eucDot
          exact continuous_finset_sum _ (fun i _ => (continuous_apply i).mul continuous_const)
        exact h2.measurable.comp (htoFiber_meas pi)
      have hint_map : ∫ y : Vec (n * d), G1 y ∂(Measure.map e μ) =
          ∫ x : Fin n → Vec d, F1 x ∂μ := by
        have h := MeasureTheory.integral_map (μ := μ) (φ := e)
          e.measurable.aemeasurable (f := G1) hG1_meas.aestronglyMeasurable
        rw [h]
        apply MeasureTheory.integral_congr_ae
        refine Filter.Eventually.of_forall ?_
        intro x
        simp [F1, G1, toFiber]
      calc
        qval pi z = ∫ x : Fin n → Vec d, (supportFunction Omega (theta z) - F1 x) ∂μ := hq_unfold
        _ = (∫ x : Fin n → Vec d, supportFunction Omega (theta z) ∂μ) -
              ∫ x : Fin n → Vec d, F1 x ∂μ := hsub
        _ = supportFunction Omega (theta z) - ∫ x : Fin n → Vec d, F1 x ∂μ := by rw [hconst_val]
        _ = supportFunction Omega (theta z) -
              ∫ y : Vec (n * d), G1 y ∂(Measure.map e μ) := by rw [hint_map]
        _ = supportFunction Omega (theta z) -
              ∫ x : Vec (n * d), eucDot (toFiber pi x) (theta z)
                ∂(Measure.map e (sampleMeasure n (theta z) Sigma)) := rfl
    have hinner_general : ∀ pi : Policy d n Omega,
        { y : ℝ | ∃ s : Vec d, s ∈ localBall M ∧
          (∀ w : Vec d, Sigma.mulVec w = 0 →
            eucDot w (theta t0) = eucDot w (theta s)) ∧
          y = qval pi s }
        = { y : ℝ | ∃ t : T,
          y = supportFunction Omega (theta t.val) -
            ∫ x : Vec (n * d), eucDot (toFiber pi x) (theta t.val) ∂(nu t) } := by
      intro pi
      ext y
      constructor
      · rintro ⟨s, hs_mem, hs_same, rfl⟩
        refine ⟨⟨s, ?_⟩, ?_⟩
        · exact ⟨hs_mem, hs_same⟩
        · simp only [Subtype.val]
          simpa [nu] using (hq_toFiber pi s)
      · rintro ⟨t, rfl⟩
        refine ⟨t.val, t.property.1, t.property.2, ?_⟩
        simpa [nu] using (hq_toFiber pi t.val).symm
    have hV_set_eq :
        { v : ℝ | ∃ pi : Policy d n Omega,
            v = sSup { y : ℝ | ∃ s : Vec d, s ∈ localBall M ∧
              (∀ w : Vec d, Sigma.mulVec w = 0 →
                eucDot w (theta t0) = eucDot w (theta s)) ∧
              y = qval pi s } }
        = { r : ℝ | ∃ pi : Vec (n * d) → Vec d,
            Measurable pi ∧ (∀ x : Vec (n * d), pi x ∈ Omega) ∧
            r = sSup { y : ℝ | ∃ t : T,
              y = supportFunction Omega (theta t.val) -
                ∫ x : Vec (n * d), eucDot (pi x) (theta t.val) ∂(nu t) } } := by
      ext r
      constructor
      · rintro ⟨pi, rfl⟩
        refine ⟨toFiber pi, htoFiber_meas pi, htoFiber_mem pi, ?_⟩
        rw [hinner_general pi]
      · rintro ⟨pi', hmeas, hmem, rfl⟩
        refine ⟨ofFiber pi' hmeas hmem, ?_⟩
        have htofiber_eq : toFiber (ofFiber pi' hmeas hmem) = pi' := by
          funext x
          simp [toFiber, ofFiber]
        have h := hinner_general (ofFiber pi' hmeas hmem)
        rw [htofiber_eq] at h
        rw [h]
    have hV_eq : Vval t0 = LHSmm := by
      change (sInf { v : ℝ | ∃ pi : Policy d n Omega,
          v = sSup { y : ℝ | ∃ s : Vec d, s ∈ localBall M ∧
            (∀ w : Vec d, Sigma.mulVec w = 0 →
              eucDot w (theta t0) = eucDot w (theta s)) ∧
            y = qval pi s } })
        = sInf { r : ℝ | ∃ pi : Vec (n * d) → Vec d,
          Measurable pi ∧ (∀ x : Vec (n * d), pi x ∈ Omega) ∧
          r = sSup { y : ℝ | ∃ t : T,
            y = supportFunction Omega (theta t.val) -
              ∫ x : Vec (n * d), eucDot (pi x) (theta t.val) ∂(nu t) } }
      rw [hV_set_eq]
    have hmm_le : RHSmm ≤ sSup { r : ℝ | ∃ tau : Measure (Vec d), Prior M tau ∧ r = Bval tau } := by
      let γ : Measure (Vec d) :=
        Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)
      let A : Matrix (Fin d) (Fin d) ℝ := hhalf_psd.sqrt
      haveI hγ_prob : IsProbabilityMeasure γ := by
        change IsProbabilityMeasure
          (Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1))
        infer_instance
      let μ0 : Measure (Fin n → Vec d) := Measure.pi (fun _ : Fin n => γ)
      haveI hμ0_prob : IsProbabilityMeasure μ0 := by
        change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => γ))
        infer_instance
      have hcont_mulVec : Continuous (fun y : Vec d => A *ᵥ y) := by
        refine continuous_pi_iff.mpr ?_
        intro i
        simp only [Matrix.mulVec]
        exact continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_apply j))
      have hsample_map : ∀ m : Vec d,
          sampleMeasure n m Sigma =
          Measure.map (fun X : Fin n → Vec d => fun i => m + A *ᵥ (X i)) μ0 := by
        intro m
        have hcont_m : Continuous (fun y : Vec d => m + A *ᵥ y) :=
          continuous_const.add hcont_mulVec
        have hmeas_m : Measurable (fun y : Vec d => m + A *ᵥ y) := hcont_m.measurable
        have hgauss_apply : ∀ m' : Vec d,
            Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m' Sigma =
            Measure.map (fun y : Vec d => m' + A *ᵥ y) γ := by
          intro m'
          unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          rw [dif_pos hhalf_psd]
        calc
          sampleMeasure n m Sigma
              = Measure.pi (fun _ : Fin n =>
                  Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma) := rfl
          _ = Measure.pi (fun _ : Fin n => Measure.map (fun y : Vec d => m + A *ᵥ y) γ) := by
                congr 1
                funext i
                exact hgauss_apply m
          _ = Measure.map (fun X : Fin n → Vec d => fun i => m + A *ᵥ (X i)) μ0 := by
                haveI hmap_sigma : ∀ _i : Fin n,
                    SigmaFinite (Measure.map (fun y : Vec d => m + A *ᵥ y) γ) := by
                  intro i
                  haveI : IsProbabilityMeasure
                      (Measure.map (fun y : Vec d => m + A *ᵥ y) γ) :=
                    Measure.isProbabilityMeasure_map hmeas_m.aemeasurable
                  infer_instance
                have hmap_ae : ∀ _i : Fin n,
                    AEMeasurable (fun y : Vec d => m + A *ᵥ y) γ :=
                  fun _ => hmeas_m.aemeasurable
                rw [← Measure.pi_map_pi (μ := fun _ : Fin n => γ)
                  (f := fun _ : Fin n => fun y : Vec d => m + A *ᵥ y) hmap_ae]
      have heucDot_sub : ∀ (w z1 z2 : Vec d),
          eucDot w (z1 - z2) = eucDot w z1 - eucDot w z2 := by
        intro w z1 z2
        unfold eucDot
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Pi.sub_apply, mul_sub]
      have hsup_le_add : ∀ z1 z2 : Vec d,
          supportFunction Omega z1 ≤ supportFunction Omega z2 +
            R * ∑ i : Fin d, |z1 i - z2 i| := by
        intro z1 z2
        let B : ℝ := R * ∑ i : Fin d, |z1 i - z2 i|
        unfold supportFunction
        refine ciSup_le (fun w : Omega => ?_)
        have hw2 : eucDot (w : Vec d) z2 ≤ (⨆ u : Omega, eucDot (u : Vec d) z2) :=
          le_ciSup (hBdd_range z2) w
        have hdiff_abs : |eucDot (w : Vec d) (z1 - z2)| ≤ B := by
          have hd := hdot_bound_any w.val w.property (z1 - z2)
          have hsum_eq : ∑ i : Fin d, |(z1 - z2) i| = ∑ i : Fin d, |z1 i - z2 i| := by
            refine Finset.sum_congr rfl ?_
            intro i _
            simp [Pi.sub_apply]
          simpa [B, hsum_eq] using hd
        have hdiff_le : eucDot (w : Vec d) (z1 - z2) ≤ B := (abs_le.mp hdiff_abs).2
        have hident : eucDot (w : Vec d) z1 =
            eucDot (w : Vec d) z2 + eucDot (w : Vec d) (z1 - z2) := by
          have hsub := heucDot_sub (w : Vec d) z1 z2
          linarith
        calc
          eucDot (w : Vec d) z1 =
              eucDot (w : Vec d) z2 + eucDot (w : Vec d) (z1 - z2) := hident
          _ ≤ (⨆ u : Omega, eucDot (u : Vec d) z2) + B := by linarith
      have hsup_lip : ∀ z1 z2 : Vec d,
          |supportFunction Omega z1 - supportFunction Omega z2| ≤
            R * ∑ i : Fin d, |z1 i - z2 i| := by
        intro z1 z2
        have h1 := hsup_le_add z1 z2
        have h2 := hsup_le_add z2 z1
        have hsum_symm : ∑ i : Fin d, |z2 i - z1 i| = ∑ i : Fin d, |z1 i - z2 i| := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [abs_sub_comm]
        rw [hsum_symm] at h2
        rw [abs_le]
        constructor <;> linarith
      have hsup_continuous : Continuous (fun z : Vec d => supportFunction Omega z) := by
        rw [Metric.continuous_iff]
        intro z ε hε
        have hK_nonneg : 0 ≤ R * (d : ℝ) := mul_nonneg hR_nonneg (Nat.cast_nonneg d)
        have hden_pos : 0 < R * (d : ℝ) + 1 := by linarith
        refine ⟨ε / (R * (d : ℝ) + 1), div_pos hε hden_pos, ?_⟩
        intro z' hz'
        have hdist_nonneg : 0 ≤ dist z' z := dist_nonneg
        have hsum_le : ∑ i : Fin d, |z' i - z i| ≤ (d : ℝ) * dist z' z := by
          calc
            ∑ i : Fin d, |z' i - z i|
                = ∑ i : Fin d, ‖((z' - z) : Vec d) i‖ := by
                    refine Finset.sum_congr rfl ?_
                    intro i _
                    simp [Pi.sub_apply, Real.norm_eq_abs]
            _ ≤ ∑ _i : Fin d, ‖((z' - z) : Vec d)‖ := by
                    refine Finset.sum_le_sum ?_
                    intro i _
                    exact norm_le_pi_norm (z' - z) i
            _ = (d : ℝ) * ‖((z' - z) : Vec d)‖ := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
                    simp [nsmul_eq_mul]
            _ = (d : ℝ) * dist z' z := by rw [dist_eq_norm]
        have hlip := hsup_lip z' z
        have hbound : |supportFunction Omega z' - supportFunction Omega z| ≤
            R * (d : ℝ) * dist z' z := by
          calc
            |supportFunction Omega z' - supportFunction Omega z|
                ≤ R * ∑ i : Fin d, |z' i - z i| := hlip
            _ ≤ R * ((d : ℝ) * dist z' z) :=
                mul_le_mul_of_nonneg_left hsum_le hR_nonneg
            _ = R * (d : ℝ) * dist z' z := by ring
        have h1 : (R * (d : ℝ)) * dist z' z ≤ (R * (d : ℝ) + 1) * dist z' z := by
          exact mul_le_mul_of_nonneg_right (by linarith) hdist_nonneg
        have h2 : (R * (d : ℝ) + 1) * dist z' z <
            (R * (d : ℝ) + 1) * (ε / (R * (d : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hz' hden_pos
        have h3 : (R * (d : ℝ) + 1) * (ε / (R * (d : ℝ) + 1)) = ε := by
          field_simp
        have h4 : R * (d : ℝ) * dist z' z < ε := by linarith
        rw [Real.dist_eq]
        exact lt_of_le_of_lt hbound h4
      have hq_meas : ∀ pi : Policy d n Omega, Measurable (fun t : Vec d => qval pi t) := by
        intro pi
        let Fjoint : Vec d → (Fin n → Vec d) → ℝ := fun t X =>
          supportFunction Omega (theta t) -
            eucDot (pi.1 (fun i => theta t + A *ᵥ (X i))).val (theta t)
        have hq_eq : (fun t : Vec d => qval pi t) =
            fun t : Vec d => ∫ X : Fin n → Vec d, Fjoint t X ∂μ0 := by
          funext t
          let target : (Fin n → Vec d) → ℝ := fun x =>
            supportFunction Omega (theta t) - eucDot (pi.1 x).val (theta t)
          let Ft : (Fin n → Vec d) → (Fin n → Vec d) := fun X i => theta t + A *ᵥ (X i)
          have hFt_cont : Continuous Ft := by
            refine continuous_pi_iff.mpr ?_
            intro i
            exact continuous_const.add (hcont_mulVec.comp (continuous_apply i))
          have htarget_meas : Measurable target := by
            have h1 : Measurable (fun x : Fin n → Vec d => (pi.1 x).val) :=
              continuous_subtype_val.measurable.comp pi.2
            have h2 : Continuous (fun w : Vec d => eucDot w (theta t)) := by
              unfold eucDot
              exact continuous_finset_sum _ (fun i _ => (continuous_apply i).mul continuous_const)
            exact measurable_const.sub (h2.measurable.comp h1)
          have hmap := MeasureTheory.integral_map (μ := μ0) (φ := Ft)
            hFt_cont.measurable.aemeasurable (f := target) htarget_meas.aestronglyMeasurable
          calc
            qval pi t = ∫ x : Fin n → Vec d, target x ∂(sampleMeasure n (theta t) Sigma) := rfl
            _ = ∫ x : Fin n → Vec d, target x ∂(Measure.map Ft μ0) := by
                  rw [hsample_map (theta t)]
            _ = ∫ X : Fin n → Vec d, target (Ft X) ∂μ0 := hmap
            _ = ∫ X : Fin n → Vec d, Fjoint t X ∂μ0 := rfl
        have hFt_joint_cont : Continuous (fun p : Vec d × (Fin n → Vec d) =>
            fun i : Fin n => theta p.1 + A *ᵥ (p.2 i)) := by
          refine continuous_pi_iff.mpr ?_
          intro i
          exact (htheta_cont.comp continuous_fst).add
            (hcont_mulVec.comp ((continuous_apply i).comp continuous_snd))
        have hmeas_Ft_joint : Measurable (fun p : Vec d × (Fin n → Vec d) =>
            fun i : Fin n => theta p.1 + A *ᵥ (p.2 i)) := hFt_joint_cont.measurable
        have htheta_fst : Measurable (fun p : Vec d × (Fin n → Vec d) => theta p.1) :=
          htheta_cont.measurable.comp continuous_fst.measurable
        have hmeas_h : Measurable (fun p : Vec d × (Fin n → Vec d) =>
            supportFunction Omega (theta p.1)) :=
          hsup_continuous.measurable.comp htheta_fst
        have hcont_eucDot_pair : Continuous (fun q : Vec d × Vec d => eucDot q.1 q.2) := by
          unfold eucDot
          exact continuous_finset_sum _ (fun i _ =>
            ((continuous_apply i).comp continuous_fst).mul
              ((continuous_apply i).comp continuous_snd))
        have hmeas_dot : Measurable (fun p : Vec d × (Fin n → Vec d) =>
            eucDot (pi.1 (fun i => theta p.1 + A *ᵥ (p.2 i))).val (theta p.1)) := by
          have hpi_comp : Measurable (fun p : Vec d × (Fin n → Vec d) =>
              pi.1 (fun i => theta p.1 + A *ᵥ (p.2 i))) :=
            pi.2.comp hmeas_Ft_joint
          have hval_meas : Measurable (fun p : Vec d × (Fin n → Vec d) =>
              (pi.1 (fun i => theta p.1 + A *ᵥ (p.2 i))).val) :=
            continuous_subtype_val.measurable.comp hpi_comp
          have hpair_meas : Measurable (fun p : Vec d × (Fin n → Vec d) =>
              ((pi.1 (fun i => theta p.1 + A *ᵥ (p.2 i))).val, theta p.1)) :=
            Measurable.prod (f := fun p : Vec d × (Fin n → Vec d) =>
              ((pi.1 (fun i => theta p.1 + A *ᵥ (p.2 i))).val, theta p.1))
              hval_meas htheta_fst
          exact hcont_eucDot_pair.measurable.comp hpair_meas
        have hmeas_Fjoint : Measurable (Function.uncurry Fjoint) := by
          change Measurable (fun p : Vec d × (Fin n → Vec d) =>
            supportFunction Omega (theta p.1) -
              eucDot (pi.1 (fun i => theta p.1 + A *ᵥ (p.2 i))).val (theta p.1))
          exact hmeas_h.sub hmeas_dot
        have hSM_Fjoint : StronglyMeasurable (Function.uncurry Fjoint) :=
          hmeas_Fjoint.stronglyMeasurable
        have hSM_int := StronglyMeasurable.integral_prod_right (ν := μ0) hSM_Fjoint
        rw [hq_eq]
        exact hSM_int.measurable
      let SR_T : Set ℝ := { r : ℝ | ∃ tau : Measure T, IsProbabilityMeasure tau ∧
        r = sInf { s : ℝ | ∃ pi : Vec (n * d) → Vec d,
          Measurable pi ∧ (∀ x : Vec (n * d), pi x ∈ Omega) ∧
          s = ∫ t : T,
            (supportFunction Omega (theta t.val) -
              ∫ x : Vec (n * d), eucDot (pi x) (theta t.val) ∂(nu t)) ∂tau } }
      change sSup SR_T ≤ sSup SR
      have hSRT_ne : SR_T.Nonempty := by
        refine ⟨_, Measure.dirac (⟨t0, ht0Kt⟩ : T), ?_, rfl⟩
        infer_instance
      have hSRT_le : ∀ b ∈ SR_T, b ≤ sSup SR := by
        intro r hr
        obtain ⟨tau, htau_prob, rfl⟩ := hr
        haveI hprob_tau : IsProbabilityMeasure tau := htau_prob
        let incl : T → Vec d := fun s => s.val
        have hincl_meas : Measurable incl := continuous_subtype_val.measurable
        let τ : Measure (Vec d) := Measure.map incl tau
        have hprior : Prior M τ := by
          constructor
          · change IsProbabilityMeasure (Measure.map incl tau)
            exact Measure.isProbabilityMeasure_map hincl_meas.aemeasurable
          · change (Measure.map incl tau) (localBall M) = 1
            have hpre : incl ⁻¹' (localBall (d := d) M) = Set.univ := by
              ext s
              simp only [Set.mem_preimage, Set.mem_univ, iff_true]
              exact s.property.1
            rw [Measure.map_apply hincl_meas hK_meas, hpre]
            exact MeasureTheory.IsProbabilityMeasure.measure_univ
        have hintegral_eq : ∀ pi : Policy d n Omega,
            ∫ t : Vec d, qval pi t ∂τ =
              ∫ s : T, (supportFunction Omega (theta s.val) -
                ∫ x : Vec (n * d), eucDot (toFiber pi x) (theta s.val) ∂(nu s)) ∂tau := by
          intro pi
          have hmap := MeasureTheory.integral_map (μ := tau) (φ := incl)
            hincl_meas.aemeasurable (f := fun t : Vec d => qval pi t)
            (hq_meas pi).aestronglyMeasurable
          calc
            ∫ t : Vec d, qval pi t ∂τ
                = ∫ t : Vec d, qval pi t ∂(Measure.map incl tau) := rfl
            _ = ∫ s : T, qval pi (incl s) ∂tau := hmap
            _ = ∫ s : T, qval pi s.val ∂tau := rfl
            _ = ∫ s : T, (supportFunction Omega (theta s.val) -
                  ∫ x : Vec (n * d), eucDot (toFiber pi x) (theta s.val) ∂(nu s)) ∂tau := by
                  apply MeasureTheory.integral_congr_ae
                  exact Filter.Eventually.of_forall (fun s => hq_toFiber pi s.val)
        have hSetEq :
            { s : ℝ | ∃ pi' : Vec (n * d) → Vec d, Measurable pi' ∧
                (∀ x : Vec (n * d), pi' x ∈ Omega) ∧
                s = ∫ t : T, (supportFunction Omega (theta t.val) -
                  ∫ x : Vec (n * d), eucDot (pi' x) (theta t.val) ∂(nu t)) ∂tau }
            = { v : ℝ | ∃ pi : Policy d n Omega, v = ∫ t : Vec d, qval pi t ∂τ } := by
          ext r
          constructor
          · rintro ⟨pi', hmeas, hmem, rfl⟩
            refine ⟨ofFiber pi' hmeas hmem, ?_⟩
            have htofiber_eq : toFiber (ofFiber pi' hmeas hmem) = pi' := by
              funext x
              simp [toFiber, ofFiber]
            have hie := hintegral_eq (ofFiber pi' hmeas hmem)
            rw [htofiber_eq] at hie
            exact hie.symm
          · rintro ⟨pi, rfl⟩
            refine ⟨toFiber pi, htoFiber_meas pi, htoFiber_mem pi, ?_⟩
            exact hintegral_eq pi
        have hB_eq : sInf { s : ℝ | ∃ pi' : Vec (n * d) → Vec d,
            Measurable pi' ∧ (∀ x : Vec (n * d), pi' x ∈ Omega) ∧
            s = ∫ t : T, (supportFunction Omega (theta t.val) -
              ∫ x : Vec (n * d), eucDot (pi' x) (theta t.val) ∂(nu t)) ∂tau }
            = Bval τ := by
          change sInf _ = sInf { v : ℝ | ∃ pi : Policy d n Omega,
            v = ∫ t : Vec d, qval pi t ∂τ }
          rw [hSetEq]
        rw [hB_eq]
        exact le_csSup hSR_bdd ⟨τ, hprior, rfl⟩
      exact csSup_le hSRT_ne hSRT_le
    calc
      Vval t0 = LHSmm := hV_eq
      _ = RHSmm := hminimax_eq
      _ ≤ sSup { r : ℝ | ∃ tau : Measure (Vec d), Prior M tau ∧ r = Bval tau } := hmm_le
  refine csSup_le ?_ ?_
  · refine ⟨Vval (0 : Vec d), ?_⟩
    exact ⟨0, h0_mem, rfl⟩
  · intro b hb
    obtain ⟨t, ht_mem, rfl⟩ := hb
    exact hpoint t ht_mem
  /- @proof-region region.target-node.session.8b6e0db82b9aefbf end -/

end Statlib.Imported

