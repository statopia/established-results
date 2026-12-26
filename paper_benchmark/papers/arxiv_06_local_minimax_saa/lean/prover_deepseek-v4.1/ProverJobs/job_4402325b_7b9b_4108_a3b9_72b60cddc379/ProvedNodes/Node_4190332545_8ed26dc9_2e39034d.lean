import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3861925785_ab518c1f_926c058a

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
theorem uniform_equicontinuity_q_pi_on_local_ball_8ed26dc9 : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (mu : Vec d)
    (n : ℕ) (hn : 1 ≤ n)
    (M : ℝ) (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_pd : Sigma.PosDef),
    ∀ eta : ℝ, 0 < eta → ∃ delta : ℝ, 0 < delta ∧
      ∀ s : Vec d, s ∈ localBall M →
      ∀ t : Vec d, t ∈ localBall M →
      eucNorm (t - s) < delta →
      ∀ pi : Policy d n Omega,
        |(∫ x : Fin n → Vec d,
            (supportFunction Omega (localMean n mu t) -
              eucDot (pi.1 x).1 (localMean n mu t))
            ∂(sampleMeasure n (localMean n mu t) Sigma)) -
          (∫ x : Fin n → Vec d,
            (supportFunction Omega (localMean n mu s) -
              eucDot (pi.1 x).1 (localMean n mu s))
            ∂(sampleMeasure n (localMean n mu s) Sigma))| < eta := by
  /- @proof-region region.target-node.session.88f68c71252aaf95 begin -/
  intro d Omega hOmega_compact hOmega_zero mu n hn M hM Sigma hSigma_symm hSigma_pd eta heta
  have hps : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef := by
    rw [hSigma_symm, smul_add, ← add_smul]
    norm_num
    exact hSigma_pd.posSemidef
  have hG_univ : ∀ v : Vec d,
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure v Sigma Set.univ = 1 := by
    intro v
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [dif_pos hps]
    rw [Measure.map_apply]
    · simp [Measure.pi_univ]
    · fun_prop
    · exact MeasurableSet.univ
  have hSampleProb : ∀ u : Vec d, IsProbabilityMeasure (sampleMeasure n u Sigma) := by
    intro u
    haveI : IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure u Sigma) := by
      rw [isProbabilityMeasure_iff]
      exact hG_univ u
    unfold sampleMeasure
    infer_instance
  have heuc_cont : Continuous (fun x : Vec d => eucNorm x) := by
    unfold eucNorm eucDot
    fun_prop
  have hcoord_le : ∀ (x : Vec d) (i : Fin d), |x i| ≤ eucNorm x := by
    intro x i
    unfold eucNorm eucDot
    calc |x i| = Real.sqrt (x i ^ 2) := (Real.sqrt_sq_eq_abs (x i)).symm
      _ = Real.sqrt (x i * x i) := by congr 1; ring
      _ ≤ Real.sqrt (∑ j : Fin d, x j * x j) := by
        apply Real.sqrt_le_sqrt
        exact Finset.single_le_sum
          (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  have hball_closed : IsClosed (localBall (d := d) M) := by
    have : localBall (d := d) M = (fun x : Vec d => eucNorm x) ⁻¹' Set.Iic M := rfl
    rw [this]
    exact isClosed_le heuc_cont continuous_const
  have hball_subset :
      localBall (d := d) M ⊆
        Set.univ.pi (fun _ : Fin d => Set.Icc (-M) M) := by
    intro x hx i _
    have hi : |x i| ≤ M := le_trans (hcoord_le x i) hx
    exact abs_le.mp hi
  have hIcc_compact : IsCompact (Set.univ.pi (fun _ : Fin d => Set.Icc (-M) M)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hLocalBall_compact : IsCompact (localBall (d := d) M) :=
    hIcc_compact.of_isClosed_subset hball_closed hball_subset
  have hlocalMean_cont : Continuous (fun t : Vec d => localMean n mu t) := by
    unfold localMean
    fun_prop
  let Theta : Set (Vec d) := (fun t : Vec d => localMean n mu t) '' localBall (d := d) M
  have hTheta_compact : IsCompact Theta := by
    dsimp [Theta]
    exact hLocalBall_compact.image hlocalMean_cont
  let l1norm : Vec d → ℝ := fun w => ∑ i : Fin d, |w i|
  have hl1_cont : Continuous l1norm := by
    dsimp [l1norm]
    fun_prop
  obtain ⟨B, hBraw⟩ :=
    hOmega_compact.exists_bound_of_continuousOn hl1_cont.continuousOn
  have hB_nonneg : 0 ≤ B :=
    le_trans (norm_nonneg (l1norm 0)) (hBraw 0 hOmega_zero)
  have hB_bound : ∀ w ∈ Omega, ∑ i : Fin d, |w i| ≤ B := by
    intro w hw
    have h := hBraw w hw
    have hnonneg : 0 ≤ ∑ i : Fin d, |w i| :=
      Finset.sum_nonneg (fun i _ => abs_nonneg (w i))
    simpa [l1norm, Real.norm_eq_abs, abs_of_nonneg hnonneg] using h
  have heuc_nonneg : ∀ x : Vec d, 0 ≤ eucNorm x := fun x => Real.sqrt_nonneg _
  have hdot_le : ∀ w ∈ Omega, ∀ z : Vec d,
      |eucDot w z| ≤ B * eucNorm z := by
    intro w hw z
    unfold eucDot
    calc |∑ i : Fin d, w i * z i|
        ≤ ∑ i : Fin d, |w i * z i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |w i| * |z i| := by simp [abs_mul]
      _ ≤ ∑ i : Fin d, |w i| * eucNorm z := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hcoord_le z i) (abs_nonneg (w i))
      _ = (∑ i : Fin d, |w i|) * eucNorm z := by rw [Finset.sum_mul]
      _ ≤ B * eucNorm z := by
        exact mul_le_mul_of_nonneg_right (hB_bound w hw) (heuc_nonneg z)
  have hdot_bdd : ∀ z : Vec d,
      BddAbove (Set.range (fun w : Omega => eucDot (w : Vec d) z)) := by
    intro z
    refine ⟨B * eucNorm z, ?_⟩
    rintro y ⟨w, rfl⟩
    exact le_trans (le_abs_self _) (hdot_le (w : Vec d) w.2 z)
  have hsup_nonneg : ∀ z : Vec d, 0 ≤ supportFunction Omega z := by
    intro z
    let w0 : Omega := ⟨0, hOmega_zero⟩
    calc (0 : ℝ) = eucDot (w0 : Vec d) z := by
          simp [w0, eucDot]
      _ ≤ ⨆ w : Omega, eucDot (w : Vec d) z :=
          le_ciSup (hdot_bdd z) w0
  haveI : Nonempty Omega := ⟨⟨0, hOmega_zero⟩⟩
  have hsup_upper : ∀ z : Vec d, supportFunction Omega z ≤ B * eucNorm z := by
    intro z
    unfold supportFunction
    refine ciSup_le (fun w : Omega => ?_)
    exact le_trans (le_abs_self _) (hdot_le (w : Vec d) w.2 z)
  have hdot_sub : ∀ (w u v : Vec d),
      eucDot w u = eucDot w v + eucDot w (u - v) := by
    intro w u v
    unfold eucDot
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.sub_apply]
    ring
  have heuc_neg : ∀ x : Vec d, eucNorm (-x) = eucNorm x := by
    intro x
    unfold eucNorm eucDot
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.neg_apply]
    ring
  have hsup_diff : ∀ u v : Vec d,
      |supportFunction Omega u - supportFunction Omega v| ≤ B * eucNorm (u - v) := by
    intro u v
    have h1 : supportFunction Omega u ≤ supportFunction Omega v + B * eucNorm (u - v) := by
      unfold supportFunction
      refine ciSup_le (fun w : Omega => ?_)
      have hw := hdot_le (w : Vec d) w.2 (u - v)
      calc eucDot (w : Vec d) u = eucDot (w : Vec d) v + eucDot (w : Vec d) (u - v) :=
            hdot_sub (w : Vec d) u v
        _ ≤ eucDot (w : Vec d) v + |eucDot (w : Vec d) (u - v)| := by
            linarith [le_abs_self (eucDot (w : Vec d) (u - v))]
        _ ≤ eucDot (w : Vec d) v + B * eucNorm (u - v) := by linarith
        _ ≤ (⨆ w : Omega, eucDot (w : Vec d) v) + B * eucNorm (u - v) := by
            gcongr
            exact le_ciSup (hdot_bdd v) w
    have h2 : supportFunction Omega v ≤ supportFunction Omega u + B * eucNorm (u - v) := by
      have hsym : supportFunction Omega v ≤ supportFunction Omega u + B * eucNorm (v - u) := by
        unfold supportFunction
        refine ciSup_le (fun w : Omega => ?_)
        have hw := hdot_le (w : Vec d) w.2 (v - u)
        have hsub := hdot_sub (w : Vec d) v u
        calc eucDot (w : Vec d) v = eucDot (w : Vec d) u + eucDot (w : Vec d) (v - u) := hsub
          _ ≤ eucDot (w : Vec d) u + |eucDot (w : Vec d) (v - u)| := by
              linarith [le_abs_self (eucDot (w : Vec d) (v - u))]
          _ ≤ eucDot (w : Vec d) u + B * eucNorm (v - u) := by linarith
          _ ≤ (⨆ w : Omega, eucDot (w : Vec d) u) + B * eucNorm (v - u) := by
              gcongr
              exact le_ciSup (hdot_bdd u) w
      have hvu : v - u = -(u - v) := by abel
      rw [hvu, heuc_neg (u - v)] at hsym
      exact hsym
    rw [abs_le]
    constructor <;> linarith
  have hF_diff : ∀ (u v : Vec d) (w : Vec d), w ∈ Omega →
      |(supportFunction Omega u - eucDot w u) -
          (supportFunction Omega v - eucDot w v)| ≤ 2 * B * eucNorm (u - v) := by
    intro u v w hw
    have h1 := hsup_diff u v
    have h2 : |eucDot w u - eucDot w v| ≤ B * eucNorm (u - v) := by
      have hsub : eucDot w u - eucDot w v = eucDot w (u - v) := by
        rw [hdot_sub w u v]; ring
      rw [hsub]
      exact hdot_le w hw (u - v)
    have hsplit : (supportFunction Omega u - eucDot w u) -
        (supportFunction Omega v - eucDot w v) =
        (supportFunction Omega u - supportFunction Omega v) -
          (eucDot w u - eucDot w v) := by ring
    rw [hsplit]
    calc |(supportFunction Omega u - supportFunction Omega v) -
            (eucDot w u - eucDot w v)|
        ≤ |supportFunction Omega u - supportFunction Omega v| +
            |eucDot w u - eucDot w v| := abs_sub _ _
      _ ≤ B * eucNorm (u - v) + B * eucNorm (u - v) := add_le_add h1 h2
      _ = 2 * B * eucNorm (u - v) := by ring
  have hzero_ball : (0 : Vec d) ∈ localBall (d := d) M := by
    simpa [localBall, eucNorm, eucDot] using le_of_lt hM
  have hu0_mem : localMean n mu 0 ∈ Theta := ⟨0, hzero_ball, rfl⟩
  obtain ⟨R, hRraw⟩ :=
    hTheta_compact.exists_bound_of_continuousOn heuc_cont.continuousOn
  have hR_bound : ∀ u ∈ Theta, eucNorm u ≤ R := by
    intro u hu
    have h := hRraw u hu
    simpa [Real.norm_eq_abs, abs_of_nonneg (heuc_nonneg u)] using h
  have hR_nonneg : 0 ≤ R := le_trans (heuc_nonneg _) (hR_bound _ hu0_mem)
  let C : ℝ := 2 * B * R + 1
  have hC_pos : 0 < C := by
    have hprod : 0 ≤ 2 * B * R :=
      mul_nonneg (mul_nonneg (by norm_num) hB_nonneg) hR_nonneg
    dsimp [C]
    linarith
  have hF_abs_bound : ∀ u ∈ Theta, ∀ w ∈ Omega,
      |supportFunction Omega u - eucDot w u| ≤ C := by
    intro u hu w hw
    have hsabs : |supportFunction Omega u| ≤ B * eucNorm u := by
      rw [abs_of_nonneg (hsup_nonneg u)]
      exact hsup_upper u
    have hdabs := hdot_le w hw u
    have hBRu : B * eucNorm u ≤ B * R :=
      mul_le_mul_of_nonneg_left (hR_bound u hu) hB_nonneg
    calc |supportFunction Omega u - eucDot w u|
        ≤ |supportFunction Omega u| + |eucDot w u| := abs_sub _ _
      _ ≤ B * eucNorm u + B * eucNorm u := add_le_add hsabs hdabs
      _ = 2 * B * eucNorm u := by ring
      _ ≤ 2 * B * R := by
          have h2u : 2 * B * eucNorm u = 2 * (B * eucNorm u) := by ring
          have h2R : 2 * B * R = 2 * (B * R) := by ring
          rw [h2u, h2R]
          exact mul_le_mul_of_nonneg_left hBRu (by norm_num)
      _ ≤ C := by
          dsimp [C]
          linarith
  have hmeas_dot_right : ∀ θ : Vec d,
      Measurable (fun w : Vec d => eucDot w θ) := by
    intro θ
    unfold eucDot
    fun_prop
  have hmeas_F : ∀ (θ : Vec d) (pi : Policy d n Omega),
      Measurable (fun x : Fin n → Vec d =>
        supportFunction Omega θ - eucDot (pi.1 x).1 θ) := by
    intro θ pi
    have hsub : Measurable (fun x : Fin n → Vec d => (pi.1 x).1) :=
      measurable_subtype_coe.comp pi.2
    have hdot : Measurable (fun x : Fin n → Vec d => eucDot (pi.1 x).1 θ) :=
      (hmeas_dot_right θ).comp hsub
    exact measurable_const.sub hdot
  have hInt_bound : ∀ (u : Vec d), u ∈ Theta →
      ∀ (μ : Measure (Fin n → Vec d)), IsProbabilityMeasure μ →
      ∀ pi : Policy d n Omega,
        Integrable (fun x : Fin n → Vec d =>
          supportFunction Omega u - eucDot (pi.1 x).1 u) μ := by
    intro u hu μ hμ pi
    haveI : IsProbabilityMeasure μ := hμ
    refine Integrable.of_bound (hmeas_F u pi).aestronglyMeasurable C ?_
    exact Filter.Eventually.of_forall (fun x => by
      have hxΩ : (pi.1 x).1 ∈ Omega := (pi.1 x).2
      have hb := hF_abs_bound u hu (pi.1 x).1 hxΩ
      simpa [Real.norm_eq_abs] using hb)
  have hIntNormBound : ∀ (μ : Measure (Fin n → Vec d)) (D : ℝ),
      IsProbabilityMeasure μ →
      ∀ g : (Fin n → Vec d) → ℝ, (∀ x, |g x| ≤ D) →
        |∫ x, g x ∂μ| ≤ D := by
    intro μ D hμ g hg
    haveI : IsProbabilityMeasure μ := hμ
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := μ) (f := g) (C := D)
      (Filter.Eventually.of_forall (fun x => by
        simpa [Real.norm_eq_abs] using hg x))
    have hreal : μ.real Set.univ = 1 := by
      simp [MeasureTheory.Measure.real]
    calc |∫ x, g x ∂μ| = ‖∫ x, g x ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ D * μ.real Set.univ := hnorm
      _ = D := by rw [hreal, mul_one]
  have hlocalMean_sub : ∀ t s : Vec d,
      localMean n mu t - localMean n mu s =
        (Real.sqrt (n : ℝ))⁻¹ • (t - s) := by
    intro t s
    unfold localMean
    rw [smul_sub]
    abel
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hc_pos : 0 < (Real.sqrt (n : ℝ))⁻¹ := inv_pos.mpr hsqrt_pos
  have hsqrt_ge_one : 1 ≤ Real.sqrt (n : ℝ) := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
    simpa using h
  have hc_le_one : (Real.sqrt (n : ℝ))⁻¹ ≤ 1 := by
    have hcy : (Real.sqrt (n : ℝ))⁻¹ * 1 ≤
        (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt_ge_one (le_of_lt hc_pos)
    simpa [inv_mul_cancel₀ (ne_of_gt hsqrt_pos)] using hcy
  have heuc_smul_le : ∀ (c : ℝ), 0 ≤ c → c ≤ 1 → ∀ x : Vec d,
      eucNorm (c • x) ≤ eucNorm x := by
    intro c hc0 hc1 x
    unfold eucNorm eucDot
    apply Real.sqrt_le_sqrt
    simp only [Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_le_sum
    intro i _
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    calc (c * x i) * (c * x i) = c ^ 2 * (x i * x i) := by ring
      _ ≤ 1 * (x i * x i) :=
          mul_le_mul_of_nonneg_right hc2 (mul_self_nonneg (x i))
      _ = x i * x i := one_mul _
  let eps1 : ℝ := eta / 2
  have heps1_pos : 0 < eps1 := by
    dsimp [eps1]
    linarith [heta]
  let eps2 : ℝ := eta / (2 * C)
  have heps2_pos : 0 < eps2 := by
    dsimp [eps2]
    exact div_pos heta (mul_pos (by norm_num) hC_pos)
  obtain ⟨r, hr_pos, hr_bound⟩ :=
    sample_measure_uniform_total_variation_ab518c1f
      d n hn mu M hM Sigma hSigma_symm hSigma_pd eps2 heps2_pos
  let A : ℝ := 2 * B
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (by norm_num) hB_nonneg
  let delta1 : ℝ := eps1 / (A + 1)
  have hdelta1_pos : 0 < delta1 := by
    dsimp [delta1]
    exact div_pos heps1_pos (by linarith)
  let delta : ℝ := min delta1 r
  have hdelta_pos : 0 < delta := lt_min hdelta1_pos hr_pos
  refine ⟨delta, hdelta_pos, ?_⟩
  intro s hs t ht hst pi
  let ut : Vec d := localMean n mu t
  let us : Vec d := localMean n mu s
  let Pt : Measure (Fin n → Vec d) := sampleMeasure n ut Sigma
  let Ps : Measure (Fin n → Vec d) := sampleMeasure n us Sigma
  let gt : (Fin n → Vec d) → ℝ := fun x =>
    supportFunction Omega ut - eucDot (pi.1 x).1 ut
  let gs : (Fin n → Vec d) → ℝ := fun x =>
    supportFunction Omega us - eucDot (pi.1 x).1 us
  have hut : ut ∈ Theta := ⟨t, ht, rfl⟩
  have hus : us ∈ Theta := ⟨s, hs, rfl⟩
  have hut_norm_le : eucNorm (ut - us) ≤ eucNorm (t - s) := by
    have hsub := hlocalMean_sub t s
    change eucNorm (localMean n mu t - localMean n mu s) ≤ eucNorm (t - s)
    rw [hsub]
    exact heuc_smul_le _ (le_of_lt hc_pos) hc_le_one (t - s)
  have huv_lt_r : eucNorm (ut - us) < r := by
    have hts_lt_r : eucNorm (t - s) < r :=
      lt_of_lt_of_le hst (min_le_right delta1 r)
    exact lt_of_le_of_lt hut_norm_le hts_lt_r
  let f : (Fin n → Vec d) → ℝ := fun x => gs x / C
  have hfmeas : Measurable f := by
    dsimp [f]
    exact (hmeas_F us pi).div_const C
  have hfbound : ∀ x : Fin n → Vec d, |f x| ≤ 1 := by
    intro x
    have hxC := hF_abs_bound us hus (pi.1 x).1 (pi.1 x).2
    dsimp [f]
    rw [abs_div, abs_of_pos hC_pos]
    exact (div_le_iff₀ hC_pos).mpr (by simpa [gs] using hxC)
  have hchild := hr_bound ut us ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩ huv_lt_r f hfmeas hfbound
  have hft : ∫ x, f x ∂Pt = (∫ x, gs x ∂Pt) / C := by
    dsimp [f]
    exact MeasureTheory.integral_div C gs
  have hfs : ∫ x, f x ∂Ps = (∫ x, gs x ∂Ps) / C := by
    dsimp [f]
    exact MeasureTheory.integral_div C gs
  have hchild_P : |(∫ x, f x ∂Pt) - (∫ x, f x ∂Ps)| < eps2 := by
    simpa [Pt, Ps] using hchild
  have hchild' : |(∫ x, gs x ∂Pt) / C - (∫ x, gs x ∂Ps) / C| < eps2 := by
    simpa [hft, hfs] using hchild_P
  have hchild'' : |(∫ x, gs x ∂Pt) - (∫ x, gs x ∂Ps)| / C < eps2 := by
    have hrew : (∫ x, gs x ∂Pt) / C - (∫ x, gs x ∂Ps) / C =
        ((∫ x, gs x ∂Pt) - (∫ x, gs x ∂Ps)) / C := by ring
    rw [hrew, abs_div, abs_of_pos hC_pos] at hchild'
    exact hchild'
  have hsecond : |(∫ x, gs x ∂Pt) - (∫ x, gs x ∂Ps)| < eps1 := by
    have hmul := (div_lt_iff₀ hC_pos).mp hchild''
    have hCeps2 : eps2 * C = eps1 := by
      dsimp [eps2, eps1]
      field_simp [ne_of_gt hC_pos]
    linarith
  have hfirst_base :
      |(∫ x, gt x ∂Pt) - (∫ x, gs x ∂Pt)| ≤ 2 * B * eucNorm (ut - us) := by
    have hgt_int : Integrable gt Pt :=
      hInt_bound ut hut Pt (hSampleProb ut) pi
    have hgs_int : Integrable gs Pt :=
      hInt_bound us hus Pt (hSampleProb ut) pi
    have hsub_int : ∫ x, gt x - gs x ∂Pt =
        (∫ x, gt x ∂Pt) - (∫ x, gs x ∂Pt) :=
      MeasureTheory.integral_sub hgt_int hgs_int
    rw [← hsub_int]
    apply hIntNormBound Pt (2 * B * eucNorm (ut - us)) (hSampleProb ut)
    intro x
    exact hF_diff ut us (pi.1 x).1 (pi.1 x).2
  have hfirst : |(∫ x, gt x ∂Pt) - (∫ x, gs x ∂Pt)| ≤
      A * eucNorm (t - s) := by
    have hcoef : 0 ≤ 2 * B := mul_nonneg (by norm_num) hB_nonneg
    have hnorm := mul_le_mul_of_nonneg_left hut_norm_le hcoef
    calc |(∫ x, gt x ∂Pt) - (∫ x, gs x ∂Pt)|
        ≤ 2 * B * eucNorm (ut - us) := hfirst_base
      _ ≤ 2 * B * eucNorm (t - s) := hnorm
      _ = A * eucNorm (t - s) := by dsimp [A]
  have hts_lt_delta1 : eucNorm (t - s) < delta1 :=
    lt_of_lt_of_le hst (min_le_left delta1 r)
  have hA1_pos : 0 < A + 1 := by linarith
  have hfirst_lt : |(∫ x, gt x ∂Pt) - (∫ x, gs x ∂Pt)| < eps1 := by
    have hmul1 : (A + 1) * eucNorm (t - s) < (A + 1) * delta1 :=
      mul_lt_mul_of_pos_left hts_lt_delta1 hA1_pos
    have hcancel : (A + 1) * delta1 = eps1 := by
      dsimp [delta1]
      field_simp [ne_of_gt hA1_pos]
    have hAd_le : A * eucNorm (t - s) ≤ (A + 1) * eucNorm (t - s) := by
      apply mul_le_mul_of_nonneg_right
      · linarith
      · exact heuc_nonneg _
    have hbound_lt : A * eucNorm (t - s) < eps1 := by linarith
    exact lt_of_le_of_lt hfirst hbound_lt
  have hfinal_lt : |(∫ x, gt x ∂Pt) - (∫ x, gs x ∂Ps)| < eta := by
    have htri : |(∫ x, gt x ∂Pt) - (∫ x, gs x ∂Ps)| ≤
        |(∫ x, gt x ∂Pt) - (∫ x, gs x ∂Pt)| +
          |(∫ x, gs x ∂Pt) - (∫ x, gs x ∂Ps)| := by
      have hrew : (∫ x, gt x ∂Pt) - (∫ x, gs x ∂Ps) =
          ((∫ x, gt x ∂Pt) - (∫ x, gs x ∂Pt)) +
            ((∫ x, gs x ∂Pt) - (∫ x, gs x ∂Ps)) := by ring
      rw [hrew]
      exact abs_add_le _ _
    calc |(∫ x, gt x ∂Pt) - (∫ x, gs x ∂Ps)|
        ≤ |(∫ x, gt x ∂Pt) - (∫ x, gs x ∂Pt)| +
            |(∫ x, gs x ∂Pt) - (∫ x, gs x ∂Ps)| := htri
      _ < eps1 + eps1 := add_lt_add hfirst_lt hsecond
      _ = eta := by dsimp [eps1]; ring
  exact hfinal_lt
  /- @proof-region region.target-node.session.88f68c71252aaf95 end -/

end Statlib.Imported

