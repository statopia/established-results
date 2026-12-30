import Lean
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Vocabulary
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Base
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ProvedNodes.Node_1367646876_01390ce1_b98a87b9
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ProvedNodes.Node_2911275999_a845ddc7_66ab29cb
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ProvedNodes.Node_62548603_089f1791_5a6f2ab7
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_5b9be9ff3e294584a0ce
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_e5bd168de5a04e059679
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_afe69378fa0f4f1fb43c

namespace PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22




open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41
open Efficiency41

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41

set_option autoImplicit false in
theorem sampling_fixed_upper_66ab454b : ∀ {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {p m : ℕ}
    (Theta : Set (Vec p)) (hopen : IsOpen Theta) (theta0 : Vec p) (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure X) (mu : Measure X) (density : Vec p → X → ℝ)
    (hdensity : ∀ theta : Vec p, theta ∈ Theta →
      Measurable (density theta) ∧ (∀ᵐ x ∂mu, 0 ≤ density theta x) ∧
        (P theta : Measure X) = mu.withDensity (fun x : X => ENNReal.ofReal (density theta x)))
    (score : X → Vec p) (hscore : Measurable score)
    (hscoreL2 : MemLp score 2 (P theta0 : Measure X))
    (hdqm : DQM mu density Theta theta0 score)
    (hFisher : (fisher (P theta0 : Measure X) score).PosDef)
    (psi : Vec p → Vec m) (J : Vec p →L[ℝ] Vec m)
    (hJ : HasFDerivWithinAt psi J Theta theta0)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (epsilon delta : ℕ → ℝ)
    (hprivacy : ∀ n : ℕ, 0 < n → 0 ≤ epsilon n ∧ delta n ∈ Set.Ico (0 : ℝ) 1)
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (hgamma : Tendsto (fun n : ℕ => gamma (epsilon n) (delta n)) atTop (𝓝 0))
    (htau : Tendsto (tau epsilon delta) atTop atTop)
    (hkappaLimit : Tendsto (kappaSeq epsilon delta) atTop (𝓝 kappa))
    (hlambdaLimit : Tendsto (lambdaSeq epsilon delta) atTop (𝓝 (⊤ : ℝ≥0∞)))
    (R : ℝ) (hR : 0 < R) (a : ℝ) (ha : 0 < a),
    let P0 : Measure X := (P theta0 : Measure X)
    let scale : ℕ → ℝ := sigma epsilon delta
    let q : Vec p → ℝ := qZero P0 score
    let window : ℕ → Set (Vec p) := fun n => neighborhood theta0 q (scale n) R
    let Jmat := derivativeMatrix J
    ∃ (part : PositivePartition P0) (M : (n : ℕ) → Kernel (Fin n → X) (Vec m)),
      (∀ n : ℕ, 0 < n → Private (epsilon n) (delta n) (M n) ∧ UsesCounts part (M n)) ∧
      Filter.limsup (fun n : ℕ =>
        ENNReal.ofReal ((scale n ^ 2)⁻¹) *
          (⨆ theta : {theta : Vec p // theta ∈ window n}, risk P psi W (M n) theta.val))
        atTop ≤ ENNReal.ofReal (Matrix.trace (W * Jmat * (fisher P0 score)⁻¹ * Jmat.transpose) + a) := by
  /- @proof-region region.target-node.session.30f9131968866555 begin -/
  intro X _ _ p m Theta hopen theta0 hzero P mu density hdensity score hscore hscoreL2 hdqm hFisher psi J hJ W hW epsilon delta hprivacy kappa hkappa hgamma htau hkappaLimit hlambdaLimit R hR a ha
  dsimp only
  let P0 : Measure X := (P theta0 : Measure X)
  let scale : ℕ → ℝ := sigma epsilon delta
  let q : Vec p → ℝ := qZero P0 score
  let window : ℕ → Set (Vec p) := fun n => neighborhood theta0 q (scale n) R
  let Jmat := derivativeMatrix J
  change ∃ (part : PositivePartition P0) (M : (n : ℕ) → Kernel (Fin n → X) (Vec m)),
    (∀ n : ℕ, 0 < n → Private (epsilon n) (delta n) (M n) ∧ UsesCounts part (M n)) ∧
    Filter.limsup (fun n : ℕ => ENNReal.ofReal ((scale n ^ 2)⁻¹) *
      (⨆ theta : {theta : Vec p // theta ∈ window n}, risk P psi W (M n) theta.val)) atTop ≤
      ENNReal.ofReal (Matrix.trace (W * Jmat * (fisher P0 score)⁻¹ * Jmat.transpose) + a)
  obtain ⟨hdensInt, htangentInt, hL1, hcenter, _, hq, hcompact⟩ :=
    first_order_dqm_01390ce1 Theta hopen theta0 hzero P mu density hdensity score hscore hscoreL2 hdqm hFisher
  obtain ⟨parts, _, _, hinfo, _, hinfoLim, hinfoPD⟩ :=
    PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported.paper_156c0183d48647038cb71783d616c931
      Theta hopen theta0 hzero P mu density hdensity score hscore hscoreL2 hdqm hFisher
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hnpos : ∀ᶠ n : ℕ in atTop, 0 < n := Filter.eventually_gt_atTop 0
  have htauPos : ∀ᶠ n in atTop, 0 < tau epsilon delta n := htau.eventually_gt_atTop 0
  have hgammaPos : ∀ᶠ n in atTop, 0 < gamma (epsilon n) (delta n) := by
    filter_upwards [htauPos, hnpos] with n hnτ hn0
    change 0 < (n : ℝ) * gamma (epsilon n) (delta n) at hnτ
    exact pos_of_mul_pos_right hnτ (by positivity)
  have hscalePos : ∀ n : ℕ, 0 < n → 0 < scale n := by
    intro n hn0
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn0
    exact Real.sqrt_pos_of_pos (add_pos_of_pos_of_nonneg (inv_pos.mpr hnreal) (by positivity))
  have hscaleSq : ∀ n : ℕ, scale n ^ 2 = (n : ℝ)⁻¹ + ((tau epsilon delta n) ^ 2)⁻¹ := by
    intro n
    exact Real.sq_sqrt (by positivity)
  have hscaleLim : Tendsto scale atTop (𝓝 0) := by
    have hni := tendsto_inv_atTop_zero.comp hn
    have hti := tendsto_inv_atTop_zero.comp htau
    have hsum : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ + ((tau epsilon delta n) ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, inv_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
        hni.add (hti.pow 2)
    simpa [scale, sigma, Function.comp_def] using (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsum
  have hLambdaReal : Tendsto (fun n : ℕ => (n : ℝ) * gamma (epsilon n) (delta n) ^ 2) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    let c : NNReal := ⟨max b 0, le_max_right _ _⟩
    filter_upwards [ENNReal.tendsto_nhds_top_iff_nnreal.mp hlambdaLimit c] with n hnl
    rw [← ENNReal.ofReal_coe_nnreal (p := c)] at hnl
    change ENNReal.ofReal (max b 0) < ENNReal.ofReal ((n : ℝ) * gamma (epsilon n) (delta n) ^ 2) at hnl
    have hpos : 0 < (n : ℝ) * gamma (epsilon n) (delta n) ^ 2 := by
      by_contra! h
      simpa [ENNReal.ofReal_eq_zero.mpr h] using hnl
    exact (le_max_left b 0).trans (((ENNReal.ofReal_lt_ofReal_iff hpos).mp hnl).le)
  have hscaleLower : ∀ n : ℕ, 0 < n → 1 ≤ (n : ℝ) * scale n ^ 2 := by
    intro n hn0
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn0
    rw [hscaleSq, mul_add, mul_inv_cancel₀ hnreal.ne']
    exact le_add_of_nonneg_right (by positivity)
  have hshiftSmall (s : Set (Vec p)) (hs : s ∈ 𝓝 (0 : Vec p)) :
      ∀ᶠ n in atTop, ∀ h : Vec p, q h ≤ R → scale n • h ∈ s := by
    obtain ⟨c, C, hc, hC, hbounds⟩ := hq
    obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp hs
    have hB : 0 < R / c := div_pos hR hc
    filter_upwards [hscaleLim.eventually_lt_const (div_pos hd hB), hnpos] with n hnd hn0
    intro h hh
    have hnorm : ‖h‖ ≤ R / c := (le_div_iff₀ hc).2 (by
      rw [mul_comm]
      exact (hbounds h).1.trans hh)
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hscalePos n hn0)]
    exact (mul_le_mul_of_nonneg_left hnorm (hscalePos n hn0).le).trans_lt ((lt_div_iff₀ hB).mp hnd)
  have hTheta0 : {t : Vec p | theta0 + t ∈ Theta} ∈ 𝓝 (0 : Vec p) := by
    have hc : Continuous (fun t : Vec p => theta0 + t) := continuous_const.add continuous_id
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hopen.mem_nhds hzero)
  have hL1' : Asymptotics.IsLittleO (𝓝 (0 : Vec p))
      (fun t : Vec p => ∫ x, |density (theta0 + t) x - density theta0 x -
        scoreEval score t x * density theta0 x| ∂mu) (fun t : Vec p => t) := by
    simpa only [nhdsWithin_eq_nhds.mpr hTheta0] using hL1
  have hpsi' : Asymptotics.IsLittleO (𝓝 (0 : Vec p))
      (fun t : Vec p => psi (theta0 + t) - psi theta0 - J t) (fun t : Vec p => t) :=
    hasFDerivAt_iff_isLittleO_nhds_zero.mp (hJ.hasFDerivAt (hopen.mem_nhds hzero))
  let I0 := fisher P0 score
  let info := fun j => PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported.ScorePartitions.partitionInformation (parts j) score
  let benchmark : Matrix (Fin p) (Fin p) ℝ → ℝ := fun I => Matrix.trace (W * Jmat * I⁻¹ * Jmat.transpose)
  have hinfoT : Tendsto info atTop (𝓝 I0) := hinfoLim
  have hdet : I0.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det (A := I0)).mp hFisher.isUnit).ne_zero
  have hinvT : Tendsto (fun j => (info j)⁻¹) atTop (𝓝 I0⁻¹) := by
    have hd := (continuous_id.matrix_det.tendsto I0).comp hinfoT
    have hadj := (continuous_id.matrix_adjugate.tendsto I0).comp hinfoT
    simpa only [Function.comp_apply, id_eq, Matrix.inv_def, Ring.inverse_eq_inv] using
      (hd.inv₀ hdet).smul hadj
  have hbenchT : Tendsto (fun j => benchmark (info j)) atTop (𝓝 (benchmark I0)) := by
    have hcont : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ => Matrix.trace (W * Jmat * A * Jmat.transpose)) :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_trace
    exact (hcont.tendsto I0⁻¹).comp hinvT
  obtain ⟨j, hjPD, hjbound⟩ := (hinfoPD.and (hbenchT.eventually_lt_const (show benchmark I0 < benchmark I0 + a / 2 by linarith))).exists
  let part : PositivePartition P0 :=
    ⟨(parts j).size, (parts j).label, (parts j).measurable_label, (parts j).positive⟩
  let I := info j
  have hI : I.PosDef := hjPD
  let A := Jmat * I⁻¹
  let v : Fin part.size → Vec m := fun k =>
    (WithLp.equiv 2 (Fin m → ℝ)).symm (A.mulVec (fun i =>
      (P0.real (part.label ⁻¹' {k}))⁻¹ * ∫ x in part.label ⁻¹' {k}, score x i ∂P0))
  obtain ⟨r, nu, M, hrnonneg, hr, heta, hnu, hnuMean, hMarkov, hpriv, hM⟩ :=
    calibrated_partition_mean_kernel_089f1791 P0 part v (psi theta0) epsilon delta hprivacy
      kappa hkappa hgamma hgammaPos hkappaLimit
  refine ⟨part, M, hpriv, ?_⟩
  let eta : ℕ → ℝ := fun n => r n * gamma (epsilon n) (delta n)
  let f : X → Vec m := fun x => v (part.label x)
  let Q : Vec m → ℝ := fun u => ∑ i : Fin m, u i * (∑ j : Fin m, W i j * u j)
  have hf : Measurable f := (measurable_of_finite v).comp part.measurable_label
  have hQnonneg (u : Vec m) : 0 ≤ Q u := by
    simpa [Q, dotProduct, Matrix.mulVec] using hW.posSemidef.dotProduct_mulVec_nonneg (fun i => u i)
  have hnuMoment : (∫⁻ z : Vec m, ENNReal.ofReal (‖z‖ ^ (2 : ℕ)) ∂(nu : Measure (Vec m))) < ⊤ := by
    have ht := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)).mp hnu.2
    simpa only [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm, ENNReal.toReal_ofNat,
      ENNReal.rpow_two] using ht
  have hfBound (x : X) : ‖f x‖ ≤ ∑ k : Fin part.size, ‖v k‖ :=
    Finset.single_le_sum (fun k _ => norm_nonneg (v k)) (Finset.mem_univ (part.label x))
  have hfMoment (θ : Vec p) : (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ (2 : ℕ)) ∂(P θ : Measure X)) < ⊤ := by
    calc
      _ ≤ ∫⁻ _ : X, ENNReal.ofReal ((∑ k : Fin part.size, ‖v k‖) ^ (2 : ℕ)) ∂(P θ : Measure X) :=
        lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hfBound x) _))
      _ < ⊤ := by simp
  have hRisk : ∀ᶠ n in atTop, ∀ θ : Vec p,
      risk P psi W (M n) θ ≤ ENNReal.ofReal
        (Q (psi theta0 + (∫ x, f x ∂(P θ : Measure X)) - psi θ) +
          (n : ℝ)⁻¹ * (∫ x, Q (f x) ∂(P θ : Measure X)) +
          ((n : ℝ) * eta n)⁻¹ ^ (2 : ℕ) * (∫ z, Q z ∂(nu : Measure (Vec m)))) := by
    filter_upwards [hnpos, hM] with n hn0 hnM
    intro θ
    exact additive_sample_mean_quadratic_risk_a845ddc7 hn0 (P θ : Measure X) f hf (hfMoment θ)
      (nu : Measure (Vec m)) hnuMoment hnuMean (psi theta0) (psi θ) ((n : ℝ) * eta n)⁻¹ W hW (M n) hnM
  have hEtaT : Tendsto (fun n : ℕ => (n : ℝ) * eta n * scale n) atTop atTop := by
    have hsqrt := Real.tendsto_sqrt_atTop.comp hLambdaReal
    have ht := hr.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) hsqrt
    refine tendsto_atTop_mono' atTop ?_ ht
    filter_upwards [hgammaPos, hnpos] with n hγ hn0
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn0
    have hG : 0 ≤ gamma (epsilon n) (delta n) := hγ.le
    have hS : 0 ≤ scale n := (hscalePos n hn0).le
    have hcmp : Real.sqrt ((n : ℝ) * gamma (epsilon n) (delta n) ^ 2) ≤
        (n : ℝ) * gamma (epsilon n) (delta n) * scale n := by
      have hnon : 0 ≤ (n : ℝ) * gamma (epsilon n) (delta n) * scale n := by positivity
      have hsq : (n : ℝ) * gamma (epsilon n) (delta n) ^ 2 ≤
          ((n : ℝ) * gamma (epsilon n) (delta n) * scale n) ^ 2 := by
        calc
          _ = ((n : ℝ) * gamma (epsilon n) (delta n) ^ 2) * 1 := by ring
          _ ≤ ((n : ℝ) * gamma (epsilon n) (delta n) ^ 2) * ((n : ℝ) * scale n ^ 2) :=
            mul_le_mul_of_nonneg_left (hscaleLower n hn0) (by positivity)
          _ = _ := by ring
      simpa [Real.sqrt_sq hnon] using Real.sqrt_le_sqrt hsq
    change r n * Real.sqrt ((n : ℝ) * gamma (epsilon n) (delta n) ^ 2) ≤ _
    calc
      _ ≤ r n * ((n : ℝ) * gamma (epsilon n) (delta n) * scale n) :=
        mul_le_mul_of_nonneg_left hcmp (hrnonneg n)
      _ = _ := by simp only [eta]; ring
  let cell : Fin part.size → Set X := fun k => part.label ⁻¹' {k}
  let prob : Vec p → Fin part.size → ℝ := fun θ k => (P θ : Measure X).real (cell k)
  let meanScore : Fin part.size → Fin p → ℝ := fun k i =>
    (prob theta0 k)⁻¹ * ∫ x in cell k, score x i ∂P0
  let B : Matrix (Fin part.size) (Fin p) ℝ := fun k i => ∫ x in cell k, score x i ∂P0
  have hcell (k : Fin part.size) : MeasurableSet (cell k) :=
    part.measurable_label (measurableSet_singleton k)
  have hcellPair : Pairwise (Function.onFun Disjoint cell) := by
    intro k l hkl
    refine Set.disjoint_left.mpr (fun x hx hy => hkl ?_)
    exact (show part.label x = k from hx).symm.trans (show part.label x = l from hy)
  have hcellCover : (⋃ k, cell k) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mpr ⟨part.label x, rfl⟩
  have hsumCell {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {ρ : Measure X} {g : X → E} (hg : Integrable g ρ) :
      (∫ x, g x ∂ρ) = ∑ k, ∫ x in cell k, g x ∂ρ := by
    simpa only [hcellCover, Measure.restrict_univ] using
      integral_iUnion_fintype hcell hcellPair (fun k => hg.integrableOn (s := cell k))
  have hprobPos (k : Fin part.size) : 0 < prob theta0 k := part.positive k
  have hprobB (k : Fin part.size) (i : Fin p) : prob theta0 k * meanScore k i = B k i := by
    dsimp only [meanScore, B]
    rw [← mul_assoc, mul_inv_cancel₀ (hprobPos k).ne', one_mul]
  have hscoreInt (i : Fin p) : Integrable (fun x => score x i) P0 ∧
      (∫ x, score x i ∂P0) = 0 := by
    have heval : scoreEval score (EuclideanSpace.single i (1 : ℝ)) = fun x => score x i := by
      funext x
      unfold scoreEval
      simp only [EuclideanSpace.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    rw [← heval]
    exact hcenter (EuclideanSpace.single i (1 : ℝ))
  have hBcenter (i : Fin p) : ∑ k, B k i = 0 :=
    (hsumCell (hscoreInt i).1).symm.trans (hscoreInt i).2
  let S : Matrix (Fin part.size) (Fin p) ℝ := meanScore
  let V : Matrix (Fin m) (Fin part.size) ℝ := fun i k => v k i
  have hV : V = A * S.transpose := by
    ext i k
    rfl
  have hIform : I = S.transpose * B := by
    unfold I info PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported.ScorePartitions.partitionInformation
    ext i l
    rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    change (B k i * (prob theta0 k)⁻¹) * B k l = S k i * B k l
    simp only [S, meanScore, B, mul_comm ((prob theta0 k)⁻¹) (∫ x in cell k, score x i ∂P0)]
  have hVB : V * B = Jmat := by
    have hinv := Matrix.nonsing_inv_mul I ((Matrix.isUnit_iff_isUnit_det (A := I)).mp hI.isUnit)
    rw [hV, Matrix.mul_assoc, ← hIform]
    simp [A, Matrix.mul_assoc, hinv]
  have hcoords (t : Vec p) (i : Fin m) : (J t) i = (Jmat.mulVec (fun j => t j)) i := by
    have ht : (∑ k : Fin p, t k • EuclideanSpace.single k (1 : ℝ)) = t := by
      ext k
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, EuclideanSpace.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    conv_lhs => rw [← ht, map_sum]
    simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, derivativeMatrix, Jmat, Matrix.mulVec, dotProduct, mul_comm]
  have hprobD (θ : Vec p) (hθ : θ ∈ Theta) (k : Fin part.size) :
      prob θ k = ∫ x in cell k, density θ x ∂mu := by
    obtain ⟨_, hnon, heq⟩ := hdensity θ hθ
    change (P θ : Measure X).real (cell k) = _
    unfold Measure.real
    rw [heq, withDensity_apply _ (hcell k),
      ← ofReal_integral_eq_lintegral_ofReal (hdensInt θ hθ).integrableOn (ae_restrict_of_ae hnon),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hnon))]
  have hpartTangent (t : Vec p) (k : Fin part.size) :
      (∫ x in cell k, scoreEval score t x * density theta0 x ∂mu) =
      (B.mulVec (fun i => t i)) k := by
    have hconvert : (∫ x in cell k, scoreEval score t x ∂P0) =
        ∫ x in cell k, scoreEval score t x * density theta0 x ∂mu := by
      obtain ⟨hm, hnon, heq⟩ := hdensity theta0 hzero
      change (∫ x in cell k, scoreEval score t x ∂(P theta0 : Measure X)) = _
      rw [heq]
      change (∫ x in cell k, scoreEval score t x ∂mu.withDensity (fun x => ↑(density theta0 x).toNNReal)) = _
      rw [setIntegral_withDensity_eq_setIntegral_smul hm.real_toNNReal _ (hcell k)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (s := cell k) hnon] with x hx
      simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hx, mul_comm]
    rw [← hconvert]
    change (∫ x in cell k, ∑ i : Fin p, t i * score x i ∂P0) = _
    rw [integral_finset_sum Finset.univ (fun i _ => ((hscoreInt i).1.const_mul (t i)).integrableOn)]
    simp only [integral_const_mul, Matrix.mulVec, dotProduct, B, mul_comm]
  let rem : Vec p → X → ℝ := fun t x => density (theta0 + t) x - density theta0 x -
    scoreEval score t x * density theta0 x
  have hprobRem (t : Vec p) (ht : theta0 + t ∈ Theta) (k : Fin part.size) :
      |prob (theta0 + t) k - prob theta0 k - (B.mulVec (fun i => t i)) k| ≤
        ∫ x, |rem t x| ∂mu := by
    have hrem : Integrable (rem t) mu := ((hdensInt _ ht).sub (hdensInt _ hzero)).sub (htangentInt t)
    have heq : prob (theta0 + t) k - prob theta0 k - (B.mulVec (fun i => t i)) k =
        ∫ x in cell k, rem t x ∂mu := by
      rw [hprobD _ ht, hprobD _ hzero, ← hpartTangent]
      have hsub : Integrable (fun x => density (theta0 + t) x - density theta0 x) (mu.restrict (cell k)) :=
        ((hdensInt _ ht).sub (hdensInt _ hzero)).integrableOn
      symm
      calc
        (∫ x in cell k, rem t x ∂mu) =
            (∫ x in cell k, density (theta0 + t) x - density theta0 x ∂mu) -
              (∫ x in cell k, scoreEval score t x * density theta0 x ∂mu) :=
          integral_sub hsub (htangentInt t).integrableOn
        _ = _ := by rw [integral_sub (hdensInt _ ht).integrableOn (hdensInt _ hzero).integrableOn]
    rw [heq, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (by
      simp only [Real.norm_eq_abs]
      exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall (fun x => abs_nonneg _)) hrem.abs)
  have hsumValues {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (ρ : Measure X) [IsFiniteMeasure ρ] (w : Fin part.size → E) :
      (∫ x, w (part.label x) ∂ρ) = ∑ k, ρ.real (cell k) • w k := by
    have hconst (k : Fin part.size) : Set.EqOn (fun x => w (part.label x)) (fun _ => w k) (cell k) := by
      intro x hx
      exact congrArg w (show part.label x = k from hx)
    have hInt (k : Fin part.size) : IntegrableOn (fun x => w (part.label x)) (cell k) ρ :=
      (integrable_const (w k)).congr ((ae_restrict_mem (hcell k)).mono (fun x hx => (hconst k hx).symm))
    calc
      _ = ∑ k, ∫ x in cell k, w (part.label x) ∂ρ := by
        simpa only [hcellCover, Measure.restrict_univ] using integral_iUnion_fintype hcell hcellPair hInt
      _ = _ := Finset.sum_congr rfl (fun k _ =>
        (setIntegral_congr_fun (hcell k) (hconst k)).trans (setIntegral_const (w k)))
  let evalV : (Fin part.size → ℝ) → Vec m := fun y => ∑ k, y k • v k
  have hevalV (y : Fin part.size → ℝ) (i : Fin m) : (evalV y) i = V.mulVec y i := by
    simp only [evalV, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, V, mul_comm]
  have hVcenter : evalV (prob theta0) = 0 := by
    ext i
    rw [hevalV, hV, ← Matrix.mulVec_mulVec]
    have hs : S.transpose.mulVec (prob theta0) = 0 := by
      funext l
      change (∑ k, meanScore k l * prob theta0 k) = 0
      rw [← hBcenter l]
      exact Finset.sum_congr rfl (fun k _ => (mul_comm _ _).trans (hprobB k l))
    rw [hs]
    simp
  have hVtangent (t : Vec p) : evalV (B.mulVec (fun i => t i)) = J t := by
    ext i
    rw [hevalV, Matrix.mulVec_mulVec, hVB, hcoords]
  let D := Matrix.diagonal (prob theta0)
  have hB : D * S = B := by
    ext k i
    rw [Matrix.diagonal_mul]
    exact hprobB k i
  have hVV : V * D * V.transpose = Jmat * I⁻¹ * Jmat.transpose := by
    have hIsym : I.transpose = I := by
      ext i l
      simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_id_of_comm] using
        congrFun (congrFun hI.isHermitian.eq i) l
    have hinv := Matrix.nonsing_inv_mul I ((Matrix.isUnit_iff_isUnit_det (A := I)).mp hI.isUnit)
    rw [hV, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      _ = A * (S.transpose * (D * S)) * A.transpose := by simp only [Matrix.mul_assoc]
      _ = A * I * A.transpose := by rw [hB, ← hIform]
      _ = _ := by simp [A, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hIsym, Matrix.mul_assoc, hinv]
  let second : Vec p → ℝ := fun θ => ∫ x, Q (f x) ∂(P θ : Measure X)
  have hsecond θ : second θ = ∑ k, prob θ k * Q (v k) := by
    exact hsumValues (P θ : Measure X) (fun k => Q (v k))
  have hsecond0 : second theta0 = benchmark I := by
    rw [hsecond]
    change _ = (W * Jmat * I⁻¹ * Jmat.transpose).trace
    rw [Matrix.mul_assoc W Jmat, Matrix.mul_assoc W (Jmat * I⁻¹), ← hVV]
    have hAssoc : W * (V * D * V.transpose) = (W * V * D) * V.transpose := by
      simp only [Matrix.mul_assoc]
    rw [hAssoc]
    change (∑ k, prob theta0 k * Q (v k)) = ∑ i, ((W * V * D) * V.transpose) i i
    have hdiag (i : Fin m) (k : Fin part.size) : (W * V * D) i k = (W * V) i k * prob theta0 k :=
      Matrix.mul_diagonal (prob theta0) (W * V) i k
    simp only [Q, Matrix.mul_apply (M := W * V * D) (N := V.transpose), hdiag,
      Matrix.transpose_apply, Matrix.mul_apply (M := W) (N := V), V, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  let L : ℝ := ∑ k : Fin part.size, ‖v k‖
  have hLnon : 0 ≤ L := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hmeanErr (t : Vec p) (ht : theta0 + t ∈ Theta) :
      ‖(∫ x, f x ∂(P (theta0 + t) : Measure X)) - J t‖ ≤ L * (∫ x, |rem t x| ∂mu) := by
    have hsum : (∫ x, f x ∂(P (theta0 + t) : Measure X)) - J t =
        ∑ k, (prob (theta0 + t) k - prob theta0 k - (B.mulVec (fun i => t i)) k) • v k := by
      calc
        _ = evalV (prob (theta0 + t)) - evalV (prob theta0) - evalV (B.mulVec (fun i => t i)) := by
          rw [hVcenter, sub_zero, hVtangent]
          congr 1
          exact hsumValues (P (theta0 + t) : Measure X) v
        _ = _ := by simp only [evalV, sub_smul, Finset.sum_sub_distrib]
    rw [hsum]
    refine (norm_sum_le _ _).trans ?_
    dsimp only [L]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    rw [norm_smul, Real.norm_eq_abs, mul_comm ‖v k‖]
    exact mul_le_mul_of_nonneg_right (hprobRem t ht k) (norm_nonneg _)
  let bias : Vec p → Vec m := fun t => psi theta0 + (∫ x, f x ∂(P (theta0 + t) : Measure X)) - psi (theta0 + t)
  have hbiasLittle (e : ℝ) (he : 0 < e) : ∀ᶠ t in 𝓝 (0 : Vec p), ‖bias t‖ ≤ e * ‖t‖ := by
    have hc : 0 < e / (2 * (L + 1)) := by positivity
    filter_upwards [hTheta0, hL1'.def hc, hpsi'.def (half_pos he)] with t ht hrem htarget
    have ht' : theta0 + t ∈ Theta := ht
    have hrem' : (∫ x, |rem t x| ∂mu) ≤ (e / (2 * (L + 1))) * ‖t‖ := by
      exact (le_abs_self _).trans hrem
    have herr : L * (∫ x, |rem t x| ∂mu) ≤ (e / 2) * ‖t‖ := by
      apply (mul_le_mul_of_nonneg_left hrem' hLnon).trans
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [← mul_div_assoc, div_le_iff₀ (show 0 < 2 * (L + 1) by positivity)]
      nlinarith
    have hsplit : bias t = ((∫ x, f x ∂(P (theta0 + t) : Measure X)) - J t) -
        (psi (theta0 + t) - psi theta0 - J t) := by
      dsimp only [bias]
      abel
    rw [hsplit]
    calc
      _ ≤ ‖(∫ x, f x ∂(P (theta0 + t) : Measure X)) - J t‖ +
          ‖psi (theta0 + t) - psi theta0 - J t‖ := norm_sub_le _ _
      _ ≤ (e / 2) * ‖t‖ + (e / 2) * ‖t‖ := add_le_add ((hmeanErr t ht').trans herr) htarget
      _ = _ := by ring
  have hprobCont (k : Fin part.size) : Tendsto (fun t : Vec p => prob (theta0 + t) k) (𝓝 0) (𝓝 (prob theta0 k)) := by
    have hremT : Tendsto (fun t : Vec p => ∫ x, |rem t x| ∂mu) (𝓝 0) (𝓝 0) := by
      apply squeeze_zero'
      · exact Eventually.of_forall (fun _ => integral_nonneg (fun _ => abs_nonneg _))
      · filter_upwards [hL1'.def (by norm_num : (0 : ℝ) < 1)] with t ht
        exact (le_abs_self _).trans (by simpa only [one_mul] using ht)
      · simpa using (continuous_id.norm.tendsto (0 : Vec p))
    have hrow : Continuous (fun t : Vec p => (B.mulVec (fun i => t i)) k) := by
      unfold Matrix.mulVec dotProduct
      fun_prop
    have hrowT : Tendsto (fun t : Vec p => ‖(B.mulVec (fun i => t i)) k‖) (𝓝 0) (𝓝 0) := by
      simpa [Matrix.mulVec, dotProduct] using hrow.norm.tendsto (0 : Vec p)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ (by simpa using hremT.add hrowT)
    filter_upwards [hTheta0] with t ht
    calc
      ‖prob (theta0 + t) k - prob theta0 k‖ ≤
          ‖prob (theta0 + t) k - prob theta0 k - (B.mulVec (fun i => t i)) k‖ +
            ‖(B.mulVec (fun i => t i)) k‖ := by
        conv_lhs => rw [← sub_add_cancel (prob (theta0 + t) k - prob theta0 k) ((B.mulVec (fun i => t i)) k)]
        exact norm_add_le _ _
      _ ≤ (∫ x, |rem t x| ∂mu) + ‖(B.mulVec (fun i => t i)) k‖ :=
        add_le_add (by simpa only [Real.norm_eq_abs] using hprobRem t ht k) le_rfl
  have hsecondT : Tendsto (fun t : Vec p => second (theta0 + t)) (𝓝 0) (𝓝 (second theta0)) := by
    simp only [hsecond]
    have hfin (s : Finset (Fin part.size)) : Tendsto (fun t : Vec p => ∑ k ∈ s, prob (theta0 + t) k * Q (v k))
        (𝓝 0) (𝓝 (∑ k ∈ s, prob theta0 k * Q (v k))) := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
      | @insert k s hk ih =>
        simpa only [Finset.sum_insert hk] using ((hprobCont k).mul tendsto_const_nhds).add ih
    exact hfin Finset.univ
  have hsecondBound : ∀ᶠ n in atTop, ∀ h : Vec p, q h ≤ R →
      second (theta0 + scale n • h) ≤ benchmark I + a / 6 :=
    hshiftSmall _ (hsecondT.eventually_le_const (by rw [hsecond0]; linarith))
  let KQ : ℝ := ∑ i : Fin m, ∑ j : Fin m, |W i j|
  have hKQ : 0 ≤ KQ := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hQbound (u : Vec m) : Q u ≤ KQ * ‖u‖ ^ 2 := by
    dsimp only [Q, KQ]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro k _
    have hi : |u i| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
    have hk : |u k| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u k
    calc
      _ ≤ |u i * (W i k * u k)| := le_abs_self _
      _ = |W i k| * (|u i| * |u k|) := by simp only [abs_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [pow_two] using mul_le_mul hi hk (abs_nonneg _) (norm_nonneg u)) (abs_nonneg _)
  have hbiasBound : ∀ᶠ n in atTop, ∀ h : Vec p, q h ≤ R →
      (scale n ^ 2)⁻¹ * Q (bias (scale n • h)) ≤ a / 6 := by
    obtain ⟨c, C, hc, hC, hbounds⟩ := hq
    let B0 := R / c
    have hB0 : 0 < B0 := div_pos hR hc
    let d : ℝ := Real.sqrt (a / (6 * (KQ + 1)))
    have hd : 0 < d := Real.sqrt_pos_of_pos (by positivity)
    have hd2 : d ^ 2 = a / (6 * (KQ + 1)) := Real.sq_sqrt (by positivity)
    have hsmall := hshiftSmall {t : Vec p | ‖bias t‖ ≤ (d / B0) * ‖t‖} (hbiasLittle _ (div_pos hd hB0))
    filter_upwards [hnpos, hsmall] with n hn0 hsm
    intro h hh
    have hs := hscalePos n hn0
    have hhB : ‖h‖ ≤ B0 := (le_div_iff₀ hc).2 (by rw [mul_comm]; exact (hbounds h).1.trans hh)
    have ht : ‖bias (scale n • h)‖ ≤ d * scale n := by
      have hmain : ‖bias (scale n • h)‖ ≤ (d / B0) * ‖scale n • h‖ := hsm h hh
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hmain
      calc
        _ ≤ (d / B0) * (scale n * B0) := hmain.trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhB hs.le) (by positivity))
        _ = _ := by field_simp [hB0.ne']
    have hq' : Q (bias (scale n • h)) ≤ KQ * (d * scale n) ^ 2 :=
      (hQbound _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2) hKQ)
    calc
      _ ≤ (scale n ^ 2)⁻¹ * (KQ * (d * scale n) ^ 2) := mul_le_mul_of_nonneg_left hq' (by positivity)
      _ = KQ * d ^ 2 := by field_simp [hs.ne']
      _ ≤ a / 6 := by
        rw [hd2, ← mul_div_assoc, div_le_iff₀ (show 0 < 6 * (KQ + 1) by positivity)]
        nlinarith
  let noise : ℝ := ∫ z, Q z ∂(nu : Measure (Vec m))
  have hnoiseBound : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) * eta n * scale n)⁻¹ ^ (2 : ℕ) * noise ≤ a / 6 := by
    have hT := (tendsto_inv_atTop_zero.comp hEtaT).pow 2 |>.mul (tendsto_const_nhds (x := noise))
    have hT' : Tendsto (fun n : ℕ => ((n : ℝ) * eta n * scale n)⁻¹ ^ (2 : ℕ) * noise) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using hT
    exact hT'.eventually_le_const (by positivity)
  refine Filter.limsup_le_of_le Filter.isCobounded_le_of_bot ?_
  filter_upwards [hnpos, hRisk, hbiasBound, hsecondBound, hnoiseBound] with n hn0 hnRisk hnBias hnSecond hnNoise
  rw [ENNReal.mul_iSup]
  apply iSup_le
  intro θ
  obtain ⟨h, hh, heq⟩ := θ.property
  have hθ : theta0 + scale n • h = θ.val := heq
  have hqR : q h ≤ R := hh
  rw [← hθ]
  let t : Vec p := scale n • h
  let s : ℝ := scale n
  let N : ℝ := n
  have hsn : 0 < s := hscalePos n hn0
  have hN : 0 < N := by
    change 0 < (n : ℝ)
    exact_mod_cast hn0
  have hss : 0 ≤ (s ^ 2)⁻¹ := by positivity
  have hsecondNon : 0 ≤ second (theta0 + t) := integral_nonneg (fun x => hQnonneg (f x))
  have hsample : (s ^ 2)⁻¹ * (N⁻¹ * second (theta0 + t)) ≤ benchmark I + a / 6 := by
    have hinv : (s ^ 2)⁻¹ * N⁻¹ ≤ 1 := by
      rw [← mul_inv]
      apply (inv_le_one₀ (show 0 < s ^ 2 * N by positivity)).2
      rw [mul_comm]
      exact hscaleLower n hn0
    calc
      _ = ((s ^ 2)⁻¹ * N⁻¹) * second (theta0 + t) := by ring
      _ ≤ 1 * second (theta0 + t) := mul_le_mul_of_nonneg_right hinv hsecondNon
      _ ≤ _ := by simpa only [one_mul] using hnSecond h hqR
  have hb : (s ^ 2)⁻¹ * Q (bias t) ≤ a / 6 := hnBias h hqR
  have hz : (s ^ 2)⁻¹ * ((N * eta n)⁻¹ ^ (2 : ℕ) * noise) ≤ a / 6 := by
    calc
      _ = ((N * eta n * s)⁻¹ ^ (2 : ℕ)) * noise := by
        simp only [mul_inv, mul_pow, inv_pow]
        ring
      _ ≤ _ := hnNoise
  have hsum : (s ^ 2)⁻¹ * (Q (bias t) + N⁻¹ * second (theta0 + t) +
        (N * eta n)⁻¹ ^ (2 : ℕ) * noise) ≤ benchmark I0 + a := by
    rw [mul_add, mul_add]
    change benchmark I < benchmark I0 + a / 2 at hjbound
    linarith
  calc
    _ ≤ ENNReal.ofReal ((s ^ 2)⁻¹) * ENNReal.ofReal (Q (bias t) + N⁻¹ * second (theta0 + t) +
          (N * eta n)⁻¹ ^ (2 : ℕ) * noise) := mul_le_mul_right (hnRisk _) _
    _ = ENNReal.ofReal ((s ^ 2)⁻¹ * (Q (bias t) + N⁻¹ * second (theta0 + t) +
          (N * eta n)⁻¹ ^ (2 : ℕ) * noise)) := (ENNReal.ofReal_mul hss).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hsum
  /- @proof-region region.target-node.session.30f9131968866555 end -/

end Statlib.Imported

