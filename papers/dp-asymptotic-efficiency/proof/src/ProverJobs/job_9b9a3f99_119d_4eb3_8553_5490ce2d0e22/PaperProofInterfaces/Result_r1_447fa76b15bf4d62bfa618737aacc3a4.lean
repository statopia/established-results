import Lean
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Vocabulary
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.ProvedNodes
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Base

namespace PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants

theorem paper_fd15edea3fe345489d38a70cd2606bb2
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {p m : ℕ}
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
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1) :
    let P0 : Measure X := (P theta0 : Measure X)
    let Jmat : Matrix (Fin m) (Fin p) ℝ := derivativeMatrix J
    projectiveBenchmark P0 score J W kappa 0 = ambientBenchmark P0 score hscoreL2 J W kappa ∧
      Tendsto (fun lam : ℝ≥0 => projectiveBenchmark P0 score J W kappa (lam : ℝ≥0∞))
        atTop (𝓝 (ENNReal.ofReal (Matrix.trace (W * Jmat * (fisher P0 score)⁻¹ * Jmat.transpose))))
:= by
  /- @proof-region region.root.c5ed0eeb7bc9 begin -/
  dsimp only
  let P0 : Measure X := (P theta0 : Measure X)
  let Jmat := derivativeMatrix J
  have hcenter : ∀ h : Vec p, (∫ x, scoreEval score h x ∂P0) = 0 :=
    dqm_score_centering_c263f9b6 Theta hopen theta0 hzero P mu density hdensity
      score hscore hscoreL2 hdqm
  have hcoord (j : Fin p) : (∫ x, score x j ∂P0) = 0 := by
    have hEval (x : X) : scoreEval score (EuclideanSpace.single j 1) x = score x j := by
      unfold scoreEval
      rw [Finset.sum_eq_single j]
      · simp only [EuclideanSpace.single_apply, if_true, one_mul]
      · intro i _ hij
        simp only [EuclideanSpace.single_apply, if_neg hij, zero_mul]
      · simp
    simpa only [hEval] using hcenter (EuclideanSpace.single j 1)
  have hcenterVec : (∫ x, score x ∂P0) = 0 := by
    apply PiLp.ext
    intro j
    let L : Vec p →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin p => ℝ) j
    change L (∫ x, score x ∂P0) = 0
    rw [← L.integral_comp_comm (memLp_one_iff_integrable.mp
      (hscoreL2.mono_exponent (by norm_num)))]
    exact hcoord j
  let sPart (part : PositivePartition P0) (x : X) : Vec p :=
    (cellProb part (part.label x))⁻¹ •
      (∫ y in part.label ⁻¹' {part.label x}, score y ∂P0)
  let info (part : PositivePartition P0) : Matrix (Fin p) (Fin p) ℝ :=
    let B : Matrix (Fin part.size) (Fin p) ℝ :=
      fun i j => ∫ x in part.label ⁻¹' {i}, score x j ∂P0
    B.transpose * (Matrix.diagonal (cellProb part))⁻¹ * B
  obtain ⟨parts, hpartsScore, hpartsInfo, hpartsPos⟩ :=
    score_partition_approximation_c9f62017 P0 score hscore hscoreL2 hFisher
  change Tendsto (fun n => eLpNorm (fun x => sPart (parts n) x - score x) 2 P0)
    atTop (𝓝 0) at hpartsScore
  change Tendsto (fun n => info (parts n)) atTop (𝓝 (fisher P0 score)) at hpartsInfo
  change ∀ᶠ n in atTop, (info (parts n)).PosDef at hpartsPos
  change projectiveBenchmark P0 score J W kappa 0 =
      ambientBenchmark P0 score hscoreL2 J W kappa ∧
    Tendsto (fun lam : ℝ≥0 => projectiveBenchmark P0 score J W kappa (lam : ℝ≥0∞))
      atTop (𝓝 (ENNReal.ofReal (W * Jmat * (fisher P0 score)⁻¹ * Jmat.transpose).trace))
  have hfinite (lam : ℝ≥0) :
      projectiveBenchmark P0 score J W kappa (lam : ℝ≥0∞) =
        ⨆ R : {r : ℝ // 0 < r}, ⨅ part : PositivePartition P0,
          partitionBenchmark part score J W kappa (lam : ℝ) R.val := by
    simp [projectiveBenchmark]
  let tr (I : Matrix (Fin p) (Fin p) ℝ) := (W * Jmat * I⁻¹ * Jmat.transpose).trace
  have hupper (part : PositivePartition P0) (hpart : (info part).PosDef) :
      ∃ c : ℝ, ∀ lam : ℝ≥0, 0 < lam →
        projectiveBenchmark P0 score J W kappa (lam : ℝ≥0∞) ≤
          ENNReal.ofReal (((lam : ℝ) / (1 + (lam : ℝ))) * tr (info part) +
            c / (1 + (lam : ℝ))) := by
    obtain ⟨c, _, hc⟩ := fixed_partition_linear_release_d61c5030
      P0 score hscore hscoreL2 hcenterVec part J W hW kappa hkappa hpart
    refine ⟨c, fun lam hlam => ?_⟩
    rw [hfinite]
    refine iSup_le fun R => (iInf_le _ part).trans ?_
    exact hc (lam : ℝ) R.val (by exact_mod_cast hlam) R.property
  have hden : Tendsto (fun lam : ℝ≥0 => 1 + (lam : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hinv : Tendsto (fun lam : ℝ≥0 => (1 + (lam : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden
  have hfrac : Tendsto (fun lam : ℝ≥0 => (lam : ℝ) / (1 + (lam : ℝ))) atTop (𝓝 1) := by
    have heq (lam : ℝ≥0) : (lam : ℝ) / (1 + (lam : ℝ)) = 1 - (1 + (lam : ℝ))⁻¹ := by
      have hpos : (0 : ℝ) < 1 + (lam : ℝ) := by positivity
      field_simp [ne_of_gt hpos]
      <;> ring
    simpa only [heq, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have htrace : Tendsto (fun n => ENNReal.ofReal (tr (info (parts n)))) atTop
      (𝓝 (ENNReal.ofReal (tr (fisher P0 score)))) := by
    let I := fisher P0 score
    have hdet : I.det ≠ 0 := isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det I).mp hFisher.isUnit)
    have hci : ContinuousAt (fun A : Matrix (Fin p) (Fin p) ℝ => A⁻¹) I := by
      apply continuousAt_matrix_inv
      rw [show (Ring.inverse : ℝ → ℝ) = (fun x => x⁻¹) from funext Ring.inverse_eq_inv]
      exact continuous_id.continuousAt.inv₀ hdet
    have hc : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ =>
        (W * Jmat * A * Jmat.transpose).trace) :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_trace
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hc.continuousAt.tendsto.comp (hci.tendsto.comp hpartsInfo))
  let q := qZero P0 score
  let f (h : Vec p) := (scoreEval_memLp_one hscoreL2 h).toLp (scoreEval score h)
  have hf (h : Vec p) : (f h : X → ℝ) =ᵐ[P0] scoreEval score h :=
    (scoreEval_memLp_one hscoreL2 h).coeFn_toLp
  have heval_add (h h' : Vec p) (x : X) :
      scoreEval score (h + h') x = scoreEval score h x + scoreEval score h' x := by
    simp [scoreEval, add_mul, Finset.sum_add_distrib]
  have heval_smul (t : ℝ) (h : Vec p) (x : X) :
      scoreEval score (t • h) x = t * scoreEval score h x := by
    simp [scoreEval, Finset.mul_sum, mul_assoc]
  let S : Vec p →ₗ[ℝ] Lp ℝ 1 P0 :=
    { toFun := f
      map_add' := by
        intro h h'
        apply Lp.ext
        filter_upwards [hf (h + h'), hf h, hf h', Lp.coeFn_add (f h) (f h')] with x hx hy hz ha
        exact hx.trans ((heval_add h h' x).trans (by rw [ha]; exact congrArg₂ (· + ·) hy.symm hz.symm))
      map_smul' := by
        intro t h
        apply Lp.ext
        filter_upwards [hf (t • h), hf h, Lp.coeFn_smul t (f h)] with x hx hy hs
        change (f (t • h) : X → ℝ) x = (↑(t • f h) : X → ℝ) x
        exact hx.trans ((heval_smul t h x).trans (by rw [hs]; exact congrArg (t * ·) hy.symm)) }
  have hq (h : Vec p) : q h = (1 / 2 : ℝ) * ‖S h‖ := by
    change (1 / 2 : ℝ) * (∫ x, |scoreEval score h x| ∂P0) = (1 / 2 : ℝ) * ‖f h‖
    rw [Lp.norm_def, eLpNorm_congr_ae (hf h), eLpNorm_one_eq_lintegral_enorm,
      ← integral_norm_eq_lintegral_enorm (scoreEval_memLp_one hscoreL2 h).aestronglyMeasurable]
    rfl
  have hq_add (h h' : Vec p) : q (h + h') ≤ q h + q h' := by
    rw [hq, hq h, hq h', map_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
  have hq_smul (t : ℝ) (h : Vec p) : q (t • h) = |t| * q h := by
    rw [hq, hq h, map_smul, norm_smul]
    change (1 / 2 : ℝ) * (|t| * ‖S h‖) = |t| * ((1 / 2 : ℝ) * ‖S h‖)
    ring
  have hq_equiv : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ h : Vec p, c * ‖h‖ ≤ q h ∧ q h ≤ C * ‖h‖ := by
    have hscoord (j : Fin p) : MemLp (fun x => score x j) 2 P0 :=
      (PiLp.proj 2 (fun _ : Fin p => ℝ) j : Vec p →L[ℝ] ℝ).comp_memLp' hscoreL2
    have hSinj : Function.Injective S := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro h hh
      have hzeroAE : ∀ᵐ x ∂P0, scoreEval score h x = 0 := by
        change f h = 0 at hh
        have he := hf h
        rw [hh] at he
        filter_upwards [he, Lp.coeFn_zero ℝ 1 P0] with x hx hx'
        exact hx.symm.trans hx'
      have hmul (i : Fin p) : (fisher P0 score).mulVec h.ofLp i = 0 := by
        have hi : (∫ x, score x i * scoreEval score h x ∂P0) = 0 := by
          have hea : (fun x => score x i * scoreEval score h x) =ᵐ[P0] (fun _ => 0) := by
            filter_upwards [hzeroAE] with x hx
            rw [hx, mul_zero]
          rw [integral_congr_ae hea, integral_zero]
        have he (x : X) : score x i * scoreEval score h x =
            ∑ j, h j * (score x i * score x j) := by
          simp only [scoreEval, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        simp only [he] at hi
        rw [integral_finset_sum Finset.univ] at hi
        · simpa only [Matrix.mulVec, dotProduct, fisher, integral_const_mul, mul_comm] using hi
        · intro j _
          exact memLp_one_iff_integrable.mp
            ((memLp_one_iff_integrable.mpr ((hscoord i).integrable_mul (hscoord j))).const_mul (h j))
      by_contra hn
      have hn' : h.ofLp ≠ 0 := by
        intro hz
        apply hn
        apply PiLp.ext
        intro j
        exact congrFun hz j
      have hp : 0 < dotProduct (star h.ofLp) ((fisher P0 score).mulVec h.ofLp) :=
        hFisher.dotProduct_mulVec_pos hn'
      simp only [dotProduct, hmul, mul_zero, Finset.sum_const_zero] at hp
      exact (lt_irrefl _ hp)
    obtain ⟨K, hK, hanti⟩ := S.injective_iff_antilipschitz.mp hSinj
    let L := S.toContinuousLinearMap
    have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
    refine ⟨(2 * (K : ℝ))⁻¹, (1 / 2 : ℝ) * ‖L‖ + 1, by positivity, by positivity, fun h => ?_⟩
    rw [hq]
    constructor
    · have hh := hanti.le_mul_dist h 0
      rw [map_zero, dist_zero_right, dist_zero_right] at hh
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity : 0 < 2 * (K : ℝ))]
      convert hh using 1 <;> ring
    · have hh : ‖S h‖ ≤ ‖L‖ * ‖h‖ := L.le_opNorm h
      calc
        (1 / 2 : ℝ) * ‖S h‖ ≤ (1 / 2 : ℝ) * (‖L‖ * ‖h‖) := by gcongr
        _ ≤ ((1 / 2 : ℝ) * ‖L‖ + 1) * ‖h‖ := by nlinarith [norm_nonneg h]
  have hlower (lam : ℝ≥0) (hlam : 0 < lam) :
      ENNReal.ofReal (((lam : ℝ) / (1 + (lam : ℝ))) * tr (fisher P0 score)) ≤
        projectiveBenchmark P0 score J W kappa (lam : ℝ≥0∞) := by
    let a : ℝ := (lam : ℝ) / (1 + (lam : ℝ))
    have ha : 0 < a := by dsimp [a]; positivity
    let Y : Vec p → Measure (Vec p) := fun h =>
      Measure.map (fun z : Fin p → ℝ => WithLp.toLp 2 z)
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (fun j : Fin p => h j) (a • (fisher P0 score)⁻¹))
    let Y' : Vec p → Measure (Vec p) := fun h =>
      Measure.map (fun u : Fin p → ℝ =>
        h + WithLp.toLp 2 ((CFC.sqrt (a • (fisher P0 score)⁻¹)).mulVec u))
        (Measure.pi (fun _ : Fin p => gaussianReal 0 1))
    have hY : ∀ h, Y h = Y' h := by
      intro h
      let C : Matrix (Fin p) (Fin p) ℝ := a • (fisher P0 score)⁻¹
      have hp : C.PosSemidef := hFisher.inv.posSemidef.smul ha.le
      have ht : C.transpose = C := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hp.1.eq
      have he : (1 / 2 : ℝ) • (C + C.transpose) = C := by
        rw [ht]
        ext i j
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        ring
      change Measure.map (WithLp.toLp 2)
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure h.ofLp C) = Y' h
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [he, dif_pos hp, Measure.map_map (WithLp.measurable_toLp 2 _)]
      · change Measure.map (WithLp.toLp 2 ∘ fun y => h.ofLp + hp.sqrt.mulVec y) _ = Y' h
        have hs : hp.sqrt = CFC.sqrt C := by
          rw [CFC.sqrt_eq_real_sqrt C (Matrix.nonneg_iff_posSemidef.mpr hp),
            cfcₙ_eq_cfc (by fun_prop) Real.sqrt_zero, hp.1.cfc_eq]
          rfl
        rw [hs]
        rfl
      · fun_prop
    have hmin := fisher_shift_minimax_af8eff91 (fisher P0 score) hFisher a ha
      q hq_add hq_smul hq_equiv J W hW
    change (⨆ R : {r : ℝ // 0 < r},
      ⨅ D : {D : Kernel (Vec p) (Vec m) // IsMarkovKernel D},
        ⨆ h : {h : Vec p // q h ≤ R.val},
          ∫⁻ y, ∫⁻ z, loss W z (J h.val) ∂(D.val y) ∂(Y' h.val)) =
      ENNReal.ofReal (a * tr (fisher P0 score)) at hmin
    change ENNReal.ofReal (a * tr (fisher P0 score)) ≤ _
    rw [← hmin, hfinite]
    refine iSup_mono fun R => le_iInf fun part => ?_
    obtain ⟨Q, hQ, hsim⟩ := fisher_gaussian_garbling_a9b5a271 P0 score hscore
      hscoreL2 hcoord hFisher part (lam : ℝ) (by exact_mod_cast hlam)
    unfold partitionBenchmark
    refine le_iInf fun K => ?_
    letI : IsMarkovKernel Q := hQ
    letI : IsMarkovKernel K.val := K.property.1
    refine (iInf_le _ ⟨K.val ∘ₖ Q, inferInstance⟩).trans (iSup_mono fun h => ?_)
    have hm : Measurable (fun z : Vec m => loss W z (J h.val)) := by
      unfold loss
      fun_prop
    change (∫⁻ y, ∫⁻ z, loss W z (J h.val) ∂((K.val ∘ₖ Q) y) ∂(Y' h.val)) ≤ _
    rw [← hY]
    simp_rw [Kernel.lintegral_comp _ _ _ hm]
    have hbind : (Y h.val).bind (fun y => Q y) = gaussianCount part score (lam : ℝ) h.val :=
      hsim h.val
    rw [← hbind, Measure.lintegral_bind Q.measurable.aemeasurable hm.lintegral_kernel.aemeasurable]
  constructor
  · let B (part : PositivePartition P0) (h : Vec p) : CountSpace part.size :=
      ⟨cellShift part score h, by
        let A : Fin part.size → Set X := fun i => part.label ⁻¹' {i}
        have hA : ∀ i, MeasurableSet (A i) :=
          fun i => part.measurable_label (MeasurableSet.singleton i)
        have hd : Pairwise (Function.onFun Disjoint A) := by
          intro i j hij
          apply Set.disjoint_left.mpr
          intro x hx hy
          simp only [A, Set.mem_preimage, Set.mem_singleton_iff] at hx hy
          exact hij (hx.symm.trans hy)
        have hu : (⋃ i, A i) = Set.univ := by
          ext x
          simp only [A, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_univ, iff_true]
          exact ⟨part.label x, rfl⟩
        have hi := memLp_one_iff_integrable.mp (scoreEval_memLp_one hscoreL2 h)
        have he := integral_iUnion hA hd hi.integrableOn
        rw [hu, Measure.restrict_univ, tsum_fintype, hcenter h] at he
        exact he.symm⟩
    have hdirac (part : PositivePartition P0) (h : Vec p) :
        gaussianCount part score 0 h = Measure.dirac (B part h) := by
      let coe : CountSpace part.size → (Fin part.size → ℝ) := Subtype.val
      have hcoe : MeasurableEmbedding coe := by
        apply MeasurableEmbedding.subtype_coe
        change MeasurableSet {x : Fin part.size → ℝ | (∑ j, x j) = 0}
        exact (MeasurableSet.singleton (0 : ℝ)).preimage
          (show Measurable (fun x : Fin part.size → ℝ => ∑ j, x j) by fun_prop)
      unfold gaussianCount
      dsimp only
      simp only [add_zero, Real.sqrt_one, one_mul, Real.sqrt_zero, zero_mul]
      rw [Measure.map_const, measure_univ, one_smul,
        ← Measure.map_dirac hcoe.measurable (B part h), hcoe.comap_map]
    have hzeroBench : projectiveBenchmark P0 score J W kappa 0 =
        ⨆ R : {r : ℝ // 0 < r}, ⨅ part : PositivePartition P0,
          ⨅ K : {K : Kernel (CountSpace part.size) (Vec m) // profilePrivate kappa K},
            ⨆ h : {h : Vec p // q h ≤ R.val},
              ∫⁻ z, loss W z (J h.val) ∂(K.val (B part h.val)) := by
      simpa only [ENNReal.coe_zero, NNReal.coe_zero, partitionBenchmark, hdirac, lintegral_dirac]
        using hfinite 0
    have hphi : Continuous (phi kappa) := by
      by_cases h : kappa = 0
      · have he : phi kappa = fun x => x := by funext x; simp [phi, h]
        rw [he]
        exact continuous_id
      · have he : phi kappa = fun x => (Real.exp (kappa * x) - 1) / kappa := by
          funext x
          simp [phi, h]
        rw [he]
        fun_prop
    have hphi0 : phi kappa 0 = 0 := by
      unfold phi
      split <;> simp
    rw [hzeroBench]
    apply le_antisymm
    · apply ENNReal.le_of_forall_pos_le_add
      intro ε hε hfin
      let C := ambientBenchmark P0 score hscoreL2 J W kappa
      have hlt : C < C + (ε : ℝ≥0∞) := ENNReal.lt_add_right hfin.ne (by exact_mod_cast hε.ne')
      obtain ⟨K, hK⟩ := iInf_lt_iff.mp hlt
      refine iSup_le fun R => ?_
      obtain ⟨c, C', hc, _, hcc⟩ := hq_equiv
      let M := R.val / c
      have hM : 0 ≤ M := div_nonneg R.property.le hc.le
      have hwindow (h : Vec p) (hh : q h ≤ R.val) : ‖h‖ ≤ M := by
        apply (le_div_iff₀ hc).mpr
        simpa only [mul_comm] using (hcc h).1.trans hh
      let jNorm : ℝ := ⨆ v : {v : Vec p // ‖v‖ ≤ 1}, Real.sqrt ((loss W (J v.val) 0).toReal)
      let b := 1 + M * jNorm
      let err (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (4 * b ^ 2 *
        min 1 (phi kappa ((M / 2) * (eLpNorm (fun x => score x - sPart (parts n) x) 2 P0).toReal)))
      have hE (n : ℕ) : eLpNorm (fun x => score x - sPart (parts n) x) 2 P0 =
          eLpNorm (fun x => sPart (parts n) x - score x) 2 P0 := by
        rw [← eLpNorm_neg]
        congr 1
        funext x
        exact neg_sub _ _
      have hErr : Tendsto err atTop (𝓝 0) := by
        have h0 := (ENNReal.continuousAt_toReal (x := 0) (by simp)).tendsto.comp hpartsScore
        have h0' : Tendsto (fun n => (eLpNorm (fun x => score x - sPart (parts n) x) 2 P0).toReal)
            atTop (𝓝 0) := by
          simpa only [hE, Function.comp_apply, ENNReal.toReal_zero] using h0
        let g : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (4 * b ^ 2 * min 1 (phi kappa ((M / 2) * u)))
        have hg : Continuous g := by
          unfold g
          exact ENNReal.continuous_ofReal.comp (continuous_const.mul
            (continuous_const.min (hphi.comp (continuous_const.mul continuous_id))))
        have hg0 : g 0 = 0 := by simp [g, hphi0]
        rw [← hg0]
        exact hg.continuousAt.tendsto.comp h0'
      let U := ⨆ h : Vec p, ∫⁻ z, loss W z (J h) ∂(K.val (ambientScore score hscoreL2 h))
      change U < C + (ε : ℝ≥0∞) at hK
      have hbnd (n : ℕ) :
          (⨅ part : PositivePartition P0,
            ⨅ L : {L : Kernel (CountSpace part.size) (Vec m) // profilePrivate kappa L},
              ⨆ h : {h : Vec p // q h ≤ R.val},
                ∫⁻ z, loss W z (J h.val) ∂(L.val (B part h.val))) ≤ U + err n := by
        obtain ⟨L, hL, hLrisk⟩ := clipped_partition_transfer_2e35466b P0 score hscore
          hscoreL2 hcenterVec (parts n) J W hW kappa hkappa K.val K.property
          R.val M R.property hM hwindow
        refine (iInf_le _ (parts n)).trans ((iInf_le _ ⟨L, hL⟩).trans (iSup_le fun h => ?_))
        exact (hLrisk h.val h.property).trans (add_le_add_left (le_iSup (fun h : Vec p =>
          ∫⁻ z, loss W z (J h) ∂(K.val (ambientScore score hscoreL2 h))) h.val) _)
      have hadd : Tendsto (fun n => U + err n) atTop (𝓝 U) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := U)).add hErr
      exact (ge_of_tendsto hadd (Eventually.of_forall hbnd)).trans hK.le
    · let C : ℝ≥0∞ := ⨆ R : {r : ℝ // 0 < r}, ⨅ part : PositivePartition P0,
          ⨅ K : {K : Kernel (CountSpace part.size) (Vec m) // profilePrivate kappa K},
            ⨆ h : {h : Vec p // q h ≤ R.val},
              ∫⁻ z, loss W z (J h.val) ∂(K.val (B part h.val))
      change ambientBenchmark P0 score hscoreL2 J W kappa ≤ C
      by_cases hc : C = ⊤
      · rw [hc]; exact le_top
      have hc' : C < ⊤ := lt_top_iff_ne_top.mpr hc
      let R (n : ℕ) : {r : ℝ // 0 < r} := ⟨(n : ℝ) + 1, by positivity⟩
      let ε (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((1 + (n : ℝ))⁻¹)
      have hε (n : ℕ) : ε n ≠ 0 := by
        dsimp only [ε]
        positivity
      have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have hεlim : Tendsto ε atTop (𝓝 0) := by
        have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_atTop_add_const_left _ 1 hnat)
        simpa only [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hi
      have hex (n : ℕ) : ∃ part : PositivePartition P0,
          ∃ K : {K : Kernel (CountSpace part.size) (Vec m) // profilePrivate kappa K},
            (⨆ h : {h : Vec p // q h ≤ (R n).val},
              ∫⁻ z, loss W z (J h.val) ∂(K.val (B part h.val))) < C + ε n := by
        have hlt := ENNReal.lt_add_right hc (hε n)
        have hw := (le_iSup (fun R : {r : ℝ // 0 < r} => ⨅ part : PositivePartition P0,
          ⨅ K : {K : Kernel (CountSpace part.size) (Vec m) // profilePrivate kappa K},
            ⨆ h : {h : Vec p // q h ≤ R.val},
              ∫⁻ z, loss W z (J h.val) ∂(K.val (B part h.val))) (R n)).trans_lt hlt
        obtain ⟨part, hp⟩ := iInf_lt_iff.mp hw
        obtain ⟨K, hK⟩ := iInf_lt_iff.mp hp
        exact ⟨part, K, hK⟩
      choose part K hK using hex
      let mean : Lp ℝ 1 P0 →L[ℝ] ℝ := L1.integralCLM
      have hmean (v : Lp ℝ 1 P0) : mean v = ∫ x, v x ∂P0 :=
        (by
          rw [← L1.integral_eq_integral, L1.integral_eq_setToL1]
          rfl)
      let E := mean.ker
      letI : IsClosed (E : Set (Lp ℝ 1 P0)) := mean.isClosed_ker
      letI : CompleteSpace E := IsClosed.completeSpace_coe
      letI : MeasureTheory.IsSeparable P0 := MeasureTheory.instIsSeparableOfCountablyGeneratedOfSFinite P0
      letI : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
      letI : SecondCountableTopology (Lp ℝ 1 P0) := Lp.SecondCountableTopology
      letI : TopologicalSpace.SeparableSpace E := by
        change TopologicalSpace.SeparableSpace {v : Lp ℝ 1 P0 // v ∈ E}
        infer_instance
      letI : MeasurableSpace E := borel E
      letI : BorelSpace E := ⟨rfl⟩
      let half (v : AmbientSpace P0) : E := (1 / 2 : ℝ) •
        (⟨v.val, by change mean v.val = 0; rw [hmean]; exact v.property⟩ : E)
      have hhalf : Measurable half := by
        letI : BorelSpace (AmbientSpace P0) := ⟨rfl⟩
        have hh : Continuous half := by
          unfold half
          exact continuous_const.smul (continuous_subtype_val.subtype_mk _)
        exact hh.measurable
      have hDist (v w : AmbientSpace P0) : ‖half v - half w‖ = ambientDist v w := by
        change ‖(1 / 2 : ℝ) • v.val - (1 / 2 : ℝ) • w.val‖ = _
        rw [← smul_sub, norm_smul]
        simp [ambientDist]
      have hLift : ∀ part : PositivePartition P0,
          ∃ T : E → CountSpace part.size, Measurable T ∧
            (∀ v w, countDist (T v) (T w) ≤ ‖v - w‖) ∧
            ∀ h : Vec p, T (half (ambientScore score hscoreL2 h)) = B part h := by
        intro P'
        let A : Fin P'.size → Set X := fun i => P'.label ⁻¹' {i}
        have hA : ∀ i, MeasurableSet (A i) :=
          fun i => P'.measurable_label (MeasurableSet.singleton i)
        have hd : Pairwise (Function.onFun Disjoint A) := by
          intro i j hij
          apply Set.disjoint_left.mpr
          intro x hx hy
          simp only [A, Set.mem_preimage, Set.mem_singleton_iff] at hx hy
          exact hij (hx.symm.trans hy)
        have hu : (⋃ i, A i) = Set.univ := by
          ext x
          simp only [A, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_univ, iff_true]
          exact ⟨P'.label x, rfl⟩
        have hi (v : Lp ℝ 1 P0) : Integrable (fun x => v x) P0 :=
          memLp_one_iff_integrable.mp (Lp.memLp v)
        let I (v : E) (i : Fin P'.size) : ℝ := ∫ x in A i, v.val x ∂P0
        have hsum (v : E) : (∑ i, I v i) = 0 := by
          have he := integral_iUnion hA hd (hi v.val).integrableOn
          rw [hu, Measure.restrict_univ, tsum_fintype, ← hmean] at he
          exact he.symm.trans (show mean v.val = 0 from v.property)
        let T' (v : E) : CountSpace P'.size := ⟨fun i => 2 * I v i, by
          rw [← Finset.mul_sum, hsum, mul_zero]⟩
        have hdiff (v w : E) (i : Fin P'.size) : I v i - I w i = I (v - w) i := by
          unfold I
          rw [← integral_sub (hi v.val).integrableOn (hi w.val).integrableOn]
          have hae : (fun x => (v.val - w.val) x) =ᵐ[P0.restrict (A i)]
              (fun x => v.val x - w.val x) := ae_restrict_le (Lp.coeFn_sub v.val w.val)
          exact integral_congr_ae hae.symm
        have hnorm (v : E) : (∫ x, ‖v.val x‖ ∂P0) = ‖v‖ := by
          change (∫ x, ‖v.val x‖ ∂P0) = ‖v.val‖
          rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm,
            integral_norm_eq_lintegral_enorm (hi v.val).aestronglyMeasurable]
        have hle (v : E) (i : Fin P'.size) : |I v i| ≤ ∫ x in A i, ‖v.val x‖ ∂P0 := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm (μ := P0.restrict (A i)) (fun x => v.val x)
        refine ⟨T', ?_, ?_, ?_⟩
        · have hIc (i : Fin P'.size) : Continuous (fun v : E => I v i) := by
            apply (LipschitzWith.of_dist_le_mul (K := (1 : ℝ≥0)) ?_).continuous
            intro v w
            rw [Real.dist_eq, hdiff, NNReal.coe_one, one_mul, dist_eq_norm]
            refine (hle (v - w) i).trans ?_
            rw [← hnorm]
            exact integral_mono_measure Measure.restrict_le_self
              (Eventually.of_forall fun _ => norm_nonneg _) (hi (v - w).val).norm
          exact (show Measurable (fun v : E => fun i : Fin P'.size => 2 * I v i) from
            (continuous_pi fun i => continuous_const.mul (hIc i)).measurable).subtype_mk
        · intro v w
          have hsumNorm := integral_iUnion hA hd (hi (v - w).val).norm.integrableOn
          rw [hu, Measure.restrict_univ, tsum_fintype, hnorm] at hsumNorm
          have hleSum := Finset.sum_le_sum (s := Finset.univ)
            (fun i _ => hle (v - w) i)
          rw [← hsumNorm] at hleSum
          have hcalc (i : Fin P'.size) : |2 * I v i - 2 * I w i| = 2 * |I (v - w) i| := by
            rw [← mul_sub, hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          change (1 / 2 : ℝ) * (∑ i, |2 * I v i - 2 * I w i|) ≤ _
          simp only [hcalc, ← Finset.mul_sum]
          linarith
        · intro h
          apply Subtype.ext
          funext i
          have ha : ((ambientScore score hscoreL2 h).val : X → ℝ) =ᵐ[P0] scoreEval score h := by
            let hm := (scoreEval_memLp_one hscoreL2 h).sub
              (memLp_const (μ := P0) (p := 1) (∫ x, scoreEval score h x ∂P0))
            change (hm.toLp _ : X → ℝ) =ᵐ[P0] _
            filter_upwards [hm.coeFn_toLp] with x hx
            simpa only [Pi.sub_apply, hcenter h, sub_zero] using hx
          have hab : ((half (ambientScore score hscoreL2 h)).val : X → ℝ) =ᵐ[P0]
              (fun x => (1 / 2 : ℝ) * scoreEval score h x) := by
            change (↑((1 / 2 : ℝ) • (ambientScore score hscoreL2 h).val) : X → ℝ) =ᵐ[P0] _
            filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (ambientScore score hscoreL2 h).val,
              ha] with x hx hy
            exact hx.trans (congrArg ((1 / 2 : ℝ) * ·) hy)
          change 2 * (∫ x in A i, (half (ambientScore score hscoreL2 h)).val x ∂P0) =
            ∫ x in A i, scoreEval score h x ∂P0
          rw [integral_congr_ae (ae_restrict_le hab), integral_const_mul]
          ring
      choose T hT hTd hTB using hLift
      have hPhiMono : Monotone (phi kappa) := by
        intro a b hab
        unfold phi
        split
        · exact hab
        · apply div_le_div_of_nonneg_right _ hkappa.1
          exact sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hkappa.1)) _
      let L (n : ℕ) : Kernel E (Vec m) := (K n).val.comap (T (part n)) (hT (part n))
      have hL (n : ℕ) : profilePrivateOn (fun v w : E => ‖v - w‖) kappa (L n) := by
        letI : IsMarkovKernel (K n).val := (K n).property.1
        refine ⟨Kernel.IsMarkovKernel.comap _ _, fun v w A hA => ?_⟩
        dsimp only [L]
        rw [Kernel.comap_apply, Kernel.comap_apply]
        refine ((K n).property.2 (T (part n) v) (T (part n) w) A hA).trans (add_le_add ?_ ?_)
        · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (hTd (part n) v w) hkappa.1))) le_rfl
        · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (hPhiMono (hTd (part n) v w)) (sub_nonneg.mpr hkappa.2))
      have hRisk (h : Vec p) (u : ℝ≥0∞) (hu : C < u) :
          ∀ᶠ n : ℕ in atTop,
            (∫⁻ z, loss W z (J h) ∂(L n (half (ambientScore score hscoreL2 h)))) ≤ u := by
        have hlim : Tendsto (fun n => C + ε n) atTop (𝓝 C) := by
          simpa only [add_zero] using (tendsto_const_nhds (x := C)).add hεlim
        have hwin : ∀ᶠ n : ℕ in atTop, q h ≤ (R n).val := by
          filter_upwards [hnat.eventually (eventually_ge_atTop (q h))] with n hn
          change q h ≤ (n : ℝ) + 1
          linarith
        filter_upwards [hwin, (tendsto_order.mp hlim).2 u hu] with n hn hnu
        dsimp only [L]
        rw [Kernel.comap_apply, hTB]
        exact (le_iSup (fun h : {h : Vec p // q h ≤ (R n).val} =>
          ∫⁻ z, loss W z (J h.val) ∂((K n).val (B (part n) h.val))) ⟨h, hn⟩).trans
            ((hK n).trans hnu).le
      obtain ⟨D, hD, hDr⟩ := compact_profile_risk_closure_d5d5e585
        W hW kappa hkappa L hL (fun h => half (ambientScore score hscoreL2 h)) J C hc' hRisk
      let D' := D.comap half hhalf
      have hD' : profilePrivateOn ambientDist kappa D' := by
        letI : IsMarkovKernel D := hD.1
        refine ⟨Kernel.IsMarkovKernel.comap _ _, fun v w A hA => ?_⟩
        simpa only [D', Kernel.comap_apply, ← hDist v w] using hD.2 (half v) (half w) A hA
      exact (iInf_le _ ⟨D', hD'⟩).trans (iSup_le fun h => by
        simpa only [D', Kernel.comap_apply] using hDr h)
  · change Tendsto (fun lam : ℝ≥0 => projectiveBenchmark P0 score J W kappa (lam : ℝ≥0∞))
      atTop (𝓝 (ENNReal.ofReal (tr (fisher P0 score))))
    have hpos : ∀ᶠ lam : ℝ≥0 in atTop, 0 < lam := by
      exact (eventually_ge_atTop (1 : ℝ≥0)).mono fun x hx => zero_lt_one.trans_le hx
    rw [tendsto_order]
    constructor
    · intro l hl
      have ht : Tendsto (fun lam : ℝ≥0 =>
          ENNReal.ofReal (((lam : ℝ) / (1 + (lam : ℝ))) * tr (fisher P0 score))) atTop
          (𝓝 (ENNReal.ofReal (tr (fisher P0 score)))) := by
        simpa only [one_mul] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (hfrac.mul (tendsto_const_nhds (x := tr (fisher P0 score))))
      filter_upwards [(tendsto_order.mp ht).1 l hl, hpos] with lam hlt hp
      exact hlt.trans_le (hlower lam hp)
    · intro u hu
      obtain ⟨n, hn, hnu⟩ := (hpartsPos.and ((tendsto_order.mp htrace).2 u hu)).exists
      obtain ⟨c, hc⟩ := hupper (parts n) hn
      have ht : Tendsto (fun lam : ℝ≥0 => ENNReal.ofReal
          (((lam : ℝ) / (1 + (lam : ℝ))) * tr (info (parts n)) + c / (1 + (lam : ℝ))))
          atTop (𝓝 (ENNReal.ofReal (tr (info (parts n))))) := by
        have h₁ := hfrac.mul (tendsto_const_nhds (x := tr (info (parts n))))
        have h₂ := (tendsto_const_nhds (x := c)).mul hinv
        simpa only [div_eq_mul_inv, one_mul, mul_zero, add_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h₁.add h₂)
      filter_upwards [(tendsto_order.mp ht).2 u hnu, hpos] with lam hlt hp
      exact (hc lam hp).trans_lt hlt
  /- @proof-region region.root.c5ed0eeb7bc9 end -/

end Statlib.Imported

