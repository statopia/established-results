import Lean
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Vocabulary
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Base
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.ProvedNodes.Node_168854146_91bba31f_4a9889e9
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.ProvedNodes.Node_2293373128_3e6d5d33_b10ea324

namespace PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants
open EndpointConstants
open scoped MatrixOrder Matrix.Norms.L2Operator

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

set_option autoImplicit false in
theorem fisher_shift_minimax_af8eff91 : ∀ {p m : ℕ} (I : Matrix (Fin p) (Fin p) ℝ) (hI : I.PosDef)
    (a : ℝ) (ha : 0 < a)
    (q : Vec p → ℝ)
    (hq_add : ∀ x y : Vec p, q (x + y) ≤ q x + q y)
    (hq_smul : ∀ (t : ℝ) (x : Vec p), q (t • x) = |t| * q x)
    (hq_equiv : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ x : Vec p, c * ‖x‖ ≤ q x ∧ q x ≤ C * ‖x‖)
    (J : Vec p →L[ℝ] Vec m) (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef),
    let Jmat := derivativeMatrix J
    let Y : Vec p → Measure (Vec p) := fun h =>
      Measure.map (fun u : Fin p → ℝ =>
        h + WithLp.toLp 2 ((CFC.sqrt (a • I⁻¹)).mulVec u))
        (Measure.pi (fun _ : Fin p => gaussianReal 0 1))
    (⨆ R : {r : ℝ // 0 < r},
      ⨅ D : {D : Kernel (Vec p) (Vec m) // IsMarkovKernel D},
        ⨆ h : {h : Vec p // q h ≤ R.val},
          ∫⁻ y, ∫⁻ z, loss W z (J h.val) ∂(D.val y) ∂(Y h.val)) =
      ENNReal.ofReal (a * Matrix.trace (W * Jmat * I⁻¹ * Jmat.transpose)) := by
  /- @proof-region region.target-node.session.21b7af196dcf765d begin -/
  intro p m I hI a ha q hq_add hq_smul hq_equiv J W hW
  let Jmat := derivativeMatrix J
  let A := CFC.sqrt (a • I⁻¹)
  let G : Measure (Fin p → ℝ) := Measure.pi (fun _ : Fin p => gaussianReal 0 1)
  let N : (Fin p → ℝ) → Vec p := fun u => WithLp.toLp 2 (A.mulVec u)
  let Y : Vec p → Measure (Vec p) := fun h => Measure.map (fun u => h + N u) G
  let F : ℝ := Matrix.trace (W * Jmat * I⁻¹ * Jmat.transpose)
  let risk (D : Kernel (Vec p) (Vec m)) (h : Vec p) : ℝ≥0∞ :=
    ∫⁻ y, ∫⁻ z, loss W z (J h) ∂(D y) ∂(Y h)
  let value (R : {r : ℝ // 0 < r}) : ℝ≥0∞ :=
    ⨅ D : {D : Kernel (Vec p) (Vec m) // IsMarkovKernel D},
      ⨆ h : {h : Vec p // q h ≤ R.val}, risk D.val h.val
  change (⨆ R, value R) = ENNReal.ofReal (a * F)
  have hJ : Measurable J := J.continuous.measurable
  have hN : Continuous N := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin p => ℝ)).comp (continuous_pi fun i => ?_)
    change Continuous (fun u : Fin p → ℝ => ∑ j, A i j * u j)
    fun_prop
  have hLoss (b : Vec m) : Measurable (fun z : Vec m => loss W z b) := by
    unfold loss
    have hc (i : Fin m) : Continuous (fun z : Vec m => z i) :=
      PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i
    fun_prop
  have hMoment : (∫⁻ u, loss W (J (N u)) 0 ∂G) = ENNReal.ofReal (a * F) := by
    have hp : (0 : Matrix (Fin p) (Fin p) ℝ) ≤ a • I⁻¹ :=
      Matrix.nonneg_iff_posSemidef.mpr (hI.inv.posSemidef.smul ha.le)
    have hAt : A.transpose = A := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
    have hAA : A * A.transpose = a • I⁻¹ := by
      rw [hAt]
      exact (CStarAlgebra.nonneg_iff_eq_sqrt_mul_sqrt.mp hp).symm
    have hm := standard_gaussian_linear_quadratic_moment_91bba31f A J W hW
    change (∫⁻ u, loss W (J (N u)) 0 ∂G) =
      ENNReal.ofReal (Matrix.trace (W * Jmat * (A * A.transpose) * Jmat.transpose)) at hm
    rw [hm, hAA, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
    rfl
  have hRiskJ (h : Vec p) : risk (Kernel.deterministic J hJ) h =
      ENNReal.ofReal (a * F) := by
    have hdet (y : Vec p) :
        (∫⁻ z, loss W z (J h) ∂((Kernel.deterministic J hJ) y)) =
          loss W (J y) (J h) := Kernel.lintegral_deterministic hJ
    change (∫⁻ y, ∫⁻ z, loss W z (J h) ∂((Kernel.deterministic J hJ) y) ∂(Y h)) = _
    simp only [hdet]
    change (∫⁻ y, loss W (J y) (J h) ∂(Measure.map (fun u => h + N u) G)) = _
    have hm : Measurable (fun y : Vec p => loss W (J y) (J h)) := (hLoss (J h)).comp hJ
    have hs : Measurable (fun u => h + N u) := (continuous_const.add hN).measurable
    rw [lintegral_map hm hs, ← hMoment]
    apply lintegral_congr
    intro u
    simp [loss, map_add, add_sub_cancel_left]
  refine le_antisymm ?_ ?_
  · refine iSup_le (fun R => ?_)
    let D : {D : Kernel (Vec p) (Vec m) // IsMarkovKernel D} :=
      ⟨Kernel.deterministic J hJ, inferInstance⟩
    exact (iInf_le _ D).trans (iSup_le fun h => (hRiskJ h.val).le)
  · let prior (t : ℝ) : Measure (Vec p) := Measure.map (fun u => t • N u) G
    have hY0 : Y 0 = Measure.map N G := by
      change Measure.map (fun u => (0 : Vec p) + N u) G = _
      simp only [zero_add]
    have hB : (∫⁻ x, loss W (J x) 0 ∂(Measure.map N G)) =
        ENNReal.ofReal (a * F) := by
      rw [← hY0, ← hRiskJ 0]
      change _ = ∫⁻ y, ∫⁻ z, loss W z (J 0) ∂((Kernel.deterministic J hJ) y) ∂(Y 0)
      simp only [map_zero, Kernel.lintegral_deterministic hJ]
    have hBayes (t : ℝ) (ht : 0 < t) (D : Kernel (Vec p) (Vec m))
        (hD : IsMarkovKernel D) :
        ENNReal.ofReal (t ^ 2 / (1 + t ^ 2)) * ENNReal.ofReal (a * F) ≤
          ∫⁻ h, risk D h ∂(prior t) := by
      have hb := gaussian_shift_prior_quadratic_lower_3e6d5d33 A J W hW t ht D hD
      change ENNReal.ofReal (t ^ 2 / (1 + t ^ 2)) *
        (∫⁻ x, loss W (J x) 0 ∂(Measure.map N G)) ≤ ∫⁻ h, risk D h ∂(prior t) at hb
      rwa [hB] at hb
    have hPriorMoment (t : ℝ) :
        (∫⁻ h : Vec p, ENNReal.ofReal (‖h‖ ^ 2) ∂(prior t)) ≠ ⊤ := by
      have hnorm (x : Vec p) : loss (1 : Matrix (Fin p) (Fin p) ℝ) x 0 =
          ENNReal.ofReal (‖x‖ ^ 2) := by
        have hi (i : Fin p) : (∑ j : Fin p, (1 : Matrix (Fin p) (Fin p) ℝ) i j * x j) = x i :=
          congrFun (Matrix.one_mulVec (fun j : Fin p => x j)) i
        unfold loss
        rw [EuclideanSpace.norm_sq_eq x]
        simp only [PiLp.zero_apply, sub_zero, hi, ← pow_two, Real.norm_eq_abs, sq_abs]
      have hsm (u : Fin p → ℝ) : WithLp.toLp 2 ((t • A).mulVec u) = t • N u := by
        rw [Matrix.smul_mulVec]
        rfl
      have hm := standard_gaussian_linear_quadratic_moment_91bba31f (t • A)
        (ContinuousLinearMap.id ℝ (Vec p)) (1 : Matrix (Fin p) (Fin p) ℝ) Matrix.PosDef.one
      dsimp only at hm
      simp only [ContinuousLinearMap.id_apply, hsm, hnorm] at hm
      have hf : Measurable (fun h : Vec p => ENNReal.ofReal (‖h‖ ^ 2)) := by fun_prop
      have hg : Measurable (fun u => t • N u) := (continuous_const.smul hN).measurable
      change (∫⁻ h : Vec p, ENNReal.ofReal (‖h‖ ^ 2) ∂(Measure.map (fun u => t • N u) G)) ≠ ⊤
      rw [lintegral_map hf hg, hm]
      exact ENNReal.ofReal_ne_top
    let S := CFC.sqrt W
    let L : Vec m →L[ℝ] Vec m := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m)) S
    have hSS : S.transpose * S = W := by
      have hSt : S.transpose = S := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.eq
      rw [hSt]
      exact (CStarAlgebra.nonneg_iff_eq_sqrt_mul_sqrt.mp
        (Matrix.nonneg_iff_posSemidef.mpr hW.posSemidef)).symm
    have hL (x : Vec m) : (L x).ofLp = S.mulVec x.ofLp := by
      change ((↑((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m)) S) : Vec m →ₗ[ℝ] Vec m) x).ofLp = _
      rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_apply]
    have hlossL (z b : Vec m) : loss W z b = ENNReal.ofReal (‖L z - L b‖ ^ 2) := by
      rw [← map_sub, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      change loss W z b = ENNReal.ofReal ((L (z - b)).ofLp ⬝ᵥ (L (z - b)).ofLp)
      rw [hL, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hSS]
      unfold loss dotProduct Matrix.mulVec
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      exact mul_comm _ _
    let clip (r : ℝ) (z : Vec m) : Vec m :=
      if r < ‖L z‖ then (r / ‖L z‖) • z else z
    have hClipMeas (r : ℝ) : Measurable (clip r) := by
      apply Measurable.ite
      · exact measurableSet_lt measurable_const L.continuous.norm.measurable
      · fun_prop
      · exact measurable_id
    have hClipNorm {r : ℝ} (hr : 0 ≤ r) (z : Vec m) : ‖L (clip r z)‖ ≤ r := by
      by_cases hz : r < ‖L z‖
      · have hn : 0 < ‖L z‖ := hr.trans_lt hz
        have hk : 0 ≤ r / ‖L z‖ := div_nonneg hr hn.le
        simp only [clip, if_pos hz, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
        rw [div_mul_cancel₀ _ hn.ne']
      · simpa only [clip, if_neg hz] using le_of_not_gt hz
    have hClipLoss {r : ℝ} (hr : 0 ≤ r) (z b : Vec m) (hb : ‖L b‖ ≤ r) :
        loss W (clip r z) b ≤ loss W z b := by
      by_cases hz : r < ‖L z‖
      · have hn : 0 < ‖L z‖ := hr.trans_lt hz
        let k := r / ‖L z‖
        have hk : 0 ≤ k := div_nonneg hr hn.le
        have hk1 : k ≤ 1 := (div_le_iff₀ hn).2 (by simpa using hz.le)
        have hkr : k * ‖L z‖ = r := div_mul_cancel₀ _ hn.ne'
        simp only [hlossL, clip, if_pos hz, map_smul]
        change ENNReal.ofReal (‖k • L z - L b‖ ^ 2) ≤ ENNReal.ofReal (‖L z - L b‖ ^ 2)
        apply ENNReal.ofReal_le_ofReal
        rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hk]
        have hi := (real_inner_le_norm (L z) (L b)).trans
          (mul_le_mul_of_nonneg_left hb hn.le)
        rw [← hkr] at hi
        have hdiff : 0 ≤ (1 + k) * ‖L z‖ ^ 2 - 2 * inner ℝ (L z) (L b) := by
          have hprod := mul_nonneg (sub_nonneg.mpr hk1) (sq_nonneg ‖L z‖)
          nlinarith only [hi, hprod]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hk1) hdiff]
      · simp only [clip, if_neg hz, le_refl]
    obtain ⟨c, C, hc, hC, hq⟩ := hq_equiv
    let M : ℝ := ‖L.comp J‖
    have hM : 0 ≤ M := norm_nonneg _
    have hMbound (h : Vec p) : ‖L (J h)‖ ≤ M * ‖h‖ := (L.comp J).le_opNorm h
    let s (n : ℕ) : ℝ := 1 + (n : ℝ)
    have hs (n : ℕ) : 0 < s n := by dsimp [s]; positivity
    let Rn (n : ℕ) : {r : ℝ // 0 < r} := ⟨C * s n, mul_pos hC (hs n)⟩
    let f (h : Vec p) : ℝ≥0∞ := ENNReal.ofReal ((2 * M) ^ 2 * ‖h‖ ^ 2)
    let tail (n : ℕ) : Set (Vec p) := {h | s n < ‖h‖}
    have htailMeas (n : ℕ) : MeasurableSet (tail n) :=
      measurableSet_lt measurable_const (by fun_prop)
    have hfm : Measurable f := by dsimp [f]; fun_prop
    have hFixed (t : ℝ) (ht : 0 < t) :
        ENNReal.ofReal (t ^ 2 / (1 + t ^ 2)) * ENNReal.ofReal (a * F) ≤ ⨆ R, value R := by
      let μ := prior t
      haveI : IsProbabilityMeasure μ :=
        Measure.isProbabilityMeasure_map ((continuous_const.smul hN).measurable.aemeasurable)
      let E (n : ℕ) : ℝ≥0∞ := ∫⁻ h, (tail n).indicator f h ∂μ
      have hE : Tendsto E atTop (𝓝 0) := by
        have hfin : (∫⁻ h, f h ∂μ) ≠ ⊤ := by
          simp only [f, ENNReal.ofReal_mul (sq_nonneg (2 * M))]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hPriorMoment t)
        have hsLim : Tendsto s atTop atTop :=
          tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop
        have hDom := tendsto_lintegral_of_dominated_convergence (μ := μ)
          (F := fun n => (tail n).indicator f) (f := fun _ => 0) f
          (fun n => hfm.indicator (htailMeas n))
          (fun n => Filter.Eventually.of_forall fun h => by
            by_cases hh : h ∈ tail n <;> simp [hh]) hfin
          (Filter.Eventually.of_forall fun h => by
            apply (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr'
            filter_upwards [hsLim.eventually_ge_atTop ‖h‖] with n hn
            have hh : h ∉ tail n := not_lt_of_ge hn
            simp [hh])
        simpa only [lintegral_const, zero_mul] using hDom
      let b := ENNReal.ofReal (t ^ 2 / (1 + t ^ 2)) * ENNReal.ofReal (a * F)
      have hwin (n : ℕ) : b ≤ value (Rn n) + E n := by
        apply tsub_le_iff_right.mp
        change b - E n ≤ ⨅ D : {D : Kernel (Vec p) (Vec m) // IsMarkovKernel D},
          ⨆ h : {h : Vec p // q h ≤ (Rn n).val}, risk D.val h.val
        apply le_iInf
        intro D
        apply tsub_le_iff_right.mpr
        let worst : ℝ≥0∞ := ⨆ h : {h : Vec p // q h ≤ (Rn n).val}, risk D.val h.val
        change b ≤ worst + E n
        let r := M * s n
        have hr : 0 ≤ r := mul_nonneg hM (hs n).le
        let Dc := D.val.map (clip r)
        haveI : IsMarkovKernel D.val := D.property
        have hDc : IsMarkovKernel Dc := Kernel.IsMarkovKernel.map D.val (hClipMeas r)
        refine (hBayes t ht Dc hDc).trans ?_
        have hPt (h : Vec p) : risk Dc h ≤ worst + (tail n).indicator f h := by
          change (∫⁻ y, ∫⁻ z, loss W z (J h) ∂(Dc y) ∂(Y h)) ≤ _
          have hy (y : Vec p) :
              (∫⁻ z, loss W z (J h) ∂(Dc y)) = (∫⁻ z, loss W (clip r z) (J h) ∂(D.val y)) :=
            Kernel.lintegral_map D.val (hClipMeas r) y (hLoss (J h))
          simp only [hy]
          by_cases hh : h ∈ tail n
          · have ht' : s n < ‖h‖ := hh
            have hbound (z : Vec m) : loss W (clip r z) (J h) ≤ f h := by
              rw [hlossL]
              have hle : ‖L (clip r z) - L (J h)‖ ≤ (2 * M) * ‖h‖ := calc
                _ ≤ ‖L (clip r z)‖ + ‖L (J h)‖ := norm_sub_le _ _
                _ ≤ r + M * ‖h‖ := add_le_add (hClipNorm hr z) (hMbound h)
                _ ≤ (2 * M) * ‖h‖ := by
                  dsimp [r]
                  linarith only [mul_le_mul_of_nonneg_left ht'.le hM]
              apply ENNReal.ofReal_le_ofReal
              dsimp [f]
              rw [← mul_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) hle 2
            haveI : IsProbabilityMeasure (Y h) :=
              Measure.isProbabilityMeasure_map ((continuous_const.add hN).measurable.aemeasurable)
            have hhBound : (∫⁻ y, ∫⁻ z, loss W (clip r z) (J h) ∂(D.val y) ∂(Y h)) ≤ f h := by
              calc
                _ ≤ ∫⁻ _ : Vec p, f h ∂(Y h) := by
                  apply lintegral_mono
                  intro y
                  haveI : IsProbabilityMeasure (D.val y) := IsMarkovKernel.isProbabilityMeasure y
                  calc
                    _ ≤ ∫⁻ _ : Vec m, f h ∂(D.val y) := lintegral_mono hbound
                    _ = f h := by simp
                _ = f h := by simp
            exact hhBound.trans (by simp [hh])
          · have ht' : ‖h‖ ≤ s n := le_of_not_gt hh
            have hb : ‖L (J h)‖ ≤ r := (hMbound h).trans (mul_le_mul_of_nonneg_left ht' hM)
            have hqR : q h ≤ (Rn n).val := (hq h).2.trans (mul_le_mul_of_nonneg_left ht' hC.le)
            have hle : (∫⁻ y, ∫⁻ z, loss W (clip r z) (J h) ∂(D.val y) ∂(Y h)) ≤ risk D.val h :=
              lintegral_mono (fun y => lintegral_mono (fun z => hClipLoss hr z (J h) hb))
            exact hle.trans (by simpa [hh, worst] using
              (le_iSup (fun h' : {h : Vec p // q h ≤ (Rn n).val} => risk D.val h'.val) ⟨h, hqR⟩))
        calc
          (∫⁻ h, risk Dc h ∂μ) ≤ ∫⁻ h, worst + (tail n).indicator f h ∂μ := lintegral_mono hPt
          _ = worst + E n := by rw [lintegral_add_left measurable_const]; simp [E]
      let v : ℝ≥0∞ := ⨆ R, value R
      have hv : Tendsto (fun n => v + E n) atTop (𝓝 v) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := v)).add hE
      apply ge_of_tendsto hv
      exact Filter.Eventually.of_forall fun n => (hwin n).trans
        (add_le_add (le_iSup value (Rn n)) le_rfl)
    have hden : Tendsto (fun t : ℝ => 1 + t ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
    have hfrac : Tendsto (fun t : ℝ => t ^ 2 / (1 + t ^ 2)) atTop (𝓝 1) := by
      have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hden
      have hh : Tendsto (fun t : ℝ => 1 - (1 + t ^ 2)⁻¹) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hi
      apply hh.congr'
      filter_upwards with t
      have hne : (1 + t ^ 2) ≠ 0 := by positivity
      field_simp
      <;> ring
    have hlim := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hfrac)
      (Or.inr (ENNReal.ofReal_ne_top (r := a * F)))
    simp only [ENNReal.ofReal_one, one_mul] at hlim
    apply le_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact hFixed t ht
  /- @proof-region region.target-node.session.21b7af196dcf765d end -/

end Statlib.Imported

