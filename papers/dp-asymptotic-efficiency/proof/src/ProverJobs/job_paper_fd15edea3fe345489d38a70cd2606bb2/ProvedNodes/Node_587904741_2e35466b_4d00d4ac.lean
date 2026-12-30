import Lean
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Vocabulary
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Base
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.ExternalNodes.Node_7f68e9380c574d74be1e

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
theorem clipped_partition_transfer_2e35466b : ∀ {X : Type*} [MeasurableSpace X] {p m : ℕ}
    (P0 : Measure X) [IsProbabilityMeasure P0]
    (s : X → Vec p) (hs : Measurable s) (hsL2 : MemLp s 2 P0)
    (hsCenter : (∫ x, s x ∂P0) = 0)
    (part : PositivePartition P0)
    (J : Vec p →L[ℝ] Vec m) (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (K : Kernel (AmbientSpace P0) (Vec m))
    (hK : profilePrivateOn ambientDist kappa K)
    (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M)
    (hwindow : ∀ h : Vec p, qZero P0 s h ≤ R → ‖h‖ ≤ M),
    let sPart : X → Vec p := fun x =>
      (cellProb part (part.label x))⁻¹ •
        (∫ y in part.label ⁻¹' {part.label x}, s y ∂P0)
    let jNorm : ℝ :=
      ⨆ v : {v : Vec p // ‖v‖ ≤ 1}, Real.sqrt ((loss W (J v.val) 0).toReal)
    let b : ℝ := 1 + M * jNorm
    let omega : ℝ → ℝ := fun d => min 1 (phi kappa d)
    let B : Vec p → CountSpace part.size := fun h =>
      ⟨cellShift part s h, by
        let A : Fin part.size → Set X := fun i => part.label ⁻¹' {i}
        have hA : ∀ i, MeasurableSet (A i) :=
          fun i => part.measurable_label (MeasurableSet.singleton i)
        have hDisj : Pairwise (Function.onFun Disjoint A) := by
          intro i j hij
          apply Set.disjoint_left.mpr
          intro x hxi hxj
          simp only [A, Set.mem_preimage, Set.mem_singleton_iff] at hxi hxj
          exact hij (hxi.symm.trans hxj)
        have hUnion : (⋃ i, A i) = Set.univ := by
          ext x
          simp only [A, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_univ, iff_true]
          exact ⟨part.label x, rfl⟩
        have hf : Integrable (scoreEval s h) P0 :=
          memLp_one_iff_integrable.mp (scoreEval_memLp_one hsL2 h)
        have hSum := integral_iUnion hA hDisj hf.integrableOn
        rw [hUnion, Measure.restrict_univ, tsum_fintype] at hSum
        change (∑ i, ∫ x in A i, scoreEval s h x ∂P0) = 0
        rw [← hSum]
        let T : Vec p →L[ℝ] ℝ :=
          ∑ j : Fin p, h j • PiLp.proj 2 (fun _ : Fin p => ℝ) j
        have hT (x : X) : scoreEval s h x = T (s x) := by
          simp [T, scoreEval, ContinuousLinearMap.sum_apply, PiLp.proj, smul_eq_mul]
        simp only [hT]
        rw [T.integral_comp_comm (memLp_one_iff_integrable.mp
          (hsL2.mono_exponent (by norm_num))), hsCenter, map_zero]⟩
    ∃ L : Kernel (CountSpace part.size) (Vec m),
      profilePrivate kappa L ∧
        ∀ h : Vec p, qZero P0 s h ≤ R →
          (∫⁻ z, loss W z (J h) ∂(L (B h))) ≤
            (∫⁻ z, loss W z (J h) ∂(K (ambientScore s hsL2 h))) +
              ENNReal.ofReal (4 * b ^ 2 *
                omega ((M / 2) * (eLpNorm (fun x => s x - sPart x) 2 P0).toReal)) := by
  /- @proof-region region.target-node.session.bdf17ef788f7f70b begin -/
  intro X _ p m P0 _ s hs hsL2 hsCenter part J W hW kappa hkappa K hK R M hR hM hwindow
  intro sPart jNorm b omega B
  letI : IsMarkovKernel K := hK.1
  have hk0 : 0 ≤ kappa := hkappa.1
  have hphi : Monotone (phi kappa) := by
    intro x y hxy
    by_cases hk : kappa = 0
    · simpa [phi, hk] using hxy
    · simp only [phi, hk, if_false]
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hk0)) 1) hk0
  have homega : Monotone omega := fun x y hxy => min_le_min le_rfl (hphi hxy)
  let A : Fin part.size → Set X := fun i => part.label ⁻¹' {i}
  have hA (i : Fin part.size) : MeasurableSet (A i) :=
    part.measurable_label (MeasurableSet.singleton i)
  have hsInt : Integrable s P0 :=
    memLp_one_iff_integrable.mp (hsL2.mono_exponent (by norm_num))
  let T (h : Vec p) : Vec p →L[ℝ] ℝ :=
    ∑ j : Fin p, h j • PiLp.proj 2 (fun _ : Fin p => ℝ) j
  have hT (h : Vec p) (v : Vec p) : T h v = ∑ j : Fin p, h j * v j := by
    simp [T, ContinuousLinearMap.sum_apply, PiLp.proj, smul_eq_mul]
  have hTscore (h : Vec p) (x : X) : T h (s x) = scoreEval s h x := hT h (s x)
  have hcenter (h : Vec p) : (∫ x, scoreEval s h x ∂P0) = 0 := by
    simp only [← hTscore, (T h).integral_comp_comm hsInt, hsCenter, map_zero]
  have hTcell (h : Vec p) (i : Fin part.size) :
      T h (∫ y in A i, s y ∂P0) = cellShift part s h i := by
    rw [← (T h).integral_comp_comm hsInt.integrableOn]
    simp only [hTscore, cellShift, A]
  have hPartScore (h : Vec p) (x : X) :
      T h (sPart x) = (B h).val (part.label x) / cellProb part (part.label x) := by
    change T h ((cellProb part (part.label x))⁻¹ • (∫ y in A (part.label x), s y ∂P0)) = _
    rw [map_smul, hTcell, smul_eq_mul, div_eq_mul_inv, mul_comm]
  obtain ⟨C, hC⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hW.posSemidef
  let U : Vec m →ₗ[ℝ] Vec m := Matrix.toEuclideanLin C
  have hscale (z : Vec m) (a : ℝ) : ‖U (a • z)‖ = |a| * ‖U z‖ := by
    rw [map_smul, norm_smul]
    rfl
  let F : Vec p → ℝ := fun v => ‖U (J v)‖
  have hF0 : F 0 = 0 := by simp [F]
  have hFscale (v : Vec p) (a : ℝ) : F (a • v) = |a| * F v := by
    simp only [F, map_smul J, hscale]
  have hCnorm (v : Vec m) : ‖U v‖ ^ 2 =
      ∑ i : Fin m, v i * (∑ j : Fin m, W i j * v j) := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ i, ‖((Matrix.toEuclideanLin C) v).ofLp i‖ ^ 2) = _
    rw [Matrix.toEuclideanLin_apply]
    change (∑ i, ‖C.mulVec v.ofLp i‖ ^ 2) = _
    change _ = dotProduct v.ofLp (W.mulVec v.ofLp)
    rw [hC, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hc' : Matrix.vecMul v.ofLp C.conjTranspose = C.mulVec v.ofLp := by
      have he := Matrix.mulVec_conjTranspose C.conjTranspose v.ofLp
      simpa using he.symm
    rw [hc']
    simp [dotProduct, Real.norm_eq_abs, sq_abs, pow_two]
  have hloss (z t : Vec m) : loss W z t = ENNReal.ofReal (‖U (z - t)‖ ^ 2) := by
    unfold loss
    rw [hCnorm]
    rfl
  let V := (U.toContinuousLinearMap).comp J
  have hFbound (v : Vec p) : F v ≤ ‖V‖ * ‖v‖ := V.le_opNorm v
  have hJN : jNorm = ⨆ v : {v : Vec p // ‖v‖ ≤ 1}, F v.val := by
    change (⨆ v : {v : Vec p // ‖v‖ ≤ 1}, Real.sqrt (loss W (J v.val) 0).toReal) = _
    simp [hloss, ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), F]
  have hJNle (v : Vec p) (hv : ‖v‖ ≤ 1) : F v ≤ jNorm := by
    rw [hJN]
    refine le_ciSup (f := fun w : {w : Vec p // ‖w‖ ≤ 1} => F w.val) ?_ ⟨v, hv⟩
    refine ⟨‖V‖, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact (hFbound w.val).trans (by simpa using mul_le_mul_of_nonneg_left w.prop (norm_nonneg V))
  have hJN0 : 0 ≤ jNorm := by simpa [hF0] using hJNle 0 (by simp)
  have hb : 0 < b := by
    change 0 < 1 + M * jNorm
    linarith [mul_nonneg hM hJN0]
  have hTarget (h : Vec p) (hh : ‖h‖ ≤ M) : ‖U (J h)‖ ≤ b := by
    change F h ≤ 1 + M * jNorm
    by_cases hzero : h = 0
    · rw [hzero, hF0]
      exact hb.le
    have hn : 0 < ‖h‖ := norm_pos_iff.mpr hzero
    let v : Vec p := ‖h‖⁻¹ • h
    have hv : ‖v‖ ≤ 1 := by simp [v, norm_smul, abs_of_pos hn, hn.ne']
    have heq : ‖h‖ • v = h := by simp [v, smul_smul, hn.ne']
    have hFeq : F h = ‖h‖ * F v := by
      simpa only [heq, abs_of_pos hn] using hFscale v ‖h‖
    have hh' : F h ≤ M * jNorm := by
      rw [hFeq]
      exact mul_le_mul hh (hJNle v hv) (norm_nonneg _) hM
    linarith
  let clip : Vec m → Vec m := fun z => if ‖U z‖ ≤ b then z else (b / ‖U z‖) • z
  have hUmeas : Measurable U := U.continuous_of_finiteDimensional.measurable
  have hclipM : Measurable clip :=
    Measurable.ite (measurableSet_le hUmeas.norm measurable_const) measurable_id
      ((measurable_const.div hUmeas.norm).smul measurable_id)
  have hclipNorm (z : Vec m) : ‖U (clip z)‖ ≤ b := by
    by_cases hz : ‖U z‖ ≤ b
    · simpa only [clip, if_pos hz] using hz
    have hn : 0 < ‖U z‖ := hb.trans (lt_of_not_ge hz)
    simp only [clip, if_neg hz, hscale, abs_of_pos (div_pos hb hn), div_mul_cancel₀ _ hn.ne', le_rfl]
  have hclipRisk (z t : Vec m) (ht : ‖U t‖ ≤ b) :
      ‖U (clip z - t)‖ ^ 2 ≤ ‖U (z - t)‖ ^ 2 := by
    by_cases hz : ‖U z‖ ≤ b
    · simp only [clip, if_pos hz, le_rfl]
    let a : ℝ := ‖U z‖
    let r : ℝ := b / a
    have ha : 0 < a := hb.trans (lt_of_not_ge hz)
    have hr : 0 < r := div_pos hb ha
    have hra : r * a = b := div_mul_cancel₀ _ ha.ne'
    have hr1 : r ≤ 1 := (div_le_iff₀ ha).2 (by simpa [a] using (lt_of_not_ge hz).le)
    have hin : inner ℝ (U z) (U t) ≤ a * b :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ht ha.le)
    have hprod : 0 ≤ (1 - r) * (a * (a + b) - 2 * inner ℝ (U z) (U t)) := by
      apply mul_nonneg (sub_nonneg.mpr hr1)
      have hab : 0 ≤ a * (a - b) := mul_nonneg ha.le (sub_nonneg.mpr (lt_of_not_ge hz).le)
      linarith
    have hquad : r ^ 2 * a ^ 2 = b ^ 2 := by rw [← mul_pow, hra]
    have hrab : r * (a * b) = b * b := by rw [← mul_assoc, hra]
    have hraa : r * (a * a) = b * a := by rw [← mul_assoc, hra]
    simp only [clip, if_neg hz, map_sub, map_smul, norm_sub_sq_real, norm_smul,
      Real.norm_eq_abs, real_inner_smul_left]
    change (|r| * a) ^ 2 - 2 * (r * inner ℝ (U z) (U t)) + ‖U t‖ ^ 2 ≤
      a ^ 2 - 2 * inner ℝ (U z) (U t) + ‖U t‖ ^ 2
    rw [abs_of_pos hr, hra]
    linarith only [hprod, hrab, hraa]
  have hclipBound (z t : Vec m) (ht : ‖U t‖ ≤ b) :
      ‖U (clip z - t)‖ ^ 2 ≤ 4 * b ^ 2 := by
    have hn : ‖U (clip z - t)‖ ≤ 2 * b := by
      rw [map_sub]
      linarith [norm_sub_le (U (clip z)) (U t), hclipNorm z]
    nlinarith [sq_nonneg (‖U (clip z - t)‖ - 2 * b),
      mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 2 * b + ‖U (clip z - t)‖ by positivity)]
  let cap : ℝ := 4 * b ^ 2
  have hcap : 0 ≤ cap := by dsimp [cap]; positivity
  have hIntegral {μ ν : Measure (Vec m)} (f : Vec m → ℝ) (hf : Measurable f)
      (hf0 : ∀ z, 0 ≤ f z) (hfCap : ∀ z, f z ≤ cap) (ε : ℝ)
      (hevent : ∀ S : Set (Vec m), MeasurableSet S →
        μ S ≤ ν S + ENNReal.ofReal ε) :
      (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ≤ (∫⁻ z, ENNReal.ofReal (f z) ∂ν) +
        ENNReal.ofReal (cap * ε) := by
    let D : ℝ → Set (Vec m) := fun t => {z | t < f z}
    have hD (t : ℝ) : MeasurableSet (D t) := measurableSet_lt measurable_const hf
    have hLayer (ρ : Measure (Vec m)) :
        (∫⁻ z, ENNReal.ofReal (f z) ∂ρ) = ∫⁻ t in Set.Ioo 0 cap, ρ (D t) := by
      rw [lintegral_eq_lintegral_meas_lt ρ (Eventually.of_forall hf0) hf.aemeasurable]
      have heq : Set.Ioo (0 : ℝ) cap = Set.Iio cap ∩ Set.Ioi 0 := by
        ext t
        exact and_comm
      rw [heq, ← Measure.restrict_restrict measurableSet_Iio]
      rw [← lintegral_indicator measurableSet_Iio]
      apply lintegral_congr
      intro t
      change ρ (D t) = (Set.Iio cap).indicator (fun t => ρ (D t)) t
      by_cases ht : t ∈ Set.Iio cap
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        have hempty : D t = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro z hz
          exact ht (lt_of_lt_of_le hz (hfCap z))
        rw [hempty, measure_empty]
    rw [hLayer μ, hLayer ν]
    calc
      _ ≤ ∫⁻ t in Set.Ioo 0 cap, ENNReal.ofReal ε + ν (D t) := by
        apply lintegral_mono
        intro t
        simpa only [add_comm] using hevent _ (hD t)
      _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo, sub_zero]
        rw [add_comm, mul_comm, ← ENNReal.ofReal_mul hcap]
  let Kclip := K.map clip
  letI : IsMarkovKernel Kclip := Kernel.IsMarkovKernel.map K hclipM
  have hKclip : profilePrivateOn ambientDist kappa Kclip := by
    refine ⟨inferInstance, ?_⟩
    intro a a' S hS
    change (K.map clip) a S ≤ ENNReal.ofReal (Real.exp (kappa * ambientDist a a')) *
      (K.map clip) a' S + ENNReal.ofReal ((1 - kappa) * phi kappa (ambientDist a a'))
    rw [Kernel.map_apply K hclipM, Kernel.map_apply K hclipM,
      Measure.map_apply hclipM hS, Measure.map_apply hclipM hS]
    exact hK.2 a a' _ (hclipM hS)
  have hFinish (I : CountSpace part.size → AmbientSpace P0) (hI : Measurable I)
      (hId : ∀ a a', ambientDist (I a) (I a') = countDist a a')
      (hCompare : ∀ a a' : AmbientSpace P0, ∀ S : Set (Vec m), MeasurableSet S →
        K a S ≤ K a' S + ENNReal.ofReal (omega (ambientDist a a')))
      (hApprox : ∀ h, ambientDist (I (B h)) (ambientScore s hsL2 h) ≤
        (‖h‖ / 2) * (eLpNorm (fun x => s x - sPart x) 2 P0).toReal) :
      ∃ L : Kernel (CountSpace part.size) (Vec m), profilePrivate kappa L ∧
        ∀ h, qZero P0 s h ≤ R →
          (∫⁻ z, loss W z (J h) ∂(L (B h))) ≤
            (∫⁻ z, loss W z (J h) ∂(K (ambientScore s hsL2 h))) +
              ENNReal.ofReal (cap * omega ((M / 2) *
                (eLpNorm (fun x => s x - sPart x) 2 P0).toReal)) := by
    refine ⟨Kclip.comap I hI, ⟨Kernel.IsMarkovKernel.comap Kclip hI, ?_⟩, ?_⟩
    · intro a a' S hS
      rw [Kernel.comap_apply, Kernel.comap_apply, ← hId]
      exact hKclip.2 _ _ _ hS
    · intro h hh
      let a := I (B h)
      let a' := ambientScore s hsL2 h
      let ε := omega ((M / 2) * (eLpNorm (fun x => s x - sPart x) 2 P0).toReal)
      have hε : omega (ambientDist a a') ≤ ε := by
        apply homega
        exact (hApprox h).trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (hwindow h hh) (by norm_num)) ENNReal.toReal_nonneg)
      have ht := hTarget h (hwindow h hh)
      let f : Vec m → ℝ := fun z => ‖U (clip z - J h)‖ ^ 2
      have hf : Measurable f := (hUmeas.comp (hclipM.sub measurable_const)).norm.pow_const 2
      have hlm : Measurable (fun z => loss W z (J h)) := by
        simp only [hloss]
        exact ((hUmeas.comp (measurable_id.sub measurable_const)).norm.pow_const (2 : ℕ)).ennreal_ofReal
      rw [Kernel.comap_apply]
      change (∫⁻ z, loss W z (J h) ∂((K.map clip) a)) ≤
        (∫⁻ z, loss W z (J h) ∂(K a')) + ENNReal.ofReal (cap * ε)
      rw [Kernel.map_apply K hclipM, lintegral_map hlm hclipM]
      simp only [hloss]
      change (∫⁻ z, ENNReal.ofReal (f z) ∂(K a)) ≤ _
      refine (hIntegral (ν := K a') f hf (fun z => sq_nonneg _)
        (fun z => hclipBound z _ ht) ε ?_).trans ?_
      · intro S hS
        exact (hCompare a a' S hS).trans (add_le_add_right (ENNReal.ofReal_le_ofReal hε) _)
      · exact add_le_add_left (lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (hclipRisk z _ ht))) _
  have hCompare (a a' : AmbientSpace P0) (S : Set (Vec m)) (hS : MeasurableSet S) :
      K a S ≤ K a' S + ENNReal.ofReal (omega (ambientDist a a')) := by
    let d := ambientDist a a'
    have hd : 0 ≤ d := by dsimp [d, ambientDist]; positivity
    have hf0 : 0 ≤ phi kappa d := by
      have hfz : phi kappa 0 = 0 := by by_cases hk : kappa = 0 <;> simp [phi, hk]
      simpa only [hfz] using hphi hd
    have heq : Real.exp (kappa * d) - 1 = kappa * phi kappa d := by
      by_cases hk : kappa = 0
      · simp [hk]
      · simp only [phi, hk, if_false]
        field_simp
    have hExp : 1 ≤ Real.exp (kappa * d) := Real.one_le_exp (mul_nonneg hk0 hd)
    have hδ : 0 ≤ (1 - kappa) * phi kappa d := mul_nonneg (sub_nonneg.mpr hkappa.2) hf0
    have haFin : K a S ≠ ⊤ := measure_ne_top _ _
    have ha'Fin : K a' S ≠ ⊤ := measure_ne_top _ _
    have hp : (K a S).toReal ≤ Real.exp (kappa * d) * (K a' S).toReal +
        (1 - kappa) * phi kappa d := by
      have hp' := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha'Fin,
          ENNReal.ofReal_ne_top⟩) (hK.2 a a' S hS)
      rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha'Fin)
        ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
        ENNReal.toReal_ofReal hδ] at hp'
    have hp1 : (K a S).toReal ≤ 1 := measureReal_le_one
    have hq1 : (K a' S).toReal ≤ 1 := measureReal_le_one
    have hφbound : (K a S).toReal ≤ (K a' S).toReal + phi kappa d := by
      have hp'' := mul_le_mul_of_nonneg_left hq1 (sub_nonneg.mpr hExp)
      linarith only [hp, hp'', heq]
    have hr : (K a S).toReal ≤ (K a' S).toReal + omega d := by
      change _ ≤ _ + min 1 (phi kappa d)
      rw [add_min]
      exact le_min (by linarith [ENNReal.toReal_nonneg (a := K a' S)]) hφbound
    have hω0 : 0 ≤ omega d := le_min zero_le_one hf0
    simpa only [ENNReal.ofReal_add ENNReal.toReal_nonneg hω0, ENNReal.ofReal_toReal haFin,
      ENNReal.ofReal_toReal ha'Fin] using ENNReal.ofReal_le_ofReal hr
  have hDisj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    simp only [A, Set.mem_preimage, Set.mem_singleton_iff] at hxi hxj
    exact hij (hxi.symm.trans hxj)
  have hUnion : (⋃ i, A i) = Set.univ := by
    ext x
    simp only [A, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact ⟨part.label x, rfl⟩
  have hFiniteLp {G : Type} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
      [SecondCountableTopology G] (g : Fin part.size → G) (q : ℝ≥0∞) :
      MemLp (g ∘ part.label) q P0 := by
    have hg : Measurable (g ∘ part.label) := Measurable.of_discrete.comp part.measurable_label
    apply MemLp.of_bound hg.aestronglyMeasurable (∑ i, ‖g i‖)
    exact Eventually.of_forall (fun x => Finset.single_le_sum
      (fun i _ => norm_nonneg (g i)) (Finset.mem_univ (part.label x)))
  have hFiniteInt (g : Fin part.size → ℝ) :
      (∫ x, g (part.label x) ∂P0) = ∑ i, cellProb part i * g i := by
    have hg : Integrable (g ∘ part.label) P0 := memLp_one_iff_integrable.mp (hFiniteLp g 1)
    have hu := integral_iUnion hA hDisj hg.integrableOn
    rw [hUnion, Measure.restrict_univ, tsum_fintype] at hu
    change (∫ x, g (part.label x) ∂P0) = _ at hu
    rw [hu]
    apply Finset.sum_congr rfl
    intro i _
    refine (setIntegral_congr_fun (hA i) (g := fun _ => g i) ?_).trans ?_
    · intro x hx
      have hx' : part.label x = i := hx
      change g (part.label x) = g i
      rw [hx']
    · exact setIntegral_const (g i)
  let D (a : CountSpace part.size) (i : Fin part.size) := a.val i / cellProb part i
  let fI (a : CountSpace part.size) : X → ℝ := D a ∘ part.label
  have hMemI (a : CountSpace part.size) : MemLp (fI a) 1 P0 := hFiniteLp (D a) 1
  let I (a : CountSpace part.size) : AmbientSpace P0 := ⟨(hMemI a).toLp _, by
    rw [integral_congr_ae (hMemI a).coeFn_toLp]
    change (∫ x, D a (part.label x) ∂P0) = 0
    rw [hFiniteInt]
    calc
      _ = ∑ i, a.val i := by
        apply Finset.sum_congr rfl
        intro i _
        have hi : cellProb part i ≠ 0 := (part.positive i).ne'
        dsimp [D]
        field_simp [hi]
      _ = 0 := a.prop⟩
  have hLpSub {a a' : Lp ℝ 1 P0} {f : X → ℝ} (hf : MemLp f 1 P0)
      (heq : (fun x => a x - a' x) =ᵐ[P0] f) : ‖a - a'‖ = ∫ x, ‖f x‖ ∂P0 := by
    rw [Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub a a').trans heq),
      eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable]
  have hIRep (a : CountSpace part.size) : (I a).val =ᵐ[P0] fI a := (hMemI a).coeFn_toLp
  have hInorm (a a' : CountSpace part.size) : ‖(I a).val - (I a').val‖ =
      ∑ i, |a.val i - a'.val i| := by
    rw [hLpSub ((hMemI a).sub (hMemI a')) ((hIRep a).sub (hIRep a'))]
    change (∫ x, ‖(D a (part.label x) - D a' (part.label x))‖ ∂P0) = _
    rw [hFiniteInt (fun i => ‖D a i - D a' i‖)]
    apply Finset.sum_congr rfl
    intro i _
    have hi : 0 < cellProb part i := part.positive i
    simp only [D, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hi]
    field_simp [hi.ne']
  have hId (a a' : CountSpace part.size) : ambientDist (I a) (I a') = countDist a a' := by
    simp only [ambientDist, countDist, hInorm]
  have hIM : Measurable I := by
    have hLip : LipschitzWith (part.size : ℝ≥0) (fun a : CountSpace part.size => (I a).val) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro a a'
      rw [dist_eq_norm, hInorm, Subtype.dist_eq]
      have hterm (i : Fin part.size) : |a.val i - a'.val i| ≤ dist a.val a'.val := by
        rw [← Real.dist_eq]
        exact (dist_pi_le_iff dist_nonneg).mp le_rfl i
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
    letI : BorelSpace (AmbientSpace P0) := ⟨rfl⟩
    exact (hLip.continuous.subtype_mk (fun a => (I a).prop)).measurable
  apply hFinish I hIM hId hCompare
  intro h
  have hSRep : (ambientScore s hsL2 h).val =ᵐ[P0] scoreEval s h := by
    let c : ℝ := ∫ x, scoreEval s h x ∂P0
    have hm : MemLp (fun x => scoreEval s h x - c) 1 P0 :=
      (scoreEval_memLp_one hsL2 h).sub (memLp_const c)
    change hm.toLp _ =ᵐ[P0] _
    exact hm.coeFn_toLp.trans (Eventually.of_forall (fun x => by simp [c, hcenter h]))
  have hf : MemLp (fun x => fI (B h) x - scoreEval s h x) 1 P0 :=
    (hMemI (B h)).sub (scoreEval_memLp_one hsL2 h)
  rw [ambientDist, hLpSub hf ((hIRep (B h)).sub hSRep)]
  have hEL2 : MemLp (fun x => s x - sPart x) 2 P0 := by
    have hP : MemLp sPart 2 P0 := hFiniteLp
      (fun i => (cellProb part i)⁻¹ • (∫ x in A i, s x ∂P0)) 2
    exact hsL2.sub hP
  have hEL1 : MemLp (fun x => s x - sPart x) 1 P0 := hEL2.mono_exponent (by norm_num)
  have hCS (v : Vec p) : ‖T h v‖ ≤ ‖h‖ * ‖v‖ := by
    rw [hT, Real.norm_eq_abs]
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using
      (abs_real_inner_le_norm h v)
  have hpoint (x : X) : ‖fI (B h) x - scoreEval s h x‖ ≤ ‖h‖ * ‖s x - sPart x‖ := by
    change ‖D (B h) (part.label x) - scoreEval s h x‖ ≤ _
    change ‖((B h).val (part.label x) / cellProb part (part.label x)) - scoreEval s h x‖ ≤ _
    rw [← hPartScore, ← hTscore, ← map_sub]
    rw [← neg_sub (s x) (sPart x), map_neg, norm_neg]
    exact hCS _
  have hbound := integral_mono (memLp_one_iff_integrable.mp hf).norm
    (Integrable.const_mul (memLp_one_iff_integrable.mp hEL1).norm ‖h‖) hpoint
  rw [integral_const_mul, integral_norm_eq_lintegral_enorm hEL1.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm] at hbound
  have h12 := ENNReal.toReal_mono hEL2.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) hEL2.aestronglyMeasurable)
  calc
    _ ≤ (1 / 2 : ℝ) * (‖h‖ * (eLpNorm (fun x => s x - sPart x) 1 P0).toReal) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (‖h‖ * (eLpNorm (fun x => s x - sPart x) 2 P0).toReal) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12 (norm_nonneg h)) (by norm_num)
    _ = _ := by ring
  /- @proof-region region.target-node.session.bdf17ef788f7f70b end -/

end Statlib.Imported

