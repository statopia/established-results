import Lean
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Vocabulary
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Base
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ProvedNodes.Node_1638444651_2b8f45d4_7aeab4d5
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ProvedNodes.Node_3065197846_46deac9d_4343a7fc

namespace PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe
open MeasureTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe.Statlib.Imported

open MeasureTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem hk_center_integrable_probability_source_6c09a4c3 : ∀ {d : ℕ}
    (lam : ℝ) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (K : ℝ → Measure (HKSpace d))
    (kappa : ProbabilityTheory.Kernel (Set.Icc (0 : ℝ) 1) (HKSpace d))
    [ProbabilityTheory.IsMarkovKernel kappa]
    (hK : ∀ s : Set.Icc (0 : ℝ) 1, kappa s = K s.val)
    (u : ℝ → HKSpace d → ℝ) (w : ℝ → HKSpace d → HKSpace d)
    (hmeas : Measurable (fun z : ℝ × HKSpace d => (u z.1 z.2, w z.1 z.2)))
    (hweak : HKWeakEquation lam K u w)
    (haction :
      (∫⁻ t, (∫⁻ x, ENNReal.ofReal (lam * |u t x| ^ 2 + (1 - lam) * ‖w t x‖ ^ 2)
        ∂(K t)) ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) < ∞),
    ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      Integrable (u t) (K t) ∧ (∫ x, u t x ∂(K t)) = 0 := by
  /- @proof-region region.target-node.session.da647ce107954ec1 begin -/
  intro d lam hlam_pos hlam_le K kappa _ hK u w hmeas hweak haction
  let I := Set.Icc (0 : ℝ) 1
  let m := volume.restrict I
  let ν : Measure I := Measure.comap Subtype.val volume
  have he : MeasurableEmbedding (Subtype.val : I → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hmap : Measure.map (Subtype.val : I → ℝ) ν = m := by
    have hr : Set.range (Subtype.val : I → ℝ) = I := by
      ext t
      exact ⟨fun ⟨s, hs⟩ => hs ▸ s.property, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩
    change Measure.map (Subtype.val : I → ℝ) (Measure.comap Subtype.val volume) = _
    rw [he.map_comap, hr]
  haveI : IsFiniteMeasure m := by dsimp [m, I]; infer_instance
  haveI : IsFiniteMeasure ν := by
    constructor
    have h := he.lintegral_map (μ := ν) (fun _ => 1)
    rw [hmap] at h
    simp at h
    rw [← h]
    exact measure_lt_top m _
  let M : Measure (I × HKSpace d) := Measure.compProd ν kappa
  haveI : IsFiniteMeasure M := ⟨by
    change (Measure.compProd ν kappa) Set.univ < ⊤
    rw [Measure.compProd_apply_univ]
    exact measure_lt_top ν _⟩
  let U : I × HKSpace d → ℝ := fun z => u z.1.val z.2
  let W : I × HKSpace d → HKSpace d := fun z => w z.1.val z.2
  have hU : Measurable U := hmeas.fst.comp ((he.measurable.comp measurable_fst).prodMk measurable_snd)
  have hW : Measurable W := hmeas.snd.comp ((he.measurable.comp measurable_fst).prodMk measurable_snd)
  let A : I × HKSpace d → ℝ := fun z => lam * |U z| ^ 2 + (1 - lam) * ‖W z‖ ^ 2
  have hA : Measurable A := (measurable_const.mul (hU.abs.pow_const 2)).add
    (measurable_const.mul (hW.norm.pow_const 2))
  have hAfin : (∫⁻ z, ENNReal.ofReal (A z) ∂M) < ⊤ := by
    change (∫⁻ z, ENNReal.ofReal (A z) ∂Measure.compProd ν kappa) < ⊤
    rw [Measure.lintegral_compProd hA.ennreal_ofReal]
    have hh := he.lintegral_map (μ := ν) (fun t => ∫⁻ x,
      ENNReal.ofReal (lam * |u t x| ^ 2 + (1 - lam) * ‖w t x‖ ^ 2) ∂K t)
    rw [hmap] at hh
    rw [hh] at haction
    have hh' : (fun a : I => ∫⁻ b, ENNReal.ofReal (A (a, b)) ∂kappa a) =
        (fun a : I => ∫⁻ b, ENNReal.ofReal (lam * |u a.val b| ^ 2 +
          (1 - lam) * ‖w a.val b‖ ^ 2) ∂K a.val) := by
      funext a
      rw [hK a]
    rw [hh']
    exact haction
  have hlam0 : 0 ≤ lam := hlam_pos.le
  have hq : 0 ≤ 1 - lam := sub_nonneg.mpr hlam_le
  have hAnonneg (z) : 0 ≤ A z := by
    exact add_nonneg (mul_nonneg hlam0 (sq_nonneg _)) (mul_nonneg hq (sq_nonneg _))
  have hAi : Integrable A M := by
    refine ⟨hA.aestronglyMeasurable, (hasFiniteIntegral_iff_norm A).2 ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hAnonneg _)] using hAfin
  let V : I × HKSpace d → HKSpace d := fun z => (1 - lam) • W z
  have hV : Measurable V := measurable_const.smul hW
  have hUi : Integrable U M := by
    have hi : Integrable (fun z => 1 + lam⁻¹ * A z) M :=
      (integrable_const 1).add (hAi.const_mul lam⁻¹)
    refine hi.mono' hU.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    have hh : |U z| ^ 2 ≤ lam⁻¹ * A z := by
      have hx : lam * |U z| ^ 2 ≤ A z := le_add_of_nonneg_right (mul_nonneg hq (sq_nonneg _))
      have hy := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hlam0)
      rwa [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul] at hy
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|U z| - 1)]
  have hVi : Integrable V M := by
    have hi : Integrable (fun z => 1 + A z) M := (integrable_const 1).add hAi
    refine hi.mono' hV.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    have h1 : ‖W z‖ ≤ 1 + ‖W z‖ ^ 2 := by nlinarith [sq_nonneg (‖W z‖ - 1)]
    have h2 := mul_le_mul_of_nonneg_left h1 hq
    have h3 : (1 - lam) * ‖W z‖ ^ 2 ≤ A z :=
      le_add_of_nonneg_left (mul_nonneg hlam0 (sq_nonneg _))
    change ‖(1 - lam) • W z‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
    linarith
  have hslice : ∀ᵐ t ∂m, Integrable (u t) (K t) := by
    rw [← hmap, he.ae_map_iff]
    filter_upwards [((Measure.integrable_compProd_iff hU.aestronglyMeasurable).1 hUi).1]
      with s hs
    rw [← hK s]
    exact hs
  obtain ⟨f, C, hC, hf, hflim⟩ := hk_smooth_expanding_cutoffs_2b8f45d4 d
  let F : ℕ → ℝ → ℝ := fun n t => ∫ x, f n x ∂K t
  let G : ℕ → ℝ → ℝ := fun n t =>
    (∫ x, (1 - lam) * fderiv ℝ (f n) x (w t x) ∂K t) +
      (∫ x, lam * f n x * u t x ∂K t)
  let a : ℝ → ℝ := fun t => ∫ x, lam * u t x ∂K t
  have hwG (n : ℕ) : AbsolutelyContinuousOnInterval (F n) 0 1 ∧
      ∀ᵐ t ∂m, HasDerivWithinAt (F n) (G n t) I t := by
    obtain ⟨hn, hn'⟩ := hweak.2 (f n) (hf n).1 (hf n).2.1
    exact ⟨hn, hn'.mono fun t ht => ht.2.2⟩
  let g : ℕ → I × HKSpace d → ℝ := fun n z =>
    fderiv ℝ (f n) z.2 (V z) + lam * f n z.2 * U z
  let p : I × HKSpace d → ℝ := fun z => lam * U z
  let B : I × HKSpace d → ℝ := fun z => C * ‖V z‖ + lam * ‖U z‖
  have hBi : Integrable B M := (hVi.norm.const_mul C).add (hUi.norm.const_mul lam)
  have hdcont (n : ℕ) : Continuous (fun y : HKSpace d × HKSpace d =>
      fderiv ℝ (f n) y.1 y.2) := by
    have hd := (hf n).1.continuous_fderiv (by simp)
    have hdf : Continuous (fun y : HKSpace d × HKSpace d => fderiv ℝ (f n) y.1) :=
      hd.comp continuous_fst
    fun_prop
  have hgm (n : ℕ) : Measurable (g n) := by
    exact ((hdcont n).measurable.comp (measurable_snd.prodMk hV)).add
      ((measurable_const.mul ((hf n).1.continuous.measurable.comp measurable_snd)).mul hU)
  have hpm : Measurable p := measurable_const.mul hU
  have hpi : Integrable p M := hUi.const_mul lam
  have htr (n : ℕ) (z : I × HKSpace d) :
      ‖fderiv ℝ (f n) z.2 (V z)‖ ≤ C / ((n : ℝ) + 1) * ‖V z‖ :=
    ((fderiv ℝ (f n) z.2).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hf n).2.2 z.2).2.2 (norm_nonneg _))
  have hgb (n : ℕ) (z : I × HKSpace d) : ‖g n z‖ ≤ B z := by
    have hn : 1 ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n by positivity]
    have hc' : C / ((n : ℝ) + 1) ≤ C := by
      rw [div_le_iff₀ (by linarith : 0 < (n : ℝ) + 1)]
      simpa using mul_le_mul_of_nonneg_left hn hC
    have hh : ‖lam * f n z.2 * U z‖ ≤ lam * ‖U z‖ := by
      rw [norm_mul, norm_mul, Real.norm_eq_abs lam, abs_of_nonneg hlam0,
        Real.norm_eq_abs (f n z.2), abs_of_nonneg ((hf n).2.2 z.2).1]
      exact mul_le_mul_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_left ((hf n).2.2 z.2).2.1 hlam0) (norm_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add
      ((htr n z).trans (mul_le_mul_of_nonneg_right hc' (norm_nonneg _))) hh)
  have hgi (n : ℕ) : Integrable (g n) M :=
    hBi.mono' (hgm n).aestronglyMeasurable (Filter.Eventually.of_forall (hgb n))
  have hker (q : I × HKSpace d → ℝ) (hqm : Measurable q) (hqi : Integrable q M) :
      Integrable (fun s : I => ∫ x, q (s,x) ∂kappa s) ν := by
    have hh := ((Measure.integrable_compProd_iff hqm.aestronglyMeasurable).1 hqi).2
    exact hh.mono' (hqm.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => norm_integral_le_integral_norm _)
  have hGi' (n : ℕ) : (G n ∘ (Subtype.val : I → ℝ)) =ᵐ[ν]
      (fun s : I => ∫ x, g n (s,x) ∂kappa s) := by
    obtain ⟨_, hh⟩ := hweak.2 (f n) (hf n).1 (hf n).2.1
    change (∀ᵐ t ∂m, _) at hh
    rw [← hmap, he.ae_map_iff] at hh
    filter_upwards [hh] with s hs
    change G n s.val = _
    simp only [G]
    rw [hK s]
    have heq : (fun x => g n (s,x)) = (fun x =>
        (1 - lam) * fderiv ℝ (f n) x (w s.val x) + lam * f n x * u s.val x) := by
      funext x
      simp [g, V, W, U]
    rw [heq, integral_add hs.1 hs.2.1]
  have hGi (n : ℕ) : Integrable (G n) m := by
    rw [← hmap, he.integrable_map_iff]
    exact (hker (g n) (hgm n) (hgi n)).congr (hGi' n).symm
  have hai : Integrable a m := by
    rw [← hmap, he.integrable_map_iff]
    refine (hker p hpm hpi).congr (Filter.Eventually.of_forall fun s => ?_)
    change (∫ x, p (s,x) ∂kappa s) = a s.val
    rw [hK s]
  have hlimF (t : ℝ) (ht : t ∈ I) : Filter.Tendsto (fun n => F n t) Filter.atTop (nhds 1) := by
    have hd := tendsto_integral_of_dominated_convergence (μ := kappa (⟨t, ht⟩ : I))
      (F := f) (f := fun _ => (1 : ℝ)) (fun _ => 1)
      (fun n => (hf n).1.continuous.measurable.aestronglyMeasurable) (integrable_const 1)
      (fun n => Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((hf n).2.2 x).1]
        exact ((hf n).2.2 x).2.1)
      (Filter.Eventually.of_forall hflim)
    simpa [F, ← hK (⟨t, ht⟩ : I)] using hd
  have hglim (z : I × HKSpace d) : Filter.Tendsto (fun n => g n z) Filter.atTop (nhds (p z)) := by
    have hden : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
    have hd : Filter.Tendsto (fun n : ℕ => C / ((n : ℝ) + 1) * ‖V z‖) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := C)).div_atTop hden).mul
        (tendsto_const_nhds (x := ‖V z‖))
    have htransport : Filter.Tendsto (fun n : ℕ => fderiv ℝ (f n) z.2 (V z)) Filter.atTop (nhds 0) :=
      squeeze_zero_norm (fun n => htr n z) hd
    simpa [g, p] using htransport.add
      (((tendsto_const_nhds (x := lam)).mul (hflim z.2)).mul (tendsto_const_nhds (x := U z)))
  have h1 : (0 : ℝ) ≤ 1 := by norm_num
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, h1⟩
  have hinterval (v : ℝ → ℝ) (hv : Integrable v m) : IntervalIntegrable v volume 0 1 := by
    apply intervalIntegrable_iff.mpr
    rw [Set.uIoc_of_le h1]
    change Integrable v (volume.restrict (Set.Ioc 0 1))
    rw [restrict_Ioc_eq_restrict_Icc]
    exact hv
  have hend (n : ℕ) (b : ℝ) (hb : b ∈ I) : (∫ t in (0 : ℝ)..b, G n t) = F n b - F n 0 := by
    let P : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, G n r
    have hi := hinterval (G n) (hGi n)
    have h0 : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le h1]
    have hPac : AbsolutelyContinuousOnInterval P 0 1 :=
      hi.absolutelyContinuousOnInterval_intervalIntegral h0
    have hd := hi.ae_hasDerivAt_integral
    rw [Set.uIcc_of_le h1] at hd
    have hd' : ∀ᵐ t ∂m, t ∈ I → ∀ c ∈ I,
        HasDerivAt (fun b => ∫ r in c..b, G n r) (G n t) t :=
      ae_mono (show m ≤ volume from Measure.restrict_le_self) hd
    have hdiff : ∀ᵐ t ∂m, HasDerivWithinAt (F n - P) 0 I t := by
      have hm : ∀ᵐ t ∂m, t ∈ I := ae_restrict_mem measurableSet_Icc
      filter_upwards [(hwG n).2, hd', hm] with t hF hP ht
      simpa only [sub_self] using hF.sub (hP ht 0 h0I).hasDerivWithinAt
    have heq := ac_on_unit_interval_const_of_ae_deriv_zero_46deac9d (F n - P)
      ((hwG n).1.sub hPac) hdiff b hb
    change F n b - P b = F n 0 - P 0 at heq
    have hp0 : P 0 = 0 := by simp [P]
    change P b = _
    linarith
  have hprim (b : ℝ) (hb : b ∈ I) : (∫ t in (0 : ℝ)..b, a t) = 0 := by
    let J := Set.Ioc (0 : ℝ) b
    let S : Set (I × HKSpace d) := {z | z.1.val ∈ J}
    have hJ : MeasurableSet J := measurableSet_Ioc
    have hS : MeasurableSet S := (he.measurable.comp measurable_fst) hJ
    have hJsub : J ⊆ I := fun t ht => ⟨ht.1.le, ht.2.trans hb.2⟩
    have hrest : m.restrict J = volume.restrict J := by
      change (volume.restrict I).restrict J = _
      rw [Measure.restrict_restrict hJ, Set.inter_eq_left.mpr hJsub]
    have htransfer (q : I × HKSpace d → ℝ) (hq : Integrable q M) (v : ℝ → ℝ)
        (hv : (v ∘ (Subtype.val : I → ℝ)) =ᵐ[ν] (fun s => ∫ x, q (s,x) ∂kappa s)) :
        (∫ t in (0 : ℝ)..b, v t) = ∫ z in S, q z ∂M := by
      rw [intervalIntegral.integral_of_le hb.1]
      change (∫ t in J, v t) = _
      rw [← hrest, ← integral_indicator hJ, ← hmap, he.integral_map, ← integral_indicator hS]
      have hqi : Integrable (S.indicator q) M := hq.indicator hS
      change (∫ s : I, J.indicator v s.val ∂ν) = ∫ z, S.indicator q z ∂Measure.compProd ν kappa
      rw [Measure.integral_compProd hqi]
      apply integral_congr_ae
      filter_upwards [hv] with s hs
      change v s.val = _ at hs
      by_cases ht : s.val ∈ J
      · rw [Set.indicator_of_mem ht, hs]
        congr 1
        funext x
        exact (Set.indicator_of_mem (show (s,x) ∈ S from ht) q).symm
      · rw [Set.indicator_of_notMem ht]
        symm
        have hEq : (fun x => S.indicator q (s,x)) = fun _ => 0 := by
          funext x
          exact Set.indicator_of_notMem (show (s,x) ∉ S from ht) q
        simp [hEq]
    have hap : (a ∘ (Subtype.val : I → ℝ)) =ᵐ[ν] (fun s => ∫ x, p (s,x) ∂kappa s) :=
      Filter.Eventually.of_forall fun s => by
        change a s.val = ∫ x, p (s,x) ∂kappa s
        rw [hK s]
    have hD := tendsto_integral_of_dominated_convergence (μ := M.restrict S) (F := g) (f := p) B
      (fun n => (hgm n).aestronglyMeasurable) hBi.integrableOn
      (fun n => Filter.Eventually.of_forall (hgb n)) (Filter.Eventually.of_forall hglim)
    have hD' : Filter.Tendsto (fun n => ∫ t in (0 : ℝ)..b, G n t) Filter.atTop
        (nhds (∫ t in (0 : ℝ)..b, a t)) := by
      simpa only [htransfer (g _) (hgi _) (G _) (hGi' _), htransfer p hpi a hap] using hD
    have hE : Filter.Tendsto (fun n => ∫ t in (0 : ℝ)..b, G n t) Filter.atTop (nhds 0) := by
      simpa only [hend _ b hb, sub_self] using (hlimF b hb).sub (hlimF 0 h0I)
    exact tendsto_nhds_unique hD' hE
  have hzero : ∀ᵐ t ∂m, a t = 0 := by
    have h1 : (0 : ℝ) ≤ 1 := by norm_num
    have hi : IntervalIntegrable a volume 0 1 := by
      apply intervalIntegrable_iff.mpr
      rw [Set.uIoc_of_le h1]
      change Integrable a (volume.restrict (Set.Ioc 0 1))
      rw [restrict_Ioc_eq_restrict_Icc]
      exact hai
    have hd := hi.ae_hasDerivAt_integral
    rw [Set.uIcc_of_le h1] at hd
    have hd' : ∀ᵐ t ∂m, t ∈ I → ∀ c ∈ I,
        HasDerivAt (fun b => ∫ r in c..b, a r) (a t) t :=
      ae_mono (show m ≤ volume from Measure.restrict_le_self) hd
    have hm : m = volume.restrict (Set.Ioo (0 : ℝ) 1) := restrict_Ioo_eq_restrict_Icc.symm
    have htmem : ∀ᵐ t ∂m, t ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [hm]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hd', htmem] with t ht ht'
    have htime : t ∈ I := ⟨ht'.1.le, ht'.2.le⟩
    have hD := ht htime 0 (show (0 : ℝ) ∈ I from ⟨le_rfl, h1⟩)
    have hz : (fun _ : ℝ => (0 : ℝ)) =ᶠ[nhds t] (fun b => ∫ r in (0 : ℝ)..b, a r) :=
      Filter.Eventually.mono (Icc_mem_nhds ht'.1 ht'.2) fun b hb => (hprim b hb).symm
    simpa using (hD.congr_of_eventuallyEq hz).deriv.symm
  filter_upwards [hslice, hzero] with t ht ht'
  refine ⟨ht, ?_⟩
  change (∫ x, lam * u t x ∂K t) = 0 at ht'
  rw [integral_const_mul] at ht'
  exact (mul_eq_zero.mp ht').resolve_left hlam_pos.ne'
  /- @proof-region region.target-node.session.da647ce107954ec1 end -/

end

end Statlib.Imported

