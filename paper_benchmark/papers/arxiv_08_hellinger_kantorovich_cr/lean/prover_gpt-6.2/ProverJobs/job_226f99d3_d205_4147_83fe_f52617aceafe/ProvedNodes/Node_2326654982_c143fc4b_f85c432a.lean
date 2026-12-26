import Lean
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Vocabulary
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Base
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ProvedNodes.Node_2356397369_28c769bf_310d5f12
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ProvedNodes.Node_2948789917_664ec6b0_1f627ab7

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
theorem hk_iid_weak_equation_c143fc4b : ∀ {d n : ℕ} (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (K : ℝ → Measure (HKSpace d))
    (hK : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → HKModelLaw (K t))
    (kappa : ProbabilityTheory.Kernel {t : ℝ // t ∈ Set.Icc (0 : ℝ) 1} (HKSpace d))
    [ProbabilityTheory.IsMarkovKernel kappa]
    (hkappa : ∀ t : {s : ℝ // s ∈ Set.Icc (0 : ℝ) 1}, kappa t = K (t : ℝ))
    (u : ℝ → HKSpace d → ℝ) (w : ℝ → HKSpace d → HKSpace d)
    (hu : Measurable (fun z : ℝ × HKSpace d => u z.1 z.2))
    (hw : Measurable (fun z : ℝ × HKSpace d => w z.1 z.2))
    (hweak : HKWeakEquation lam K u w)
    (hact : (∫⁻ t : ℝ, (∫⁻ x : HKSpace d,
      ENNReal.ofReal (lam * |u t x| ^ 2 + (1 - lam) * ‖w t x‖ ^ 2) ∂(K t))
      ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) < ∞),
    let e : Fin n × Fin d ≃ Fin (n * d) := finProdFinEquiv
    let J : HKSample d n → HKSpace (n * d) := fun x =>
      (EuclideanSpace.equiv (Fin (n * d)) ℝ).symm (fun k : Fin (n * d) =>
        let ij := e.symm k
        x ij.1 ij.2)
    let B : HKSpace (n * d) → HKSample d n := fun (y : HKSpace (n * d)) (i : Fin n) =>
      (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j : Fin d => y (e (i, j)))
    let mu : ℝ → Measure (HKSpace (n * d)) := fun t : ℝ =>
      Measure.map J (hkIIDLaw n (K t))
    let U : ℝ → HKSpace (n * d) → ℝ := fun (t : ℝ) (y : HKSpace (n * d)) =>
      ∑ i : Fin n, u t (B y i)
    let W : ℝ → HKSpace (n * d) → HKSpace (n * d) := fun (t : ℝ) (y : HKSpace (n * d)) =>
      J (fun i : Fin n => w t (B y i))
    HKWeakEquation lam mu U W := by
  /- @proof-region region.target-node.session.e225e8950d405f47 begin -/
  classical
  intro d n hn lam hlam0 hlam1 K hK kappa hkMarkov hkappa u w hu hw hweak hact
  dsimp only
  let e : Fin n × Fin d ≃ Fin (n * d) := finProdFinEquiv
  let J : HKSample d n → HKSpace (n * d) := fun x =>
    (EuclideanSpace.equiv (Fin (n * d)) ℝ).symm (fun k => x (e.symm k).1 (e.symm k).2)
  let B : HKSpace (n * d) → HKSample d n := fun y i =>
    (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => y (e (i, j)))
  let mu : ℝ → Measure (HKSpace (n * d)) := fun t => Measure.map J (hkIIDLaw n (K t))
  let U : ℝ → HKSpace (n * d) → ℝ := fun t y => ∑ i : Fin n, u t (B y i)
  let W : ℝ → HKSpace (n * d) → HKSpace (n * d) := fun t y => J (fun i => w t (B y i))
  change HKWeakEquation lam mu U W
  have hJ : Continuous J := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n * d) => ℝ)).symm.continuous.comp
    apply continuous_pi
    intro k
    exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) (e.symm k).2).comp (continuous_apply (e.symm k).1)
  have hB : Continuous B := by
    apply continuous_pi
    intro i
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous.comp
    apply continuous_pi
    intro j
    exact PiLp.continuous_apply 2 (fun _ : Fin (n * d) => ℝ) (e (i,j))
  have hBJ : ∀ x, B (J x) = x := by
    intro x
    funext i
    ext j
    change x (e.symm (e (i,j))).1 (e.symm (e (i,j))).2 = x i j
    rw [Equiv.symm_apply_apply]
  have hprob : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (mu t) := by
    intro t ht
    letI : IsProbabilityMeasure (K t) := (hK t ht).1
    refine ⟨?_⟩
    change (Measure.map J (Measure.pi (fun _ : Fin n => K t))) Set.univ = 1
    rw [Measure.map_apply hJ.measurable MeasurableSet.univ]
    simp
  refine ⟨?_, ?_⟩
  · intro t ht
    letI := hprob t ht
    infer_instance
  intro f hf hfc
  have hJB : ∀ y, J (B y) = y := by
    intro y
    ext k
    change y (e ((e.symm k).1, (e.symm k).2)) = y k
    simpa only [Prod.eta, Equiv.apply_symm_apply]
  let JL : HKSample d n ≃L[ℝ] HKSpace (n * d) :=
    { toFun := J
      invFun := B
      left_inv := hBJ
      right_inv := hJB
      map_add' := by
        intro x y
        ext k
        rfl
      map_smul' := by
        intro c x
        ext k
        rfl
      continuous_toFun := hJ
      continuous_invFun := hB }
  let G : HKSample d n → ℝ := f ∘ JL
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := hf.comp JL.contDiff
  have hGc : HasCompactSupport G := by
    apply (JL.toHomeomorph.isProperMap.isCompact_preimage hfc).of_isClosed_subset
      isClosed_closure
    apply closure_minimal
    · intro x hx
      exact subset_closure hx
    · exact isClosed_closure.preimage hJ
  obtain ⟨m, g, hg, happrox⟩ := hk_uniform_c1_tensor_approximation_28c769bf hn G hG hGc
  let P : ℝ → Measure (HKSample d n) := fun t => hkIIDLaw n (K t)
  let V : ℝ → HKSample d n → HKSample d n := fun t x i => w t (x i)
  have hWJ (t : ℝ) (x : HKSample d n) : W t (J x) = JL (V t x) := by
    change J (fun i => w t (B (J x) i)) = J (V t x)
    rw [hBJ]
  have hUJ (t : ℝ) (x : HKSample d n) : U t (J x) = ∑ i : Fin n, u t (x i) := by
    change (∑ i : Fin n, u t (B (J x) i)) = _
    rw [hBJ]
  have hDG (x v : HKSample d n) : fderiv ℝ G x v = fderiv ℝ f (J x) (JL v) := by
    have hh := ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt (x := JL x))
    exact congrArg (fun L : HKSample d n →L[ℝ] ℝ => L v)
      (hh.comp x JL.hasFDerivAt).fderiv
  have hF (t : ℝ) : (∫ y, f y ∂mu t) = ∫ x, G x ∂P t :=
    integral_map hJ.measurable.aemeasurable hf.continuous.aestronglyMeasurable
  let I := Set.Icc (0 : ℝ) 1
  let dt := volume.restrict I
  let Psub : I → Measure (HKSample d n) := fun t => Measure.pi (fun _ : Fin n => kappa t)
  have hPsub (t : I) : Psub t = P t := by
    simp only [Psub, P, hkIIDLaw, hkappa]
  haveI (t : I) : IsProbabilityMeasure (Psub t) := by
    dsimp only [Psub]
    infer_instance
  have hPsub_meas : Measurable Psub := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro s ⟨r, hr, rfl⟩
    simp only [Psub, Measure.pi_pi]
    exact Finset.measurable_prod _ (fun i _ => kappa.measurable_coe (hr i (Set.mem_univ i)))
  let kp : ProbabilityTheory.Kernel I (HKSample d n) := ⟨Psub, hPsub_meas⟩
  haveI : ProbabilityTheory.IsMarkovKernel kp := ⟨fun t => by
    change IsProbabilityMeasure (Psub t)
    infer_instance⟩
  let clamp : ℝ → I := fun t => ⟨max 0 (min 1 t), by
    constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp : Measurable clamp := by
    apply Measurable.subtype_mk
    fun_prop
  have hclamp_id (t : ℝ) (ht : t ∈ I) : (clamp t : ℝ) = t := by
    change max 0 (min 1 t) = t
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let kR : ProbabilityTheory.Kernel ℝ (HKSpace d) :=
    ⟨fun t => kappa (clamp t), kappa.measurable.comp hclamp⟩
  let pR : ProbabilityTheory.Kernel ℝ (HKSample d n) :=
    ⟨fun t => kp (clamp t), hPsub_meas.comp hclamp⟩
  haveI : ProbabilityTheory.IsMarkovKernel kR := ⟨fun t => by
    change IsProbabilityMeasure (kappa (clamp t)); infer_instance⟩
  haveI : ProbabilityTheory.IsMarkovKernel pR := ⟨fun t => by
    change IsProbabilityMeasure (Psub (clamp t)); infer_instance⟩
  have hkR t (ht : t ∈ I) : kR t = K t := by
    change kappa (clamp t) = K t
    rw [hkappa, hclamp_id t ht]
  have hpR t (ht : t ∈ I) : pR t = P t := by
    change Psub (clamp t) = P t
    rw [hPsub, hclamp_id t ht]
  have hpR_pi t : pR t = Measure.pi (fun _ : Fin n => kR t) := rfl
  have htime : ∀ᵐ t ∂dt, t ∈ I := ae_restrict_mem measurableSet_Icc
  let energy : ℝ × HKSpace d → ℝ := fun z =>
    lam * |u z.1 z.2| ^ 2 + (1-lam) * ‖w z.1 z.2‖ ^ 2
  have henergy_meas : Measurable energy := by
    exact (measurable_const.mul (hu.abs.pow_const 2)).add
      (measurable_const.mul (hw.norm.pow_const 2))
  have henergy_nonneg (z : ℝ × HKSpace d) : 0 ≤ energy z := by
    dsimp [energy]
    exact add_nonneg (mul_nonneg hlam0 (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr hlam1) (sq_nonneg _))
  have henergy_int : Integrable energy (Measure.compProd dt kR) := by
    refine ⟨henergy_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall henergy_nonneg)).2 ?_⟩
    rw [Measure.lintegral_compProd henergy_meas.ennreal_ofReal]
    convert hact using 1
    apply lintegral_congr_ae
    filter_upwards [htime] with t ht
    rw [hkR t ht]
  let chi : ℝ × HKSpace d → ℝ := fun z => lam * |u z.1 z.2| + (1-lam) * ‖w z.1 z.2‖
  have hchiM : Measurable chi := (measurable_const.mul hu.abs).add (measurable_const.mul hw.norm)
  have hchi0 (z : ℝ × HKSpace d) : 0 ≤ chi z :=
    add_nonneg (mul_nonneg hlam0 (abs_nonneg _)) (mul_nonneg (sub_nonneg.mpr hlam1) (norm_nonneg _))
  have hchiI : Integrable chi (Measure.compProd dt kR) := by
    apply (henergy_int.add (integrable_const (1 : ℝ))).mono' hchiM.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hchi0 z)]
    change lam * |u z.1 z.2| + (1-lam) * ‖w z.1 z.2‖ ≤ energy z + 1
    have h1 : |u z.1 z.2| ≤ |u z.1 z.2| ^ 2 + 1 := by nlinarith [sq_nonneg (|u z.1 z.2| - 1)]
    have h2 : ‖w z.1 z.2‖ ≤ ‖w z.1 z.2‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖w z.1 z.2‖ - 1)]
    dsimp [energy]
    nlinarith [mul_le_mul_of_nonneg_left h1 hlam0, mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hlam1)]
  let joint := Measure.compProd dt pR
  let proj (i : Fin n) (z : ℝ × HKSample d n) : ℝ × HKSpace d := (z.1, z.2 i)
  have hproj (i : Fin n) : MeasurePreserving (proj i) joint (Measure.compProd dt kR) := by
    have hm : Measurable (proj i) := by dsimp [proj]; fun_prop
    refine ⟨hm, ?_⟩
    ext s hs
    rw [Measure.map_apply hm hs]
    dsimp only [joint]
    rw [Measure.compProd_apply (hm hs), Measure.compProd_apply hs]
    apply lintegral_congr
    intro t
    rw [hpR_pi]
    exact ((measurePreserving_eval (fun _ : Fin n => kR t) i).map_eq ▸
      Measure.map_apply (measurePreserving_eval (fun _ : Fin n => kR t) i).measurable
        (measurable_prodMk_left hs)).symm
  let A (z : ℝ × HKSample d n) : ℝ := ∑ i : Fin n, chi (proj i z)
  have hAI : Integrable A joint := by
    exact integrable_finset_sum _ (fun i _ => (hproj i).integrable_comp_of_integrable hchiI)
  have hAM : Measurable A := Finset.measurable_sum _ (fun i _ => hchiM.comp (hproj i).measurable)
  have hA0 (z : ℝ × HKSample d n) : 0 ≤ A z := Finset.sum_nonneg (fun i _ => hchi0 (proj i z))
  let v0 (z : ℝ × HKSample d n) : HKSample d n := (1-lam) • V z.1 z.2
  let s0 (z : ℝ × HKSample d n) : ℝ := ∑ i : Fin n, lam * u z.1 (z.2 i)
  have hvM : Measurable v0 := by
    dsimp only [v0]
    apply measurable_const.smul
    apply measurable_pi_lambda
    intro i
    exact hw.comp (hproj i).measurable
  have hsM : Measurable s0 := Finset.measurable_sum _ (fun i _ => measurable_const.mul (hu.comp (hproj i).measurable))
  have hvA (z : ℝ × HKSample d n) : ‖v0 z‖ ≤ A z := by
    apply (pi_norm_le_iff_of_nonneg (hA0 z)).2
    intro i
    change ‖(1-lam) • w z.1 (z.2 i)‖ ≤ A z
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlam1)]
    exact (le_add_of_nonneg_left (mul_nonneg hlam0 (abs_nonneg _))).trans
      (Finset.single_le_sum (fun j _ => hchi0 (proj j z)) (Finset.mem_univ i))
  have hsA (z : ℝ × HKSample d n) : ‖s0 z‖ ≤ A z := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlam0]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hlam1) (norm_nonneg _))
  let tr (q : HKSample d n → ℝ) (z : ℝ × HKSample d n) := fderiv ℝ q z.2 (v0 z)
  let sr (q : HKSample d n → ℝ) (z : ℝ × HKSample d n) := q z.2 * s0 z
  let gen (q : HKSample d n → ℝ) (z : ℝ × HKSample d n) := tr q z + sr q z
  let F (q : HKSample d n → ℝ) (t : ℝ) := ∫ x, q x ∂pR t
  let L (q : HKSample d n → ℝ) (t : ℝ) := ∫ x, gen q (t,x) ∂pR t
  have htrM (q : HKSample d n → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) : Measurable (tr q) := by
    have hc : Continuous (fun p : ((HKSample d n →L[ℝ] ℝ) × HKSample d n) => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hc.measurable.comp (((hq.continuous_fderiv (by simp)).measurable.comp measurable_snd).prodMk hvM)
  have hsrM (q : HKSample d n → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) : Measurable (sr q) :=
    (hq.continuous.measurable.comp measurable_snd).mul hsM
  have htrI (q : HKSample d n → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqC : HasCompactSupport q) :
      Integrable (tr q) joint := by
    obtain ⟨C, hC⟩ := (hqC.fderiv ℝ).exists_bound_of_continuous (hq.continuous_fderiv (by simp))
    have hC0 := (norm_nonneg _).trans (hC 0)
    apply (hAI.const_mul C).mono' (htrM q hq).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun z =>
      ((fderiv ℝ q z.2).le_opNorm (v0 z)).trans (mul_le_mul (hC z.2) (hvA z) (norm_nonneg _) hC0))
  have hsrI (q : HKSample d n → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqC : HasCompactSupport q) :
      Integrable (sr q) joint := by
    obtain ⟨C, hC⟩ := hqC.exists_bound_of_continuous hq.continuous
    have hC0 := (norm_nonneg _).trans (hC 0)
    apply (hAI.const_mul C).mono' (hsrM q hq).aestronglyMeasurable
    filter_upwards with z
    exact (norm_mul _ _).le.trans (mul_le_mul (hC z.2) (hsA z) (norm_nonneg _) hC0)
  have hgenI (q : HKSample d n → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqC : HasCompactSupport q) :
      Integrable (gen q) joint := (htrI q hq hqC).add (hsrI q hq hqC)
  have hslice {q : ℝ × HKSample d n → ℝ} (hq : Integrable q joint) :
      ∀ᵐ t ∂dt, Integrable (fun x => q (t,x)) (pR t) :=
    ((Measure.integrable_compProd_iff hq.aestronglyMeasurable).1 hq).1
  have hFgt : Set.EqOn (fun t => ∫ y, f y ∂mu t) (F G) I := by
    intro t ht
    change (∫ y, f y ∂mu t) = ∫ x, G x ∂pR t
    rw [hF]
    rw [hpR t ht]
  have hf_sliceM (t : ℝ) : Measurable (fun y =>
      (1-lam) * fderiv ℝ f y (W t y)) ∧ Measurable (fun y => lam * f y * U t y) := by
    have hW : Measurable (W t) := by
      change Measurable (J ∘ fun y i => w t (B y i))
      apply hJ.measurable.comp
      apply measurable_pi_lambda
      intro i
      exact hw.comp (measurable_const.prodMk ((continuous_apply i).comp hB).measurable)
    have hU : Measurable (U t) := by
      change Measurable (fun y => ∑ i : Fin n, u t (B y i))
      apply Finset.measurable_sum
      intro i hi
      exact hu.comp (measurable_const.prodMk ((continuous_apply i).comp hB).measurable)
    have hc : Continuous (fun p : ((HKSpace (n*d) →L[ℝ] ℝ) × HKSpace (n*d)) => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact ⟨measurable_const.mul (hc.measurable.comp (((hf.continuous_fderiv (by simp)).measurable).prodMk hW)),
      (measurable_const.mul hf.continuous.measurable).mul hU⟩
  have htr_eq (t : ℝ) (x : HKSample d n) :
      (1-lam) * fderiv ℝ f (J x) (W t (J x)) = tr G (t,x) := by
    rw [hWJ, ← hDG]
    change (1-lam) * fderiv ℝ G x (V t x) = fderiv ℝ G x ((1-lam) • V t x)
    simp
  have hsr_eq (t : ℝ) (x : HKSample d n) :
      lam * f (J x) * U t (J x) = sr G (t,x) := by
    rw [hUJ]
    change lam * G x * (∑ i, u t (x i)) = G x * ∑ i, lam * u t (x i)
    rw [← Finset.mul_sum]
    ring
  let tensor (b : Fin n → HKSpace d → ℝ) (x : HKSample d n) := ∏ i : Fin n, b i (x i)
  have htensor_der (b : Fin n → HKSpace d → ℝ)
      (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i)) (x v : HKSample d n) :
      fderiv ℝ (tensor b) x v = ∑ i : Fin n,
        (∏ j ∈ Finset.univ.erase i, b j (x j)) * fderiv ℝ (b i) (x i) (v i) := by
    have hdi (i : Fin n) : HasFDerivAt (fun x : HKSample d n => b i (x i))
        ((fderiv ℝ (b i) (x i)).comp (ContinuousLinearMap.proj i)) x :=
      ((hb i).differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
        ((ContinuousLinearMap.proj i : HKSample d n →L[ℝ] HKSpace d).hasFDerivAt (x := x))
    have hd := HasFDerivAt.finset_prod (u := Finset.univ) (fun i _ => hdi i)
    have he := congrArg (fun D : HKSample d n →L[ℝ] ℝ => D v) hd.fderiv
    simpa [tensor] using he
  let Ex (b : Fin n → HKSpace d → ℝ) (t : ℝ) := ∏ i : Fin n, ∫ x, b i x ∂K t
  have htensor_F (b : Fin n → HKSpace d → ℝ) : Set.EqOn (F (tensor b)) (Ex b) I := by
    intro t ht
    letI : IsProbabilityMeasure (K t) := (hK t ht).1
    change (∫ x, tensor b x ∂pR t) = _
    rw [hpR t ht]
    exact integral_fintype_prod_eq_prod b
  let oneGen (b : HKSpace d → ℝ) (t : ℝ) (x : HKSpace d) :=
    (1-lam) * fderiv ℝ b x (w t x) + lam * b x * u t x
  have htensor_gen (b : Fin n → HKSpace d → ℝ)
      (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i)) (t : ℝ) (x : HKSample d n) :
      gen (tensor b) (t,x) = ∑ i : Fin n,
        (∏ j ∈ Finset.univ.erase i, b j (x j)) * oneGen (b i) t (x i) := by
    change fderiv ℝ (tensor b) x ((1-lam) • V t x) +
      tensor b x * (∑ i : Fin n, lam * u t (x i)) = _
    rw [htensor_der b hb, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hfac : tensor b x = b i (x i) * (∏ j ∈ Finset.univ.erase i, b j (x j)) :=
      (Finset.mul_prod_erase _ _ hi).symm
    rw [hfac]
    change (∏ j ∈ Finset.univ.erase i, b j (x j)) *
      fderiv ℝ (b i) (x i) ((1-lam) • w t (x i)) + _ = _
    simp only [map_smul, smul_eq_mul, oneGen]
    ring
  have htensor_rhs (b : Fin n → HKSpace d → ℝ)
      (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i)) (hbC : ∀ i, HasCompactSupport (b i))
      (t : ℝ) (ht : t ∈ I) (hi : ∀ i, Integrable (oneGen (b i) t) (K t)) :
      L (tensor b) t = ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, ∫ x, b j x ∂K t) *
        (∫ x, oneGen (b i) t x ∂K t) := by
    letI : IsProbabilityMeasure (K t) := (hK t ht).1
    have hfactor (j : Fin n) : Continuous (fun x : HKSample d n => b j (x j)) :=
      (hb j).continuous.comp (continuous_apply j)
    have hbound (i : Fin n) (s : Finset (Fin n)) :
        Integrable (fun x : HKSample d n => (∏ j ∈ s, b j (x j)) * oneGen (b i) t (x i)) (P t) := by
      induction s using Finset.induction_on with
      | empty =>
        simpa using (measurePreserving_eval (fun _ : Fin n => K t) i).integrable_comp_of_integrable (hi i)
      | insert j r hj ih =>
        obtain ⟨C, hC⟩ := (hbC j).exists_bound_of_continuous (hb j).continuous
        simpa only [Finset.prod_insert hj, mul_assoc] using
          ih.bdd_mul (hfactor j).aestronglyMeasurable (Filter.Eventually.of_forall (fun x => hC (x j)))
    change (∫ x, gen (tensor b) (t,x) ∂pR t) = _
    rw [hpR t ht]
    simp_rw [htensor_gen b hb]
    rw [integral_finset_sum _ (fun i _ => hbound i (Finset.univ.erase i))]
    apply Finset.sum_congr rfl
    intro i him
    let bi : Fin n → HKSpace d → ℝ := fun j => if j = i then oneGen (b i) t else b j
    have hbi (x : HKSample d n) : (∏ j : Fin n, bi j (x j)) =
        (∏ j ∈ Finset.univ.erase i, b j (x j)) * oneGen (b i) t (x i) := by
      rw [← Finset.mul_prod_erase _ (fun j => bi j (x j)) him, mul_comm]
      congr 1
      · apply Finset.prod_congr rfl
        intro j hj
        simp [bi, (Finset.mem_erase.mp hj).1]
      · simp [bi]
    simp_rw [← hbi]
    change (∫ x, ∏ j : Fin n, bi j (x j) ∂Measure.pi (fun _ : Fin n => K t)) = _
    rw [integral_fintype_prod_eq_prod bi, ← Finset.mul_prod_erase _ (fun j => ∫ x, bi j x ∂K t) him, mul_comm]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      simp [bi, (Finset.mem_erase.mp hj).1]
    · simp [bi]
  have htensor_ae (b : Fin n → HKSpace d → ℝ)
      (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i)) (hbC : ∀ i, HasCompactSupport (b i)) :
      ∀ᵐ t ∂dt, HasDerivWithinAt (F (tensor b)) (L (tensor b) t) I t := by
    have hx (i : Fin n) := (hweak.2 (b i) (hb i) (hbC i)).2
    filter_upwards [htime, ae_all_iff.mpr hx] with t ht hxt
    have hi (i : Fin n) : Integrable (oneGen (b i) t) (K t) := (hxt i).1.add (hxt i).2.1
    have hd (i : Fin n) : HasDerivWithinAt (fun r => ∫ x, b i x ∂K r)
        (∫ x, oneGen (b i) t x ∂K t) I t := by
      dsimp only [oneGen]
      rw [integral_add (hxt i).1 (hxt i).2.1]
      exact (hxt i).2.2
    rw [htensor_rhs b hb hbC t ht hi]
    have he : HasDerivWithinAt (Ex b) (∑ i : Fin n,
        (∏ j ∈ Finset.univ.erase i, ∫ x, b j x ∂K t) * (∫ x, oneGen (b i) t x ∂K t)) I t := by
      have hprod : (∏ i : Fin n, (fun r => ∫ x, b i x ∂K r)) = Ex b := by
        funext r
        simp only [Finset.prod_apply, Ex]
      simpa only [hprod, smul_eq_mul] using
        (HasDerivWithinAt.finset_prod (u := Finset.univ) (fun i _ => hd i))
    exact he.congr (fun r hr => htensor_F b hr) (htensor_F b ht)
  have hconst (c : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 1 := by
    rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    exact ⟨1, by norm_num, fun E hE hlen => by simpa using hε⟩
  have htensor_AC (b : Fin n → HKSpace d → ℝ)
      (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i)) (hbC : ∀ i, HasCompactSupport (b i)) :
      AbsolutelyContinuousOnInterval (Ex b) 0 1 := by
    have hs (s : Finset (Fin n)) : AbsolutelyContinuousOnInterval
        (fun t => ∏ i ∈ s, ∫ x, b i x ∂K t) 0 1 := by
      induction s using Finset.induction_on with
      | empty => simpa using hconst 1
      | insert i s hi ih =>
        simpa only [Finset.prod_insert hi] using ((hweak.2 (b i) (hb i) (hbC i)).1.fun_mul ih)
    exact hs Finset.univ
  have htensor_smooth (b : Fin n → HKSpace d → ℝ)
      (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i)) : ContDiff ℝ (⊤ : ℕ∞) (tensor b) := by
    have hs (s : Finset (Fin n)) : ContDiff ℝ (⊤ : ℕ∞) (fun x : HKSample d n => ∏ i ∈ s, b i (x i)) := by
      induction s using Finset.induction_on with
      | empty => simp; fun_prop
      | insert i s hi ih =>
        have hc := (hb i).comp ((ContinuousLinearMap.proj i : HKSample d n →L[ℝ] HKSpace d).contDiff (n := (⊤ : ℕ∞)))
        simpa only [Finset.prod_insert hi] using hc.mul ih
    exact hs Finset.univ
  have htensor_compact (b : Fin n → HKSpace d → ℝ)
      (hbC : ∀ i, HasCompactSupport (b i)) : HasCompactSupport (tensor b) := by
    apply (isCompact_univ_pi hbC).of_isClosed_subset isClosed_closure
    apply closure_minimal
    · intro x hx i hi
      apply subset_closure
      intro hzero
      exact hx (by
        change (∏ j : Fin n, b j (x j)) = 0
        rw [← Finset.mul_prod_erase _ (fun j => b j (x j)) (Finset.mem_univ i), hzero, zero_mul])
    · exact (isCompact_univ_pi hbC).isClosed
  have houter {q : ℝ × HKSample d n → ℝ} (hM : Measurable q) (hq : Integrable q joint) :
      Integrable (fun t => ∫ x, q (t,x) ∂pR t) dt := by
    have hSM : StronglyMeasurable (Function.uncurry (fun t x => q (t,x))) := hM.stronglyMeasurable
    apply (((Measure.integrable_compProd_iff hq.aestronglyMeasurable).1 hq).2).mono'
      (hSM.integral_kernel_prod_right (κ := pR)).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun _ => norm_integral_le_integral_norm _)
  have hLI (q : HKSample d n → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqC : HasCompactSupport q) :
      Integrable (L q) dt := houter ((htrM q hq).add (hsrM q hq)) (hgenI q hq hqC)
  have htensor_INT (b : Fin n → HKSpace d → ℝ)
      (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i)) (hbC : ∀ i, HasCompactSupport (b i)) :
      ∀ t ∈ I, F (tensor b) t - F (tensor b) 0 = ∫ r in (0 : ℝ)..t, L (tensor b) r := by
    have hD : ∀ᵐ t ∂dt, HasDerivWithinAt (Ex b) (L (tensor b) t) I t := by
      filter_upwards [htime, htensor_ae b hb hbC] with t ht hd
      exact hd.congr (fun r hr => (htensor_F b hr).symm) (htensor_F b ht).symm
    intro t ht
    have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, by norm_num⟩
    rw [htensor_F b ht, htensor_F b h0]
    exact absolutely_continuous_integral_of_ae_has_deriv_664ec6b0 _ _ (htensor_AC b hb hbC)
      (hLI _ (htensor_smooth b hb) (htensor_compact b hbC)) hD t ht
  have hinterval {a : ℝ → ℝ} (ha : Integrable a dt) (t : ℝ) (ht : t ∈ I) :
      IntervalIntegrable a volume 0 t := by
    apply IntegrableOn.intervalIntegrable
    rw [Set.uIcc_of_le ht.1]
    have hsub : Set.Icc (0 : ℝ) t ⊆ I := fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
    exact ha.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hspace {q : HKSample d n → ℝ} (hq : Continuous q) (hc : HasCompactSupport q) (t : ℝ) :
      Integrable q (pR t) := by
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hq
    exact (integrable_const C).mono' hq.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  let H (k : ℕ) (x : HKSample d n) := ∑ a : Fin (m k), tensor (g k a) x
  have hHsmooth (k : ℕ) (s : Finset (Fin (m k))) :
      ContDiff ℝ (⊤ : ℕ∞) (fun x => ∑ a ∈ s, tensor (g k a) x) := by
    induction s using Finset.induction_on with
    | empty => simp; fun_prop
    | insert a s ha ih =>
      simpa only [Finset.sum_insert ha] using (htensor_smooth (g k a) (fun i => (hg k a i).1)).add ih
  have hHgen (k : ℕ) (s : Finset (Fin (m k))) (z : ℝ × HKSample d n) :
      gen (fun x => ∑ a ∈ s, tensor (g k a) x) z = ∑ a ∈ s, gen (tensor (g k a)) z := by
    induction s using Finset.induction_on with
    | empty => simp [gen, tr, sr]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      change fderiv ℝ (tensor (g k a) + (fun x => ∑ j ∈ s, tensor (g k j) x)) z.2 (v0 z) + _ = _
      rw [fderiv_add ((htensor_smooth _ (fun i => (hg k a i).1)).differentiable (by simp)).differentiableAt
        ((hHsmooth k s).differentiable (by simp)).differentiableAt]
      dsimp [gen, tr, sr] at ih ⊢
      linear_combination ih
  have hHgenI (k : ℕ) : Integrable (gen (H k)) joint := by
    have hh : gen (H k) = fun z => ∑ a : Fin (m k), gen (tensor (g k a)) z :=
      funext (hHgen k Finset.univ)
    rw [hh]
    exact integrable_finset_sum _ (fun a _ => hgenI _ (htensor_smooth _ (fun i => (hg k a i).1))
      (htensor_compact _ (fun i => (hg k a i).2)))
  have hHLI (k : ℕ) : Integrable (L (H k)) dt :=
    houter ((htrM _ (hHsmooth k Finset.univ)).add (hsrM _ (hHsmooth k Finset.univ))) (hHgenI k)
  have hHint (k : ℕ) (t : ℝ) (ht : t ∈ I) :
      F (H k) t - F (H k) 0 = ∫ r in (0 : ℝ)..t, L (H k) r := by
    have hslice_all : ∀ᵐ r ∂dt, ∀ a : Fin (m k), Integrable (fun x => gen (tensor (g k a)) (r,x)) (pR r) :=
      ae_all_iff.mpr (fun a => hslice (hgenI _ (htensor_smooth _ (fun i => (hg k a i).1))
        (htensor_compact _ (fun i => (hg k a i).2))))
    have hLsum : L (H k) =ᵐ[dt] fun r => ∑ a : Fin (m k), L (tensor (g k a)) r := by
      filter_upwards [hslice_all] with r hr
      change (∫ x, gen (fun x => ∑ a ∈ Finset.univ, tensor (g k a) x) (r,x) ∂pR r) = _
      simp_rw [hHgen]
      exact integral_finset_sum _ (fun a _ => hr a)
    have hFsum (r : ℝ) : F (H k) r = ∑ a : Fin (m k), F (tensor (g k a)) r :=
      integral_finset_sum _ (fun a _ => hspace (htensor_smooth _ (fun i => (hg k a i).1)).continuous
        (htensor_compact _ (fun i => (hg k a i).2)) r)
    rw [hFsum, hFsum, ← Finset.sum_sub_distrib]
    have hh (a : Fin (m k)) := htensor_INT (g k a) (fun i => (hg k a i).1) (fun i => (hg k a i).2) t ht
    simp_rw [hh]
    rw [← intervalIntegral.integral_finset_sum (s := Finset.univ) (fun a _ =>
      hinterval (hLI _ (htensor_smooth _ (fun i => (hg k a i).1))
        (htensor_compact _ (fun i => (hg k a i).2))) t ht)]
    simp only [intervalIntegral.integral_of_le ht.1]
    have hsub : Set.Ioc (0 : ℝ) t ⊆ I := fun r hr => ⟨hr.1.le, hr.2.trans ht.2⟩
    exact integral_congr_ae (ae_mono (Measure.restrict_mono hsub le_rfl) hLsum.symm)
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hε0 (k : ℕ) : 0 ≤ ε k := by dsimp [ε]; positivity
  have hεlim : Filter.Tendsto ε Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hGspace (t : ℝ) : Integrable G (pR t) := hspace hG.continuous hGc t
  have hHspace (k : ℕ) (t : ℝ) : Integrable (H k) (pR t) :=
    integrable_finset_sum _ (fun a _ => hspace (htensor_smooth _ (fun i => (hg k a i).1)).continuous
      (htensor_compact _ (fun i => (hg k a i).2)) t)
  have hFerr (k : ℕ) (t : ℝ) : ‖F (H k) t - F G t‖ ≤ ε k := by
    change ‖(∫ x, H k x ∂pR t) - ∫ x, G x ∂pR t‖ ≤ ε k
    rw [← integral_sub (hHspace k t) (hGspace t)]
    have hb : ∀ᵐ x ∂pR t, ‖H k x - G x‖ ≤ ε k :=
      Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using (happrox k x).1)
    simpa using norm_integral_le_of_norm_le_const hb
  have hgenerr (k : ℕ) (z : ℝ × HKSample d n) :
      ‖gen (H k) z - gen G z‖ ≤ (2 * ε k) * A z := by
    have htrb : ‖tr (H k) z - tr G z‖ ≤ ε k * A z := by
      change ‖(fderiv ℝ (H k) z.2 - fderiv ℝ G z.2) (v0 z)‖ ≤ ε k * A z
      exact ((fderiv ℝ (H k) z.2 - fderiv ℝ G z.2).le_opNorm (v0 z)).trans
        (mul_le_mul (happrox k z.2).2 (hvA z) (norm_nonneg _) (hε0 k))
    have hsrb : ‖sr (H k) z - sr G z‖ ≤ ε k * A z := by
      change ‖H k z.2 * s0 z - G z.2 * s0 z‖ ≤ ε k * A z
      rw [← sub_mul, norm_mul]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using (happrox k z.2).1)
        (hsA z) (norm_nonneg _) (hε0 k)
    change ‖tr (H k) z + sr (H k) z - (tr G z + sr G z)‖ ≤ _
    rw [show tr (H k) z + sr (H k) z - (tr G z + sr G z) =
      (tr (H k) z - tr G z) + (sr (H k) z - sr G z) by ring]
    refine (norm_add_le _ _).trans ((add_le_add htrb hsrb).trans ?_)
    rw [← add_mul, ← two_mul]
  let Abar (t : ℝ) : ℝ := ∫ x, A (t,x) ∂pR t
  have hAbarI : Integrable Abar dt := houter hAM hAI
  have hLGI : Integrable (L G) dt := hLI G hG hGc
  have hLerr (k : ℕ) : ∀ᵐ r ∂dt, ‖L (H k) r - L G r‖ ≤ (2 * ε k) * Abar r := by
    filter_upwards [hslice (hHgenI k), hslice (hgenI G hG hGc), hslice hAI] with r hHr hGr hAr
    change ‖(∫ x, gen (H k) (r,x) ∂pR r) - ∫ x, gen G (r,x) ∂pR r‖ ≤ _
    rw [← integral_sub hHr hGr]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hb := integral_mono (hHr.sub hGr).norm (hAr.const_mul (2 * ε k)) (fun x => hgenerr k (r,x))
    simpa only [integral_const_mul, Abar] using hb
  have hGint (t : ℝ) (ht : t ∈ I) : F G t - F G 0 = ∫ r in (0 : ℝ)..t, L G r := by
    have hsub : Set.Ioc (0 : ℝ) t ⊆ I := fun r hr => ⟨hr.1.le, hr.2.trans ht.2⟩
    have hμ : volume.restrict (Set.Ioc (0 : ℝ) t) ≤ dt := Measure.restrict_mono hsub le_rfl
    let c : ℝ := ∫ r in Set.Ioc (0 : ℝ) t, Abar r
    have hbound (k : ℕ) : ‖(∫ r in (0 : ℝ)..t, L (H k) r) - (∫ r in (0 : ℝ)..t, L G r)‖ ≤ (2 * ε k) * c := by
      simp only [intervalIntegral.integral_of_le ht.1]
      have hHk := (hHLI k).mono_measure hμ
      have hGk := hLGI.mono_measure hμ
      rw [← integral_sub hHk hGk]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hb := integral_mono_ae (hHk.sub hGk).norm ((hAbarI.mono_measure hμ).const_mul (2 * ε k))
        (ae_mono hμ (hLerr k))
      simpa only [integral_const_mul, c] using hb
    have hconv (r : ℝ) : Filter.Tendsto (fun k => F (H k) r) Filter.atTop (nhds (F G r)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      apply (squeeze_zero_norm (fun k => ?_) hεlim)
      simpa only [norm_norm] using hFerr k r
    have hl : Filter.Tendsto (fun k => ∫ r in (0 : ℝ)..t, L (H k) r) Filter.atTop
        (nhds (∫ r in (0 : ℝ)..t, L G r)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have hlim : Filter.Tendsto (fun k => (2 * ε k) * c) Filter.atTop (nhds 0) := by
        simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hεlim).mul (tendsto_const_nhds (x := c))
      apply (squeeze_zero_norm (fun k => ?_) hlim)
      simpa only [norm_norm] using hbound k
    have hr := (hconv t).sub (hconv 0)
    exact tendsto_nhds_unique hr (by simpa only [hHint _ t ht] using hl)
  let ell : ℝ → ℝ := I.indicator (L G)
  let Φ (t : ℝ) : ℝ := F G 0 + ∫ r in (0 : ℝ)..t, ell r
  have hell : Integrable ell volume := (integrable_indicator_iff measurableSet_Icc).2 hLGI
  have hΦAC : AbsolutelyContinuousOnInterval Φ 0 1 :=
    (hconst (F G 0)).fun_add ((hell.integrableOn.intervalIntegrable (a := 0) (b := 1)).absolutelyContinuousOnInterval_intervalIntegral
      (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact ⟨le_rfl, by norm_num⟩))
  have hΦeq : Set.EqOn (fun t => ∫ y, f y ∂mu t) Φ I := by
    intro t ht
    have he : (∫ r in (0 : ℝ)..t, ell r) = ∫ r in (0 : ℝ)..t, L G r := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le ht.1]
      intro r hr
      have hrI : r ∈ I := ⟨hr.1, hr.2.trans ht.2⟩
      simp [ell, hrI]
    change (∫ y, f y ∂mu t) = F G 0 + _
    rw [show (∫ y, f y ∂mu t) = F G t from hFgt ht, he]
    linarith [hGint t ht]
  refine ⟨?_, ?_⟩
  · rw [absolutelyContinuousOnInterval_iff] at hΦAC ⊢
    intro δ hδ
    obtain ⟨η, hη, hη'⟩ := hΦAC δ hδ
    refine ⟨η, hη, ?_⟩
    intro E hE hlen
    convert hη' E hE hlen using 1
    apply Finset.sum_congr rfl
    intro i hi
    have he := hE
    unfold AbsolutelyContinuousOnInterval.disjWithin at he
    have hil : (E.2 i).1 ∈ I := by
      simp only [Set.mem_setOf_eq, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at he
      unfold I
      aesop
    have hir : (E.2 i).2 ∈ I := by
      simp only [Set.mem_setOf_eq, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at he
      unfold I
      aesop
    exact congrArg₂ dist (hΦeq hil) (hΦeq hir)
  · have hD : ∀ᵐ t ∂dt, ∀ c : ℝ, HasDerivAt (fun a => ∫ r in c..a, ell r) (ell t) t :=
      ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hell.locallyIntegrable)
    filter_upwards [htime, hD, hslice (htrI G hG hGc), hslice (hsrI G hG hGc)] with t ht hd htrt hsrt
    let Tf (y : HKSpace (n*d)) : ℝ := (1-lam) * fderiv ℝ f y (W t y)
    let Sf (y : HKSpace (n*d)) : ℝ := lam * f y * U t y
    have hmap : mu t = Measure.map J (pR t) := by rw [hpR t ht]
    have hTi : Integrable Tf (mu t) := by
      rw [hmap]
      apply (integrable_map_measure (hf_sliceM t).1.aestronglyMeasurable hJ.measurable.aemeasurable).2
      exact htrt.congr (Filter.Eventually.of_forall (fun x => (htr_eq t x).symm))
    have hSi : Integrable Sf (mu t) := by
      rw [hmap]
      apply (integrable_map_measure (hf_sliceM t).2.aestronglyMeasurable hJ.measurable.aemeasurable).2
      exact hsrt.congr (Filter.Eventually.of_forall (fun x => (hsr_eq t x).symm))
    refine ⟨hTi, hSi, ?_⟩
    have hL_eq : L G t = (∫ y, Tf y ∂mu t) + (∫ y, Sf y ∂mu t) := by
      have hTi_eq : (∫ y, Tf y ∂mu t) = ∫ x, tr G (t,x) ∂pR t := by
        rw [hmap, integral_map hJ.measurable.aemeasurable (hf_sliceM t).1.aestronglyMeasurable]
        exact integral_congr_ae (Filter.Eventually.of_forall (htr_eq t))
      have hSi_eq : (∫ y, Sf y ∂mu t) = ∫ x, sr G (t,x) ∂pR t := by
        rw [hmap, integral_map hJ.measurable.aemeasurable (hf_sliceM t).2.aestronglyMeasurable]
        exact integral_congr_ae (Filter.Eventually.of_forall (hsr_eq t))
      rw [hTi_eq, hSi_eq]
      exact integral_add htrt hsrt
    have hd' : HasDerivWithinAt Φ (L G t) I t := by
      simpa [Φ, ell, ht] using ((hd 0).const_add (F G 0)).hasDerivWithinAt (s := I)
    rw [← hL_eq]
    exact hd'.congr (fun r hr => hΦeq hr) (hΦeq ht)
  /- @proof-region region.target-node.session.e225e8950d405f47 end -/

end

end Statlib.Imported

