import Lean
import ProverJobs.job_paper_768a09fec23f4871b55eb8805e5502f9.Vocabulary
import ProverJobs.job_paper_768a09fec23f4871b55eb8805e5502f9.ProvedNodes
import ProverJobs.job_paper_768a09fec23f4871b55eb8805e5502f9.Base

namespace PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9

open MeasureTheory
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

theorem paper_768a09fec23f4871b55eb8805e5502f9 {m : ℕ}
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (mu : ℝ → Measure (HKSpace m)) (hcurve : HKAC2 lam mu)
    (hmu_ac : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → (mu t).AbsolutelyContinuous volume)
    (xi : ℝ → HKSpace m → ℝ) (v : ℝ → HKSpace m → HKSpace m)
    (hsolution : HKFiniteActionSolution lam mu xi v)
    (f : HKSpace m → ℝ) (hf : LocallyLipschitz f)
    (hf_integrable : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → Integrable f (mu t))
    (hf_sq : (∫⁻ t in Set.Icc (0 : ℝ) 1,
      (∫⁻ x, ENNReal.ofReal (|f x| ^ (2 : ℕ)) ∂(mu t)) ∂volume) < ∞)
    (hgrad_sq : (∫⁻ t in Set.Icc (0 : ℝ) 1,
      (∫⁻ x, ENNReal.ofReal (‖hkGradient f x‖ ^ (2 : ℕ)) ∂(mu t)) ∂volume) < ∞) :
    AbsolutelyContinuousOnInterval (fun t : ℝ => ∫ x, f x ∂(mu t)) 0 1 ∧
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), HKTestDerivative lam mu xi v f t
:= by
  /- @proof-region region.root.f476e28906ca begin -/
  let I := Set.Icc (0 : ℝ) 1
  let E := HKSpace m
  have hweak := hsolution.2.2.1
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hprob (t : I) : IsProbabilityMeasure (mu t) := (hcurve.1 t t.property).1
  obtain ⟨k, hkMarkov, hk⟩ := measurable_probability_slices_0526ea1e
    (fun t : I => mu t) hprob (by
      intro g hgs hgc
      have hc := (hweak.2 g hgs hgc).1.continuousOn
      rw [Set.uIcc_of_le h01] at hc
      exact hc.restrict)
  letI : ProbabilityTheory.IsMarkovKernel k := hkMarkov
  have hI : MeasurableSet I := measurableSet_Icc
  have he : MeasurableEmbedding (Subtype.val : I → ℝ) := MeasurableEmbedding.subtype_coe hI
  let τ : Measure I := Measure.comap Subtype.val volume
  have hτ : Measure.map (Subtype.val : I → ℝ) τ = volume.restrict I := by
    rw [he.map_comap]
    congr 1
    ext t
    exact ⟨fun ⟨s, hs⟩ => hs ▸ s.property, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩
  letI : IsFiniteMeasure τ := ⟨by
    rw [show τ Set.univ = (Measure.map (Subtype.val : I → ℝ) τ) Set.univ by
      rw [Measure.map_apply he.measurable MeasurableSet.univ]; rfl, hτ]
    simp [I]⟩
  let γ : Measure (I × E) := τ.compProd k
  let ν : Measure E := γ.map Prod.snd
  letI : IsFiniteMeasure γ := by dsimp [γ]; infer_instance
  letI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map γ Prod.snd
  have hνac : ν.AbsolutelyContinuous volume := by
    apply Measure.AbsolutelyContinuous.mk
    intro A hA hAnull
    rw [show ν A = γ (Prod.snd ⁻¹' A) from Measure.map_apply measurable_snd hA,
      Measure.compProd_apply (measurable_snd hA)]
    have hz (t : I) : k t (Prod.mk t ⁻¹' (Prod.snd ⁻¹' A)) = 0 :=
      hk t ▸ hmu_ac t t.property hAnull
    rw [show (fun t : I => k t (Prod.mk t ⁻¹' (Prod.snd ⁻¹' A))) = fun _ => 0 from funext hz]
    simp
  have hspace (g : E → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ x, g x ∂ν) = ∫⁻ t in I, ∫⁻ x, g x ∂mu t := by
    calc
      (∫⁻ x, g x ∂ν) = ∫⁻ p : I × E, g p.2 ∂γ := lintegral_map hg measurable_snd
      _ = ∫⁻ t : I, ∫⁻ x, g x ∂k t ∂τ :=
        Measure.lintegral_compProd (μ := τ) (κ := k) (hg.comp measurable_snd)
      _ = ∫⁻ t in I, ∫⁻ x, g x ∂mu t := by
        rw [← hτ, he.lintegral_map]
        simp only [hk]
  have hγlin (g : I × E → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ p, g p ∂γ) = ∫⁻ t : I, ∫⁻ x, g (t, x) ∂mu t ∂τ := by
    rw [Measure.lintegral_compProd (μ := τ) (κ := k) hg]
    apply lintegral_congr
    intro t
    rw [hk t]
  let X : I × E → ℝ := fun p => xi p.1 p.2
  let V : I × E → E := fun p => v p.1 p.2
  have hX : Measurable X := hsolution.1.fst
  have hV : Measurable V := hsolution.1.snd
  have henergy : (∫⁻ p, ENNReal.ofReal (lam * ‖X p‖ ^ 2 + (1 - lam) * ‖V p‖ ^ 2) ∂γ) < ∞ := by
    rw [hγlin _ (by fun_prop)]
    have ha := hsolution.2.1
    unfold hkAction hkPairEnergySq at ha
    rw [← hτ, he.lintegral_map] at ha
    simpa only [X, V, Real.norm_eq_abs, sq_abs] using ha
  have hLp2 {D : Type} [NormedAddCommGroup D] [MeasurableSpace D] [BorelSpace D]
      [SecondCountableTopology D]
      {u : I × E → D} (hu : Measurable u)
      (hfin : (∫⁻ p, ENNReal.ofReal (‖u p‖ ^ (2 : ℕ)) ∂γ) < ∞) : MemLp u 2 γ := by
    refine ⟨hu.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    have hpow (p : I × E) : ‖u p‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖u p‖ ^ (2 : ℕ)) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [ENNReal.toReal_ofNat]
    simp_rw [hpow]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne
  let X₀ : I × E → ℝ := if lam = 0 then 0 else X
  let V₀ : I × E → E := if 1 - lam = 0 then 0 else V
  have hactive {D : Type} [NormedAddCommGroup D] [MeasurableSpace D] [BorelSpace D]
      [SecondCountableTopology D] (u : I × E → D) (hu : Measurable u) (c : ℝ) (hc : 0 ≤ c)
      (hbound : ∀ p, c * ‖u p‖ ^ 2 ≤ lam * ‖X p‖ ^ 2 + (1 - lam) * ‖V p‖ ^ 2) :
      MemLp (if c = 0 then 0 else u) 2 γ := by
    by_cases hzero : c = 0
    · simpa [hzero] using (show MemLp (0 : I × E → D) 2 γ from by simp)
    · rw [if_neg hzero]
      apply hLp2 hu
      have hcmp : ENNReal.ofReal c * (∫⁻ p, ENNReal.ofReal (‖u p‖ ^ 2) ∂γ) < ∞ := by
        rw [← lintegral_const_mul _ (show Measurable (fun p => ENNReal.ofReal (‖u p‖ ^ (2 : ℕ))) by fun_prop)]
        refine lt_of_le_of_lt (lintegral_mono ?_) henergy
        intro p
        simpa only [ENNReal.ofReal_mul hc] using ENNReal.ofReal_le_ofReal (hbound p)
      by_contra! htop
      rw [top_le_iff.mp htop] at hcmp
      have hc' : ENNReal.ofReal c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (lt_of_le_of_ne hc (Ne.symm hzero))
      exact hcmp.ne (ENNReal.mul_eq_top.mpr (Or.inl ⟨hc', rfl⟩))
  have hX₀ : MemLp X₀ 2 γ := hactive X hX lam hlam0 (fun p => by
    have h : 0 ≤ (1 - lam) * ‖V p‖ ^ 2 := mul_nonneg (sub_nonneg.mpr hlam1) (sq_nonneg _)
    linarith)
  have hV₀ : MemLp V₀ 2 γ := hactive V hV (1 - lam) (sub_nonneg.mpr hlam1) (fun p => by
    have h : 0 ≤ lam * ‖X p‖ ^ 2 := by positivity
    linarith)
  have hgradmeas (g : E → ℝ) : Measurable (hkGradient g) := by
    change Measurable (fun x => (EuclideanSpace.measurableEquiv (Fin m)).symm
      (fun i => fderiv ℝ g x (EuclideanSpace.single i 1)))
    exact (EuclideanSpace.measurableEquiv (Fin m)).symm.measurable.comp
      (measurable_pi_lambda _ (fun i => measurable_fderiv_apply_const ℝ g _))
  have hgrad (g : E → ℝ) (x w : E) : fderiv ℝ g x w = inner ℝ (hkGradient g x) w := by
    let b := EuclideanSpace.basisFun (Fin m) ℝ
    have hb (i : Fin m) : fderiv ℝ g x (b i) = inner ℝ (hkGradient g x) (b i) := by
      rw [show b i = EuclideanSpace.single i 1 from EuclideanSpace.basisFun_apply _ _ _,
        real_inner_comm (EuclideanSpace.single i 1) (hkGradient g x), EuclideanSpace.inner_single_left]
      simp [hkGradient, EuclideanSpace.equiv] <;> rfl
    conv_lhs => rw [← b.sum_repr w]
    conv_rhs => rw [← b.sum_repr w]
    rw [map_sum, inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ContinuousLinearMap.map_smul, hb, real_inner_comm ((b.repr w).ofLp i • b i) (hkGradient g x),
      real_inner_smul_left, real_inner_comm (hkGradient g x) (b i)]
    rfl
  have hX₀meas : Measurable X₀ := by
    by_cases h : lam = 0
    · simpa only [X₀, if_pos h] using (measurable_const : Measurable (fun _ : I × E => (0 : ℝ)))
    · simpa only [X₀, if_neg h] using hX
  have hV₀meas : Measurable V₀ := by
    by_cases h : 1 - lam = 0
    · simpa only [V₀, if_pos h] using (measurable_const : Measurable (fun _ : I × E => (0 : E)))
    · simpa only [V₀, if_neg h] using hV
  let A (g : E → ℝ) (p : I × E) := (1 - lam) * inner ℝ (hkGradient g p.2) (V₀ p)
  let B (g : E → ℝ) (p : I × E) := lam * (g p.2 * X₀ p)
  have hAeq (g : E → ℝ) (r : I) (x : E) : A g (r, x) = (1 - lam) * fderiv ℝ g x (v r x) := by
    by_cases h : 1 - lam = 0 <;> simp [A, V₀, V, h, hgrad]
  have hBeq (g : E → ℝ) (r : I) (x : E) : B g (r, x) = lam * g x * xi r x := by
    by_cases h : lam = 0 <;> simp [B, X₀, X, h, mul_assoc]
  have hlift {D : Type} [NormedAddCommGroup D] {u : E → D} (hu : MemLp u 2 ν) :
      MemLp (fun p : I × E => u p.2) 2 γ :=
    (memLp_map_measure_iff hu.1 measurable_snd.aemeasurable).mp hu
  have hAint (g : E → ℝ) (hg : MemLp (hkGradient g) 2 ν) : Integrable (A g) γ := by
    have hprod : Integrable (fun p : I × E => ‖hkGradient g p.2‖ * ‖V₀ p‖) γ :=
      (hlift hg).norm.integrable_mul hV₀.norm
    have hinner : Integrable (fun p : I × E => inner ℝ (hkGradient g p.2) (V₀ p)) γ :=
      hprod.mono (((hgradmeas g).comp measurable_snd).inner hV₀meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact norm_inner_le_norm _ _)
    exact hinner.const_mul _
  have hBint (g : E → ℝ) (hg : MemLp g 2 ν) : Integrable (B g) γ :=
    ((hlift hg).integrable_mul hX₀).const_mul _
  have hmoment := hspace (fun x => ENNReal.ofReal (|f x| ^ (2 : ℕ))) (by
    have hm := hf.continuous.measurable
    fun_prop)
  have hgmoment := hspace (fun x => ENNReal.ofReal (‖hkGradient f x‖ ^ (2 : ℕ))) (by
    have hm := hgradmeas f
    fun_prop)
  let fn : ℕ → E → ℝ := fun n x => f x * min 1 (max 0 (2 - ‖x‖ / ((n : ℝ) + 1)))
  have hcut := radial_cutoff_in_spatial_l2_8d896a12
    ν (by infer_instance) hνac f hf (hmoment ▸ hf_sq) (hgmoment ▸ hgrad_sq)
  dsimp only at hcut
  have hfn := hcut.1
  have hfnval := hcut.2.1
  have hfngrad := hcut.2.2
  have hslice (u : I × E → ℝ) (hu : Integrable u γ) :
      ∀ᵐ t : I ∂τ, Integrable (fun x => u (t, x)) (mu t) := by
    have h := ((Measure.integrable_compProd_iff (κ := k) (μ := τ) hu.1).mp hu).1
    filter_upwards [h] with t ht
    rwa [← hk t]
  let F (g : E → ℝ) (t : ℝ) := ∫ x, g x ∂mu t
  let H (g : E → ℝ) (t : ℝ) :=
    (∫ x, (1 - lam) * fderiv ℝ g x (v t x) ∂mu t) + ∫ x, lam * g x * xi t x ∂mu t
  have hderivAE (g : E → ℝ) (hg : MemLp g 2 ν) (hgg : MemLp (hkGradient g) 2 ν) :
      ∀ᵐ t ∂volume.restrict I,
        Integrable (fun x => (1 - lam) * fderiv ℝ g x (v t x)) (mu t) ∧
        Integrable (fun x => lam * g x * xi t x) (mu t) := by
    rw [← hτ, he.ae_map_iff]
    filter_upwards [hslice _ (hAint g hgg), hslice _ (hBint g hg)] with t ha hb
    simpa only [hAeq, hBeq] using And.intro ha hb
  have htime (u : I × E → ℝ) (hu : Integrable u γ) :
      Integrable (fun t : I => ∫ x, u (t, x) ∂mu t) τ := by
    have h := ((Measure.integrable_compProd_iff (κ := k) (μ := τ) hu.1).mp hu).2
    have hm := StronglyMeasurable.integral_kernel_prod_right' (κ := k) hu.1.stronglyMeasurable_mk
    have heq : (fun t : I => ∫ x, hu.1.mk u (t, x) ∂k t) =ᵐ[τ]
        (fun t : I => ∫ x, u (t, x) ∂k t) := by
      filter_upwards [Measure.ae_ae_of_ae_compProd (μ := τ) (κ := k) hu.1.ae_eq_mk] with t ht
      have ht' : (fun x => u (t, x)) =ᵐ[k t] (fun x => hu.1.mk u (t, x)) := ht
      exact integral_congr_ae ht'.symm
    have hh := h.mono hm.aestronglyMeasurable (by
      filter_upwards [heq] with t ht
      rw [ht, Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg (u (t, x)))]
      exact norm_integral_le_integral_norm _)
    have hh' := hh.congr heq
    simpa only [hk] using hh'
  have hH (g : E → ℝ) (hg : MemLp g 2 ν) (hgg : MemLp (hkGradient g) 2 ν) :
      IntegrableOn (H g) I := by
    unfold IntegrableOn
    rw [← hτ, he.integrable_map_iff]
    simpa only [Function.comp_apply, H, hAeq, hBeq] using
      (htime _ (hAint g hgg)).add (htime _ (hBint g hg))
  have hinterval (h : ℝ → ℝ) (hh : IntegrableOn h I) (t : I) :
      IntervalIntegrable h volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le t.property.1).mpr
    exact hh.mono_set (fun r hr => ⟨hr.1, hr.2.trans t.property.2⟩)
  have hfinish (hident : ∀ t : I, F f t - F f 0 = ∫ r in (0 : ℝ)..(t : ℝ), H f r) :
      AbsolutelyContinuousOnInterval (F f) 0 1 ∧
      ∀ᵐ t ∂volume.restrict (Set.Ioo 0 1), HKTestDerivative lam mu xi v f t := by
    let P (t : ℝ) := F f 0 + ∫ r in (0 : ℝ)..t, H f r
    have hP : Set.EqOn P (F f) I := fun t ht => by
      dsimp [P]
      linarith [hident ⟨t, ht⟩]
    have hzero : (0 : ℝ) ∈ Set.uIcc 0 1 := by rw [Set.uIcc_of_le h01]; exact ⟨le_rfl, h01⟩
    have hi := hinterval _ (hH f hfnval.1 hfngrad.1) ⟨1, ⟨h01, le_rfl⟩⟩
    have hprim := hi.absolutelyContinuousOnInterval_intervalIntegral hzero
    constructor
    · rw [absolutelyContinuousOnInterval_iff] at hprim ⊢
      intro ε hε
      obtain ⟨δ, hδ, hδ'⟩ := hprim ε hε
      refine ⟨δ, hδ, ?_⟩
      intro S hS hlen
      have hc := hδ' S hS hlen
      convert hc using 1
      apply Finset.sum_congr rfl
      intro i hi'
      have he₁ : (S.2 i).1 ∈ I := by
        have hh := hS.1 i hi'
        simpa only [Set.uIcc_of_le h01] using hh.1
      have he₂ : (S.2 i).2 ∈ I := by
        have hh := hS.1 i hi'
        simpa only [Set.uIcc_of_le h01] using hh.2
      rw [← hP he₁, ← hP he₂]
      simp [P, Real.dist_eq]
    · rw [restrict_Ioo_eq_restrict_Icc]
      change ∀ᵐ t ∂volume.restrict I, HKTestDerivative lam mu xi v f t
      have hae := (ae_restrict_iff' hI).mpr (by
        simpa only [Set.uIcc_of_le h01] using hi.ae_hasDerivAt_integral)
      filter_upwards [hderivAE f hfnval.1 hfngrad.1, hae, ae_restrict_mem hI] with t ht hd htI
      refine ⟨ht.1, ht.2, ?_⟩
      have hp : HasDerivAt P (H f t) t := by
        simpa [P] using (hd 0 (by simpa only [Set.uIcc_of_le h01] using hzero)).const_add (F f 0)
      exact hp.hasDerivWithinAt.congr hP.symm (hP htI).symm
  have hftc (G : ℝ → ℝ) (h : ℝ → ℝ) (hG : AbsolutelyContinuousOnInterval G 0 1)
      (hh : IntegrableOn h I) (hd : ∀ᵐ r ∂volume.restrict I, HasDerivWithinAt G (h r) I r)
      (t : I) : G t - G 0 = ∫ r in (0 : ℝ)..(t : ℝ), h r :=
    ac_interval_integral_of_ae_derivative_e31afbd8 G h hG hh hd t t.property
  have hsmooth (g : E → ℝ) (hgs : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
      (hg : MemLp g 2 ν) (hgg : MemLp (hkGradient g) 2 ν) (t : I) :
      F g t - F g 0 = ∫ r in (0 : ℝ)..(t : ℝ), H g r := by
    have hw := hweak.2 g hgs hgc
    exact hftc _ _ hw.1 (hH g hg hgg) (hw.2.mono fun r hr => hr.2.2) t
  let J (t : I) (u : I × E → ℝ) : ℝ :=
    ∫ p, (Prod.fst ⁻¹' ((Subtype.val : I → ℝ) ⁻¹' Set.Ioc 0 (t : ℝ))).indicator u p ∂γ
  have hJ (t : I) (u : I × E → ℝ) (hu : Integrable u γ) :
      J t u = ∫ r in (Subtype.val : I → ℝ) ⁻¹' Set.Ioc 0 (t : ℝ), ∫ x, u (r, x) ∂mu r ∂τ := by
    let S : Set I := (Subtype.val : I → ℝ) ⁻¹' Set.Ioc 0 (t : ℝ)
    have hS : MeasurableSet S := he.measurable measurableSet_Ioc
    unfold J
    rw [Measure.integral_compProd (μ := τ) (κ := k) (hu.indicator (measurable_fst hS)), ← integral_indicator hS]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro r
    change (∫ x, (Prod.fst ⁻¹' S).indicator u (r, x) ∂k r) = _
    rw [hk r]
    by_cases hr : r ∈ S
    · have hm (x : E) : (r, x) ∈ Prod.fst ⁻¹' S := hr
      simp only [Set.indicator_of_mem hr, Set.indicator_of_mem (hm _)]
    · have hm (x : E) : (r, x) ∉ Prod.fst ⁻¹' S := hr
      simp only [Set.indicator_of_notMem hr, Set.indicator_of_notMem (hm _), integral_zero]
  have hJnorm (t : I) (u : I × E → ℝ) (hu : eLpNorm u 1 γ ≠ ⊤) :
      ‖J t u‖ ≤ (eLpNorm u 1 γ).toReal := by
    let S : Set (I × E) := Prod.fst ⁻¹' ((Subtype.val : I → ℝ) ⁻¹' Set.Ioc 0 (t : ℝ))
    have hS : MeasurableSet S := measurable_fst (he.measurable measurableSet_Ioc)
    change ‖∫ p, S.indicator u p ∂γ‖ ≤ _
    rw [integral_indicator hS]
    have hb := norm_integral_le_lintegral_norm (μ := γ.restrict S) u
    simp only [ofReal_norm, ← eLpNorm_one_eq_lintegral_enorm] at hb
    exact hb.trans (ENNReal.toReal_mono hu (eLpNorm_mono_measure u Measure.restrict_le_self))
  have hJsub (t : I) (u w : I × E → ℝ) (hu : Integrable u γ) (hw : Integrable w γ) :
      J t (fun p => u p - w p) = J t u - J t w := by
    let S : Set (I × E) := Prod.fst ⁻¹' ((Subtype.val : I → ℝ) ⁻¹' Set.Ioc 0 (t : ℝ))
    have hS : MeasurableSet S := measurable_fst (he.measurable measurableSet_Ioc)
    change (∫ p, S.indicator (fun p => u p - w p) p ∂γ) =
      (∫ p, S.indicator u p ∂γ) - (∫ p, S.indicator w p ∂γ)
    simp only [integral_indicator hS]
    exact integral_sub hu.integrableOn hw.integrableOn
  have hJH (g : E → ℝ) (hg : MemLp g 2 ν) (hgg : MemLp (hkGradient g) 2 ν) (t : I) :
      (∫ r in (0 : ℝ)..(t : ℝ), H g r) = J t (A g) + J t (B g) := by
    let S : Set ℝ := Set.Ioc 0 (t : ℝ)
    have hS : MeasurableSet S := measurableSet_Ioc
    have hsub : S ⊆ I := fun r hr => ⟨hr.1.le, hr.2.trans t.property.2⟩
    rw [intervalIntegral.integral_of_le t.property.1]
    change (∫ r in S, H g r) = _
    rw [show volume.restrict S = (volume.restrict I).restrict S by
      rw [Measure.restrict_restrict hS, Set.inter_eq_left.mpr hsub], ← hτ, he.setIntegral_map]
    rw [hJ t _ (hAint g hgg), hJ t _ (hBint g hg)]
    have hsum := integral_add (μ := τ.restrict ((Subtype.val : I → ℝ) ⁻¹' S))
      ((htime _ (hAint g hgg)).integrableOn) ((htime _ (hBint g hg)).integrableOn)
    simpa only [H, hAeq, hBeq] using hsum
  have hpair {D W : Type} [NormedAddCommGroup D] [NormedAddCommGroup W]
      (u : ℕ → E → D) (w : I × E → W) (hw : MemLp w 2 γ)
      (hu : ∀ n, MemLp (u n) 2 ν)
      (hu0 : Filter.Tendsto (fun n => eLpNorm (u n) 2 ν) Filter.atTop (nhds 0))
      (b : D → W → ℝ) (C : NNReal)
      (hb : ∀ d w, ‖b d w‖₊ ≤ C * ‖d‖₊ * ‖w‖₊) (t : I) :
      Filter.Tendsto (fun n => ‖J t (fun p => b (u n p.2) (w p))‖) Filter.atTop (nhds 0) := by
    let K : ℝ≥0∞ := (C : ℝ≥0∞) * eLpNorm w 2 γ
    have hK : K ≠ ⊤ := ENNReal.mul_ne_top (by simp) hw.2.ne
    have hbd (n : ℕ) : eLpNorm (fun p : I × E => b (u n p.2) (w p)) 1 γ ≤
        eLpNorm (u n) 2 ν * K := by
      have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 2) (q := 2) (r := 1) (hlift (hu n)).1 hw.1 b C
        (Filter.Eventually.of_forall fun p => hb (u n p.2) (w p))
      have heq : eLpNorm (fun p : I × E => u n p.2) 2 γ = eLpNorm (u n) 2 ν :=
        (eLpNorm_map_measure (hu n).1 measurable_snd.aemeasurable).symm
      simpa only [heq, K, mul_assoc, mul_left_comm, mul_comm] using h
    have hlim : Filter.Tendsto (fun n => eLpNorm (u n) 2 ν * K) Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul hu0 (Or.inr hK) tendsto_const_nhds (Or.inr (by simp))
    have hlim' : Filter.Tendsto (fun n => (eLpNorm (u n) 2 ν * K).toReal) Filter.atTop (nhds 0) := by
      simpa only [ENNReal.toReal_zero] using (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hlim
    apply squeeze_zero (fun _ => norm_nonneg _) _ hlim'
    intro n
    have hne : eLpNorm (u n) 2 ν * K ≠ ⊤ := ENNReal.mul_ne_top (hu n).2.ne hK
    exact (hJnorm t _ (ne_of_lt ((hbd n).trans_lt (lt_top_iff_ne_top.mpr hne)))).trans
      (ENNReal.toReal_mono hne (hbd n))
  have hpass (gs : ℕ → E → ℝ) (g : E → ℝ)
      (hv : ∀ n, MemLp (gs n) 2 ν) (hg : MemLp g 2 ν)
      (hd : ∀ n, MemLp (hkGradient (gs n)) 2 ν) (hgg : MemLp (hkGradient g) 2 ν)
      (hv0 : Filter.Tendsto (fun n => eLpNorm (fun x => gs n x - g x) 2 ν) Filter.atTop (nhds 0))
      (hd0 : Filter.Tendsto (fun n => eLpNorm (fun x => hkGradient (gs n) x - hkGradient g x) 2 ν)
        Filter.atTop (nhds 0)) (t : I)
      (hval : ∀ r : I, Filter.Tendsto (fun n => F (gs n) r) Filter.atTop (nhds (F g r)))
      (hids : ∀ n, F (gs n) t - F (gs n) 0 = ∫ r in (0 : ℝ)..(t : ℝ), H (gs n) r) :
      F g t - F g 0 = ∫ r in (0 : ℝ)..(t : ℝ), H g r := by
    have hpa := hpair (fun n x => hkGradient (gs n) x - hkGradient g x) V₀ hV₀
      (fun n => (hd n).sub hgg) hd0 (fun d w => (1 - lam) * inner ℝ d w) ‖1 - lam‖₊
      (fun d w => by
        rw [nnnorm_mul, mul_assoc]
        exact mul_le_mul_left' (show ‖inner ℝ d w‖₊ ≤ ‖d‖₊ * ‖w‖₊ from norm_inner_le_norm d w) _) t
    have hpb := hpair (fun n x => gs n x - g x) X₀ hX₀
      (fun n => (hv n).sub hg) hv0 (fun d w => lam * (d * w)) ‖lam‖₊
      (fun d w => by simp only [nnnorm_mul, mul_assoc, le_refl]) t
    have ha : Filter.Tendsto (fun n => J t (A (gs n))) Filter.atTop (nhds (J t (A g))) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine hpa.congr (fun n => ?_)
      rw [← hJsub _ _ _ (hAint _ (hd n)) (hAint _ hgg)]
      simp only [A, inner_sub_left, mul_sub]
    have hb : Filter.Tendsto (fun n => J t (B (gs n))) Filter.atTop (nhds (J t (B g))) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine hpb.congr (fun n => ?_)
      rw [← hJsub _ _ _ (hBint _ (hv n)) (hBint _ hg)]
      simp only [B, sub_mul, mul_sub]
    rw [hJH _ hg hgg t]
    have hr := ha.add hb
    have hleft := (hval t).sub (hval ⟨0, ⟨le_rfl, h01⟩⟩)
    exact tendsto_nhds_unique hleft (hr.congr (fun n => by rw [hids n, hJH _ (hv n) (hd n) t]))
  have hcompactval {g : E → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
      ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hg.norm.bddAbove_range_of_hasCompactSupport (hasCompactSupport_norm_iff.mpr hc)
    exact ⟨C, fun x => hC (Set.mem_range_self x)⟩
  have hgradbound (g : E → ℝ) (x : E) : ‖hkGradient g x‖ ≤ ‖fderiv ℝ g x‖ := by
    have h := (fderiv ℝ g x).le_opNorm (hkGradient g x)
    rw [hgrad, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)] at h
    by_contra! hlt
    have hp : 0 < ‖hkGradient g x‖ := (norm_nonneg _).trans_lt hlt
    nlinarith [mul_pos hp (sub_pos.mpr hlt)]
  have hsmoothLp {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g) :
      MemLp g 2 ν ∧ MemLp (hkGradient g) 2 ν := by
    obtain ⟨C, hC⟩ := hcompactval hg.continuous hc
    obtain ⟨D, hD⟩ := (hg.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
      (hasCompactSupport_norm_iff.mpr (hc.fderiv ℝ))
    exact ⟨MemLp.of_bound hg.continuous.measurable.aestronglyMeasurable C (Filter.Eventually.of_forall hC),
      MemLp.of_bound (hgradmeas g).aestronglyMeasurable D
        (Filter.Eventually.of_forall fun x => (hgradbound g x).trans (hD (Set.mem_range_self x)))⟩
  have huniform (gs : ℕ → E → ℝ) (g : E → ℝ) (hu : TendstoUniformly gs g Filter.atTop) :
      Filter.Tendsto (fun n => eLpNorm (fun x => gs n x - g x) 2 ν) Filter.atTop (nhds 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    let C := ν Set.univ ^ (1 / (2 : ℝ))
    have hC : C ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_lt_top ν Set.univ).ne).ne
    have hsmall : Filter.Tendsto (fun a : ℝ => ENNReal.ofReal a * C) (nhds 0) (nhds 0) := by
      have hcont : Filter.Tendsto ENNReal.ofReal (nhds (0 : ℝ)) (nhds (ENNReal.ofReal 0)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto
      have hh := ENNReal.Tendsto.mul hcont
        (b := C) (Or.inr hC) tendsto_const_nhds (Or.inr (by simp))
      simpa using hh
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ * C < ε := by
      have hh := hsmall.eventually (gt_mem_nhds hε)
      exact (hh.filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : ∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioi 0), a ∈ Set.Ioi 0)).exists.imp
        (fun δ h => ⟨h.2, h.1⟩)
    have hb := (Metric.tendstoUniformly_iff.mp hu) δ hδ
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
    refine ⟨N, fun n hn => ?_⟩
    have hh := eLpNorm_mono (μ := ν) (p := 2) (g := fun _ : E => δ) (f := fun x => gs n x - g x)
      (fun x => by simpa [dist_comm, dist_eq_norm, Real.norm_of_nonneg hδ.le] using (hN n hn x).le)
    rw [eLpNorm_const' _ (by norm_num) (by norm_num)] at hh
    rw [Real.enorm_eq_ofReal_abs, abs_of_pos hδ, ENNReal.toReal_ofNat] at hh
    exact hh.trans hδε.le
  have hFbound (g : E → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
      (ρ : Measure E) [IsFiniteMeasure ρ] : Integrable g ρ := by
    obtain ⟨C, hC⟩ := hcompactval hg hc
    exact (integrable_const C).mono hg.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (hC x).trans (le_abs_self C))
  have hcompact (g : E → ℝ) (hl : ∃ L : NNReal, LipschitzWith L g) (hc : HasCompactSupport g)
      (hg : MemLp g 2 ν) (hgg : MemLp (hkGradient g) 2 ν) (t : I) :
      F g t - F g 0 = ∫ r in (0 : ℝ)..(t : ℝ), H g r := by
    obtain ⟨gs, hs, hu, _, hd0⟩ := smooth_mollification_in_spatial_l2_cf0134a2 m ν
      (by infer_instance) hνac g hl hc
    have hgs n := hsmoothLp (hs n).1 (hs n).2
    refine hpass gs g (fun n => (hgs n).1) hg (fun n => (hgs n).2) hgg (huniform gs g hu) hd0 t ?_
      (fun n => hsmooth _ (hs n).1 (hs n).2 (hgs n).1 (hgs n).2 t)
    intro r
    letI := hprob r
    have hgi := hFbound g (let ⟨_, h⟩ := hl; h.continuous) hc (mu r)
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformly_iff.mp hu) (ε / 2) (by positivity)] with n hn
    have hi := hFbound (gs n) (hs n).1.continuous (hs n).2 (mu r)
    rw [dist_eq_norm]
    change ‖(∫ x, gs n x ∂mu r) - ∫ x, g x ∂mu r‖ < ε
    rw [← integral_sub hi hgi]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    have hle := integral_mono (hi.sub hgi).norm (integrable_const (ε / 2)) (fun x => by
      change ‖gs n x - g x‖ ≤ ε / 2
      rw [← dist_eq_norm, dist_comm]
      exact (hn x).le)
    rw [integral_const, measureReal_univ_eq_one, one_smul] at hle
    exact hle.trans_lt (by linarith)
  have hsliceCut (r : I) : Filter.Tendsto (fun n => F (fn n) r) Filter.atTop (nhds (F f r)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    · intro n
      obtain ⟨L, hL⟩ := (hfn n).1
      exact hL.continuous.measurable.aestronglyMeasurable
    · exact (hf_integrable r r.property).norm
    · intro n
      apply Filter.Eventually.of_forall
      intro x
      have hm0 : 0 ≤ min (1 : ℝ) (max 0 (2 - ‖x‖ / ((n : ℝ) + 1))) :=
        le_min (by norm_num) (le_max_left _ _)
      change |f x * min 1 (max 0 (2 - ‖x‖ / ((n : ℝ) + 1)))| ≤ |f x|
      rw [abs_mul, abs_of_nonneg hm0]
      exact mul_le_of_le_one_right (abs_nonneg _) (min_le_left _ _)
    · apply Filter.Eventually.of_forall
      intro x
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpos : 0 < (n : ℝ) + 1 := by positivity
      have hd : ‖x‖ / ((n : ℝ) + 1) ≤ 1 := by
        apply (div_le_iff₀ hpos).mpr
        linarith
      have hmin : (1 : ℝ) ≤ max 0 (2 - ‖x‖ / ((n : ℝ) + 1)) :=
        (show (1 : ℝ) ≤ 2 - ‖x‖ / ((n : ℝ) + 1) by linarith).trans (le_max_right _ _)
      simp [fn, min_eq_left hmin]
  apply hfinish
  intro t
  exact hpass fn f (fun n => (hfn n).2.2.1) hfnval.1 (fun n => (hfn n).2.2.2) hfngrad.1
    hfnval.2 hfngrad.2 t hsliceCut
    (fun n => hcompact (fn n) (hfn n).1 (hfn n).2.1 (hfn n).2.2.1 (hfn n).2.2.2 t)
  /- @proof-region region.root.f476e28906ca end -/

end

end Statlib.Imported

