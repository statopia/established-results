import Lean
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Vocabulary
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Base
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.ProvedNodes.Node_1185486594_ff4b884a_e1d32265

namespace PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold
open GaussianThreshold
set_option maxHeartbeats 2000000

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold

set_option autoImplicit false in
theorem gaussian_single_face_endpoint_9cbe570b : ∀ (r : ℕ) (hr : 0 < r) {ι : Type*} [Finite ι] [DecidableEq ι]
    (v : ι → Support r) (hv : LinearIndependent ℝ v),
    let gamma : Measure (Support r) := standardLaw r
    let C (b : ι → ℝ) : ℝ :=
      gamma.real {w : Support r | ∀ a : ι, Inner.inner ℝ (v a) w ≤ b a}
    ∀ j : ι,
      let K : Submodule ℝ (Support r) := Submodule.span ℝ ({v j} : Set (Support r))
      let P : Support r → Support r := K.orthogonal.starProjection
      let mu : Measure (Support r) := Measure.map P gamma
      let sigma : ℝ := ‖v j‖
      let c (s : ℝ) : Support r := (s / sigma ^ (2 : ℕ)) • v j
      let D (b : ι → ℝ) : ℝ :=
        (ProbabilityTheory.gaussianPDFReal 0 1 (b j / sigma) / sigma) *
          mu.real {h : Support r | ∀ a : ι, a ≠ j → Inner.inner ℝ (v a) (c (b j) + h) < b a}
      (∀ b : ι → ℝ, HasDerivAt (fun t : ℝ => C (Function.update b j t)) (D b) (b j)) ∧
        Continuous D := by
  /- @proof-region region.target-node.session.b7e107e90ba9ebd0 begin -/
  classical
  intro r hr ι _ _ v hv gamma C j K P mu sigma c D
  have hvj : v j ≠ 0 := hv.ne_zero j
  have hsigma : 0 < sigma := norm_pos_iff.mpr hvj
  let f : Support r → ℝ := fun w => Inner.inner ℝ (v j) w
  let ν : Measure ℝ := gaussianReal 0 (‖v j‖₊ ^ (2 : ℕ))
  have hsplit : Measure.map (fun w : Support r => (f w, P w)) gamma = ν.prod mu ∧
      Measure.map f gamma = ν := standard_law_singleton_orthogonal_split_ff4b884a r hr _ hvj
  have hP : Continuous P := K.orthogonal.starProjection.continuous
  have hf : Continuous f := continuous_const.inner continuous_id
  have hc : Continuous c := (continuous_id.div_const _).smul continuous_const
  have hdec (w : Support r) : c (f w) + P w = w := by
    have hk : K.starProjection w = c (f w) := Submodule.starProjection_singleton ℝ w
    rw [← hk]
    exact Submodule.starProjection_add_starProjection_orthogonal w
  have hne (a : ι) (ha : a ≠ j) : P (v a) ≠ 0 := by
    intro hzero
    apply hv.notMem_span a
    have hjin : v j ∈ v '' ({a}ᶜ : Set ι) := ⟨j, by simpa using ha.symm, rfl⟩
    apply Submodule.span_mono (Set.singleton_subset_iff.mpr hjin)
    have hmem := K.starProjection_apply_mem (v a)
    have he : K.starProjection (v a) + P (v a) = v a :=
      Submodule.starProjection_add_starProjection_orthogonal (v a)
    rw [hzero, add_zero] at he
    exact he ▸ hmem
  have hnull (a : ι) (ha : a ≠ j) (y : ℝ) :
      mu {h : Support r | Inner.inner ℝ (v a) h = y} = 0 := by
    let g : Support r → ℝ := fun w => Inner.inner ℝ (v a) w
    have hg : Measurable g := (continuous_const.inner continuous_id : Continuous g).measurable
    have hmap : Measure.map g mu = gaussianReal 0 (‖P (v a)‖₊ ^ (2 : ℕ)) := by
      change Measure.map g (Measure.map P gamma) = _
      rw [Measure.map_map hg hP.measurable]
      have he : g ∘ P = fun w => Inner.inner ℝ (P (v a)) w := by
        funext w
        exact (K.orthogonal.inner_starProjection_left_eq_right (v a) w).symm
      rw [he]
      exact (standard_law_singleton_orthogonal_split_ff4b884a r hr _ (hne a ha)).2
    letI : NoAtoms (gaussianReal 0 (‖P (v a)‖₊ ^ (2 : ℕ))) :=
      noAtoms_gaussianReal (pow_ne_zero _ (nnnorm_eq_zero.not.mpr (hne a ha)))
    have he : (Measure.map g mu) {y} = (gaussianReal 0 (‖P (v a)‖₊ ^ (2 : ℕ))) {y} :=
      congrArg (fun m : Measure ℝ => m {y}) hmap
    rw [Measure.map_apply hg (measurableSet_singleton y)] at he
    simpa [g] using he
  letI : IsProbabilityMeasure gamma := (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mp
    (hsplit.2.symm ▸ (inferInstance : IsProbabilityMeasure ν))
  letI : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map hP.measurable.aemeasurable
  let E : ℝ → (ι → ℝ) → Set (Support r) := fun s b =>
    {h | ∀ a : ι, a ≠ j → Inner.inner ℝ (v a) (c s + h) < b a}
  let E₀ : ℝ → (ι → ℝ) → Set (Support r) := fun s b =>
    {h | ∀ a : ι, a ≠ j → Inner.inner ℝ (v a) (c s + h) ≤ b a}
  have hE (s : ℝ) (b : ι → ℝ) : MeasurableSet (E s b) := by
    have he : E s b = ⋂ a : {a : ι // a ≠ j}, {h : Support r |
        Inner.inner ℝ (v a) (c s + h) < b a} := by
      ext h
      simp [E, Subtype.forall]
    rw [he]
    apply MeasurableSet.iInter
    intro a
    exact (isOpen_lt (continuous_const.inner (continuous_const.add continuous_id)) continuous_const).measurableSet
  have hboundary (s : ℝ) (b : ι → ℝ) : ∀ᵐ h ∂mu, ∀ a : ι, a ≠ j →
      Inner.inner ℝ (v a) (c s + h) ≠ b a := by
    rw [Filter.eventually_all]
    intro a
    by_cases ha : a = j
    · exact Filter.Eventually.of_forall fun _ h => (h ha).elim
    · have hn : ∀ᵐ h ∂mu, Inner.inner ℝ (v a) h ≠ b a - Inner.inner ℝ (v a) (c s) :=
        ae_iff.mpr (by simpa using hnull a ha (b a - Inner.inner ℝ (v a) (c s)))
      filter_upwards [hn] with h hh _ he
      rw [inner_add_right] at he
      exact hh (by linarith)
  have hweak (s : ℝ) (b : ι → ℝ) : mu.real (E₀ s b) = mu.real (E s b) := by
    apply measureReal_congr
    filter_upwards [hboundary s b] with h hh
    apply propext
    change (∀ a : ι, a ≠ j → Inner.inner ℝ (v a) (c s + h) ≤ b a) ↔
      (∀ a : ι, a ≠ j → Inner.inner ℝ (v a) (c s + h) < b a)
    exact ⟨fun hw a ha => lt_of_le_of_ne (hw a ha) (hh a ha), fun hw a ha => (hw a ha).le⟩
  have hQ : Continuous (fun p : ℝ × (ι → ℝ) => mu.real (E p.1 p.2)) := by
    let I : (ℝ × (ι → ℝ)) → Support r → ℝ := fun p => (E p.1 p.2).indicator 1
    have hI (p : ℝ × (ι → ℝ)) : (∫ h, I p h ∂mu) = mu.real (E p.1 p.2) :=
      integral_indicator_one (hE p.1 p.2)
    apply continuous_iff_continuousAt.mpr
    intro p
    change Filter.Tendsto _ (nhds p) (nhds (mu.real (E p.1 p.2)))
    simp_rw [← hI]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : Support r => 1)
    · exact Filter.Eventually.of_forall fun q =>
        (measurable_const.indicator (hE q.1 q.2)).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro q
      apply Filter.Eventually.of_forall
      intro h
      by_cases hm : h ∈ E q.1 q.2 <;> simp [I, hm]
    · exact integrable_const 1
    · filter_upwards [hboundary p.1 p.2] with h hh
      have he : ∀ᶠ q : ℝ × (ι → ℝ) in nhds p, h ∈ E q.1 q.2 ↔ h ∈ E p.1 p.2 := by
        have hlocal : ∀ᶠ q : ℝ × (ι → ℝ) in nhds p, ∀ a : ι, a ≠ j →
            (Inner.inner ℝ (v a) (c q.1 + h) < q.2 a ↔
              Inner.inner ℝ (v a) (c p.1 + h) < p.2 a) := by
          rw [Filter.eventually_all]
          intro a
          by_cases ha : a = j
          · exact Filter.Eventually.of_forall fun _ hn => (hn ha).elim
          have hl : Continuous (fun q : ℝ × (ι → ℝ) => Inner.inner ℝ (v a) (c q.1 + h)) :=
            continuous_const.inner ((hc.comp continuous_fst).add continuous_const)
          have hright : Continuous (fun q : ℝ × (ι → ℝ) => q.2 a) :=
            (continuous_apply a).comp continuous_snd
          rcases lt_or_gt_of_ne (hh a ha) with hp | hp
          · filter_upwards [hl.continuousAt.tendsto.eventually_lt hright.continuousAt.tendsto hp] with q hq _
            exact ⟨fun _ => hp, fun _ => hq⟩
          · filter_upwards [hright.continuousAt.tendsto.eventually_lt hl.continuousAt.tendsto hp] with q hq _
            exact ⟨fun ht => (not_lt_of_gt hq ht).elim, fun ht => (not_lt_of_gt hp ht).elim⟩
        filter_upwards [hlocal] with q hq
        exact ⟨fun hm a ha => (hq a ha).mp (hm a ha), fun hm a ha => (hq a ha).mpr (hm a ha)⟩
      have heq : (fun q => I q h) =ᶠ[nhds p] fun _ => I p h := by
        filter_upwards [he] with q hq
        by_cases hm : h ∈ E p.1 p.2
        · simp [I, hm, hq.mpr hm]
        · have hn : h ∉ E q.1 q.2 := fun ht => hm (hq.mp ht)
          simp [I, hm, hn]
      exact (Filter.tendsto_congr' heq).mpr tendsto_const_nhds
  let S (b : ι → ℝ) (t : ℝ) : Set (ℝ × Support r) :=
    {p | p.1 ≤ t ∧ p.2 ∈ E₀ p.1 b}
  have hS (b : ι → ℝ) (t : ℝ) : MeasurableSet (S b t) := by
    have he : S b t = Prod.fst ⁻¹' Set.Iic t ∩
        ⋂ a : {a : ι // a ≠ j}, {p : ℝ × Support r |
          Inner.inner ℝ (v a) (c p.1 + p.2) ≤ b a} := by
      ext p
      simp [S, E₀, Subtype.forall]
    rw [he]
    apply (measurableSet_Iic.preimage continuous_fst.measurable).inter
    apply MeasurableSet.iInter
    intro a
    exact (isClosed_le (continuous_const.inner ((hc.comp continuous_fst).add continuous_snd))
      continuous_const).measurableSet
  have hproduct (b : ι → ℝ) (t : ℝ) : C (Function.update b j t) = (ν.prod mu).real (S b t) := by
    have he : (fun w : Support r => (f w, P w)) ⁻¹' S b t =
        {w : Support r | ∀ a : ι, Inner.inner ℝ (v a) w ≤ Function.update b j t a} := by
      ext w
      change (f w ≤ t ∧ (∀ a : ι, a ≠ j → Inner.inner ℝ (v a) (c (f w) + P w) ≤ b a)) ↔ _
      rw [hdec]
      constructor
      · rintro ⟨hj, ha⟩ a
        by_cases he : a = j
        · subst a
          simpa using hj
        · simpa [Function.update, he] using ha a he
      · intro hh
        refine ⟨?_, fun a ha => ?_⟩
        · simpa using hh j
        · simpa [Function.update, ha] using hh a
    have hm : (ν.prod mu) (S b t) = gamma {w : Support r |
        ∀ a : ι, Inner.inner ℝ (v a) w ≤ Function.update b j t a} := by
      rw [← hsplit.1, Measure.map_apply (hf.prodMk hP).measurable (hS b t), he]
    exact congrArg ENNReal.toReal hm.symm
  let Q (b : ι → ℝ) (s : ℝ) : ℝ := mu.real (E s b)
  have hQb (b : ι → ℝ) : Continuous (Q b) := by
    change Continuous ((fun p : ℝ × (ι → ℝ) => mu.real (E p.1 p.2)) ∘ (fun s : ℝ => (s, b)))
    have hpair : Continuous (fun s : ℝ => (s, b)) := continuous_id.prodMk continuous_const
    exact hQ.comp hpair
  have hsep (b : ι → ℝ) (t : ℝ) : C (Function.update b j t) = ∫ s in Set.Iic t, Q b s ∂ν := by
    let A : Set ℝ := Set.Iic t
    let F : ℝ → ℝ := A.indicator (Q b)
    have hmF : Measurable F := (hQb b).measurable.indicator measurableSet_Iic
    have hF (s : ℝ) : 0 ≤ F s := by
      by_cases hs : s ∈ A
      · have hFs : F s = Q b s := by simp [F, hs]
        rw [hFs]
        exact ENNReal.toReal_nonneg
      · have hFs : F s = 0 := by simp [F, hs]
        rw [hFs]
    have he (s : ℝ) : mu (Prod.mk s ⁻¹' S b t) = ENNReal.ofReal (F s) := by
      by_cases hs : s ∈ A
      · have hst : s ≤ t := hs
        have hp : Prod.mk s ⁻¹' S b t = E₀ s b := by
          ext h
          simp [S, hst]
        have hFs : F s = Q b s := by simp [F, hs]
        rw [hp, hFs]
        change mu (E₀ s b) = ENNReal.ofReal (mu.real (E s b))
        calc
          mu (E₀ s b) = ENNReal.ofReal (mu.real (E₀ s b)) :=
            (ENNReal.ofReal_toReal (measure_ne_top mu (E₀ s b))).symm
          _ = ENNReal.ofReal (mu.real (E s b)) := congrArg ENNReal.ofReal (hweak s b)
      · have hst : ¬s ≤ t := hs
        have hp : Prod.mk s ⁻¹' S b t = ∅ := by
          ext h
          simp [S, hst]
        simp [hp, F, hs]
    have hprod : (ν.prod mu) (S b t) = ∫⁻ s, mu (Prod.mk s ⁻¹' S b t) ∂ν :=
      Measure.prod_apply (hS b t)
    have hcng : (∫⁻ s, mu (Prod.mk s ⁻¹' S b t) ∂ν) = ∫⁻ s, ENNReal.ofReal (F s) ∂ν :=
      lintegral_congr he
    have hlin : (ν.prod mu) (S b t) = ∫⁻ s, ENNReal.ofReal (F s) ∂ν := hprod.trans hcng
    calc
      C (Function.update b j t) = (ν.prod mu).real (S b t) := hproduct b t
      _ = (∫⁻ s, ENNReal.ofReal (F s) ∂ν).toReal := congrArg ENNReal.toReal hlin
      _ = ∫ s in Set.Iic t, Q b s ∂ν := by
        have hi : (∫ s, (ENNReal.ofReal (F s)).toReal ∂ν) =
            (∫⁻ s, ENNReal.ofReal (F s) ∂ν).toReal :=
          integral_toReal hmF.ennreal_ofReal.aemeasurable
            (Filter.Eventually.of_forall fun s => ENNReal.ofReal_lt_top (r := F s))
        have hFn : (fun s => (ENNReal.ofReal (F s)).toReal) = F :=
          funext fun s => ENNReal.toReal_ofReal (hF s)
        rw [hFn] at hi
        have hint : (∫ s, F s ∂ν) = ∫ s in Set.Iic t, Q b s ∂ν :=
          integral_indicator measurableSet_Iic
        exact hi.symm.trans hint
  let var : NNReal := ‖v j‖₊ ^ (2 : ℕ)
  let ρ : ℝ → ℝ := gaussianPDFReal 0 var
  have hvar : var ≠ 0 := pow_ne_zero _ (nnnorm_eq_zero.not.mpr hvj)
  have hρ : Continuous ρ := by
    change Continuous (gaussianPDFReal 0 var)
    rw [gaussianPDFReal_def]
    fun_prop
  have hnorm (s : ℝ) : ρ s = gaussianPDFReal 0 1 (s / sigma) / sigma := by
    change gaussianPDFReal 0 var s = _
    have hvco : (var : ℝ) = sigma ^ 2 := NNReal.coe_pow _ _
    rw [gaussianPDFReal_def 0 var, gaussianPDFReal_def 0 1, hvco]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq hsigma.le, mul_inv_rev]
    have he : -(s ^ 2) / (2 * sigma ^ 2) = -((s / sigma) ^ 2) / 2 := by
      field_simp [hsigma.ne']
    rw [he]
    rw [div_eq_mul_inv]
    ring
  have hmeasure : ν = volume.withDensity (gaussianPDF 0 var) :=
    gaussianReal_of_var_ne_zero 0 hvar
  let G (b : ι → ℝ) (s : ℝ) : ℝ := ρ s * Q b s
  have hGc (b : ι → ℝ) : Continuous (G b) := hρ.mul (hQb b)
  have hGi (b : ι → ℝ) : Integrable (G b) volume := by
    have hrint : Integrable ρ volume := integrable_gaussianPDFReal 0 var
    apply hrint.mono' (hGc b).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro s
    have hnon : 0 ≤ Q b s := ENNReal.toReal_nonneg
    have hle : Q b s ≤ 1 := by
      have hp : mu.real (E s b) ≤ mu.real Set.univ := measureReal_mono (Set.subset_univ _)
      simpa [Q, Measure.real] using hp
    have hrnon : 0 ≤ ρ s := gaussianPDFReal_nonneg _ _ _
    change ‖ρ s * Q b s‖ ≤ ρ s
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrnon hnon)]
    exact mul_le_of_le_one_right hrnon hle
  have hformula (b : ι → ℝ) (t : ℝ) : C (Function.update b j t) = ∫ s in Set.Iic t, G b s := by
    rw [hsep b t, hmeasure]
    have hfinite : ∀ᵐ s ∂(volume.restrict (Set.Iic t)), gaussianPDF 0 var s < ⊤ := by
      apply Filter.Eventually.of_forall
      intro s
      rw [gaussianPDF_def]
      exact ENNReal.ofReal_lt_top
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF 0 var)
      hfinite (Q b) measurableSet_Iic]
    have he : (fun s : ℝ => (gaussianPDF 0 var s).toReal • Q b s) = G b := by
      funext s
      rw [gaussianPDF_def]
      change (ENNReal.ofReal (ρ s)).toReal * Q b s = ρ s * Q b s
      rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 var s)]
    rw [he]
  constructor
  · intro b
    have hdiff : HasDerivAt (fun t => ∫ s in (b j)..t, G b s) (G b (b j)) (b j) :=
      intervalIntegral.integral_hasDerivAt_right ((hGc b).intervalIntegrable _ _)
        ((hGc b).stronglyMeasurableAtFilter volume _) (hGc b).continuousAt
    have he (t : ℝ) : C (Function.update b j t) =
        (∫ s in Set.Iic (b j), G b s) + ∫ s in (b j)..t, G b s := by
      rw [hformula b t, ← intervalIntegral.integral_Iic_sub_Iic (hGi b).integrableOn (hGi b).integrableOn]
      ring
    have hdval : G b (b j) = D b := by
      change ρ (b j) * Q b (b j) = (gaussianPDFReal 0 1 (b j / sigma) / sigma) * Q b (b j)
      rw [hnorm]
    rw [← hdval]
    rw [show (fun t => C (Function.update b j t)) = _ from funext he]
    exact hdiff.const_add _
  · have hdiag : Continuous (fun b : ι → ℝ => (b j, b)) := (continuous_apply j).prodMk continuous_id
    have hqb : Continuous (fun b : ι → ℝ => Q b (b j)) := by
      change Continuous ((fun p : ℝ × (ι → ℝ) => mu.real (E p.1 p.2)) ∘ (fun b : ι → ℝ => (b j, b)))
      exact hQ.comp hdiag
    have hρb : Continuous (fun b : ι → ℝ => ρ (b j)) := hρ.comp (continuous_apply j)
    have he : D = fun b => ρ (b j) * Q b (b j) := by
      funext b
      change (gaussianPDFReal 0 1 (b j / sigma) / sigma) * Q b (b j) = ρ (b j) * Q b (b j)
      rw [hnorm]
    rw [he]
    exact hρb.mul hqb
  /- @proof-region region.target-node.session.b7e107e90ba9ebd0 end -/

end

end Statlib.Imported

