import Lean
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Vocabulary
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Base
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.ProvedNodes.Node_1387717340_d5ec5fe7_7fa86a6a
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.ProvedNodes.Node_3287330540_008c6b9e_597ca3dd
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.ExternalNodes.Node_96fa0fff568f43d78472

namespace PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix
open LogisticMatrix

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix

set_option autoImplicit false in
theorem arbitrary_normal_signed_trace_cbaad044 : ∀ (C0 : ℝ) (hC0 : 0 < C0),
    ∃ CT : ℝ, 0 < CT ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (d p k : ℕ) (hd : 1 ≤ d) (hp : 1 ≤ p) (hk : 1 ≤ k)
        (u : Fin (p + p) → Support d)
        (hu_unit : ∀ j : Fin (p + p), ‖u j‖ = 1)
        (V G : Ω → Support d) (delta kappa sigma h : ℝ) (a : Fin (p + p) → ℝ)
        (hdelta : 0 < delta) (hkappa : 1 ≤ kappa) (hsigma : 0 < sigma) (hh : 0 < h),
        let A : (Fin (p + p) → ℝ) → ℝ → Set (Support d) :=
          PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold.region u
        Measurable V → Measurable G → Measure.map G P = standardLaw d → IndepFun V G P →
        (∀ (c : Fin (p + p) → ℝ) (t : ℝ), 0 < t →
          P.real (V ⁻¹' (A c t \ A c (-t))) ≤ C0 * kappa * (t + delta)) →
        let U : Ω → Support d := fun omega => V omega + sigma • G omega
        let H2 : Support d → ℝ := fun g => ‖g‖ ^ 2 - (d : ℝ)
        let F : Support d → ℝ := fun x =>
          (1 + ∑ j : Fin (p + p), Real.exp ((Inner.inner ℝ (u j) x - a j) / h))⁻¹
        |∫ omega : Ω, H2 (G omega) * F (U omega) * (1 - F (U omega)) ^ k ∂P| ≤
          CT * ((2 : ℝ) ^ k * h / (k : ℝ)) * kappa *
            (L p + (delta / sigma) * (L p) ^ ((3 : ℝ) / 2)) := by
  /- @proof-region region.target-node.session.e3f47fed0a9aa395 begin -/
  intro C0 hC0
  obtain ⟨CT, hCT, htrace⟩ := independent_normal_signed_trace_008c6b9e.{0} C0 hC0
  refine ⟨CT, hCT, ?_⟩
  intro Ω _ P _ d p k hd hp hk u hu_unit V G delta kappa sigma h a hdelta hkappa hsigma hh
  intro A hV hG hLaw hInd hshell U H2 F
  let m := p + p
  let D := d + m
  let ν := Measure.map V P
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hV.aemeasurable
  have hJoint : Measure.map (fun ω => (V ω, G ω)) P = ν.prod (standardLaw d) := by
    rw [← hLaw]
    exact (indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hG.aemeasurable).mp hInd
  let weight : (Fin m → ℝ) → ℝ := fun b =>
    let f := (1 + ∑ j : Fin m, Real.exp ((b j - a j) / h))⁻¹
    f * (1 - f) ^ k
  have hweight : ∀ b, ‖weight b‖ ≤ 1 := by
    intro b
    let s := ∑ j : Fin m, Real.exp ((b j - a j) / h)
    have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    have h1 : 1 ≤ 1 + s := by linarith
    have hf0 : 0 ≤ (1 + s)⁻¹ := inv_nonneg.mpr (by linarith)
    have hf1 : (1 + s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have hg0 : 0 ≤ 1 - (1 + s)⁻¹ := sub_nonneg.mpr hf1
    have hg1 : 1 - (1 + s)⁻¹ ≤ 1 := sub_le_self _ hf0
    change ‖(1 + s)⁻¹ * (1 - (1 + s)⁻¹) ^ k‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hf0 (pow_nonneg hg0 _))]
    exact mul_le_one₀ hf1 (pow_nonneg hg0 _) (pow_le_one₀ hg0 hg1)
  have hD : 1 ≤ D := by dsimp [D]; omega
  obtain ⟨n, μ, z, hn, hμ, hz, hzInd, hzLp, hzMean, hzCov, hzBound⟩ :=
    finite_small_isotropic_summands_d5ec5fe7 D delta hD hdelta
  letI : IsProbabilityMeasure μ := hμ
  have hprob (r : ℕ) : IsProbabilityMeasure (standardLaw r) := by
    unfold standardLaw
    letI : IsProbabilityMeasure (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r) := by
      first | exact Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.standardPi_probability r | (unfold Statlib.StatFoundation.RandomVariable.Gaussian.standardPi; infer_instance)
    apply Measure.isProbabilityMeasure_map
    fun_prop
  letI : IsProbabilityMeasure (standardLaw D) := hprob D
  let Q := (ν.prod (standardLaw D)).prod μ
  let e := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := d) (m := m)).symm
  let Gl : (Support d × Support D) × (Fin n → Bool) → Support D := fun x => x.1.2
  let zl : Fin n → (Support d × Support D) × (Fin n → Bool) → Support D := fun i => z i ∘ Prod.snd
  have hGl : Measurable Gl := measurable_snd.comp measurable_fst
  have hμproj : MeasurePreserving (Prod.snd : (Support d × Support D) × (Fin n → Bool) → _) Q μ :=
    measurePreserving_snd
  have hGproj : MeasurePreserving Gl Q (standardLaw D) :=
    measurePreserving_snd.comp measurePreserving_fst
  have hzlm (i : Fin n) : Measurable (zl i) := (hz i).comp measurable_snd
  have hzlLp (i : Fin n) : MemLp (zl i) 2 Q := (hzLp i).comp_measurePreserving hμproj
  have hμint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
      (f : (Fin n → Bool) → E) (hf : Measurable f) :
      (∫ x, f (Prod.snd x) ∂Q) = ∫ eps, f eps ∂μ := by
    calc
      _ = ∫ eps, f eps ∂Measure.map Prod.snd Q :=
        (integral_map hμproj.measurable.aemeasurable hf.aestronglyMeasurable).symm
      _ = _ := by rw [hμproj.map_eq]
  have hzlMean (i : Fin n) : (∫ x, zl i x ∂Q) = 0 := by
    exact (hμint (z i) (hz i)).trans (hzMean i)
  have hzlCov (q s : Fin D) : (∑ i : Fin n, ∫ x,
      let w := EuclideanSpace.equiv (Fin D) ℝ (zl i x)
      w q * w s ∂Q) = (1 : Matrix (Fin D) (Fin D) ℝ) q s := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hzCov q s)
    exact hμint (fun eps =>
      EuclideanSpace.equiv (Fin D) ℝ (z i eps) q * EuclideanSpace.equiv (Fin D) ℝ (z i eps) s)
      (by fun_prop)
  have hzlInd : iIndepFun zl Q := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hzInd ⊢
    intro S sets hsets
    have hpre : (⋂ i ∈ S, zl i ⁻¹' sets i) = Prod.snd ⁻¹' (⋂ i ∈ S, z i ⁻¹' sets i) := by
      ext x
      simp [zl]
    have hms : MeasurableSet (⋂ i ∈ S, z i ⁻¹' sets i) := by
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => (hz i) (hsets i hi)
    rw [hpre, hμproj.measure_preimage hms.nullMeasurableSet, hzInd S hsets]
    apply Finset.prod_congr rfl
    intro i hi
    exact (hμproj.measure_preimage (((hz i) (hsets i hi)).nullMeasurableSet)).symm
  have heleft (x : Support d × Support m) (i : Fin d) : (e x).ofLp (Fin.castAdd m i) = x.1.ofLp i := by
    exact congrArg (fun y : Support d × Support m => y.1.ofLp i) (e.symm_apply_apply x)
  have heright (x : Support d × Support m) (i : Fin m) : (e x).ofLp (Fin.natAdd d i) = x.2.ofLp i := by
    exact congrArg (fun y : Support d × Support m => y.2.ofLp i) (e.symm_apply_apply x)
  have heinner (x y : Support d × Support m) :
      Inner.inner ℝ (e x) (e y) = Inner.inner ℝ x.1 y.1 + Inner.inner ℝ x.2 y.2 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_add, heleft, heright]
  have henorm (x : Support d × Support m) : ‖e x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using heinner x x
  let basis := EuclideanSpace.basisFun (Fin m) ℝ
  let rows (s c : ℝ) (j : Fin m) := e (c • u j, s • basis j)
  have hrowsInd (s c : ℝ) (hs : s ≠ 0) : LinearIndependent ℝ (rows s c) := by
    apply LinearIndependent.of_comp ((LinearMap.snd ℝ (Support d) (Support m)).comp e.symm.toLinearEquiv.toLinearMap)
    have haux := basis.orthonormal.linearIndependent.units_smul (fun _ => Units.mk0 s hs)
    convert haux using 1
    funext j
    change (e.symm (e (c • u j, s • basis j))).2 = s • basis j
    rw [e.symm_apply_apply]
  have hrowsNorm (s c : ℝ) (hc : c ^ 2 + s ^ 2 = 1) (j : Fin m) : ‖rows s c j‖ = 1 := by
    have heq : ‖rows s c j‖ ^ 2 = 1 := by
      change ‖e (c • u j, s • basis j)‖ ^ 2 = 1
      rw [henorm]
      simpa only [norm_smul, Real.norm_eq_abs, hu_unit j, basis.orthonormal.norm_eq_one, mul_one, sq_abs] using hc
    nlinarith [norm_nonneg (rows s c j)]
  let Vl (c : ℝ) : (Support d × Support D) × (Fin n → Bool) → Support D :=
    fun x => e (c⁻¹ • x.1.1, 0)
  have hVl (c : ℝ) : Measurable (Vl c) := e.continuous.measurable.comp (by fun_prop)
  have hVproj : MeasurePreserving (fun x : (Support d × Support D) × (Fin n → Bool) => x.1.1) Q ν :=
    measurePreserving_fst.comp measurePreserving_fst
  have hVlInd (c : ℝ) : IndepFun (Vl c) Gl Q := by
    apply (indepFun_iff_map_prod_eq_prod_map_map (hVl c).aemeasurable hGl.aemeasurable).mpr
    let f : Support d → Support D := fun x => e (c⁻¹ • x, 0)
    have hf : Measurable f := e.continuous.measurable.comp (by fun_prop)
    have hfst : Measure.map (Prod.fst : (Support d × Support D) × (Fin n → Bool) → _) Q = ν.prod (standardLaw D) :=
      measurePreserving_fst.map_eq
    have hK : Measure.map (Vl c) Q = Measure.map f ν := by
      rw [← hVproj.map_eq, Measure.map_map hf hVproj.measurable]
      rfl
    have hprod : (Measure.map f ν).prod (standardLaw D) =
        Measure.map (Prod.map f id) (ν.prod (standardLaw D)) := by
      simpa using Measure.map_prod_map ν (standardLaw D) hf measurable_id
    rw [hK, hGproj.map_eq, hprod, ← hfst, Measure.map_map (hf.prodMap measurable_id) measurable_fst]
    rfl
  let reg := @PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold.region
  have hreg {r : ℕ} (w : Fin (p + p) → Support r) (b : Fin (p + p) → ℝ) (t : ℝ) :
      MeasurableSet (reg w b t) := by
    have heq : reg w b t = ⋂ j : Fin (p + p), {x : Support r | Inner.inner ℝ (w j) x ≤ b j + t} := by
      ext x
      change (∀ j, Inner.inner ℝ (w j) x ≤ b j + t) ↔ _
      simp
    rw [heq]
    exact MeasurableSet.iInter fun j => (show Measurable fun x : Support r => Inner.inner ℝ (w j) x by fun_prop) measurableSet_Iic
  have hVlInner (s c : ℝ) (hc : c ≠ 0) (x : (Support d × Support D) × (Fin n → Bool)) (j : Fin m) :
      Inner.inner ℝ (rows s c j) (Vl c x) = Inner.inner ℝ (u j) x.1.1 := by
    simp only [rows, Vl, heinner, real_inner_smul_left, real_inner_smul_right, inner_zero_right, add_zero]
    field_simp
  have hVlShell (s c : ℝ) (hc : c ≠ 0) (b : Fin m → ℝ) (t : ℝ) (ht : 0 < t) :
      Q.real (Vl c ⁻¹' (reg (rows s c) b t \ reg (rows s c) b (-t))) ≤ C0 * kappa * (t + delta) := by
    have hpre : Vl c ⁻¹' (reg (rows s c) b t \ reg (rows s c) b (-t)) =
        (fun x : (Support d × Support D) × (Fin n → Bool) => x.1.1) ⁻¹' (A b t \ A b (-t)) := by
      ext x
      change ((∀ j, Inner.inner ℝ (rows s c j) (Vl c x) ≤ b j + t) ∧
          ¬ (∀ j, Inner.inner ℝ (rows s c j) (Vl c x) ≤ b j + (-t))) ↔ _
      simp only [hVlInner s c hc]
      rfl
    have hS : MeasurableSet (A b t \ A b (-t)) := (hreg u b t).diff (hreg u b (-t))
    rw [hpre, Measure.real, hVproj.measure_preimage hS.nullMeasurableSet]
    change (Measure.map V P (A b t \ A b (-t))).toReal ≤ _
    rw [Measure.map_apply hV hS]
    exact hshell b t ht
  let B := CT * ((2 : ℝ) ^ k * h / (k : ℝ)) * kappa *
    (L p + (delta / sigma) * (L p) ^ ((3 : ℝ) / 2))
  let T (x : (Support d × Support D) × (Fin n → Bool)) := ‖Gl x‖ ^ 2 - (D : ℝ)
  let face (s c : ℝ) (x : (Support d × Support D) × (Fin n → Bool)) (j : Fin m) :=
    Inner.inner ℝ (u j) x.1.1 + sigma *
      (c * Inner.inner ℝ (u j) (e.symm (Gl x)).1 + s * Inner.inner ℝ (basis j) (e.symm (Gl x)).2)
  have hbound (s c : ℝ) (hs : s ≠ 0) (hc : c ≠ 0) (hu : c ^ 2 + s ^ 2 = 1) :
      |∫ x, T x * weight (face s c x) ∂Q| ≤ B := by
    have hzFace (i : Fin n) : ∀ᵐ x ∂Q, ∀ j : Fin m,
        |Inner.inner ℝ (rows s c j) (zl i x)| ≤ delta := by
      filter_upwards with x j
      exact (abs_real_inner_le_norm _ _).trans (by
        rw [hrowsNorm s c hu j, one_mul]
        exact hzBound i x.2)
    have hest := htrace Q n D p k hD hp hk (rows s c) (hrowsInd s c hs) (hrowsNorm s c hu)
      zl (Vl c) Gl delta kappa sigma h a hdelta.le hkappa hsigma hh hzlm hzlInd hzlLp
      hzlMean hzlCov hzFace (hVl c) (hVlShell s c hc) hGl hGproj.map_eq (hVlInd c)
    let f (x : Support D) := (1 + ∑ j : Fin m, Real.exp ((Inner.inner ℝ (rows s c j) x - a j) / h))⁻¹
    change |∫ x, T x * f (Vl c x + sigma • Gl x) * (1 - f (Vl c x + sigma • Gl x)) ^ k ∂Q| ≤ B at hest
    have hEq : (∫ x, T x * weight (face s c x) ∂Q) =
        ∫ x, T x * f (Vl c x + sigma • Gl x) * (1 - f (Vl c x + sigma • Gl x)) ^ k ∂Q := by
      apply integral_congr_ae
      filter_upwards with x
      have hface (j : Fin m) : Inner.inner ℝ (rows s c j) (Vl c x + sigma • Gl x) = face s c x j := by
        have hsplit := heinner (c • u j, s • basis j) (e.symm (Gl x))
        rw [e.apply_symm_apply, real_inner_smul_left, real_inner_smul_left] at hsplit
        rw [inner_add_right, hVlInner s c hc, real_inner_smul_right]
        exact congrArg (fun b : ℝ => Inner.inner ℝ (u j) x.1.1 + sigma * b) hsplit
      have heq : face s c x = fun j => Inner.inner ℝ (rows s c j) (Vl c x + sigma • Gl x) :=
        funext fun j => (hface j).symm
      rw [heq]
      simp only [weight, f, mul_assoc]
    rw [hEq]
    exact hest
  let g₀ := gaussianReal 0 1
  have hGauss (r : ℕ) :
      MeasurePreserving (EuclideanSpace.equiv (Fin r) ℝ).symm
        (Measure.pi fun _ : Fin r => g₀) (standardLaw r) := by
    change MeasurePreserving (EuclideanSpace.equiv (Fin r) ℝ).symm
      (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r) (standardLaw r)
    exact ⟨(EuclideanSpace.equiv (Fin r) ℝ).symm.continuous.measurable, rfl⟩
  have hGaussInv (r : ℕ) :
      MeasurePreserving (EuclideanSpace.equiv (Fin r) ℝ)
        (standardLaw r) (Measure.pi fun _ : Fin r => g₀) := by
    refine ⟨(EuclideanSpace.equiv (Fin r) ℝ).continuous.measurable, ?_⟩
    rw [← (hGauss r).map_eq, Measure.map_map (EuclideanSpace.equiv (Fin r) ℝ).continuous.measurable (hGauss r).measurable]
    have hid : ((EuclideanSpace.equiv (Fin r) ℝ) : Support r → (Fin r → ℝ)) ∘
        (EuclideanSpace.equiv (Fin r) ℝ).symm = id := by
      funext x
      exact (EuclideanSpace.equiv (Fin r) ℝ).apply_symm_apply x
    rw [hid]
    simp
  have hgLp : MemLp (id : ℝ → ℝ) 2 g₀ := memLp_id_gaussianReal 2
  have hgSq : (∫ x : ℝ, x ^ 2 ∂g₀) = 1 := by
    have hv := variance_eq_sub hgLp
    rw [variance_id_gaussianReal] at hv
    change (↑(1 : NNReal) : ℝ) = (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) -
      (∫ x : ℝ, x ∂gaussianReal 0 1) ^ 2 at hv
    rw [integral_id_gaussianReal] at hv
    simpa [g₀] using hv.symm
  have hSq (r : ℕ) : Integrable (fun x : Support r => ‖x‖ ^ 2) (standardLaw r) ∧
      (∫ x : Support r, ‖x‖ ^ 2 ∂standardLaw r) = (r : ℝ) := by
    let q (i : Fin r) (x : Support r) := x.ofLp i
    have hq (i : Fin r) : MeasurePreserving (q i) (standardLaw r) g₀ :=
      (measurePreserving_eval (fun _ : Fin r => gaussianReal 0 1) i).comp (hGaussInv r)
    have hi (i : Fin r) : Integrable (fun x => q i x ^ 2) (standardLaw r) :=
      (hgLp.comp_measurePreserving (hq i)).integrable_sq
    have heq : (fun x : Support r => ‖x‖ ^ 2) = fun x => ∑ i : Fin r, q i x ^ 2 := by
      funext x
      simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, q]
    rw [heq]
    refine ⟨integrable_finset_sum _ (fun i _ => hi i), ?_⟩
    rw [integral_finset_sum _ (fun i _ => hi i)]
    have he (i : Fin r) : (∫ x, q i x ^ 2 ∂standardLaw r) = 1 := by
      calc
        _ = ∫ y : ℝ, y ^ 2 ∂Measure.map (q i) (standardLaw r) :=
          (integral_map (hq i).aemeasurable (by apply Measurable.aestronglyMeasurable; fun_prop)).symm
        _ = 1 := by rw [(hq i).map_eq, hgSq]
    simp [he]
  have hHerm (r : ℕ) : Integrable (fun x : Support r => ‖x‖ ^ 2 - (r : ℝ)) (standardLaw r) ∧
      (∫ x : Support r, (‖x‖ ^ 2 - (r : ℝ)) ∂standardLaw r) = 0 := by
    letI : IsProbabilityMeasure (standardLaw r) := hprob r
    refine ⟨(hSq r).1.sub (integrable_const _), ?_⟩
    rw [integral_sub (hSq r).1 (integrable_const _), (hSq r).2]
    simp
  have hTint : Integrable T Q :=
    (hGproj.integrable_comp (hHerm D).1.aestronglyMeasurable).mpr (hHerm D).1
  have hwCont : Continuous weight := by
    unfold weight
    dsimp only
    have hc : Continuous fun b : Fin m → ℝ => 1 + ∑ j : Fin m, Real.exp ((b j - a j) / h) := by fun_prop
    have hnz (b : Fin m → ℝ) : 1 + ∑ j : Fin m, Real.exp ((b j - a j) / h) ≠ 0 := by positivity
    have hf := hc.inv₀ hnz
    exact hf.mul ((continuous_const.sub hf).pow k)
  have hfaceCont (x : (Support d × Support D) × (Fin n → Bool)) :
      Continuous (fun y : ℝ × ℝ => face y.1 y.2 x) := by
    unfold face
    fun_prop
  have hfaceM (s c : ℝ) : Measurable (face s c) := by
    have heM := e.symm.continuous.measurable.comp hGl
    unfold face
    fun_prop
  let s (i : ℕ) : ℝ := ((i : ℝ) + 2)⁻¹
  let c (i : ℕ) : ℝ := Real.sqrt (1 - s i ^ 2)
  have hsLim : Filter.Tendsto s Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun i : ℕ => ((i + 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (by exact Filter.tendsto_atTop_mono (fun i : ℕ => Nat.le_add_right i 2) Filter.tendsto_id)
    simpa only [s, Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using tendsto_inv_atTop_zero.comp ht
  have hcLim : Filter.Tendsto c Filter.atTop (nhds 1) := by
    have ht : Filter.Tendsto (fun i => 1 - s i ^ 2) Filter.atTop (nhds (1 - (0 : ℝ) ^ 2)) :=
      tendsto_const_nhds.sub (hsLim.pow 2)
    simpa [c, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ht
  have hlim : |∫ x, T x * weight (face 0 1 x) ∂Q| ≤ B := by
    have hconv : Filter.Tendsto (fun i => ∫ x, T x * weight (face (s i) (c i) x) ∂Q) Filter.atTop
        (nhds (∫ x, T x * weight (face 0 1 x) ∂Q)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖T x‖) ?_ hTint.norm ?_ ?_
      · intro i
        exact (hTint.aestronglyMeasurable.mul (hwCont.measurable.comp (hfaceM (s i) (c i))).aestronglyMeasurable)
      · intro i
        filter_upwards with x
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hweight _)
      · filter_upwards with x
        exact tendsto_const_nhds.mul (hwCont.continuousAt.tendsto.comp
          ((hfaceCont x).continuousAt.tendsto.comp (hsLim.prodMk_nhds hcLim)))
    apply le_of_tendsto hconv.abs
    filter_upwards with i
    have hden : (1 : ℝ) < (i : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hsp : 0 < s i := by dsimp [s]; positivity
    have hsl : s i < 1 := by
      change ((i : ℝ) + 2)⁻¹ < 1
      exact inv_lt_one_of_one_lt₀ hden
    have hcp : 0 < 1 - s i ^ 2 := by nlinarith [mul_pos hsp (sub_pos.mpr hsl)]
    exact hbound _ _ hsp.ne' (Real.sqrt_pos.2 hcp).ne' (by dsimp [c]; rw [Real.sq_sqrt hcp.le]; ring)
  let sig := finSumFinEquiv (m := d) (n := m)
  let K := MeasurableEquiv.piCongrLeft (fun _ : Fin d ⊕ Fin m => ℝ) sig.symm
  let J := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin m => ℝ)
  have hK := measurePreserving_piCongrLeft (fun _ : Fin d ⊕ Fin m => gaussianReal 0 1) sig.symm
  have hJ := measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin m => gaussianReal 0 1)
  have hsplit : MeasurePreserving e.symm (standardLaw D) ((standardLaw d).prod (standardLaw m)) := by
    have hp' := ((hGauss d).prod (hGauss m)).comp (hJ.comp (hK.comp (hGaussInv D)))
    convert hp' using 1
    funext x
    apply Prod.ext
    · ext i
      change x.ofLp (Fin.castAdd m i) = K ((EuclideanSpace.equiv (Fin D) ℝ) x) (Sum.inl i)
      have heq := MeasurableEquiv.piCongrLeft_apply_apply sig.symm (β := fun _ => ℝ) ((EuclideanSpace.equiv (Fin D) ℝ) x) (sig (Sum.inl i))
      rw [sig.symm_apply_apply] at heq
      exact heq.symm
    · ext i
      change x.ofLp (Fin.natAdd d i) = K ((EuclideanSpace.equiv (Fin D) ℝ) x) (Sum.inr i)
      have heq := MeasurableEquiv.piCongrLeft_apply_apply sig.symm (β := fun _ => ℝ) ((EuclideanSpace.equiv (Fin D) ℝ) x) (sig (Sum.inr i))
      rw [sig.symm_apply_apply] at heq
      exact heq.symm
  letI : IsProbabilityMeasure (standardLaw d) := hprob d
  letI : IsProbabilityMeasure (standardLaw m) := hprob m
  let R := ν.prod (standardLaw d)
  let S := R.prod (standardLaw m)
  let Y (x : (Support d × Support D) × (Fin n → Bool)) :=
    ((x.1.1, (e.symm (Gl x)).1), (e.symm (Gl x)).2)
  have hY : MeasurePreserving Y Q S := by
    have hadd : MeasurePreserving (fun x : Support d × (Support d × Support m) => ((x.1, x.2.1), x.2.2))
        (ν.prod ((standardLaw d).prod (standardLaw m))) S :=
      MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc ν (standardLaw d) (standardLaw m))
    exact hadd.comp (((MeasurePreserving.id ν).prod hsplit).comp measurePreserving_fst)
  let W (x : Support d × Support d) := weight (fun j => Inner.inner ℝ (u j) (x.1 + sigma • x.2))
  let Tm (g : Support m) := ‖g‖ ^ 2 - (m : ℝ)
  have hW : Measurable W := hwCont.measurable.comp (by fun_prop)
  have hTm : Measurable Tm := by unfold Tm; fun_prop
  have hH2 : Measurable H2 := by unfold H2; fun_prop
  let f (x : Support d × Support d) := H2 x.2 * W x
  let g (x : (Support d × Support d) × Support m) := W x.1 * Tm x.2
  have hf : Measurable f := (hH2.comp measurable_snd).mul hW
  have hg : Measurable g := (hW.comp measurable_fst).mul (hTm.comp measurable_snd)
  have hfR : Integrable f R := by
    have hI : Integrable (fun x : Support d × Support d => H2 x.2) R := by
      exact (measurePreserving_snd.integrable_comp (hHerm d).1.aestronglyMeasurable).mpr (hHerm d).1
    simpa only [f, mul_comm] using hI.bdd_mul hW.aestronglyMeasurable (Filter.Eventually.of_forall fun x => hweight _)
  have hgS : Integrable g S := by
    have hI : Integrable (fun x : (Support d × Support d) × Support m => Tm x.2) S := by
      exact (measurePreserving_snd.integrable_comp (hHerm m).1.aestronglyMeasurable).mpr (hHerm m).1
    exact hI.bdd_mul (hW.comp measurable_fst).aestronglyMeasurable (Filter.Eventually.of_forall fun x => hweight _)
  have hgf : (∫ x, g x ∂S) = 0 := by
    change (∫ x, W x.1 * Tm x.2 ∂(R.prod (standardLaw m))) = 0
    rw [integral_prod_mul, (hHerm m).2, mul_zero]
  have hchange : (∫ x, T x * weight (face 0 1 x) ∂Q) = integral R f := by
    calc
      _ = ∫ x, (f (Y x).1 + g (Y x)) ∂Q := by
        apply integral_congr_ae
        filter_upwards with x
        have ht : T x = H2 (Y x).1.2 + Tm (Y x).2 := by
          have hn' := henorm (e.symm (Gl x))
          rw [e.apply_symm_apply] at hn'
          change ‖Gl x‖ ^ 2 - (D : ℝ) = _
          rw [hn']
          dsimp [D, H2, Tm, Y]
          push_cast
          ring
        have hw : weight (face 0 1 x) = W (Y x).1 := by
          apply congrArg weight
          funext j
          simp only [face, Y, one_mul, zero_mul, add_zero, inner_add_right, real_inner_smul_right]
        rw [ht, hw]
        simp only [f, g]
        ring
      _ = ∫ x, (f x.1 + g x) ∂(Measure.map Y Q) :=
        (integral_map hY.aemeasurable (((hf.comp measurable_fst).add hg).aestronglyMeasurable)).symm
      _ = ∫ x, (f x.1 + g x) ∂S := by rw [hY.map_eq]
      _ = (∫ x, f x.1 ∂S) + ∫ x, g x ∂S := by
        rw [integral_add _ hgS]
        exact (measurePreserving_fst.integrable_comp hfR.aestronglyMeasurable).mpr hfR
      _ = integral R f := by
        rw [hgf, add_zero]
        calc
          _ = ∫ x, f x ∂Measure.map Prod.fst S :=
            (integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable).symm
          _ = integral R f := by rw [measurePreserving_fst.map_eq]
  have hOrig : (∫ ω, H2 (G ω) * F (U ω) * (1 - F (U ω)) ^ k ∂P) = integral R f := by
    dsimp only [R]
    rw [← hJoint, integral_map (hV.prodMk hG).aemeasurable hf.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with ω
    change H2 (G ω) * F (U ω) * (1 - F (U ω)) ^ k = f (V ω, G ω)
    change H2 (G ω) * F (U ω) * (1 - F (U ω)) ^ k =
      H2 (G ω) * (F (U ω) * (1 - F (U ω)) ^ k)
    exact mul_assoc _ _ _
  rw [hOrig, ← hchange]
  exact hlim
  /- @proof-region region.target-node.session.e3f47fed0a9aa395 end -/

end

end Statlib.Imported

