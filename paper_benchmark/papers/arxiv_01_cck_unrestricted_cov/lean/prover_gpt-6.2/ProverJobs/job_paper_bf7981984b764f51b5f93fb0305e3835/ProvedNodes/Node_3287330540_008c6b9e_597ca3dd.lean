import Lean
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Vocabulary
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Base
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.ProvedNodes.Node_2467467254_97949866_d849ca9e
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.ProvedNodes.Node_750965683_975f9e1c_8b976585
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
theorem independent_normal_signed_trace_008c6b9e : ∀ (C0 : ℝ) (hC0 : 0 < C0),
    ∃ CT : ℝ, 0 < CT ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (n d p k : ℕ) (hd : 1 ≤ d) (hp : 1 ≤ p) (hk : 1 ≤ k)
        (u : Fin (p + p) → Support d)
        (hu_indep : LinearIndependent ℝ u)
        (hu_unit : ∀ j : Fin (p + p), ‖u j‖ = 1)
        (zeta : Fin n → Ω → Support d) (V G : Ω → Support d)
        (delta kappa sigma h : ℝ) (a : Fin (p + p) → ℝ)
        (hdelta : 0 ≤ delta) (hkappa : 1 ≤ kappa) (hsigma : 0 < sigma) (hh : 0 < h),
        let A : (Fin (p + p) → ℝ) → ℝ → Set (Support d) :=
          PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold.region u
        (∀ i : Fin n, Measurable (zeta i)) → iIndepFun zeta P →
        (∀ i : Fin n, MemLp (zeta i) 2 P) →
        (∀ i : Fin n, (∫ omega, zeta i omega ∂P) = 0) →
        (∀ q s : Fin d,
          (∑ i : Fin n, ∫ omega,
            let z := EuclideanSpace.equiv (Fin d) ℝ (zeta i omega)
            z q * z s ∂P) = (1 : Matrix (Fin d) (Fin d) ℝ) q s) →
        (∀ i : Fin n, ∀ᵐ omega ∂P,
          ∀ j : Fin (p + p), |Inner.inner ℝ (u j) (zeta i omega)| ≤ delta) →
        Measurable V →
        (∀ (c : Fin (p + p) → ℝ) (t : ℝ), 0 < t →
          P.real (V ⁻¹' (A c t \ A c (-t))) ≤ C0 * kappa * (t + delta)) →
        Measurable G → Measure.map G P = standardLaw d → IndepFun V G P →
        let U : Ω → Support d := fun omega => V omega + sigma • G omega
        let H2 : Support d → ℝ := fun g => ‖g‖ ^ 2 - (d : ℝ)
        let F : Support d → ℝ := fun x =>
          (1 + ∑ j : Fin (p + p), Real.exp ((Inner.inner ℝ (u j) x - a j) / h))⁻¹
        |∫ omega, H2 (G omega) * F (U omega) * (1 - F (U omega)) ^ k ∂P| ≤
          CT * ((2 : ℝ) ^ k * h / (k : ℝ)) * kappa *
            (L p + (delta / sigma) * (L p) ^ ((3 : ℝ) / 2)) := by
  /- @proof-region region.target-node.session.39cf9ec1e13f5f75 begin -/
  intro C0 hC0
  obtain ⟨CT, hCT, htrace⟩ :=
    PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.paper_379036c7d15f4650a20af3ccc6ac4232 C0 hC0
  refine ⟨CT, hCT, ?_⟩
  intro Ω _ P _ n d p k hd hp hk u hu_indep hu_unit zeta V G delta kappa sigma h a
    hdelta hkappa hsigma hh A hz_meas hz_indep hz_lp hz_mean hz_cov hz_env
    hV hShell hG hLaw hInd U H2 F
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := by omega
    subst n
    have q : Fin d := ⟨0, by omega⟩
    have hq := hz_cov q q
    simpa using hq
  have hb := htrace P n p d u zeta V G delta kappa sigma hn (by omega) hdelta
    hu_unit hu_indep hz_meas hz_indep hz_lp hz_mean hz_cov hz_env hV hkappa hShell
    hG hLaw hInd hsigma
  let J := PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold.traceIntegral P G u
  let D := PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold.traceDerivative P G u
  have hD (b : Fin (p + p) → ℝ) :
      D b = ∑ j, deriv (fun t => J (Function.update b j t)) (b j) := rfl
  have hJ (b : Fin (p + p) → ℝ) : J b = ∫ ω, H2 (G ω) *
      (if ∀ j, Inner.inner ℝ (u j) (G ω) ≤ b j then 1 else 0) ∂P := by
    classical
    unfold J PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold.traceIntegral
    apply integral_congr_ae
    filter_upwards [] with ω
    simp [H2, Set.indicator_apply, PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold.region]
  have hJ' : J = fun b => ∫ ω,
      ({x : Ω | ∀ j, Inner.inner ℝ (u j) (G x) ≤ b j} : Set Ω).indicator
        (fun x => H2 (G x)) ω ∂P := by
    funext b
    rw [hJ]
    apply integral_congr_ae
    filter_upwards [] with ω
    classical
    simp [Set.indicator_apply]
  obtain ⟨B, hB, hreg⟩ := gaussian_trace_common_shift_regularity_97949866 d (p+p)
    (by omega) (by omega) u hu_indep
  have hreg' := hreg P G hG hLaw
  change Integrable (fun ω => H2 (G ω)) P ∧ _ at hreg'
  rw [← hJ'] at hreg'
  simp only [← hD] at hreg'
  obtain ⟨hH, _, hJcont, hDcont, hDb, hshift⟩ := hreg'
  classical
  let I := Fin (p + p)
  let f : Support d → ℝ → ℝ := fun x s =>
    (1 + ∑ j : I, Real.exp ((Inner.inner ℝ (u j) x - a j - s) / h))⁻¹
  have hf0 (x : Support d) : f x 0 = F x := by simp [f, F, I]
  have hfm (s : ℝ) : Measurable (fun x => f x s) := by
    unfold f
    fun_prop
  have hHm : Measurable H2 := by
    unfold H2
    fun_prop
  have hUm : Measurable U := by
    unfold U
    fun_prop
  have hmom (q : I → ℝ) :
      (∫ ω, |D (fun j => (q j - Inner.inner ℝ (u j) (V ω)) / sigma)| ∂P) ≤
        CT * kappa * (sigma * L p + delta * (L p) ^ ((3 : ℝ) / 2)) := hb q
  let M := CT * kappa * (L p + (delta / sigma) * (L p) ^ ((3 : ℝ) / 2))
  have hM : M * sigma = CT * kappa * (sigma * L p + delta * (L p) ^ ((3 : ℝ) / 2)) := by
    dsimp [M]
    field_simp
    <;> ring
  let Mu := Measure.map V P
  let Nu := Measure.map G P
  haveI : IsProbabilityMeasure Mu := Measure.isProbabilityMeasure_map hV.aemeasurable
  haveI : IsProbabilityMeasure Nu := Measure.isProbabilityMeasure_map hG.aemeasurable
  have hjoint : Measure.map (fun ω => (V ω, G ω)) P = Mu.prod Nu :=
    (indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hG.aemeasurable).mp hInd
  have hHNu : Integrable H2 Nu := by
    exact (integrable_map_measure hHm.aestronglyMeasurable hG.aemeasurable).2 hH
  have hdot (j : I) (x : Support d) :
      (∑ q : Fin d, EuclideanSpace.equiv (Fin d) ℝ (u j) q *
        EuclideanSpace.equiv (Fin d) ℝ x q) = Inner.inner ℝ (u j) x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  let S : Set ((I → ℝ) × Support d) := {y | ∀ j : I, Inner.inner ℝ (u j) y.2 ≤ y.1 j}
  have hSm : MeasurableSet S := by
    have he : S = ⋂ j : I, {y : (I → ℝ) × Support d | Inner.inner ℝ (u j) y.2 ≤ y.1 j} := by
      ext y
      simp [S]
    rw [he]
    exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) (by fun_prop)
  have hhard (q : I → ℝ) (s : ℝ) :
      (∫ ω, H2 (G ω) * (if ∀ j : I, Inner.inner ℝ (u j) (U ω) ≤ q j + s then 1 else 0) ∂P) =
      ∫ ω, J (fun j => (q j + s - Inner.inner ℝ (u j) (V ω)) / sigma) ∂P := by
    let b : Support d → I → ℝ := fun v j => (q j + s - Inner.inner ℝ (u j) v) / sigma
    have hbm : Measurable b := measurable_pi_lambda _ (fun j => by dsimp [b]; fun_prop)
    let T : Support d × Support d → ℝ := fun y =>
      ((fun w : Support d × Support d => (b w.1, w.2)) ⁻¹' S).indicator (fun w => H2 w.2) y
    have hTm : Measurable T := (hHm.comp measurable_snd).indicator
      (hSm.preimage (hbm.comp measurable_fst |>.prodMk measurable_snd))
    have hTi : Integrable T (Mu.prod Nu) := by
      apply (hHNu.comp_snd Mu).norm.mono' hTm.aestronglyMeasurable
      filter_upwards [] with y
      dsimp [T]
      rw [Set.indicator_apply]
      split <;> simp
    have hleft (ω : Ω) :
        H2 (G ω) * (if ∀ j : I, Inner.inner ℝ (u j) (U ω) ≤ q j + s then 1 else 0) = T (V ω, G ω) := by
      have he : (∀ j : I, Inner.inner ℝ (u j) (U ω) ≤ q j + s) ↔
          ∀ j : I, Inner.inner ℝ (u j) (G ω) ≤ b (V ω) j := by
        simp only [U, b, inner_add_right, inner_smul_right, RCLike.ofReal_real_eq_id, id_eq]
        constructor <;> intro hj j
        · apply (le_div_iff₀ hsigma).2
          linarith [hj j]
        · have h' := (le_div_iff₀ hsigma).1 (hj j)
          linarith
      simp [T, Set.indicator_apply, S, he]
    have hright (v : Support d) : (∫ g, T (v, g) ∂Nu) = J (b v) := by
      rw [integral_map hG.aemeasurable (show AEStronglyMeasurable (fun g => T (v,g)) Nu from
        (hTm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable), hJ]
      apply integral_congr_ae
      filter_upwards [] with ω
      simp only [T, Set.indicator_apply, Set.mem_preimage, S, Set.mem_setOf_eq]
      by_cases hq : ∀ j : Fin (p + p), Inner.inner ℝ (u j) (G ω) ≤ b v j
      · rw [if_pos hq, if_pos hq, mul_one]
      · rw [if_neg hq, if_neg hq, mul_zero]
    calc
      _ = ∫ ω, T (V ω, G ω) ∂P := by simp only [hleft]
      _ = ∫ y, T y ∂Mu.prod Nu := by
        rw [← hjoint, integral_map (hV.prodMk hG).aemeasurable hTm.aestronglyMeasurable]
      _ = ∫ v, (∫ g, T (v, g) ∂Nu) ∂Mu := integral_prod T hTi
      _ = ∫ v, J (b v) ∂Mu := by simp only [hright]
      _ = _ := integral_map hV.aemeasurable (hJcont.measurable.comp hbm).aestronglyMeasurable
  let Z := (I → ℝ) × ℝ
  let c : Z → I → ℝ := fun z j =>
    if 0 < z.2 ∧ (∀ i : I, 0 < z.1 i) then a j + h * Real.log (z.1 j / z.2) else 0
  have hcm : Measurable c := by
    have hpos : MeasurableSet {z : Z | 0 < z.2 ∧ ∀ i : I, 0 < z.1 i} := by
      have he : {z : Z | 0 < z.2 ∧ ∀ i : I, 0 < z.1 i} =
          {z : Z | 0 < z.2} ∩ ⋂ i : I, {z : Z | 0 < z.1 i} := by ext z; simp
      rw [he]
      exact (measurableSet_lt measurable_const measurable_snd).inter
        (MeasurableSet.iInter fun j => measurableSet_lt measurable_const
          (show Measurable (fun z : (I → ℝ) × ℝ => z.1 j) by fun_prop))
    apply measurable_pi_lambda
    intro j
    exact Measurable.ite hpos
      (show Measurable (fun z : (I → ℝ) × ℝ => a j + h * Real.log (z.1 j / z.2)) by fun_prop)
      measurable_const
  let Q (ell : ℕ) : Measure Z :=
    (Measure.pi (fun _ : I => expMeasure 1)).prod (gammaMeasure (ell : ℝ) 1)
  have hQprob (ell : ℕ) (hell : 0 < ell) : IsProbabilityMeasure (Q ell) := by
    letI (i : I) : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
    letI : IsProbabilityMeasure (gammaMeasure (ell : ℝ) 1) :=
      isProbabilityMeasure_gammaMeasure (by exact_mod_cast hell) (by norm_num)
    dsimp [Q]
    infer_instance
  let E (ell : ℕ) (s : ℝ) := ∫ ω, H2 (G ω) * f (U ω) s ^ ell ∂P
  let b (s : ℝ) (y : Z × Ω) : I → ℝ :=
    fun j => (c y.1 j + s - Inner.inner ℝ (u j) (V y.2)) / sigma
  have hbm (s : ℝ) : Measurable (b s) := by
    apply measurable_pi_lambda
    intro j
    dsimp [b]
    fun_prop
  have hJbound (r : I → ℝ) : ‖J r‖ ≤ ∫ ω, ‖H2 (G ω)‖ ∂P := by
    rw [hJ]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono ?_ hH.norm ?_
    · apply hH.norm.mono'
      · exact ((hHm.comp hG).mul (measurable_const.ite
          (hSm.preimage (measurable_const.prodMk hG)) measurable_const)).norm.aestronglyMeasurable
      · filter_upwards [] with ω
        split <;> simp
    · intro ω
      dsimp only
      split <;> simp
  have hJi (ell : ℕ) (hell : 0 < ell) (s : ℝ) :
      Integrable (fun y => J (b s y)) ((Q ell).prod P) := by
    letI := hQprob ell hell
    exact (integrable_const (∫ ω, ‖H2 (G ω)‖ ∂P)).mono'
      (hJcont.measurable.comp (hbm s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hJbound (b s y))
  have hmix (ell : ℕ) (hell : 0 < ell) (s : ℝ) :
      E ell s = ∫ y, J (b s y) ∂(Q ell).prod P := by
    letI := hQprob ell hell
    let T : Set (Z × Ω) := (fun y : Z × Ω =>
      ((fun j : I => c y.1 j + s), U y.2)) ⁻¹' S
    have hTm : MeasurableSet T := by
      apply hSm.preimage
      apply Measurable.prodMk _ (hUm.comp measurable_snd)
      apply measurable_pi_lambda
      intro j
      fun_prop
    let K : Z × Ω → ℝ := T.indicator (fun y => H2 (G y.2))
    have hKm : Measurable K := ((hHm.comp hG).comp measurable_snd).indicator hTm
    have hKi : Integrable K ((Q ell).prod P) := by
      apply (hH.comp_snd (Q ell)).norm.mono' hKm.aestronglyMeasurable
      filter_upwards [] with y
      dsimp [K]
      rw [Set.indicator_apply]
      split <;> simp
    have hsec (ω : Ω) : (∫ z, K (z,ω) ∂Q ell) = H2 (G ω) * f (U ω) s ^ ell := by
      let Tω : Set Z := (fun z : Z => (z,ω)) ⁻¹' T
      have hTω : MeasurableSet Tω := hTm.preimage (measurable_id.prodMk measurable_const)
      have heq : f (U ω) s ^ ell = (Q ell).real Tω := by
        have hmix' := logistic_threshold_mixture_975f9e1c d (p+p) ell hd (by omega)
          (by omega) (fun j => EuclideanSpace.equiv (Fin d) ℝ (u j)) a h hh
          (fun _ _ => 0) (U ω) s
        simpa only [hdot, f, Q, Tω, T, S, Set.preimage_setOf_eq, c] using hmix'
      rw [heq]
      change (∫ z, Tω.indicator (fun _ => H2 (G ω)) z ∂Q ell) = _
      rw [integral_indicator hTω, integral_const]
      simp [Measure.real, hTω, mul_comm]
    have hsec' (z : Z) : (∫ ω, K (z,ω) ∂P) = ∫ ω, J (b s (z,ω)) ∂P := by
      rw [← hhard (c z) s]
      apply integral_congr_ae
      filter_upwards [] with ω
      simp [K, T, S, Set.indicator_apply]
    calc
      E ell s = ∫ ω, (∫ z, K (z,ω) ∂Q ell) ∂P := by simp only [E, hsec]
      _ = ∫ y, K y ∂(Q ell).prod P := (integral_prod_symm K hKi).symm
      _ = ∫ z, (∫ ω, K (z,ω) ∂P) ∂Q ell := integral_prod K hKi
      _ = ∫ z, (∫ ω, J (b s (z,ω)) ∂P) ∂Q ell := by simp only [hsec']
      _ = _ := (integral_prod _ (hJi ell hell s)).symm
  have hEd (ell : ℕ) (hell : 0 < ell) (s : ℝ) :
      ∃ e : ℝ, HasDerivAt (E ell) e s ∧ |e| ≤ M := by
    letI := hQprob ell hell
    let R := (Q ell).prod P
    let D' (t : ℝ) (y : Z × Ω) := sigma⁻¹ * D (b t y)
    have hDm (t : ℝ) : Measurable (D' t) :=
      measurable_const.mul (hDcont.measurable.comp (hbm t))
    have hD'b (t : ℝ) (y : Z × Ω) : ‖D' t y‖ ≤ sigma⁻¹ * B := by
      rw [show D' t y = sigma⁻¹ * D (b t y) from rfl, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hsigma.le), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hDb _) (inv_nonneg.mpr hsigma.le)
    have htranslate (y : Z × Ω) (t : ℝ) :
        (fun j : I => b 0 y j + t * sigma⁻¹) = b t y := by
      funext j
      dsimp [b]
      simp only [div_eq_mul_inv]
      ring
    have hpoint (y : Z × Ω) (t : ℝ) :
        HasDerivAt (fun s => J (b s y)) (D' t y) t := by
      have he : (fun s => J (fun j : I => b 0 y j + s * sigma⁻¹)) = (fun s => J (b s y)) := by
        funext r
        rw [htranslate]
      have ht := hshift (b 0 y) sigma⁻¹ t
      change HasDerivAt (fun r => J (fun j : I => b 0 y j + r * sigma⁻¹))
        (sigma⁻¹ * D (fun j : I => b 0 y j + t * sigma⁻¹)) t at ht
      rw [he, htranslate y t] at ht
      exact ht
    obtain ⟨hDi, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := R) (s := Set.univ) (x₀ := s) (F := fun t y => J (b t y)) (F' := D')
      (bound := fun _ => sigma⁻¹ * B) (by simp)
      (Filter.Eventually.of_forall fun t => (hJcont.measurable.comp (hbm t)).aestronglyMeasurable)
      (hJi ell hell s) (hDm s).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y t _ => hD'b t y) (integrable_const _)
      (Filter.Eventually.of_forall fun y t _ => hpoint y t)
    refine ⟨∫ y, D' s y ∂ R, ?_, ?_⟩
    · have he : E ell = fun t => ∫ y, J (b t y) ∂ R := funext (hmix ell hell)
      rwa [he]
    · calc
        _ ≤ ∫ y, ‖D' s y‖ ∂ R := norm_integral_le_integral_norm _
        _ = ∫ z, (∫ ω, ‖D' s (z,ω)‖ ∂P) ∂Q ell := integral_prod _ hDi.norm
        _ ≤ ∫ _ : Z, M ∂Q ell := by
          have hm (z : Z) : (∫ ω, ‖D' s (z,ω)‖ ∂P) ≤ M := by
            have he (ω : Ω) : ‖D' s (z,ω)‖ = sigma⁻¹ * |D (b s (z,ω))| := by
              simp [D', Real.norm_eq_abs, abs_mul, abs_of_pos hsigma]
            simp only [he, integral_const_mul]
            rw [← div_eq_inv_mul]
            apply (div_le_iff₀ hsigma).2
            rw [hM]
            exact hmom (fun j => c z j + s)
          refine integral_mono ?_ (integrable_const _) hm
          exact hDi.norm.integral_prod_left
        _ = M := by simp
  have hfpos (x : Support d) (s : ℝ) : 0 < f x s := by
    unfold f
    positivity
  have hfle (x : Support d) (s : ℝ) : f x s ≤ 1 := by
    unfold f
    have hn : 0 ≤ ∑ j : I, Real.exp ((Inner.inner ℝ (u j) x - a j - s) / h) := by positivity
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hfd (x : Support d) (s : ℝ) :
      HasDerivAt (f x) (f x s * (1 - f x s) / h) s := by
    let v (t : ℝ) (j : I) := Real.exp ((Inner.inner ℝ (u j) x - a j - t) / h)
    have hv (j : I) : HasDerivAt (fun t => v t j) (v s j * (-1 / h)) s := by
      exact (Real.hasDerivAt_exp _).comp s
        (((hasDerivAt_id s).const_sub (Inner.inner ℝ (u j) x - a j)).div_const h)
    have hs := (HasDerivAt.fun_sum (u := (Finset.univ : Finset I)) (fun j _ => hv j)).const_add 1
    have hn : 0 < 1 + ∑ j : I, v s j := by dsimp [v]; positivity
    have hv' := hs.fun_inv hn.ne'
    change HasDerivAt (f x) _ s at hv'
    convert hv' using 1
    change (1 + ∑ j : I, v s j)⁻¹ * (1 - (1 + ∑ j : I, v s j)⁻¹) / h = _
    rw [← Finset.sum_mul]
    field_simp
    <;> ring
  let Y (s : ℝ) := ∫ ω, H2 (G ω) * (1 - f (U ω) s) ^ k ∂P
  let W (s : ℝ) (ω : Ω) := H2 (G ω) * f (U ω) s * (1 - f (U ω) s) ^ k
  let r : ℝ := (k : ℝ) / h
  have hr : 0 < r := div_pos (by exact_mod_cast (show 0 < k by omega)) hh
  have htheta (x : Support d) (s : ℝ) : 0 ≤ 1 - f x s ∧ 1 - f x s ≤ 1 := by
    constructor <;> linarith [hfle x s, hfpos x s]
  have hpow (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) (ell : ℕ) : 0 ≤ z ^ ell ∧ z ^ ell ≤ 1 :=
    ⟨pow_nonneg hz _, by simpa using pow_le_pow_left₀ hz hz' ell⟩
  have hYpoint (ω : Ω) (s : ℝ) :
      HasDerivAt (fun t => H2 (G ω) * (1 - f (U ω) t) ^ k) (-r * W s ω) s := by
    have hd' := (((hfd (U ω) s).const_sub 1).fun_pow k).const_mul (H2 (G ω))
    have he : (1 - f (U ω) s) ^ (k - 1) * (1 - f (U ω) s) = (1 - f (U ω) s) ^ k := by
      rw [← pow_succ]
      congr 1
      omega
    convert hd' using 1
    dsimp [r, W]
    rw [← he]
    ring
  have hYm (s : ℝ) : Measurable (fun ω => H2 (G ω) * (1 - f (U ω) s) ^ k) :=
    (hHm.comp hG).mul ((measurable_const.sub ((hfm s).comp hUm)).pow_const k)
  have hYi (s : ℝ) : Integrable (fun ω => H2 (G ω) * (1 - f (U ω) s) ^ k) P := by
    apply hH.norm.mono' (hYm s).aestronglyMeasurable
    filter_upwards [] with ω
    obtain ⟨h1, h2⟩ := htheta (U ω) s
    obtain ⟨h3, h4⟩ := hpow _ h1 h2 k
    rw [norm_mul, Real.norm_eq_abs ((1 - f (U ω) s) ^ k), abs_of_nonneg h3]
    exact mul_le_of_le_one_right (norm_nonneg _) h4
  have hYd (s : ℝ) : HasDerivAt Y (-r * ∫ ω, W s ω ∂P) s := by
    have hWm (t : ℝ) : Measurable (W t) := by
      unfold W
      exact ((hHm.comp hG).mul ((hfm t).comp hUm)).mul
        ((measurable_const.sub ((hfm t).comp hUm)).pow_const k)
    have hbnd (t : ℝ) (ω : Ω) : ‖-r * W t ω‖ ≤ r * ‖H2 (G ω)‖ := by
      obtain ⟨h1, h2⟩ := htheta (U ω) t
      obtain ⟨h3, h4⟩ := hpow _ h1 h2 k
      simp only [W, norm_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hr.le,
        abs_of_nonneg (hfpos (U ω) t).le, abs_of_nonneg h3]
      apply mul_le_mul_of_nonneg_left _ hr.le
      calc
        _ ≤ |H2 (G ω)| * f (U ω) t :=
          mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (hfpos (U ω) t).le) h4
        _ ≤ |H2 (G ω)| := mul_le_of_le_one_right (abs_nonneg _) (hfle (U ω) t)
    have hd' := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := P) (s := Set.univ) (x₀ := s) (F := fun t ω => H2 (G ω) * (1 - f (U ω) t) ^ k)
      (F' := fun t ω => -r * W t ω) (bound := fun ω => r * ‖H2 (G ω)‖) (by simp)
      (Filter.Eventually.of_forall fun t => (hYm t).aestronglyMeasurable) (hYi s)
      ((measurable_const.mul (hWm s)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω t _ => hbnd t ω)
      (hH.norm.const_mul r) (Filter.Eventually.of_forall fun ω t _ => hYpoint ω t)).2
    simpa only [integral_const_mul] using hd'
  have hMnonneg : 0 ≤ M := by
    obtain ⟨e, _, he⟩ := hEd 1 (by omega) 0
    exact (abs_nonneg e).trans he
  have hEall (ell : ℕ) : HasDerivAt (E ell) (deriv (E ell) 0) 0 ∧
      |deriv (E ell) 0| ≤ M := by
    by_cases hl : 0 < ell
    · obtain ⟨e, he, heb⟩ := hEd ell hl 0
      rw [he.deriv]
      exact ⟨he, heb⟩
    · have he : E ell = fun _ => ∫ ω, H2 (G ω) ∂P := by
        have hzero : ell = 0 := by omega
        funext s
        simp [E, hzero]
      have hd : HasDerivAt (E ell) 0 0 := by rw [he]; exact hasDerivAt_const _ _
      rw [hd.deriv]
      exact ⟨hd, by simpa using hMnonneg⟩
  let K := Finset.range (k + 1)
  let w (ell : ℕ) : ℝ := (-1 : ℝ) ^ ell * (k.choose ell : ℝ)
  have hEi (ell : ℕ) (s : ℝ) : Integrable (fun ω => H2 (G ω) * f (U ω) s ^ ell) P := by
    apply hH.norm.mono' ((hHm.comp hG).mul (((hfm s).comp hUm).pow_const ell)).aestronglyMeasurable
    filter_upwards [] with ω
    obtain ⟨hp0, hp1⟩ := hpow _ (hfpos (U ω) s).le (hfle (U ω) s) ell
    change ‖H2 (G ω) * f (U ω) s ^ ell‖ ≤ ‖H2 (G ω)‖
    rw [norm_mul, Real.norm_eq_abs (f (U ω) s ^ ell), abs_of_nonneg hp0]
    exact mul_le_of_le_one_right (norm_nonneg _) hp1
  have hsum (s : ℝ) : Y s = ∑ ell ∈ K, w ell * E ell s := by
    have he (ω : Ω) : H2 (G ω) * (1 - f (U ω) s) ^ k =
        ∑ ell ∈ K, w ell * (H2 (G ω) * f (U ω) s ^ ell) := by
      have hsub : 1 - f (U ω) s = (-1 : ℝ) * f (U ω) s + 1 := by ring
      rw [hsub, add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ell _
      simp only [mul_pow, one_pow, mul_one, w]
      ac_rfl
    simp only [Y, he]
    rw [integral_finset_sum K (fun ell _ => (hEi ell s).const_mul (w ell))]
    simp only [E, integral_const_mul]
  have hYsum : HasDerivAt Y (∑ ell ∈ K, w ell * deriv (E ell) 0) 0 := by
    have he : Y = fun s => ∑ ell ∈ K, w ell * E ell s := funext hsum
    rw [he]
    exact HasDerivAt.fun_sum (fun ell _ => ((hEall ell).1).const_mul (w ell))
  have hchoose : ∑ ell ∈ K, (k.choose ell : ℝ) = (2 : ℝ) ^ k := by
    have he : (1 : ℝ) + 1 = 2 := by norm_num
    simpa only [K, he, one_pow, one_mul] using (add_pow (1 : ℝ) 1 k).symm
  have hbound : |-r * ∫ ω, W 0 ω ∂P| ≤ (2 : ℝ) ^ k * M := by
    rw [← (hYd 0).deriv, hYsum.deriv]
    calc
      _ ≤ ∑ ell ∈ K, |w ell * deriv (E ell) 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ell ∈ K, (k.choose ell : ℝ) * M := by
        apply Finset.sum_le_sum
        intro ell _
        simp only [w, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (hEall ell).2 (by positivity)
      _ = _ := by rw [← Finset.sum_mul, hchoose]
  have hW0 : (∫ ω, W 0 ω ∂P) = ∫ ω, H2 (G ω) * F (U ω) * (1 - F (U ω)) ^ k ∂P := by
    simp only [W, hf0]
  rw [abs_mul, abs_neg, abs_of_pos hr, hW0, mul_comm r] at hbound
  refine ((le_div_iff₀ hr).2 hbound).trans_eq ?_
  dsimp [M, r]
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  field_simp
  <;> ring
  /- @proof-region region.target-node.session.39cf9ec1e13f5f75 end -/

end

end Statlib.Imported

