import Lean
import ProverJobs.job_paper_811002266c1544618e543d58bfb35d57.ExternalNodes.Node_2623191d2a8548cc99a5
import ProverJobs.job_paper_811002266c1544618e543d58bfb35d57.ExternalNodes.Node_5c60567cdbc949caad2b
import ProverJobs.job_paper_811002266c1544618e543d58bfb35d57.ExternalNodes.Node_85c842e5b21d4fc8919d
import ProverJobs.job_paper_811002266c1544618e543d58bfb35d57.ExternalNodes.Node_effb0c6f64f14a04b1a0
import ProverJobs.job_paper_811002266c1544618e543d58bfb35d57.Vocabulary
import ProverJobs.job_paper_811002266c1544618e543d58bfb35d57.ProvedNodes
import ProverJobs.job_paper_811002266c1544618e543d58bfb35d57.Base

namespace PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PrivacyDominated then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PrivacyDominated))
open _root_.PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported.PrivacyDominated

theorem paper_811002266c1544618e543d58bfb35d57
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {p m : ℕ}
    (Theta : Set (Vec p)) (hopen : IsOpen Theta) (theta0 : Vec p) (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure X) (mu : Measure X) (density : Vec p → X → ℝ)
    (hdensity : ∀ theta : Vec p, theta ∈ Theta →
      Measurable (density theta) ∧ (∀ᵐ x : X ∂mu, 0 ≤ density theta x) ∧
        (P theta : Measure X) = mu.withDensity (fun x : X => ENNReal.ofReal (density theta x)))
    (score : X → Vec p) (hscore : Measurable score)
    (hL1 : L1Regularity mu (P theta0 : Measure X) density Theta theta0 score)
    (hident : ∀ h : Vec p, (∀ᵐ x : X ∂(P theta0 : Measure X), scoreEval score h x = 0) → h = 0)
    (psi : Vec p → Vec m) (J : Vec p →L[ℝ] Vec m)
    (hJ : HasFDerivWithinAt psi J Theta theta0)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (epsilon delta : ℕ → ℝ)
    (hprivacy : ∀ n : ℕ, 0 < n → 0 ≤ epsilon n ∧ delta n ∈ Set.Ico (0 : ℝ) 1)
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (hgamma : Tendsto (fun n : ℕ => gamma (epsilon n) (delta n)) atTop (𝓝 0))
    (htau : Tendsto (tau epsilon delta) atTop atTop)
    (hkappaLimit : Tendsto (kappaSeq epsilon delta) atTop (𝓝 kappa))
    (hlambdaLimit : Tendsto (lambdaSeq epsilon delta) atTop (𝓝 0))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hRscale : Tendsto (fun n : ℕ => R n / tau epsilon delta n) atTop (𝓝 0))
    (hwindow : ∀ n : ℕ, 0 < n →
      neighborhood theta0 (qZero (P theta0 : Measure X) score) (tau epsilon delta n)⁻¹ (R n) ⊆ Theta) :
    ambientBenchmark (P theta0 : Measure X) score J W kappa ≤
      Filter.liminf (fun n : ℕ => ENNReal.ofReal (tau epsilon delta n ^ 2) *
        minimaxRisk P psi W n (epsilon n) (delta n)
          (neighborhood theta0 (qZero (P theta0 : Measure X) score)
            (tau epsilon delta n)⁻¹ (R n))) atTop
:= by
  /- @proof-region region.root.86d56cbd80a1 begin -/
  classical
  let P0 : Measure X := P theta0
  let T := tau epsilon delta
  let window (n : ℕ) := neighborhood theta0 (qZero P0 score) (T n)⁻¹ (R n)
  let c (n : ℕ) := ENNReal.ofReal (T n ^ 2)
  let F (n : ℕ) := c n * minimaxRisk P psi W n (epsilon n) (delta n) (window n)
  change ambientBenchmark P0 score J W kappa ≤ liminf F atTop
  by_contra! hn
  obtain ⟨L, hL, hLB⟩ := exists_between hn
  have hLfin : L < ⊤ := hLB.trans_le le_top
  have hfreq : ∃ᶠ n in atTop, F n < L := by
    by_contra hf
    apply (not_le_of_gt hL)
    unfold Filter.Frequently at hf
    have he : ∀ᶠ n in atTop, L ≤ F n := by simpa only [not_not, not_lt] using hf
    exact le_liminf_of_le (by isBoundedDefault) he
  have hT : ∀ᶠ n in atTop, 0 < T n := htau.eventually_gt_atTop 0
  choose S hS hSuniq using
    centered_score_class_cc7fb8f8 Theta hopen theta0 hzero P mu density hdensity score hscore hL1
  obtain ⟨D, hDc, hDd, hDz, hDb⟩ := bounded_centered_dense_set_4cd7842d (P theta0)
  have hconst (n : ℕ) : IsMarkovKernel (Kernel.const (Fin n → X) (Measure.dirac (0 : Vec m))) :=
    inferInstance
  have hconstantPriv (n : ℕ) (hn : 0 < n) :
      Private (epsilon n) (delta n) (Kernel.const (Fin n → X) (Measure.dirac (0 : Vec m))) := by
    refine ⟨hconst n, ?_⟩
    intro x y A _ _
    simp only [Kernel.const_apply]
    have he : 1 ≤ ENNReal.ofReal (Real.exp (epsilon n)) := by
      have : Real.exp 0 ≤ Real.exp (epsilon n) := Real.exp_le_exp.mpr (hprivacy n hn).1
      simpa using ENNReal.ofReal_le_ofReal this
    calc
      Measure.dirac (0 : Vec m) A = 1 * Measure.dirac (0 : Vec m) A := (one_mul _).symm
      _ ≤ _ := le_trans (mul_le_mul_right' he _) le_self_add
  have hchoose (n : ℕ) (hn : 0 < n) (ht : 0 < T n) (hf : F n < L) :
      ∃ M : {M : Kernel (Fin n → X) (Vec m) // Private (epsilon n) (delta n) M},
        c n * (⨆ theta : {theta // theta ∈ window n}, risk P psi W M.val theta.val) < L := by
    letI : Nonempty {M : Kernel (Fin n → X) (Vec m) // Private (epsilon n) (delta n) M} :=
      ⟨⟨_, hconstantPriv n hn⟩⟩
    change c n * (⨅ M : {M : Kernel (Fin n → X) (Vec m) // Private (epsilon n) (delta n) M},
      ⨆ theta : {theta // theta ∈ window n}, risk P psi W M.val theta.val) < L at hf
    rw [ENNReal.mul_iInf (fun h _ => (ENNReal.ofReal_ne_top (r := T n ^ 2) h).elim)] at hf
    exact iInf_lt_iff.mp hf
  let good (n : ℕ) := F n < L ∧ 0 < T n ∧ 0 < n
  obtain ⟨s, hs, hsg⟩ := extraction_of_frequently_atTop
    (hfreq.and_eventually (hT.and (eventually_gt_atTop (0 : ℕ))))
  let M (n : ℕ) : Kernel (Fin n → X) (Vec m) :=
    if hg : good n then (Classical.choose (hchoose n hg.2.2 hg.2.1 hg.1)).val
    else Kernel.const _ (Measure.dirac 0)
  have hMmarkov n : IsMarkovKernel (M n) := by
    classical
    unfold M
    split
    · exact (Classical.choose (hchoose n ‹good n›.2.2 ‹good n›.2.1 ‹good n›.1)).property.1
    · exact hconst n
  have hMpriv n (hn : 0 < n) : Private (epsilon n) (delta n) (M n) := by
    classical
    unfold M
    split
    · exact (Classical.choose (hchoose n ‹good n›.2.2 ‹good n›.2.1 ‹good n›.1)).property
    · exact hconstantPriv n hn
  have hMrisk n (hg : good n) :
      c n * (⨆ theta : {theta // theta ∈ window n}, risk P psi W (M n) theta.val) < L := by
    simpa only [M, dif_pos hg] using Classical.choose_spec (hchoose n hg.2.2 hg.2.1 hg.1)
  let U (n : ℕ) (z : Vec m) := T n • (z - psi theta0)
  have hU n : Measurable (U n) := by
    unfold U
    fun_prop
  let N (n : ℕ) := (M n).map (U n)
  have hNmarkov n : IsMarkovKernel (N n) := by
    letI := hMmarkov n
    exact Kernel.IsMarkovKernel.map _ (hU n)
  have hNpriv n (hn : 0 < n) : Private (epsilon n) (delta n) (N n) := by
    refine ⟨hNmarkov n, ?_⟩
    intro x y A hxy hA
    simp only [N, Kernel.map_apply _ (hU n), Measure.map_apply (hU n) hA]
    exact (hMpriv n hn).2 x y ((U n) ⁻¹' A) hxy ((hU n) hA)
  have hDense : Dense D := by
    rw [Metric.dense_iff]
    intro f r hr
    obtain ⟨g, hg, hfg⟩ := hDd f (r / 2) (by positivity)
    refine ⟨g, ?_, hg⟩
    change dist g.val f.val < r
    rw [dist_comm, dist_eq_norm]
    unfold tangentDist at hfg
    linarith
  have hBound f (hf : f ∈ D) : MemLp (f.val : X → ℝ) ⊤ P0 := by
    obtain ⟨B, hB⟩ := hDb f hf
    exact memLp_top_of_bound (Lp.aestronglyMeasurable f.val) B (by simpa only [Real.norm_eq_abs] using hB)
  let E := PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2.Statlib.Imported.paper_48c2b9c471de4f22888891587f59e1f2
    (m := m) Theta hopen theta0 hzero P mu density hdensity score hscore hL1 epsilon delta hprivacy
    kappa hkappa hgamma htau hkappaLimit hlambdaLimit D hDc hDense
  have hz : PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2.Statlib.Imported.PrivacyTangentExtraction.tangentZero (P theta0 : Measure X) ∈ D := by
    obtain ⟨f, hf, he⟩ := hDz
    convert hf using 1
    apply Subtype.ext
    exact he.symm
  let E := E hz (fun f hf => hDb f hf)
  have hthreshold (f : D) : ∃ a : ℕ, ∀ n ≥ a,
      0 < T n ∧ ∀ᵐ x ∂P0, 0 ≤ 1 + f.val.val x / T n := by
    obtain ⟨B, hb⟩ := hDb f.val f.property
    apply eventually_atTop.mp
    filter_upwards [hT, htau.eventually_gt_atTop B] with n hpos hlarge
    refine ⟨hpos, ?_⟩
    filter_upwards [hb] with x hx
    have hh : -(T n) ≤ f.val.val x := by
      have := (abs_le.mp hx).1
      linarith
    have := (le_div_iff₀ hpos).2 (show (-1 : ℝ) * T n ≤ f.val.val x by simpa using hh)
    linarith
  choose a ha using hthreshold
  let auxMeas (n : ℕ) (f : D) := P0.withDensity (fun x => ENNReal.ofReal (1 + f.val.val x / T n))
  have hauxProb (n : ℕ) (f : D) (hn : a f ≤ n) : IsProbabilityMeasure (auxMeas n f) := by
    letI : IsProbabilityMeasure P0 := inferInstanceAs (IsProbabilityMeasure (P theta0 : Measure X))
    have hi := (L1.integrable_coeFn f.val.val).div_const (T n)
    have hOne : Integrable (fun _ : X => (1 : ℝ)) P0 := integrable_const _
    rw [isProbabilityMeasure_iff]
    change (P0.withDensity _ ) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ]
    simp only [Measure.restrict_univ]
    have hInt : Integrable (fun x : X => 1 + f.val.val x / T n) P0 := hOne.add hi
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ha f n hn).2]
    have hsum : (∫ x : X, 1 + f.val.val x / T n ∂P0) =
        (∫ _ : X, (1 : ℝ) ∂P0) + (∫ x : X, f.val.val x / T n ∂P0) := integral_add hOne hi
    rw [hsum, integral_div, f.val.property]
    simp
  let Paux (n : ℕ) (f : D) : ProbabilityMeasure X :=
    if hn : a f ≤ n then ⟨auxMeas n f, hauxProb n f hn⟩ else P theta0
  have haux : PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2.Statlib.Imported.PrivacyTangentExtraction.IsPerturbationFamily (P theta0) T D Paux := by
    intro f
    refine ⟨a f, ?_, ?_⟩
    · intro n hn
      simp only [Paux, dif_neg (not_le_of_gt hn)]
    · intro n hn
      exact ⟨(ha f n hn).1, (ha f n hn).2, by simp only [Paux, dif_pos hn, auxMeas]; rfl⟩
  obtain ⟨r, Kbar, hKbar, hr, hsr, hweakD, hprofile⟩ :=
    E Paux haux N hNmarkov hNpriv s hs (fun j => (hsg j).2.2)
  let v := s ∘ r
  have hv : StrictMono v := hs.comp hr
  have hvGood (j : ℕ) : good (v j) := hsg (r j)
  let θ (j : ℕ) (h : Vec p) := theta0 + (T (v j))⁻¹ • h
  let w (j : ℕ) (h : Vec p) := T (v j) • (psi (θ j h) - psi theta0)
  have hq (t : ℝ) (h : Vec p) : qZero P0 score (t • h) = |t| * qZero P0 score h := by
    have hs' (x : X) : scoreEval score (t • h) x = t * scoreEval score h x := by
      simp only [scoreEval, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    unfold qZero
    simp only [hs', abs_mul, integral_const_mul]
    ring
  have hθwindow (h : Vec p) : ∀ᶠ j in atTop, θ j h ∈ window (v j) := by
    filter_upwards [(hR.comp hv.tendsto_atTop).eventually_gt_atTop 0,
      (hR.comp hv.tendsto_atTop).eventually_gt_atTop (qZero P0 score h)] with j hRpos hRq
    change 0 < R (v j) at hRpos
    change qZero P0 score h < R (v j) at hRq
    refine ⟨(R (v j))⁻¹ • h, ?_, ?_⟩
    · change qZero P0 score ((R (v j))⁻¹ • h) ≤ 1
      rw [hq, abs_of_pos (inv_pos.mpr hRpos), ← div_eq_inv_mul]
      exact (div_le_iff₀ hRpos).2 (by simpa using hRq.le)
    · change theta0 + (T (v j))⁻¹ • (R (v j) • ((R (v j))⁻¹ • h)) = θ j h
      simp [θ, smul_smul, ne_of_gt hRpos]
  have hw (h : Vec p) : Tendsto (fun j => w j h) atTop (𝓝 (J h)) := by
    have hc : HasDerivAt (fun t : ℝ => theta0 + t • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add theta0
    have hd : HasFDerivAt psi J ((fun t : ℝ => theta0 + t • h) 0) := by
      simpa using hJ.hasFDerivAt (hopen.mem_nhds hzero)
    have hl := (hd.comp_hasDerivAt 0 hc).tendsto_slope_zero
    have hinv : Tendsto (fun j => (T (v j))⁻¹) atTop (nhdsWithin (0 : ℝ) {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(htau.comp hv.tendsto_atTop).inv_tendsto_atTop, ?_⟩
      exact Eventually.of_forall (fun j => by simpa using (inv_ne_zero (ne_of_gt (hvGood j).2.1)))
    simpa [w, θ, Function.comp_def] using hl.comp hinv
  have hauxEq (f : D) : ∀ᶠ j in atTop,
      (Paux (v j) f : Measure X) =
        PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Statlib.Imported.ModelDirectionLimits.perturbationLaw P0 (T (v j)) f.val := by
    filter_upwards [hv.tendsto_atTop.eventually (eventually_ge_atTop (a f))] with j hj
    have he := ha f (v j) hj
    simp only [Paux, dif_pos hj, auxMeas]
    unfold PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Statlib.Imported.ModelDirectionLimits.perturbationLaw
    rw [if_pos he]
    rfl
  let E2 := PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Statlib.Imported.paper_c7efbe3dec514f4fb91f1f32e5b98ff7
    Theta hopen theta0 hzero P mu density hdensity score hscore hL1 epsilon delta hprivacy
    kappa hkappa hgamma htau hkappaLimit hlambdaLimit D hDc hDense hz hBound N hNpriv v hv
    (fun j => (hvGood j).2.2) Kbar
  have hprof2 : PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Statlib.Imported.ModelDirectionLimits.compactProfilePrivate kappa Kbar := by
    exact ⟨hKbar, hprofile⟩
  have hmodel := E2 hprof2 (by
    intro f hf
    have hl := hweakD ⟨f, hf⟩
    unfold PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Statlib.Imported.ModelDirectionLimits.WeaklyConverges
    intro g
    apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl g).congr'
    filter_upwards [hauxEq ⟨f, hf⟩] with j hj
    change (∫ z, g z ∂((PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2.Statlib.Imported.PrivacyTangentExtraction.compactReleaseLaw
      (N (v j)) (Paux (v j) ⟨f, hf⟩)) : Measure _)) =
      ∫ z, g z ∂(PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Statlib.Imported.ModelDirectionLimits.releaseLaw (N (v j))
        (PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Statlib.Imported.ModelDirectionLimits.perturbationLaw P0 (T (v j)) f))
    rw [← hj]
    rfl)
  let ν (j : ℕ) (h : Vec p) : ProbabilityMeasure (Vec m) := by
    letI := hNmarkov (v j)
    exact ⟨((N (v j)) ∘ₖ Kernel.const Unit (Measure.pi (fun _ : Fin (v j) => (P (θ j h) : Measure X)))) (), inferInstance⟩
  have hν (j : ℕ) (h : Vec p) : (ν j h : Measure (Vec m)) =
      Measure.bind (Measure.pi (fun _ : Fin (v j) => (P (θ j h) : Measure X))) (N (v j)) := by
    change ((N (v j)) ∘ₖ Kernel.const Unit (Measure.pi (fun _ : Fin (v j) => (P (θ j h) : Measure X)))) () = _
    rw [Kernel.comp_apply, Kernel.const_apply]
  have hweak (h : Vec p) : Tendsto (fun j =>
      PaperProofTasks.job_paper_6e478283300c415086ecbcc48828fabe.Statlib.Imported.LimitingOutputRisk.compactifyLaw (ν j h))
      atTop (𝓝 (PaperProofTasks.job_paper_6e478283300c415086ecbcc48828fabe.Statlib.Imported.LimitingOutputRisk.outputLaw Kbar (S h))) := by
    obtain ⟨hmean, hconv⟩ := hmodel h
    let f : TangentSpace P0 := ⟨_, hmean⟩
    have hf : f = S h := hSuniq h f (MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (hL1.1 h)))
    change PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Statlib.Imported.ModelDirectionLimits.WeaklyConverges
      (fun j => PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Statlib.Imported.ModelDirectionLimits.releaseLaw (N (v j)) (P (θ j h) : Measure X)) (Kbar f) at hconv
    rw [hf] at hconv
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro g
    exact hconv g
  have hLossMeas (y : Vec m) : Measurable (fun z : Vec m => loss W z y) := by
    unfold loss
    apply Measurable.ennreal_ofReal
    fun_prop
  have hLoss (n : ℕ) (z : Vec m) (θ' : Vec p) :
      loss W (U n z) (T n • (psi θ' - psi theta0)) = c n * loss W z (psi θ') := by
    unfold loss c
    rw [← ENNReal.ofReal_mul (sq_nonneg (T n))]
    congr 1
    have hd (i : Fin m) : U n z i - (T n • (psi θ' - psi theta0)) i = T n * (z i - psi θ' i) := by
      simp only [U, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    simp only [hd, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hlimRisk (h : Vec p) : limsup (fun j => ∫⁻ z, loss W z (w j h) ∂(ν j h : Measure (Vec m))) atTop ≤ L := by
    apply limsup_le_of_le (by isBoundedDefault)
    filter_upwards [hθwindow h] with j hj
    have he : (∫⁻ z, loss W z (w j h) ∂(ν j h : Measure (Vec m))) = c (v j) * risk P psi W (M (v j)) (θ j h) := by
      rw [hν, Measure.lintegral_bind (N (v j)).measurable.aemeasurable (hLossMeas _).aemeasurable]
      unfold risk
      have hm : Measurable (fun x => ∫⁻ z, loss W z (psi (θ j h)) ∂(M (v j) x)) :=
        (Measure.measurable_lintegral (hLossMeas (psi (θ j h)))).comp (M (v j)).measurable
      rw [← lintegral_const_mul (c (v j)) hm]
      congr 1
      funext x
      rw [show N (v j) = (M (v j)).map (U (v j)) from rfl, Kernel.map_apply _ (hU _), lintegral_map (hLossMeas _) (hU _),
        ← lintegral_const_mul _ (hLossMeas _)]
      apply lintegral_congr_ae
      exact Eventually.of_forall (fun z => hLoss (v j) z (θ j h))
    rw [he]
    apply le_trans _ (hMrisk (v j) (hvGood j)).le
    exact mul_le_mul_left' (le_iSup (fun θ' : {θ' // θ' ∈ window (v j)} => risk P psi W (M (v j)) θ'.val) ⟨θ j h, hj⟩) _
  have hport := PaperProofTasks.job_paper_6e478283300c415086ecbcc48828fabe.Statlib.Imported.paper_6e478283300c415086ecbcc48828fabe
    Theta hopen theta0 hzero P mu density hdensity score hscore hL1 S hS psi J hJ W hW epsilon delta hprivacy kappa hkappa
    hgamma htau hkappaLimit hlambdaLimit Kbar ν w L hLfin hweak hw hlimRisk
  have hEmb : MeasurableEmbedding (OnePoint.some : Vec m → OnePoint (Vec m)) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  let π := Function.extend (OnePoint.some : Vec m → OnePoint (Vec m)) id (fun _ => (0 : Vec m))
  have hπsome (z : Vec m) : π (OnePoint.some z) = z :=
    hEmb.injective.extend_apply _ _ _
  have hπ : Measurable π := hEmb.measurable_extend measurable_id measurable_const
  let K := Kbar.map π
  have hKpriv : profilePrivate kappa K := by
    refine ⟨Kernel.IsMarkovKernel.map _ hπ, ?_⟩
    intro f g A hA
    simp only [K, Kernel.map_apply _ hπ, Measure.map_apply hπ hA]
    exact hprofile f g (π ⁻¹' A) (hπ hA)
  have hfinPart (h : Vec p) : K (S h) =
      PaperProofTasks.job_paper_6e478283300c415086ecbcc48828fabe.Statlib.Imported.LimitingOutputRisk.finitePart (Kbar (S h)) := by
    unfold PaperProofTasks.job_paper_6e478283300c415086ecbcc48828fabe.Statlib.Imported.LimitingOutputRisk.finitePart
    ext A hA
    rw [show K = Kbar.map π from rfl, Kernel.map_apply _ hπ, Measure.map_apply hπ hA,
      hEmb.comap_apply]
    have hfinite : ∀ᵐ z ∂(Kbar (S h)), z ≠ (OnePoint.infty : OnePoint (Vec m)) := by
      rw [ae_iff]
      simpa using (hport h).1
    apply measure_congr
    filter_upwards [hfinite] with z hz
    refine OnePoint.rec (fun hne => (hne rfl).elim) (fun x _ => ?_) z hz
    change (π (OnePoint.some x) ∈ A) = (OnePoint.some x ∈ OnePoint.some '' A)
    rw [hπsome]
    apply propext
    constructor
    · exact fun hx => ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, he⟩
      exact hEmb.injective he ▸ hy
  have hRisk : ambientRisk score J W K ≤ L := by
    unfold ambientRisk
    refine iSup_le (fun h => iSup_le (fun f => ?_))
    rw [hSuniq h f.val f.property, hfinPart]
    exact (hport h).2
  exact hLB.not_ge ((iInf_le (fun K' : {K' // profilePrivate kappa K'} => ambientRisk score J W K'.val)
    ⟨K, hKpriv⟩).trans hRisk)
  /- @proof-region region.root.86d56cbd80a1 end -/

end Statlib.Imported

