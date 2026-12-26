import Lean
import ProverJobs.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Vocabulary
import ProverJobs.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Base
import ProverJobs.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.ExternalNodes.Node_4e38c0b212aeaf238af1
import ProverJobs.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.ExternalNodes.Node_db4d645b77957b8d955d

namespace PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem stieltjes_convergence_from_confinement_5520effb : ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν_mean : (∫ x : ℝ, x ∂ν) = 0)
    (hν_var : (∫ x : ℝ, x ^ 2 ∂ν) = 1)
    (hν_moments : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) ν)
    (ε : ℕ → ℕ → Ω → ℝ)
    (hε_meas : ∀ p : UpperTriIndex, Measurable (upperTriX ε p))
    (hε_indep : ProbabilityTheory.iIndepFun
      (fun p : UpperTriIndex => upperTriX ε p) μ)
    (hε_law : ∀ p : UpperTriIndex, Measure.map (upperTriX ε p) μ = ν),
    ∀ x : ℂ, x ∉ realSegmentInComplex (-2) 2 →
      ∀ᵐ ω ∂μ,
        Tendsto (fun n : ℕ => wignerStieltjesTransform ε n ω x) atTop
          (𝓝 (semicircleStieltjesTransform x)) := by
  /- @proof-region region.target-node.session.08dc4445160be9f1 begin -/
  intro Ω _ μ _ ν _ hν_mean hν_var hν_moments ε hε_meas hε_indep hε_law x hx
  have hν_moments_real : ∀ q : ℝ, 0 < q → Integrable (fun y : ℝ => |y| ^ q) ν := by
    intro q hq
    let k : ℕ := Nat.ceil q
    have hq_nonneg : 0 ≤ q := le_of_lt hq
    have hq_le_k : q ≤ (k : ℝ) := Nat.le_ceil q
    have hbound : ∀ y : ℝ, |y| ^ q ≤ 1 + |y| ^ k := by
      intro y
      by_cases hy : |y| ≤ 1
      · have h1 : |y| ^ q ≤ 1 := Real.rpow_le_one (abs_nonneg y) hy hq_nonneg
        have h0 : 0 ≤ |y| ^ k := pow_nonneg (abs_nonneg y) k
        linarith
      · have hy1 : 1 ≤ |y| := le_of_not_ge hy
        calc
          |y| ^ q ≤ |y| ^ (k : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hy1 hq_le_k
          _ = |y| ^ k := Real.rpow_natCast |y| k
          _ ≤ 1 + |y| ^ k := by
            have h0 : 0 ≤ |y| ^ k := pow_nonneg (abs_nonneg y) k
            linarith
    have hrhs : Integrable (fun y : ℝ => 1 + |y| ^ k) ν :=
      (integrable_const (1 : ℝ)).add (hν_moments k)
    have hmeas : AEStronglyMeasurable (fun y : ℝ => |y| ^ q) ν :=
      ((Real.continuous_rpow_const hq_nonneg).comp continuous_abs).aestronglyMeasurable
    refine Integrable.mono' hrhs hmeas (Eventually.of_forall ?_)
    intro y
    simpa [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) q)] using hbound y
  have hweak : ∀ᵐ ω ∂μ,
      Statlib.StatFoundation.Convergence.WeakConvergence (fun n : ℕ => wignerESM ε n ω) semicircleProbMeasure :=
    ext_bai_and_silverstein_2010_theorem_2_5_4e38c0b2 ν hν_mean hν_var
      hν_moments_real ε hε_meas hε_indep hε_law
  have hconf :=
    ext_bai_and_silverstein_2010_theorem_5_2_db4d645b ν hν_mean hν_var
      hν_moments ε hε_meas hε_indep hε_law
  have hexη : ∃ η : ℝ, 0 < η ∧
      ∀ t : ℝ, -2 - η ≤ t → t ≤ 2 + η → (t : ℂ) - x ≠ 0 := by
    by_cases hxim : x.im = 0
    · have hxre : x.re < -2 ∨ 2 < x.re := by
        by_contra hc
        apply hx
        refine ⟨hxim, ?_, ?_⟩ <;> linarith [not_or.mp hc]
      rcases hxre with hlt | hgt
      · refine ⟨(-2 - x.re) / 2, by linarith, ?_⟩
        intro t ht1 ht2 hzero
        have h := congrArg Complex.re hzero
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at h
        linarith
      · refine ⟨(x.re - 2) / 2, by linarith, ?_⟩
        intro t ht1 ht2 hzero
        have h := congrArg Complex.re hzero
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at h
        linarith
    · refine ⟨1, by norm_num, ?_⟩
      intro t ht1 ht2 hzero
      have him := congrArg Complex.im hzero
      simp [hxim] at him
  rcases hexη with ⟨η, hηpos, hηsep⟩
  have hexf : ∃ f : ℝ → ℂ, Continuous f ∧ (∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) ∧
      ∀ t : ℝ, -2 - η ≤ t → t ≤ 2 + η → f t = ((t : ℂ) - x)⁻¹ := by
    by_cases hxim : x.im = 0
    · have hxre : x.re < -2 - η ∨ 2 + η < x.re := by
        by_cases hlt : x.re < -2 - η
        · exact Or.inl hlt
        · right
          have hge : -2 - η ≤ x.re := le_of_not_gt hlt
          by_contra hle
          have hle' : x.re ≤ 2 + η := le_of_not_gt hle
          have hzero : (x.re : ℂ) - x = 0 := by
            apply Complex.ext <;> simp [hxim]
          exact hηsep x.re hge hle' hzero
      rcases hxre with hlt | hgt
      · let c : ℝ := (x.re + (-2 - η)) / 2
        have hxc : x.re < c := by simp [c]; linarith
        have hc : c < -2 - η := by simp [c]; linarith
        let g : ℝ → ℂ := fun t =>
          if t ≤ c then ((c : ℂ) - x)⁻¹ else ((t : ℂ) - x)⁻¹
        have hnonzero : ∀ t : ℝ, c ≤ t → (t : ℂ) - x ≠ 0 := by
          intro t ht hzero
          have hre := congrArg Complex.re hzero
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
          linarith
        have hgcont : Continuous g := by
          dsimp [g]
          refine continuous_if_le (f := fun t : ℝ => t) (g := fun _ : ℝ => c)
            (f' := fun _ : ℝ => ((c : ℂ) - x)⁻¹)
            (g' := fun t : ℝ => ((t : ℂ) - x)⁻¹)
            continuous_id continuous_const continuousOn_const ?_ ?_
          · have hbase : ContinuousOn (fun t : ℝ => (t : ℂ) - x) {t : ℝ | c ≤ t} :=
              (Complex.continuous_ofReal.sub continuous_const).continuousOn
            exact hbase.inv₀ hnonzero
          · intro t ht
            have htc : t = c := ht
            subst t
            rfl
        let d : ℝ := c - x.re
        have hdpos : 0 < d := by simp [d]; linarith
        have hgbound : ∃ C : ℝ, ∀ t : ℝ, ‖g t‖ ≤ C := by
          refine ⟨d⁻¹, ?_⟩
          intro t
          dsimp [g]
          split_ifs with ht
          · have hge : d ≤ ‖(c : ℂ) - x‖ := by
              have h1 := Complex.abs_re_le_norm ((c : ℂ) - x)
              have hre : ((c : ℂ) - x).re = d := by simp [Complex.sub_re, d]
              rw [hre, abs_of_pos hdpos] at h1
              exact h1
            have hzpos : 0 < ‖(c : ℂ) - x‖ := lt_of_lt_of_le hdpos hge
            calc
              ‖((c : ℂ) - x)⁻¹‖ = ‖(c : ℂ) - x‖⁻¹ := norm_inv _
              _ ≤ d⁻¹ := (inv_le_inv₀ hzpos hdpos).mpr hge
          · have htc : c ≤ t := le_of_lt (lt_of_not_ge ht)
            have hge : d ≤ ‖(t : ℂ) - x‖ := by
              have h1 := Complex.abs_re_le_norm ((t : ℂ) - x)
              have hre : ((t : ℂ) - x).re = t - x.re := by simp [Complex.sub_re]
              have hnonneg : 0 ≤ t - x.re := by linarith
              have hd_le : d ≤ t - x.re := by simp [d]; linarith
              rw [hre, abs_of_nonneg hnonneg] at h1
              exact le_trans hd_le h1
            have hzpos : 0 < ‖(t : ℂ) - x‖ := lt_of_lt_of_le hdpos hge
            calc
              ‖((t : ℂ) - x)⁻¹‖ = ‖(t : ℂ) - x‖⁻¹ := norm_inv _
              _ ≤ d⁻¹ := (inv_le_inv₀ hzpos hdpos).mpr hge
        refine ⟨g, hgcont, hgbound, ?_⟩
        intro t ht1 ht2
        dsimp [g]
        have hgt : ¬ t ≤ c := by linarith
        simp [hgt]
      · let c : ℝ := (x.re + (2 + η)) / 2
        have hc : 2 + η < c := by simp [c]; linarith
        have hxc : c < x.re := by simp [c]; linarith
        let g : ℝ → ℂ := fun t =>
          if t ≤ c then ((t : ℂ) - x)⁻¹ else ((c : ℂ) - x)⁻¹
        have hnonzero : ∀ t : ℝ, t ≤ c → (t : ℂ) - x ≠ 0 := by
          intro t ht hzero
          have hre := congrArg Complex.re hzero
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
          linarith
        have hgcont : Continuous g := by
          dsimp [g]
          refine continuous_if_le (f := fun t : ℝ => t) (g := fun _ : ℝ => c)
            (f' := fun t : ℝ => ((t : ℂ) - x)⁻¹)
            (g' := fun _ : ℝ => ((c : ℂ) - x)⁻¹)
            continuous_id continuous_const ?_ continuousOn_const ?_
          · have hbase : ContinuousOn (fun t : ℝ => (t : ℂ) - x) {t : ℝ | t ≤ c} :=
              (Complex.continuous_ofReal.sub continuous_const).continuousOn
            exact hbase.inv₀ hnonzero
          · intro t ht
            have htc : t = c := ht
            subst t
            rfl
        let d : ℝ := x.re - c
        have hdpos : 0 < d := by simp [d]; linarith
        have hgbound : ∃ C : ℝ, ∀ t : ℝ, ‖g t‖ ≤ C := by
          refine ⟨d⁻¹, ?_⟩
          intro t
          dsimp [g]
          split_ifs with ht
          · have hge : d ≤ ‖(t : ℂ) - x‖ := by
              have h1 := Complex.abs_re_le_norm ((t : ℂ) - x)
              have hre : ((t : ℂ) - x).re = t - x.re := by simp [Complex.sub_re]
              have hnonpos : t - x.re ≤ 0 := by linarith
              have hd_le : d ≤ -(t - x.re) := by simp [d]; linarith
              rw [hre, abs_of_nonpos hnonpos] at h1
              exact le_trans hd_le h1
            have hzpos : 0 < ‖(t : ℂ) - x‖ := lt_of_lt_of_le hdpos hge
            calc
              ‖((t : ℂ) - x)⁻¹‖ = ‖(t : ℂ) - x‖⁻¹ := norm_inv _
              _ ≤ d⁻¹ := (inv_le_inv₀ hzpos hdpos).mpr hge
          · have hge : d ≤ ‖(c : ℂ) - x‖ := by
              have h1 := Complex.abs_re_le_norm ((c : ℂ) - x)
              have hre : ((c : ℂ) - x).re = c - x.re := by simp [Complex.sub_re]
              have hnonpos : c - x.re ≤ 0 := by linarith
              have hd_eq : d = -(c - x.re) := by simp [d]
              rw [hre, abs_of_nonpos hnonpos, ← hd_eq] at h1
              exact h1
            have hzpos : 0 < ‖(c : ℂ) - x‖ := lt_of_lt_of_le hdpos hge
            calc
              ‖((c : ℂ) - x)⁻¹‖ = ‖(c : ℂ) - x‖⁻¹ := norm_inv _
              _ ≤ d⁻¹ := (inv_le_inv₀ hzpos hdpos).mpr hge
        refine ⟨g, hgcont, hgbound, ?_⟩
        intro t ht1 ht2
        dsimp [g]
        have hle : t ≤ c := by linarith
        simp [hle]
    · refine ⟨fun t : ℝ => ((t : ℂ) - x)⁻¹, ?_, ?_, ?_⟩
      · have hnonzero : ∀ t : ℝ, (t : ℂ) - x ≠ 0 := by
          intro t hzero
          have him := congrArg Complex.im hzero
          simp [hxim] at him
        exact (Complex.continuous_ofReal.sub continuous_const).inv₀ hnonzero
      · refine ⟨|x.im|⁻¹, ?_⟩
        intro t
        rw [norm_inv]
        have hge : |x.im| ≤ ‖(t : ℂ) - x‖ := by
          have h := Complex.abs_im_le_norm ((t : ℂ) - x)
          simpa using h
        have hxpos : 0 < |x.im| := abs_pos.mpr hxim
        have hzpos : 0 < ‖(t : ℂ) - x‖ := lt_of_lt_of_le hxpos hge
        exact (inv_le_inv₀ hzpos hxpos).mpr hge
      · intro t ht1 ht2
        rfl
  rcases hconf with ⟨_, hconfTail⟩
  have hboth : ∀ᵐ ω ∂μ,
      Statlib.StatFoundation.Convergence.WeakConvergence (fun n : ℕ => wignerESM ε n ω) semicircleProbMeasure ∧
      (∀ᶠ n : ℕ in atTop,
        noiseEigenvalueProcess ε n 1 ω ≤ 2 + η ∧
        -2 - η ≤ noiseEigenvalueProcess ε n n ω) :=
    hweak.and (hconfTail η hηpos)
  refine hboth.mono ?_
  intro ω hω
  rcases hω with ⟨hωweak, hωconf⟩
  rcases hexf with ⟨f, hfcont, hfbound, hfeq⟩
  have hweak_f : Tendsto
      (fun n : ℕ => ∫ t : ℝ, f t ∂ (wignerESM ε n ω : Measure ℝ))
      atTop (𝓝 (∫ t : ℝ, f t ∂ (semicircleProbMeasure : Measure ℝ))) := by
    let C : ℝ := Classical.choose hfbound
    have hC : ∀ t : ℝ, ‖f t‖ ≤ C := Classical.choose_spec hfbound
    have hCnonneg : 0 ≤ C := le_trans (norm_nonneg (f 0)) (hC 0)
    let fReFun : ℝ → ℝ := fun t => (f t).re
    let fImFun : ℝ → ℝ := fun t => (f t).im
    have hReBound : ∀ x y : ℝ, dist (fReFun x) (fReFun y) ≤ 2 * C := by
      intro x y
      have h1 : |(f x).re - (f y).re| ≤ ‖f x - f y‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (f x - f y)
      have h2 : ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      have h3 : ‖f x‖ + ‖f y‖ ≤ 2 * C := by linarith [hC x, hC y]
      simpa [Real.dist_eq] using le_trans h1 (le_trans h2 h3)
    have hImBound : ∀ x y : ℝ, dist (fImFun x) (fImFun y) ≤ 2 * C := by
      intro x y
      have h1 : |(f x).im - (f y).im| ≤ ‖f x - f y‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (f x - f y)
      have h2 : ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      have h3 : ‖f x‖ + ‖f y‖ ≤ 2 * C := by linarith [hC x, hC y]
      simpa [Real.dist_eq] using le_trans h1 (le_trans h2 h3)
    let fRe : BoundedContinuousFunction ℝ ℝ :=
      ⟨⟨fReFun, Complex.reCLM.continuous.comp hfcont⟩, ⟨2 * C, hReBound⟩⟩
    let fIm : BoundedContinuousFunction ℝ ℝ :=
      ⟨⟨fImFun, Complex.imCLM.continuous.comp hfcont⟩, ⟨2 * C, hImBound⟩⟩
    have hRe : Tendsto
        (fun n : ℕ => ∫ t : ℝ, fRe t ∂ (wignerESM ε n ω : Measure ℝ))
        atTop (𝓝 (∫ t : ℝ, fRe t ∂ (semicircleProbMeasure : Measure ℝ))) :=
      ((MeasureTheory.ProbabilityMeasure.continuous_integral_boundedContinuousFunction fRe).tendsto
        semicircleProbMeasure).comp hωweak
    have hIm : Tendsto
        (fun n : ℕ => ∫ t : ℝ, fIm t ∂ (wignerESM ε n ω : Measure ℝ))
        atTop (𝓝 (∫ t : ℝ, fIm t ∂ (semicircleProbMeasure : Measure ℝ))) :=
      ((MeasureTheory.ProbabilityMeasure.continuous_integral_boundedContinuousFunction fIm).tendsto
        semicircleProbMeasure).comp hωweak
    have hf_int (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Integrable f ρ := by
      refine Integrable.mono' (integrable_const (C : ℝ)) hfcont.aestronglyMeasurable ?_
      exact Eventually.of_forall hC
    have hre_n : ∀ n : ℕ,
        (∫ t : ℝ, fReFun t ∂ (wignerESM ε n ω : Measure ℝ)) =
          (∫ t : ℝ, f t ∂ (wignerESM ε n ω : Measure ℝ)).re := by
      intro n
      simpa [fReFun] using
        (Complex.reCLM.integral_comp_comm (hf_int (wignerESM ε n ω : Measure ℝ)))
    have him_n : ∀ n : ℕ,
        (∫ t : ℝ, fImFun t ∂ (wignerESM ε n ω : Measure ℝ)) =
          (∫ t : ℝ, f t ∂ (wignerESM ε n ω : Measure ℝ)).im := by
      intro n
      simpa [fImFun] using
        (Complex.imCLM.integral_comp_comm (hf_int (wignerESM ε n ω : Measure ℝ)))
    have hre_sc :
        (∫ t : ℝ, fReFun t ∂ (semicircleProbMeasure : Measure ℝ)) =
          (∫ t : ℝ, f t ∂ (semicircleProbMeasure : Measure ℝ)).re := by
      simpa [fReFun] using
        (Complex.reCLM.integral_comp_comm (hf_int (semicircleProbMeasure : Measure ℝ)))
    have him_sc :
        (∫ t : ℝ, fImFun t ∂ (semicircleProbMeasure : Measure ℝ)) =
          (∫ t : ℝ, f t ∂ (semicircleProbMeasure : Measure ℝ)).im := by
      simpa [fImFun] using
        (Complex.imCLM.integral_comp_comm (hf_int (semicircleProbMeasure : Measure ℝ)))
    have hRe' : Tendsto
        (fun n : ℕ => (∫ t : ℝ, f t ∂ (wignerESM ε n ω : Measure ℝ)).re)
        atTop (𝓝 ((∫ t : ℝ, f t ∂ (semicircleProbMeasure : Measure ℝ)).re)) := by
      rw [show (fun n : ℕ => (∫ t : ℝ, f t ∂ (wignerESM ε n ω : Measure ℝ)).re) =
          (fun n : ℕ => ∫ t : ℝ, fReFun t ∂ (wignerESM ε n ω : Measure ℝ)) by
        funext n
        exact (hre_n n).symm]
      rw [show (∫ t : ℝ, f t ∂ (semicircleProbMeasure : Measure ℝ)).re =
          ∫ t : ℝ, fReFun t ∂ (semicircleProbMeasure : Measure ℝ) from hre_sc.symm]
      exact hRe
    have hIm' : Tendsto
        (fun n : ℕ => (∫ t : ℝ, f t ∂ (wignerESM ε n ω : Measure ℝ)).im)
        atTop (𝓝 ((∫ t : ℝ, f t ∂ (semicircleProbMeasure : Measure ℝ)).im)) := by
      rw [show (fun n : ℕ => (∫ t : ℝ, f t ∂ (wignerESM ε n ω : Measure ℝ)).im) =
          (fun n : ℕ => ∫ t : ℝ, fImFun t ∂ (wignerESM ε n ω : Measure ℝ)) by
        funext n
        exact (him_n n).symm]
      rw [show (∫ t : ℝ, f t ∂ (semicircleProbMeasure : Measure ℝ)).im =
          ∫ t : ℝ, fImFun t ∂ (semicircleProbMeasure : Measure ℝ) from him_sc.symm]
      exact hIm
    have hPair := hRe'.prodMk_nhds hIm'
    let Φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
    have hΦcont : Continuous Φ :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    have hΦ := (hΦcont.tendsto _).comp hPair
    have hΦ' : Tendsto
        (fun n : ℕ => Φ
          ((∫ t : ℝ, f t ∂ (wignerESM ε n ω : Measure ℝ)).re,
           (∫ t : ℝ, f t ∂ (wignerESM ε n ω : Measure ℝ)).im))
        atTop (𝓝 (Φ
          ((∫ t : ℝ, f t ∂ (semicircleProbMeasure : Measure ℝ)).re,
           (∫ t : ℝ, f t ∂ (semicircleProbMeasure : Measure ℝ)).im))) := hΦ
    have hseq : (fun n : ℕ => Φ
          ((∫ t : ℝ, f t ∂ (wignerESM ε n ω : Measure ℝ)).re,
           (∫ t : ℝ, f t ∂ (wignerESM ε n ω : Measure ℝ)).im)) =
        (fun n : ℕ => ∫ t : ℝ, f t ∂ (wignerESM ε n ω : Measure ℝ)) := by
      funext n
      exact Complex.re_add_im _
    have hlim : Φ
          ((∫ t : ℝ, f t ∂ (semicircleProbMeasure : Measure ℝ)).re,
           (∫ t : ℝ, f t ∂ (semicircleProbMeasure : Measure ℝ)).im) =
        ∫ t : ℝ, f t ∂ (semicircleProbMeasure : Measure ℝ) := Complex.re_add_im _
    rw [hseq, hlim] at hΦ'
    exact hΦ'
  have hμsc_f :
      (∫ t : ℝ, f t ∂ (semicircleProbMeasure : Measure ℝ)) =
        semicircleStieltjesTransform x := by
    have hae_supp : ∀ᵐ t : ℝ ∂ (Statlib.RandomMatrix.Vocabulary.semicircleMeasure),
        t ∈ Set.Icc (-2 : ℝ) 2 := by
      rw [MeasureTheory.ae_iff]
      change (Statlib.RandomMatrix.Vocabulary.semicircleMeasure : Measure ℝ)
        ((Set.Icc (-2 : ℝ) 2)ᶜ) = 0
      rw [Statlib.RandomMatrix.Vocabulary.semicircleMeasure]
      rw [MeasureTheory.withDensity_apply _ measurableSet_Icc.compl]
      refine MeasureTheory.setLIntegral_eq_zero measurableSet_Icc.compl ?_
      intro a ha
      rw [Set.mem_compl_iff, Set.mem_Icc] at ha
      have hd : Statlib.RandomMatrix.Vocabulary.semicircleDensity a = 0 := by
        unfold Statlib.RandomMatrix.Vocabulary.semicircleDensity
        split_ifs <;> simp_all
      simp [hd]
    have hae_eq :
        (fun t : ℝ => f t) =ᵐ[ (semicircleProbMeasure : Measure ℝ) ]
          (fun t : ℝ => ((t : ℂ) - x)⁻¹) := by
      filter_upwards [hae_supp] with t ht
      exact hfeq t (by linarith [ht.1]) (by linarith [ht.2])
    calc
      (∫ t : ℝ, f t ∂ (semicircleProbMeasure : Measure ℝ))
          = ∫ t : ℝ, ((t : ℂ) - x)⁻¹ ∂ (semicircleProbMeasure : Measure ℝ) :=
            MeasureTheory.integral_congr_ae hae_eq
      _ = semicircleStieltjesTransform x := rfl
  have hevent_eq : ∀ᶠ n : ℕ in atTop,
      wignerStieltjesTransform ε n ω x =
        ∫ t : ℝ, f t ∂ (wignerESM ε n ω : Measure ℝ) := by
    have hcomb : ∀ᶠ n : ℕ in atTop,
        1 ≤ n ∧
        noiseEigenvalueProcess ε n 1 ω ≤ 2 + η ∧
        -2 - η ≤ noiseEigenvalueProcess ε n n ω :=
      (eventually_ge_atTop 1).and hωconf
    refine hcomb.mono ?_
    intro n hn
    rcases hn with ⟨hn1, htop, hbot⟩
    let A : Matrix (Fin n) (Fin n) ℂ := wignerHermitianMatrix ε n ω
    let hA : A.IsHermitian := wignerHermitianMatrix_isHermitian ε n ω
    have hξ_bounds : ∀ i : Fin n,
        -2 - η ≤ descendingEigenvalues hA i ∧
          descendingEigenvalues hA i ≤ 2 + η := by
      have hanti : Antitone (descendingEigenvalues hA) := by
        intro i j hij
        unfold descendingEigenvalues
        apply hA.eigenvalues₀_antitone
        exact Fin.le_iff_val_le_val.mpr (by simpa using (Fin.le_iff_val_le_val.mp hij))
      let i0 : Fin n := ⟨0, by omega⟩
      let ilast : Fin n := ⟨n - 1, by omega⟩
      have hproc_top : noiseEigenvalueProcess ε n 1 ω = descendingEigenvalues hA i0 := by
        simp [noiseEigenvalueProcess, jthEigenvalue, descendingEigenvalues, i0, A, hA, hn1]
      have hproc_bot : noiseEigenvalueProcess ε n n ω = descendingEigenvalues hA ilast := by
        simp [noiseEigenvalueProcess, jthEigenvalue, descendingEigenvalues, ilast, A, hA, hn1]
      have htop' : descendingEigenvalues hA i0 ≤ 2 + η := by
        simpa [hproc_top] using htop
      have hbot' : -2 - η ≤ descendingEigenvalues hA ilast := by
        simpa [hproc_bot] using hbot
      intro i
      constructor
      · have hile : i ≤ ilast :=
          Fin.le_iff_val_le_val.mpr (by
            have hi := i.isLt
            simp [ilast]
            omega)
        exact le_trans hbot' (hanti hile)
      · have hi0 : i0 ≤ i :=
          Fin.le_iff_val_le_val.mpr (by simp [i0])
        exact le_trans (hanti hi0) htop'
    have heig_bounds : ∀ i : Fin n,
        -2 - η ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 2 + η := by
      have hroots :
          Multiset.map hA.eigenvalues (Finset.univ : Finset (Fin n)).val =
            Multiset.map hA.eigenvalues₀
              (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).val := by
        have h1 := hA.roots_charpoly_eq_eigenvalues
        have h2 := hA.roots_charpoly_eq_eigenvalues₀
        have hc := h1.symm.trans h2
        have hre := congrArg (fun m : Multiset ℂ => Multiset.map Complex.re m) hc
        simpa [Multiset.map_map, Function.comp_def] using hre
      intro i
      have hmem :
          hA.eigenvalues i ∈
            Multiset.map hA.eigenvalues (Finset.univ : Finset (Fin n)).val := by
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      rw [hroots] at hmem
      obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem
      let jn : Fin n := Fin.cast (Fintype.card_fin n) j
      have hj_eq : descendingEigenvalues hA jn = hA.eigenvalues₀ j := by
        simp [descendingEigenvalues, jn]
      have hb := hξ_bounds jn
      rw [hj_eq] at hb
      simpa [hj] using hb
    have h_int_esm :
        (∫ t : ℝ, f t ∂ (wignerESM ε n ω : Measure ℝ)) =
          (∑ i : Fin n, f (descendingEigenvalues hA i)) / (n : ℂ) := by
      let ξ : Fin n → ℝ := fun i => descendingEigenvalues hA i
      let ν0 : Measure ℝ := ∑ i : Fin n, Measure.dirac (ξ i)
      have hν0_finite : IsFiniteMeasure ν0 := by infer_instance
      let νf : FiniteMeasure ℝ := ⟨ν0, hν0_finite⟩
      have hESM : (wignerESM ε n ω : Measure ℝ) = (νf.normalize : Measure ℝ) := by
        simp [wignerESM, hermitianEmpiricalSpectralMeasure, A, hA, ξ, ν0, νf]
      have hν0_univ : ν0 Set.univ = (n : ENNReal) := by
        dsimp [ν0]
        rw [MeasureTheory.Measure.finset_sum_apply]
        simp
      have hνf_ne : νf ≠ 0 := by
        intro h0
        have hu : (νf : Measure ℝ) Set.univ = 0 := by
          rw [show (νf : Measure ℝ) = 0 from
            congrArg (fun μ : FiniteMeasure ℝ => (μ : Measure ℝ)) h0]
          simp
        have huniv : (νf : Measure ℝ) Set.univ = (n : ENNReal) := hν0_univ
        rw [huniv] at hu
        have hnpos : (n : ENNReal) ≠ 0 := by
          exact_mod_cast (show n ≠ 0 by omega)
        exact hnpos hu
      have hmassn : νf.mass = (n : NNReal) := by
        apply NNReal.coe_injective
        unfold MeasureTheory.FiniteMeasure.mass
        change (ν0 Set.univ).toReal = (n : ℝ)
        rw [hν0_univ, ENNReal.toReal_natCast]
      let C : ℝ := Classical.choose hfbound
      have hC : ∀ t : ℝ, ‖f t‖ ≤ C := Classical.choose_spec hfbound
      have hf_dirac : ∀ i : Fin n, Integrable f (Measure.dirac (ξ i)) := by
        intro i
        refine Integrable.mono'
          (integrable_const (C : ℝ) : Integrable (fun _ : ℝ => C) (Measure.dirac (ξ i)))
          hfcont.aestronglyMeasurable ?_
        exact Eventually.of_forall hC
      have h_int_sum :
          (∫ t : ℝ, f t ∂ (νf : Measure ℝ)) = ∑ i : Fin n, f (ξ i) := by
        change (∫ t : ℝ, f t ∂ (∑ i : Fin n, Measure.dirac (ξ i))) =
          ∑ i : Fin n, f (ξ i)
        rw [MeasureTheory.integral_finset_sum_measure]
        · simp [MeasureTheory.integral_dirac]
        · intro i _
          exact hf_dirac i
      rw [hESM]
      have hnorm := MeasureTheory.FiniteMeasure.toMeasure_normalize_eq_of_nonzero νf hνf_ne
      rw [hnorm, MeasureTheory.integral_smul_nnreal_measure, h_int_sum, hmassn]
      simp [ξ, NNReal.smul_def, Complex.real_smul, div_eq_mul_inv]
      exact mul_comm _ _
    have h_trace :
        wignerStieltjesTransform ε n ω x =
          (∑ i : Fin n, ((descendingEigenvalues hA i : ℂ) - x)⁻¹) / (n : ℂ) := by
      let u : Matrix (Fin n) (Fin n) ℂ := ↑hA.eigenvectorUnitary
      have hstar_mul : star u * u = 1 := by
        simpa [u] using Matrix.UnitaryGroup.star_mul_self hA.eigenvectorUnitary
      have hmul_star : u * star u = 1 :=
        (Matrix.mul_eq_one_comm).mp hstar_mul
      let D0 : Matrix (Fin n) (Fin n) ℂ :=
        Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
      have hspec : A = u * D0 * star u := by
        have h := hA.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at h
        simpa [u, D0, Function.comp_def] using h
      let d : Fin n → ℂ := fun i => (hA.eigenvalues i : ℂ) - x
      have hd_ne : ∀ i : Fin n, d i ≠ 0 := by
        intro i
        exact hηsep (hA.eigenvalues i) (heig_bounds i).1 (heig_bounds i).2
      have hDsub : D0 - x • 1 = Matrix.diagonal d := by
        dsimp [D0, d]
        rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
      have hcenter :
          u * (x • (1 : Matrix (Fin n) (Fin n) ℂ)) * star u = x • 1 := by
        simp [Matrix.mul_assoc, hmul_star]
      have hB_decomp :
          A - x • 1 = u * Matrix.diagonal d * star u := by
        calc
          A - x • 1 = u * D0 * star u - x • 1 := by rw [hspec]
          _ = u * D0 * star u -
                u * (x • (1 : Matrix (Fin n) (Fin n) ℂ)) * star u := by
            rw [hcenter]
          _ = u * (D0 - x • 1) * star u := by
            noncomm_ring
          _ = u * Matrix.diagonal d * star u := by rw [hDsub]
      have hdiag_mul :
          Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹) = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst i
          simp [Matrix.diagonal_apply, hd_ne j]
        · simp [Matrix.diagonal_apply, hij]
      have hBC :
          (A - x • 1) *
            (u * Matrix.diagonal (fun i => (d i)⁻¹) * star u) = 1 := by
        rw [hB_decomp]
        calc
          (u * Matrix.diagonal d * star u) *
              (u * Matrix.diagonal (fun i => (d i)⁻¹) * star u)
              = u * (Matrix.diagonal d *
                  (star u * (u * (Matrix.diagonal (fun i => (d i)⁻¹) * star u)))) := by
                simp only [Matrix.mul_assoc]
          _ = u * (Matrix.diagonal d *
                  ((star u * u) * (Matrix.diagonal (fun i => (d i)⁻¹) * star u))) := by
                rw [← Matrix.mul_assoc (star u) u
                  (Matrix.diagonal (fun i => (d i)⁻¹) * star u)]
          _ = u * (Matrix.diagonal d *
                  (Matrix.diagonal (fun i => (d i)⁻¹) * star u)) := by
                rw [show star u * u = 1 from hstar_mul]
                simp
          _ = u * ((Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹)) * star u) := by
                rw [← Matrix.mul_assoc (Matrix.diagonal d)
                  (Matrix.diagonal (fun i => (d i)⁻¹)) (star u)]
          _ = u * star u := by
                rw [hdiag_mul]
                simp
          _ = 1 := hmul_star
      have hinv :
          (A - x • 1)⁻¹ = u * Matrix.diagonal (fun i => (d i)⁻¹) * star u :=
        Matrix.inv_eq_right_inv hBC
      have htrace_mat :
          Matrix.trace ((A - x • 1)⁻¹) =
            Matrix.trace (Matrix.diagonal (fun i => (d i)⁻¹)) := by
        rw [hinv]
        calc
          Matrix.trace ((u * Matrix.diagonal (fun i => (d i)⁻¹)) * star u)
              = Matrix.trace (star u * (u * Matrix.diagonal (fun i => (d i)⁻¹))) :=
                Matrix.trace_mul_comm _ _
          _ = Matrix.trace (Matrix.diagonal (fun i => (d i)⁻¹)) := by
                rw [← Matrix.mul_assoc, hstar_mul]
                simp
      have htrace_sum :
          Matrix.trace ((A - x • 1)⁻¹) =
            ∑ i : Fin n, ((hA.eigenvalues i : ℂ) - x)⁻¹ := by
        rw [htrace_mat, Matrix.trace_diagonal]
      have hroots :
          Multiset.map hA.eigenvalues (Finset.univ : Finset (Fin n)).val =
            Multiset.map hA.eigenvalues₀
              (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).val := by
        have h1 := hA.roots_charpoly_eq_eigenvalues
        have h2 := hA.roots_charpoly_eq_eigenvalues₀
        have hc := h1.symm.trans h2
        have hre := congrArg (fun m : Multiset ℂ => Multiset.map Complex.re m) hc
        simpa [Multiset.map_map, Function.comp_def] using hre
      let F : ℝ → ℂ := fun r => ((r : ℂ) - x)⁻¹
      have hsum_eig0 :
          (∑ i : Fin n, F (hA.eigenvalues i)) =
            ∑ j : Fin (Fintype.card (Fin n)), F (hA.eigenvalues₀ j) := by
        have hm := congrArg (fun m : Multiset ℝ => (Multiset.map F m).sum) hroots
        have hm' :
            (Multiset.map (F ∘ hA.eigenvalues)
                (Finset.univ : Finset (Fin n)).val).sum =
              (Multiset.map (F ∘ hA.eigenvalues₀)
                (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).val).sum := by
          simpa [Multiset.map_map, Function.comp_def] using hm
        simpa [Finset.sum_eq_multiset_sum] using hm'
      have hdesc_sum :
          (∑ i : Fin n, F (descendingEigenvalues hA i)) =
            ∑ j : Fin (Fintype.card (Fin n)), F (hA.eigenvalues₀ j) := by
        let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
          finCongr (Fintype.card_fin n).symm
        refine Fintype.sum_equiv e (fun i => F (descendingEigenvalues hA i))
          (fun j => F (hA.eigenvalues₀ j)) ?_
        intro i
        simp [descendingEigenvalues, e]
      have hsum_trace_desc :
          (∑ i : Fin n, ((hA.eigenvalues i : ℂ) - x)⁻¹) =
            ∑ i : Fin n, ((descendingEigenvalues hA i : ℂ) - x)⁻¹ := by
        have h := hsum_eig0.trans hdesc_sum.symm
        simpa [F] using h
      change Matrix.trace ((A - x • 1)⁻¹) / (n : ℂ) =
        (∑ i : Fin n, ((descendingEigenvalues hA i : ℂ) - x)⁻¹) / (n : ℂ)
      rw [htrace_sum, hsum_trace_desc]
    have hsum_eq :
        (∑ i : Fin n, f (descendingEigenvalues hA i)) =
          ∑ i : Fin n, ((descendingEigenvalues hA i : ℂ) - x)⁻¹ := by
      apply Finset.sum_congr rfl
      intro i _
      exact hfeq (descendingEigenvalues hA i) (hξ_bounds i).1 (hξ_bounds i).2
    rw [h_trace, h_int_esm, hsum_eq]
  have hweak_msc : Tendsto
      (fun n : ℕ => ∫ t : ℝ, f t ∂ (wignerESM ε n ω : Measure ℝ))
      atTop (𝓝 (semicircleStieltjesTransform x)) := by
    rwa [hμsc_f] at hweak_f
  exact (tendsto_congr' hevent_eq).2 hweak_msc
  /- @proof-region region.target-node.session.08dc4445160be9f1 end -/

end Statlib.Imported

