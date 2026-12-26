import Lean
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Vocabulary
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Base
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.ProvedNodes.Node_1685858414_785ae696_abe4ae35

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
theorem gaussian_boundary_regular_positive_ba801c43 : ∀ (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (u : Fin m → Support r) (hu : ∀ j : Fin m, ‖u j‖ = 1)
    (hli : LinearIndependent ℝ u),
    let F (b : Fin m → ℝ) : ℝ := (standardLaw r).real (region u b 0)
    let F1 (j : Fin m) (b : Fin m → ℝ) : ℝ :=
      deriv (fun t : ℝ => F (Function.update b j t)) (b j)
    let F2 (j l : Fin m) (b : Fin m → ℝ) : ℝ :=
      deriv (fun t : ℝ => F1 j (Function.update b l t)) (b l)
    (∀ j : Fin m,
      (∀ b : Fin m → ℝ,
        HasDerivAt (fun t : ℝ => F (Function.update b j t)) (F1 j b) (b j)) ∧
      Continuous (F1 j) ∧ (∀ b : Fin m → ℝ, 0 ≤ F1 j b)) ∧
    (∀ j l : Fin m, j < l →
      (∀ b : Fin m → ℝ,
        HasDerivAt (fun t : ℝ => F1 j (Function.update b l t)) (F2 j l b) (b l)) ∧
      Continuous (F2 j l) ∧ (∀ b : Fin m → ℝ, 0 ≤ F2 j l b)) := by
  /- @proof-region region.target-node.session.457dde995c42e3ca begin -/
  intro m r hm hr u hu hli
  let F (b : Fin m → ℝ) : ℝ := (standardLaw r).real (region u b 0)
  let F1 (j : Fin m) (b : Fin m → ℝ) : ℝ :=
    deriv (fun t : ℝ => F (Function.update b j t)) (b j)
  let F2 (j l : Fin m) (b : Fin m → ℝ) : ℝ :=
    deriv (fun t : ℝ => F1 j (Function.update b l t)) (b l)
  change (∀ j, (∀ b, HasDerivAt (fun t => F (Function.update b j t)) (F1 j b) (b j)) ∧
      Continuous (F1 j) ∧ (∀ b, 0 ≤ F1 j b)) ∧
    (∀ j l, j < l → (∀ b, HasDerivAt (fun t => F1 j (Function.update b l t))
      (F2 j l b) (b l)) ∧ Continuous (F2 j l) ∧ (∀ b, 0 ≤ F2 j l b))
  let S : Set (Support r) := region u (fun _ => 0) 0
  have hS : MeasurableSet S := by
    change MeasurableSet {x | ∀ j : Fin m, Inner.inner ℝ (u j) x ≤ (0 : ℝ) + 0}
    simp only [zero_add]
    have he : {x : Support r | ∀ j : Fin m, Inner.inner ℝ (u j) x ≤ 0} =
        ⋂ j : Fin m, {x : Support r | Inner.inner ℝ (u j) x ≤ 0} := by
      ext x
      simp
    rw [he]
    apply MeasurableSet.iInter
    intro j
    have hc : Continuous (fun x : Support r => Inner.inner ℝ (u j) x) := by fun_prop
    exact hc.measurable measurableSet_Iic
  have hSmoothShift : ContDiff ℝ 2
      (fun v : Support r => (standardLaw r).real ((fun x : Support r => x - v) ⁻¹' S)) :=
    standard_law_translated_set_cont_diff_two_785ae696 r S hS
  let A : Support r →ₗ[ℝ] (Fin m → ℝ) :=
    LinearMap.pi (fun j => (innerSL ℝ (u j)).toLinearMap)
  have hA (x : Support r) (j : Fin m) : A x j = Inner.inner ℝ (u j) x := by
    exact (LinearMap.pi_apply _ _ _).trans (innerSL_apply ℝ _ _)
  let B : (Fin m → ℝ) →ₗ[ℝ] Support r :=
    { toFun := fun b => ∑ j, b j • u j
      map_add' := by
        intro b c
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a b
        simp [Finset.smul_sum, smul_smul] }
  have hGram : Function.Injective (A.comp B) := by
    intro b c hbc
    let d := b - c
    have hd : (A.comp B) d = 0 := by
      change (A.comp B) (b - c) = 0
      rw [map_sub, hbc, sub_self]
    have hp (j : Fin m) : Inner.inner ℝ (u j) (B d) = 0 := by
      rw [← hA]
      exact congrFun hd j
    have hBd : B d = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      calc
        Inner.inner ℝ (B d) (B d) = ∑ j, d j * Inner.inner ℝ (u j) (B d) := by
          conv_lhs => change Inner.inner ℝ (∑ j, d j • u j) (B d)
          simp only [sum_inner, real_inner_smul_left]
        _ = 0 := by simp [hp]
    have hdj (j : Fin m) : d j = 0 :=
      (linearIndependent_iff'.mp hli) Finset.univ d hBd j (Finset.mem_univ j)
    funext j
    exact sub_eq_zero.mp (hdj j)
  have hAs : Function.Surjective A := by
    intro b
    obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.mp hGram b
    exact ⟨B c, hc⟩
  obtain ⟨R, hR⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hAs)
  let T := R.toContinuousLinearMap
  have hT (b : Fin m → ℝ) (j : Fin m) : Inner.inner ℝ (u j) (T b) = b j := by
    rw [← hA]
    exact congrArg (fun L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) => L b j) hR
  have hSmooth : ContDiff ℝ 2 F := by
    have he : F = (fun v : Support r => (standardLaw r).real
        ((fun x : Support r => x - v) ⁻¹' S)) ∘ T := by
      funext b
      change (standardLaw r).real (region u b 0) =
        (standardLaw r).real {x : Support r | x - T b ∈ S}
      congr 1
      ext x
      change (∀ j : Fin m, Inner.inner ℝ (u j) x ≤ b j + 0) ↔
        (∀ j : Fin m, Inner.inner ℝ (u j) (x - T b) ≤ (0 : ℝ) + 0)
      simp [inner_sub_right, hT]
    rw [he]
    exact hSmoothShift.comp T.contDiff
  let e (j : Fin m) : Fin m → ℝ := Function.update (fun _ => 0) j 1
  have hUpdate (j : Fin m) (b : Fin m → ℝ) :
      HasDerivAt (fun t => Function.update b j t) (e j) (b j) := by
    have heq : (fun t : ℝ => Function.update b j t) =
        (fun t : ℝ => b + (t - b j) • e j) := by
      funext t i
      by_cases hi : i = j
      · subst i
        simp [e]
      · simp [e, Function.update_of_ne hi]
    rw [heq]
    simpa using ((((hasDerivAt_id (b j)).sub_const (b j)).smul_const (e j)).const_add b)
  have hCoord {G : (Fin m → ℝ) → ℝ} (hG : Differentiable ℝ G)
      (j : Fin m) (b : Fin m → ℝ) : HasDerivAt
      (fun t => G (Function.update b j t)) ((fderiv ℝ G b) (e j)) (b j) := by
    have hg := (hG b).hasFDerivAt
    have hb : Function.update b j (b j) = b := Function.update_eq_self j b
    rw [← hb] at hg
    have h := hg.comp_hasDerivAt (b j) (hUpdate j b)
    simpa only [Function.comp_apply, Function.update_eq_self] using h
  have hD1 (j : Fin m) (b : Fin m → ℝ) :
      HasDerivAt (fun t => F (Function.update b j t)) (F1 j b) (b j) := by
    have h := hCoord (hSmooth.differentiable (by norm_num)) j b
    change HasDerivAt _ (deriv (fun t => F (Function.update b j t)) (b j)) _
    rw [h.deriv]
    exact h
  have hC1 (j : Fin m) : ContDiff ℝ 1 (F1 j) := by
    have heq : F1 j = fun b => (fderiv ℝ F b) (e j) := by
      funext b
      exact (hCoord (hSmooth.differentiable (by norm_num)) j b).deriv
    rw [heq]
    have h := hSmooth.contDiff_fderiv_apply (m := 1) (by norm_num)
    exact h.comp (contDiff_id.prodMk contDiff_const)
  have hD2 (j l : Fin m) (b : Fin m → ℝ) :
      HasDerivAt (fun t => F1 j (Function.update b l t)) (F2 j l b) (b l) := by
    have h := hCoord ((hC1 j).differentiable (by norm_num)) l b
    change HasDerivAt _ (deriv (fun t => F1 j (Function.update b l t)) (b l)) _
    rw [h.deriv]
    exact h
  have hC2 (j l : Fin m) : Continuous (F2 j l) := by
    have heq : F2 j l = fun b => (fderiv ℝ (F1 j) b) (e l) := by
      funext b
      exact (hCoord ((hC1 j).differentiable (by norm_num)) l b).deriv
    rw [heq]
    have h := (hC1 j).contDiff_fderiv_apply (m := 0) (by norm_num)
    exact (h.comp (contDiff_id.prodMk contDiff_const)).continuous
  have hProb : IsProbabilityMeasure (standardLaw r) := by
    letI : IsProbabilityMeasure
        (_root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r) := by
      unfold _root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi
        _root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardReal
      infer_instance
    unfold standardLaw
    exact Measure.isProbabilityMeasure_map (EuclideanSpace.measurableEquiv (Fin r)).symm.measurable.aemeasurable
  letI : IsProbabilityMeasure (standardLaw r) := hProb
  have hMeas (b : Fin m → ℝ) : MeasurableSet (region u b 0) := by
    have he : region u b 0 =
        ⋂ j : Fin m, {x : Support r | Inner.inner ℝ (u j) x ≤ b j + 0} := by
      ext x
      simp [region]
    rw [he]
    apply MeasurableSet.iInter
    intro j
    have hc : Continuous (fun x : Support r => Inner.inner ℝ (u j) x) := by fun_prop
    exact hc.measurable measurableSet_Iic
  have hIncl {b c : Fin m → ℝ} (h : ∀ i, b i ≤ c i) : region u b 0 ⊆ region u c 0 := by
    intro x hx i
    simpa only [add_zero] using (le_trans (by simpa only [add_zero] using hx i) (h i))
  have hUpdateIncl (j : Fin m) (b : Fin m → ℝ) {s t : ℝ} (hst : s ≤ t) :
      region u (Function.update b j s) 0 ⊆ region u (Function.update b j t) 0 := by
    apply hIncl
    intro i
    by_cases hi : i = j
    · subst i
      simpa using hst
    · simp [Function.update_of_ne hi]
  have hMon (j : Fin m) (b : Fin m → ℝ) : Monotone (fun t => F (Function.update b j t)) := by
    intro s t hst
    exact measureReal_mono (hUpdateIncl j b hst) (measure_ne_top _ _)
  have hStrip (b : Fin m → ℝ) (j : Fin m) (s t : ℝ) (x : Support r) :
      x ∈ region u (Function.update b j t) 0 \ region u (Function.update b j s) 0 ↔
        x ∈ region u (Function.update b j t) 0 ∧ s < Inner.inner ℝ (u j) x := by
    change (_ ∧ x ∉ region u (Function.update b j s) 0) ↔ _
    constructor
    · rintro ⟨ht, hs⟩
      refine ⟨ht, lt_of_not_ge (fun hn => hs ?_)⟩
      intro i
      by_cases hi : i = j
      · subst i
        simpa using hn
      · simpa only [Function.update_of_ne hi] using ht i
    · rintro ⟨ht, hs⟩
      refine ⟨ht, fun hn => (not_le_of_gt hs) ?_⟩
      simpa using hn j
  have hIncr (j l : Fin m) (hjl : j ≠ l) (b : Fin m → ℝ) {s t : ℝ} (hst : s ≤ t) :
      Monotone (fun q => F (Function.update (Function.update b l t) j q) -
        F (Function.update (Function.update b l s) j q)) := by
    intro a c hac
    let b₁ := Function.update b l s
    let b₂ := Function.update b l t
    have hd (v : Fin m → ℝ) : F (Function.update v j c) - F (Function.update v j a) =
        (standardLaw r).real (region u (Function.update v j c) 0 \ region u (Function.update v j a) 0) := by
      symm
      exact measureReal_diff (hUpdateIncl j v hac) (hMeas _) (measure_ne_top _ _)
    have hi : region u (Function.update b₁ j c) 0 \ region u (Function.update b₁ j a) 0 ⊆
        region u (Function.update b₂ j c) 0 \ region u (Function.update b₂ j a) 0 := by
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := (hStrip b₁ j a c x).mp hx
      apply (hStrip b₂ j a c x).mpr
      refine ⟨?_, hx₂⟩
      dsimp only [b₁, b₂] at hx₁ ⊢
      rw [← Function.update_comm hjl c t b]
      rw [← Function.update_comm hjl c s b] at hx₁
      exact hUpdateIncl l (Function.update b j c) hst hx₁
    have hv := measureReal_mono (μ := standardLaw r) hi (measure_ne_top _ _)
    rw [← hd b₁, ← hd b₂] at hv
    change F (Function.update b₂ j a) - F (Function.update b₁ j a) ≤
      F (Function.update b₂ j c) - F (Function.update b₁ j c)
    linarith
  have hMon1 (j l : Fin m) (hjl : j ≠ l) (b : Fin m → ℝ) :
      Monotone (fun t => F1 j (Function.update b l t)) := by
    intro s t hst
    let b₁ := Function.update b l s
    let b₂ := Function.update b l t
    have h₁ : HasDerivAt (fun q => F (Function.update b₁ j q)) (F1 j b₁) (b j) := by
      simpa only [b₁, Function.update_of_ne hjl] using hD1 j b₁
    have h₂ : HasDerivAt (fun q => F (Function.update b₂ j q)) (F1 j b₂) (b j) := by
      simpa only [b₂, Function.update_of_ne hjl] using hD1 j b₂
    have hn := (hIncr j l hjl b hst).deriv_nonneg (x := b j)
    change 0 ≤ deriv ((fun q => F (Function.update b₂ j q)) -
      (fun q => F (Function.update b₁ j q))) (b j) at hn
    rw [(h₂.sub h₁).deriv] at hn
    exact sub_nonneg.mp hn
  exact ⟨fun j => ⟨hD1 j, (hC1 j).continuous, fun b => (hMon j b).deriv_nonneg⟩,
    fun j l hjl => ⟨hD2 j l, hC2 j l, fun b => (hMon1 j l hjl.ne b).deriv_nonneg⟩⟩
  /- @proof-region region.target-node.session.457dde995c42e3ca end -/

end

end Statlib.Imported

