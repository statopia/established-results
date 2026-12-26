import Lean
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Vocabulary
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Base
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.ProvedNodes.Node_1177742720_7f3cf4cb_b22a1852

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
theorem gaussian_trace_common_shift_regularity_97949866 : ∀ (d m : ℕ) (hd : 0 < d) (hm : 0 < m)
    (u : Fin m → Support d) (hu : LinearIndependent ℝ u),
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (G : Ω → Support d),
        Measurable G → Measure.map G P = standardLaw d →
        let H : Support d → ℝ := fun g => ‖g‖ ^ 2 - (d : ℝ)
        let J : (Fin m → ℝ) → ℝ := fun b =>
          ∫ omega, ({x : Ω | ∀ j : Fin m, inner ℝ (u j) (G x) ≤ b j} : Set Ω).indicator
            (fun x => H (G x)) omega ∂P
        let D : (Fin m → ℝ) → ℝ := fun b =>
          ∑ j : Fin m, deriv (fun t : ℝ => J (Function.update b j t)) (b j)
        Integrable (fun omega : Ω => H (G omega)) P ∧
          (∀ (b : Fin m → ℝ) (j : Fin m),
            DifferentiableAt ℝ (fun t : ℝ => J (Function.update b j t)) (b j)) ∧
          Continuous J ∧ Continuous D ∧
          (∀ b : Fin m → ℝ, |D b| ≤ B) ∧
          (∀ (b : Fin m → ℝ) (v s : ℝ),
            HasDerivAt (fun t : ℝ => J (fun j : Fin m => b j + t * v))
              (v * D (fun j : Fin m => b j + s * v)) s) := by
  /- @proof-region region.target-node.session.1ce2264406548711 begin -/
  intro d m hd hm u hu
  let H : Support d → ℝ := fun g => ‖g‖ ^ 2 - (d : ℝ)
  let A : (Fin m → ℝ) → Set (Support d) :=
    fun b => {g | ∀ j, inner ℝ (u j) g ≤ b j}
  let F : (Fin m → ℝ) → ℝ := fun b => ∫ g, (A b).indicator H g ∂standardLaw d
  have hA (b : Fin m → ℝ) : MeasurableSet (A b) := by
    have he : A b = ⋂ j : Fin m, {g : Support d | inner ℝ (u j) g ≤ b j} := by
      ext g
      simp [A]
    rw [he]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le ((continuous_const.inner continuous_id).measurable) measurable_const
  obtain ⟨rho, hρcont, hρnonneg, hρlaw, hH, hW, hM⟩ :=
    standard_support_gaussian_trace_kernel_7f3cf4cb d hd
  let W : Support d → ℝ := fun x => H x * rho x
  change Integrable H (standardLaw d) at hH
  change ContDiff ℝ 1 W at hW
  change ∀ R : ℝ, 0 ≤ R → ∃ M : Support d → ℝ,
    (∀ y, 0 ≤ M y) ∧ Integrable M volume ∧
    ∀ y q, ‖q‖ ≤ R → |W (y + q)| ≤ M y ∧ ‖fderiv ℝ W (y + q)‖ ≤ M y at hM
  let T : Support d →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi (fun j => (innerSL ℝ) (u j))
  have hT (x : Support d) (j : Fin m) : T x j = inner ℝ (u j) x :=
    innerSL_apply_apply ℝ (u j) x
  let L := Fintype.linearCombination ℝ u
  have hL : Function.Injective L :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hu
  let Q : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := T.toLinearMap.comp L
  have hQ0 (a : Fin m → ℝ) (ha : Q a = 0) : a = 0 := by
    have ha' (j : Fin m) : inner ℝ (u j) (L a) = 0 := by
      change T (L a) j = 0
      exact congrFun ha j
    have hz : inner ℝ (L a) (L a) = 0 := calc
      inner ℝ (L a) (L a) = ∑ j, inner ℝ (a j • u j) (L a) := by
        conv_lhs => arg 2; change Fintype.linearCombination ℝ u a; rw [Fintype.linearCombination_apply]
        exact sum_inner Finset.univ (fun j => a j • u j) (L a)
      _ = 0 := by simp [real_inner_smul_left, ha']
    apply hL
    simpa only [map_zero] using inner_self_eq_zero.mp hz
  have hQ : Function.Surjective Q := LinearMap.injective_iff_surjective.mp (by
    intro a b hab
    apply sub_eq_zero.mp
    apply hQ0
    rw [map_sub, hab, sub_self])
  have hTs : Function.Surjective T := by
    intro b
    obtain ⟨a, ha⟩ := hQ b
    exact ⟨L a, ha⟩
  obtain ⟨R, hTR⟩ := T.exists_right_inverse_of_surjective (LinearMap.range_eq_top.mpr hTs)
  have hR (b : Fin m → ℝ) : T (R b) = b :=
    congrArg (fun f : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) => f b) hTR
  let μ : Measure (Support d) := volume.restrict (A 0)
  have hFvol (b : Fin m → ℝ) : F b = ∫ x, (A b).indicator W x ∂volume := by
    change (∫ x, (A b).indicator H x ∂standardLaw d) = _
    rw [hρlaw, integral_withDensity_eq_integral_toReal_smul hρcont.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ A b <;> simp [hx, W, ENNReal.toReal_ofReal (hρnonneg x), mul_comm]
  have htranslate (b : Fin m → ℝ) : F b = ∫ y, W (y + R b) ∂μ := by
    have he (y : Support d) : y + R b ∈ A b ↔ y ∈ A 0 := by
      change (∀ j, inner ℝ (u j) (y + R b) ≤ b j) ↔
        (∀ j, inner ℝ (u j) y ≤ 0)
      simp only [← hT, map_add, hR, Pi.add_apply, add_le_iff_nonpos_left]
    rw [hFvol, ← integral_add_right_eq_self ((A b).indicator W) (R b)]
    change _ = ∫ y in A 0, W (y + R b) ∂volume
    rw [← integral_indicator (hA 0)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      by_cases hy : y ∈ A 0
      · simp [hy, (he y).mpr hy]
      · have hny : y + R b ∉ A b := fun hx => hy ((he y).mp hx)
        simp [hy, hny]
  let K : (Fin m → ℝ) → Support d → (Fin m → ℝ) →L[ℝ] ℝ :=
    fun b y => (fderiv ℝ W (y + R b)).comp R
  let E : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ := fun b => ∫ y, K b y ∂μ
  have hWd := hW.differentiable one_ne_zero
  have hWdc := hW.continuous_fderiv one_ne_zero
  have hKx (b : Fin m → ℝ) : Continuous (K b) :=
    (hWdc.comp (continuous_id.add continuous_const)).clm_comp continuous_const
  have hKb (y : Support d) : Continuous (fun b => K b y) :=
    (hWdc.comp (continuous_const.add R.continuous)).clm_comp continuous_const
  have hWx (b : Fin m → ℝ) : Continuous (fun y : Support d => W (y + R b)) :=
    hW.continuous.comp (continuous_id.add continuous_const)
  have hKd (b : Fin m → ℝ) (y : Support d) :
      HasFDerivAt (fun z => W (y + R z)) (K b y) b := by
    have hi : HasFDerivAt (fun z => y + R z) R b := R.hasFDerivAt.const_add y
    exact (hWd (y + R b)).hasFDerivAt.comp b hi
  have hKbound (b : Fin m → ℝ) : ∃ (s : Set (Fin m → ℝ)) (M : Support d → ℝ),
      s ∈ nhds b ∧ (∀ y, 0 ≤ M y) ∧ Integrable M volume ∧
      ∀ z ∈ s, ∀ y, ‖W (y + R z)‖ ≤ M y ∧ ‖K z y‖ ≤ M y * ‖R‖ := by
    let r := ‖R b‖ + 1
    have hr : 0 ≤ r := by dsimp [r]; positivity
    obtain ⟨M, hMpos, hMi, hMq⟩ := hM r hr
    let s : Set (Fin m → ℝ) := R ⁻¹' Metric.ball 0 r
    have hs (z : Fin m → ℝ) : z ∈ s ↔ ‖R z‖ < r := by
      change dist (R z) 0 < r ↔ _
      rw [dist_zero_right]
    refine ⟨s, M, ?_, hMpos, hMi, ?_⟩
    · apply (Metric.isOpen_ball.preimage R.continuous).mem_nhds
      exact (hs b).mpr (by dsimp [r]; linarith)
    · intro z hz y
      obtain ⟨h1, h2⟩ := hMq y (R z) ((hs z).mp hz).le
      refine ⟨h1, ?_⟩
      calc
        ‖K z y‖ ≤ ‖fderiv ℝ W (y + R z)‖ * ‖R‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M y * ‖R‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hEd (b : Fin m → ℝ) : HasFDerivAt F (E b) b := by
    obtain ⟨s, M, hs, hMp, hMi, hMb⟩ := hKbound b
    have hWb : Integrable (fun y => W (y + R b)) μ :=
      hMi.restrict.mono (hWx b).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs (M y), abs_of_nonneg (hMp y)]
          exact (hMb b (mem_of_mem_nhds hs) y).1)
    have hI : HasFDerivAt (fun z => ∫ y, W (y + R z) ∂μ) (E b) b := by
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le
        (bound := fun y => M y * ‖R‖) hs
      · exact Filter.Eventually.of_forall fun z => (hWx z).aestronglyMeasurable
      · exact hWb
      · exact (hKx b).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun y z hz => (hMb z hz y).2
      · exact (hMi.mul_const _).restrict
      · exact Filter.Eventually.of_forall fun y z _ => hKd z y
    rwa [← funext htranslate] at hI
  have hEc : Continuous E := by
    rw [continuous_iff_continuousAt]
    intro b
    obtain ⟨s, M, hs, _, hMi, hMb⟩ := hKbound b
    apply continuousAt_of_dominated (bound := fun y => M y * ‖R‖)
    · exact Filter.Eventually.of_forall fun z => (hKx z).aestronglyMeasurable
    · exact Filter.Eventually.mono hs fun z hz =>
        Filter.Eventually.of_forall fun y => (hMb z hz y).2
    · exact (hMi.mul_const _).restrict
    · exact Filter.Eventually.of_forall fun y => (hKb y).continuousAt
  have hF : ∃ B : ℝ, 0 ≤ B ∧
      (∀ (b : Fin m → ℝ) (j : Fin m),
        DifferentiableAt ℝ (fun t : ℝ => F (Function.update b j t)) (b j)) ∧
      Continuous F ∧ Continuous (fun b : Fin m → ℝ =>
        ∑ j : Fin m, deriv (fun t : ℝ => F (Function.update b j t)) (b j)) ∧
      (∀ b : Fin m → ℝ,
        |∑ j : Fin m, deriv (fun t : ℝ => F (Function.update b j t)) (b j)| ≤ B) ∧
      (∀ (b : Fin m → ℝ) (v s : ℝ),
        HasDerivAt (fun t : ℝ => F (fun j : Fin m => b j + t * v))
          (v * ∑ j : Fin m, deriv (fun t : ℝ => F
            (Function.update (fun k : Fin m => b k + s * v) j t)) (b j + s * v)) s) := by
    let e : Fin m → Fin m → ℝ := fun j k => if k = j then 1 else 0
    have hcoord (b : Fin m → ℝ) (j : Fin m) :
        HasDerivAt (fun t : ℝ => F (Function.update b j t)) (E b (e j)) (b j) := by
      have hc : HasDerivAt (fun t : ℝ => Function.update b j t) (e j) (b j) := by
        apply hasDerivAt_pi.mpr
        intro k
        by_cases h : k = j
        · simpa [e, Function.update_apply, h] using hasDerivAt_id (b j)
        · simpa [e, Function.update_apply, h] using hasDerivAt_const (b j) (b k)
      have hu' : Function.update b j (b j) = b := by
        funext k
        by_cases h : k = j <;> simp [Function.update_apply, h]
      have hd' : HasFDerivAt F (E b) (Function.update b j (b j)) := hu'.symm ▸ hEd b
      exact hd'.comp_hasDerivAt (b j) hc
    have hD (b : Fin m → ℝ) :
        (∑ j : Fin m, deriv (fun t : ℝ => F (Function.update b j t)) (b j)) = E b 1 := by
      simp only [fun j => (hcoord b j).deriv, ← map_sum]
      congr 1
      funext k
      rw [Finset.sum_apply, Pi.one_apply, Finset.sum_eq_single k]
      · simp [e]
      · intro j _ hj
        simp [e, Ne.symm hj]
      · simp
    let N : Support d → ℝ := fun y => ‖(fderiv ℝ W y).comp R‖
    obtain ⟨M, hMp, hMi, hMb⟩ := hM 0 le_rfl
    have hNi : Integrable N volume := by
      have hc : Continuous N := (hWdc.clm_comp continuous_const).norm
      refine (hMi.mul_const ‖R‖).mono hc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      have hm' := (hMb y 0 (by simp)).2
      rw [add_zero] at hm'
      simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg ((fderiv ℝ W y).comp R)),
        abs_of_nonneg (mul_nonneg (hMp y) (norm_nonneg R)), N]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hm' (norm_nonneg R))
    let C : ℝ := ∫ y, N y ∂volume
    have hC : 0 ≤ C := integral_nonneg (fun y => norm_nonneg _)
    have hEb (b : Fin m → ℝ) : ‖E b‖ ≤ C := calc
      ‖E b‖ ≤ ∫ y, ‖K b y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, N (y + R b) ∂volume :=
        integral_mono_measure Measure.restrict_le_self
          (Filter.Eventually.of_forall fun y => norm_nonneg _) (hNi.comp_add_right (R b))
      _ = C := integral_add_right_eq_self N (R b)
    refine ⟨C * ‖(1 : Fin m → ℝ)‖, mul_nonneg hC (norm_nonneg _),
      fun b j => (hcoord b j).differentiableAt, ?_, ?_, ?_, ?_⟩
    · exact continuous_iff_continuousAt.mpr fun b => (hEd b).continuousAt
    · simpa only [hD] using (hEc.clm_apply (continuous_const : Continuous
        (fun _ : Fin m → ℝ => (1 : Fin m → ℝ))))
    · intro b
      rw [hD, ← Real.norm_eq_abs]
      exact ((E b).le_opNorm 1).trans (mul_le_mul_of_nonneg_right (hEb b) (norm_nonneg _))
    · intro b v s
      let p : ℝ → Fin m → ℝ := fun t j => b j + t * v
      have hp : HasDerivAt p (v • (1 : Fin m → ℝ)) s := by
        apply hasDerivAt_pi.mpr
        intro j
        simpa [p] using (((hasDerivAt_id s).mul_const v).const_add (b j))
      have h := (hEd (p s)).comp_hasDerivAt s hp
      change HasDerivAt (fun t => F (p t))
        (v * ∑ j : Fin m, deriv (fun t : ℝ => F (Function.update (p s) j t)) ((p s) j)) s
      simpa only [hD, map_smul, smul_eq_mul] using h
  obtain ⟨B, hB, hcoord, hcont, hcontD, hbound, hshift⟩ := hF
  refine ⟨B, hB, ?_⟩
  intro Ω _ P _ G hG hlaw
  dsimp only
  let J : (Fin m → ℝ) → ℝ := fun b =>
    ∫ x, (G ⁻¹' A b).indicator (fun x => H (G x)) x ∂P
  have hJ : J = F := by
    funext b
    have hi : AEStronglyMeasurable ((A b).indicator H) (Measure.map G P) := by
      rw [hlaw]
      exact (hH.indicator (hA b)).aestronglyMeasurable
    have ht := integral_map hG.aemeasurable hi
    rw [hlaw] at ht
    change (∫ x, (G ⁻¹' A b).indicator (fun x => H (G x)) x ∂P) =
      ∫ g, (A b).indicator H g ∂standardLaw d
    rw [ht]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      by_cases hx : G x ∈ A b
      · simp [hx]
      · simp [hx]
  have hHG : Integrable (fun x => H (G x)) P := by
    have ht : Integrable H (Measure.map G P) := hlaw.symm ▸ hH
    exact (integrable_map_measure ht.aestronglyMeasurable hG.aemeasurable).mp ht
  change Integrable (fun x => H (G x)) P ∧
      (∀ b j, DifferentiableAt ℝ (fun t : ℝ => J (Function.update b j t)) (b j)) ∧
      Continuous J ∧ Continuous (fun b : Fin m → ℝ =>
        ∑ j : Fin m, deriv (fun t : ℝ => J (Function.update b j t)) (b j)) ∧
      (∀ b : Fin m → ℝ,
        |∑ j : Fin m, deriv (fun t : ℝ => J (Function.update b j t)) (b j)| ≤ B) ∧
      (∀ (b : Fin m → ℝ) (v s : ℝ),
        HasDerivAt (fun t : ℝ => J (fun j : Fin m => b j + t * v))
          (v * ∑ j : Fin m, deriv (fun t : ℝ => J
            (Function.update (fun k : Fin m => b k + s * v) j t)) (b j + s * v)) s)
  rw [hJ]
  exact ⟨hHG, hcoord, hcont, hcontD, hbound, hshift⟩
  /- @proof-region region.target-node.session.1ce2264406548711 end -/

end

end Statlib.Imported

