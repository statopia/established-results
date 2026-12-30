import Lean
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Vocabulary
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Base
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.ProvedNodes.Node_3238277811_24de7e9f_a3e1dbb1
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.ProvedNodes.Node_336890878_0a586c8c_d5926fbe

namespace PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CLTTrial then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CLTTrial))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.CLTTrial

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem exact_contrast_variance_cefde677 : ∀ {S R : Type*} [DecidableEq S] [DecidableEq R]
    (arms : Finset (S × R)) (n : ℕ) (hn : 2 ≤ n)
    (size : CLTArm arms → ℕ)
    (hsizePos : ∀ g : CLTArm arms, 0 < size g)
    (hsizeSum : (∑ g : CLTArm arms, size g) = n)
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (alloc : Ω → Fin n → CLTArm arms)
    (halloc : @Measurable Ω (Fin n → CLTArm arms) _ ⊤ alloc)
    (hcomplete : by
      classical
      let valid : (Fin n → CLTArm arms) → Prop :=
        fun gamma => ∀ g : CLTArm arms, (assigned gamma g).card = size g
      exact ∀ gamma : Fin n → CLTArm arms,
        P.toMeasure.real {ω : Ω | alloc ω = gamma} =
          if valid gamma then ((Finset.univ.filter valid).card : ℝ)⁻¹ else 0)
    (Y : Ω → Fin n → ℝ) (hY : Measurable Y)
    (L : Fin n → CLTArm arms → ProbabilityMeasure ℝ)
    (B : ℝ) (hB : 0 < B)
    (hbounded : ∀ (i : Fin n) (g : CLTArm arms),
      (L i g).toMeasure (Icc (-B) B) = 1)
    (hproduct : ∀ gamma : Fin n → CLTArm arms,
      0 < P.toMeasure.real {ω : Ω | alloc ω = gamma} →
      Measure.map Y (ProbabilityTheory.cond P.toMeasure {ω : Ω | alloc ω = gamma}) =
        Measure.pi (fun i : Fin n => (L i (gamma i)).toMeasure))
    (c : CLTArm arms → ℝ),
    let mu := fun (g : CLTArm arms) (i : Fin n) => ∫ y : ℝ, y ∂(L i g).toMeasure
    let v := fun (g : CLTArm arms) (i : Fin n) =>
      ProbabilityTheory.variance (fun y : ℝ => y) (L i g).toMeasure
    let tauHat := fun ω : Ω =>
      ∑ g : CLTArm arms, c g * ((∑ i ∈ assigned (alloc ω) g, Y ω i) / (size g : ℝ))
    let tau := ∑ g : CLTArm arms, c g * cltPopMean (mu g)
    let tauUnit := fun i : Fin n => ∑ g : CLTArm arms, c g * mu g i
    let sU := cltPopCov tauUnit tauUnit
    let D := fun ω : Ω =>
      (∑ g : CLTArm arms, c g * ((∑ i ∈ assigned (alloc ω) g, mu g i) / (size g : ℝ))) - tau
    let Q := fun ω : Ω => tauHat ω - tau - D ω
    let vA := (∑ g : CLTArm arms,
      (c g) ^ (2 : ℕ) / (size g : ℝ) * cltPopCov (mu g) (mu g)) - sU / (n : ℝ)
    let vQ := fun gamma : Fin n → CLTArm arms =>
      ∑ g : CLTArm arms, (c g) ^ (2 : ℕ) / (size g : ℝ) ^ (2 : ℕ) *
        (∑ i ∈ assigned gamma g, v g i)
    let vQbar := ∑ g : CLTArm arms, (c g) ^ (2 : ℕ) / (size g : ℝ) * cltPopMean (v g)
    (∀ ω : Ω, tauHat ω - tau = D ω + Q ω) ∧
    (∫ ω, D ω ∂P.toMeasure) = 0 ∧
    (∀ gamma : Fin n → CLTArm arms,
      0 < P.toMeasure.real {ω : Ω | alloc ω = gamma} →
      let fiber := ProbabilityTheory.cond P.toMeasure {ω : Ω | alloc ω = gamma}
      (∫ ω, Q ω ∂fiber) = 0 ∧ (∫ ω, (Q ω) ^ (2 : ℕ) ∂fiber) = vQ gamma) ∧
    (∫ ω, (D ω) ^ (2 : ℕ) ∂P.toMeasure) = vA ∧
    (∫ ω, (Q ω) ^ (2 : ℕ) ∂P.toMeasure) = vQbar ∧
    (∫ ω, D ω * Q ω ∂P.toMeasure) = 0 ∧
    (∫ ω, tauHat ω ∂P.toMeasure) = tau ∧
    ProbabilityTheory.variance tauHat P.toMeasure = vA + vQbar ∧
    sU = ∑ g : CLTArm arms, ∑ h : CLTArm arms, c g * c h * cltPopCov (mu g) (mu h) := by
  /- @proof-region region.target-node.session.c4319162f8805346 begin -/
  classical
  intro S R _ _ arms n hn size hsizePos hsizeSum Ω _ P alloc halloc hcomplete
    Y hY L B hB hbounded hproduct c mu v tauHat tau tauUnit sU D Q vA vQ vQbar
  let G := CLTArm arms
  let H (x : G → Fin n → ℝ) (g : G) (ω : Ω) :=
    (∑ i ∈ assigned (alloc ω) g, x g i) / (size g : ℝ)
  have hHm (x : G → Fin n → ℝ) (g : G) :
      (∫ ω, H x g ω ∂P.toMeasure) = cltPopMean (x g) :=
    (fixed_array_randomization_0a586c8c arms n hn size hsizePos hsizeSum
      P alloc halloc hcomplete x).1 g
  have hHcov (g h : G) :
      covariance (H mu g) (H mu h) P.toMeasure =
        (if g = h then cltPopCov (mu g) (mu g) / (size g : ℝ) else 0) -
          cltPopCov (mu g) (mu h) / (n : ℝ) :=
    (fixed_array_randomization_0a586c8c arms n hn size hsizePos hsizeSum
      P alloc halloc hcomplete mu).2 g h
  have hcomp (F : (Fin n → G) → ℝ) : Measurable (F ∘ alloc) := by
    letI : MeasurableSpace (Fin n → G) := ⊤
    letI : MeasurableSingletonClass (Fin n → G) := ⟨fun _ => trivial⟩
    exact (measurable_of_finite F).comp halloc
  have hsplit (ω : Ω) : tauHat ω - tau = D ω + Q ω := by
    change tauHat ω - tau = D ω + (tauHat ω - tau - D ω)
    ring
  have hpopMean : cltPopMean tauUnit = ∑ g : G, c g * cltPopMean (mu g) := by
    simp only [cltPopMean, tauUnit, Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hcenter (i : Fin n) : tauUnit i - cltPopMean tauUnit =
      ∑ g : G, c g * (mu g i - cltPopMean (mu g)) := by
    rw [hpopMean]
    simp only [tauUnit, mul_sub, Finset.sum_sub_distrib]
    rfl
  have hSU : sU = ∑ g : G, ∑ h : G, c g * c h * cltPopCov (mu g) (mu h) := by
    change cltPopCov tauUnit tauUnit = _
    unfold cltPopCov
    simp only [hcenter, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro i _
    ring
  let E (γ : Fin n → G) : Set Ω := {ω | alloc ω = γ}
  let C (γ : Fin n → G) := cond P.toMeasure (E γ)
  have hE (γ : Fin n → G) : MeasurableSet (E γ) := by
    change @MeasurableSet Ω _ (alloc ⁻¹' {γ})
    exact halloc (t := {γ}) (by trivial)
  have hCE (γ : Fin n → G) : ∀ᵐ ω ∂C γ, ω ∈ E γ := by
    change ∀ᵐ ω ∂(P.toMeasure (E γ))⁻¹ • P.toMeasure.restrict (E γ), ω ∈ E γ
    exact Measure.ae_smul_measure (ae_restrict_mem (hE γ)) _
  have hregroup (γ : Fin n → G) (f : G → Fin n → ℝ) :
      (∑ g : G, ∑ i ∈ assigned γ g, f g i) = ∑ i : Fin n, f (γ i) i := by
    calc
      _ = ∑ g : G, ∑ i ∈ assigned γ g, f (γ i) i := by
        apply Finset.sum_congr rfl
        intro g _
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : γ i = g := (Finset.mem_filter.mp hi).2
        rw [hi']
      _ = _ := by
        simpa [assigned] using Finset.sum_fiberwise_eq_sum_filter Finset.univ Finset.univ γ
          (fun i => f (γ i) i)
  let a (γ : Fin n → G) (i : Fin n) := c (γ i) / (size (γ i) : ℝ)
  let F (γ : Fin n → G) (z : Fin n → ℝ) :=
    ∑ i : Fin n, a γ i * (z i - mu (γ i) i)
  have hFm (γ : Fin n → G) : Measurable (F γ) := by
    apply Finset.measurable_sum
    intro i _
    exact measurable_const.mul ((measurable_pi_apply i).sub measurable_const)
  have hQF (γ : Fin n → G) (ω : Ω) (hω : alloc ω = γ) : Q ω = F γ (Y ω) := by
    dsimp only [Q, D, tauHat, F, a]
    rw [hω, ← hregroup γ (fun g i => (c g / (size g : ℝ)) * (Y ω i - mu g i))]
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    have hh (x : Fin n → ℝ) :
        (∑ g : G, ∑ i ∈ assigned γ g, c g * (x i * (↑(size g) : ℝ)⁻¹)) =
        ∑ g : G, ∑ i ∈ assigned γ g, c g * (↑(size g) : ℝ)⁻¹ * x i := by
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hh (Y ω)]
    have hh' :
        (∑ g : G, ∑ i ∈ assigned γ g, c g * (mu g i * (↑(size g) : ℝ)⁻¹)) =
        ∑ g : G, ∑ i ∈ assigned γ g, c g * (↑(size g) : ℝ)⁻¹ * mu g i := by
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hh']
    ring
  have hQv (γ : Fin n → G) : (∑ i : Fin n, (a γ i)^2 * v (γ i) i) = vQ γ := by
    rw [← hregroup γ (fun g i => (c g / (size g : ℝ)) ^ 2 * v g i)]
    simp only [vQ, div_pow, Finset.mul_sum]
    rfl
  have hbox : MeasurableSet {z : Fin n → ℝ | ∀ i : Fin n, z i ∈ Icc (-B) B} := by
    have heq : {z : Fin n → ℝ | ∀ i : Fin n, z i ∈ Icc (-B) B} =
        ⋂ i : Fin n, (fun z : Fin n → ℝ => z i) ⁻¹' Icc (-B) B := by
      ext z
      simp
    rw [heq]
    exact MeasurableSet.iInter (fun i => (measurable_pi_apply i) measurableSet_Icc)
  have hfiber (γ : Fin n → G) (hp : 0 < P.toMeasure.real (E γ)) :
      (∀ᵐ ω ∂C γ, ∀ i : Fin n, Y ω i ∈ Icc (-B) B) ∧
      (∫ ω, Q ω ∂C γ) = 0 ∧ (∫ ω, (Q ω)^2 ∂C γ) = vQ γ := by
    have hm : Measure.map Y (C γ) = Measure.pi (fun i => (L i (γ i)).toMeasure) :=
      hproduct γ hp
    have hh := centered_product_weighted_moments_24de7e9f n B hB
      (fun i => L i (γ i)) (fun i => hbounded i (γ i)) (a γ)
    have heq : Q =ᶠ[ae (C γ)] fun ω => F γ (Y ω) := by
      filter_upwards [hCE γ] with ω hω
      exact hQF γ ω hω
    refine ⟨(ae_map_iff hY.aemeasurable hbox).mp (hm.symm ▸ hh.1), ?_, ?_⟩
    · rw [integral_congr_ae heq, ← integral_map hY.aemeasurable (hFm γ).aestronglyMeasurable, hm]
      exact hh.2.1
    · have heq2 : (fun ω => (Q ω)^2) =ᶠ[ae (C γ)] fun ω => (F γ (Y ω))^2 := by
        filter_upwards [heq] with ω hw
        rw [hw]
      have hmap := integral_map (μ := C γ) hY.aemeasurable
        ((hFm γ).pow_const 2).aestronglyMeasurable
      rw [integral_congr_ae heq2, ← hmap, hm, ← hQv]
      exact hh.2.2
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro γ δ hne
    refine Set.disjoint_left.mpr ?_
    intro ω hγ hδ
    exact hne ((show alloc ω = γ from hγ).symm.trans hδ)
  have hcover : (⋃ γ : Fin n → G, E γ) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    exact Set.mem_iUnion.mpr ⟨alloc ω, rfl⟩
  have hpart : P.toMeasure = Measure.sum (fun γ => P.toMeasure.restrict (E γ)) := by
    have hh := Measure.restrict_iUnion (μ := P.toMeasure) hdisj hE
    simpa [hcover] using hh
  have hrestrict (γ : Fin n → G) : P.toMeasure.restrict (E γ) = P.toMeasure (E γ) • C γ := by
    by_cases hz : P.toMeasure (E γ) = 0
    · rw [hz, zero_smul]
      exact Measure.restrict_eq_zero.mpr hz
    · change _ = P.toMeasure (E γ) • ((P.toMeasure (E γ))⁻¹ • P.toMeasure.restrict (E γ))
      rw [smul_smul, ENNReal.mul_inv_cancel hz (measure_ne_top _ _), one_smul]
  have hIntPart (f : Ω → ℝ) (hf : Integrable f P.toMeasure) :
      (∫ ω, f ω ∂P.toMeasure) = ∑ γ : Fin n → G,
        P.toMeasure.real (E γ) * (∫ ω, f ω ∂C γ) := by
    calc
      _ = ∫ ω, f ω ∂(∑ γ : Fin n → G, P.toMeasure.restrict (E γ)) := by
        rw [← Measure.sum_fintype, ← hpart]
      _ = ∑ γ : Fin n → G, ∫ ω, f ω ∂P.toMeasure.restrict (E γ) :=
        integral_finset_sum_measure (fun γ _ => hf.mono_measure Measure.restrict_le_self)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro γ _
        rw [hrestrict γ, integral_smul_measure]
        rfl
  have hhat (ω : Ω) : tauHat ω = ∑ i : Fin n, a (alloc ω) i * Y ω i := by
    rw [← hregroup (alloc ω) (fun g i => c g / (size g : ℝ) * Y ω i)]
    dsimp only [tauHat]
    apply Finset.sum_congr rfl
    intro g _
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hhatM : Measurable tauHat := by
    rw [show tauHat = (fun ω => ∑ i : Fin n, a (alloc ω) i * Y ω i) from funext hhat]
    apply Finset.measurable_sum
    intro i _
    exact (hcomp (fun γ => a γ i)).mul ((measurable_pi_apply i).comp hY)
  let d (γ : Fin n → G) :=
    (∑ g : G, c g * ((∑ i ∈ assigned γ g, mu g i) / (size g : ℝ))) - tau
  have hDM : Measurable D := hcomp d
  have hQM : Measurable Q := (hhatM.sub measurable_const).sub hDM
  have hnonneg (γ : Fin n → G) : 0 ≤ P.toMeasure.real (E γ) := measureReal_nonneg
  have hboxP : ∀ᵐ ω ∂P.toMeasure, ∀ i : Fin n, Y ω i ∈ Icc (-B) B := by
    have hbad : MeasurableSet {ω : Ω | ¬ ∀ i : Fin n, Y ω i ∈ Icc (-B) B} :=
      (hY hbox).compl
    rw [ae_iff, hpart, Measure.sum_apply _ hbad]
    have hz (γ : Fin n → G) : P.toMeasure.restrict (E γ) {ω | ¬ ∀ i : Fin n, Y ω i ∈ Icc (-B) B} = 0 := by
      by_cases hp : 0 < P.toMeasure.real (E γ)
      · rw [hrestrict, Measure.smul_apply, ae_iff.mp (hfiber γ hp).1]
        simp
      · have hr : P.toMeasure.real (E γ) = 0 := le_antisymm (le_of_not_gt hp) (hnonneg γ)
        have he := (measureReal_eq_zero_iff (measure_ne_top P.toMeasure (E γ))).mp hr
        rw [Measure.restrict_eq_zero.mpr he]
        rfl
    simp only [hz, tsum_zero]
  have hboundedAlloc (f : (Fin n → G) → ℝ) :
      ∀ ω, ‖f (alloc ω)‖ ≤ ∑ γ : Fin n → G, ‖f γ‖ := by
    intro ω
    exact Finset.single_le_sum (f := fun γ => ‖f γ‖) (fun γ _ => norm_nonneg (f γ))
      (Finset.mem_univ (alloc ω))
  have hIntAlloc (f : (Fin n → G) → ℝ) : Integrable (f ∘ alloc) P.toMeasure :=
    Integrable.of_bound (hcomp f).aestronglyMeasurable _ (Filter.Eventually.of_forall (hboundedAlloc f))
  have hDI : Integrable D P.toMeasure := hIntAlloc d
  have hD2I : Integrable (fun ω => (D ω)^2) P.toMeasure := hIntAlloc (fun γ => (d γ)^2)
  have hhatBound : ∀ᵐ ω ∂P.toMeasure, ‖tauHat ω‖ ≤ ∑ i : Fin n, (∑ γ : Fin n → G, ‖a γ i‖) * B := by
    filter_upwards [hboxP] with ω hω
    rw [Real.norm_eq_abs, hhat]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact mul_le_mul (hboundedAlloc (fun γ => a γ i) ω)
      (by simpa [Real.norm_eq_abs, abs_le] using hω i) (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hhatI : Integrable tauHat P.toMeasure := Integrable.of_bound hhatM.aestronglyMeasurable _ hhatBound
  have hQI : Integrable Q P.toMeasure := (hhatI.sub (by exact integrable_const tau)).sub hDI
  have hQBound : ∀ᵐ ω ∂P.toMeasure, ‖Q ω‖ ≤
      (∑ i : Fin n, (∑ γ : Fin n → G, ‖a γ i‖) * B) + ‖tau‖ + (∑ γ : Fin n → G, ‖d γ‖) := by
    filter_upwards [hhatBound] with ω hω
    change ‖tauHat ω - tau - d (alloc ω)‖ ≤ _
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hω le_rfl))
      (hboundedAlloc d ω))
  have hQ2I : Integrable (fun ω => (Q ω)^2) P.toMeasure := by
    simpa only [pow_two] using hQI.bdd_mul hQM.aestronglyMeasurable hQBound
  have hDQI : Integrable (fun ω => D ω * Q ω) P.toMeasure :=
    hQI.bdd_mul hDM.aestronglyMeasurable (Filter.Eventually.of_forall (hboundedAlloc d))
  have hIntFiberConst (f : (Fin n → G) → ℝ) (γ : Fin n → G)
      (hp : 0 < P.toMeasure.real (E γ)) : (∫ ω, f (alloc ω) ∂C γ) = f γ := by
    have heq : (fun ω => f (alloc ω)) =ᶠ[ae (C γ)] fun _ => f γ := by
      filter_upwards [hCE γ] with ω hω
      rw [show alloc ω = γ from hω]
    have hnz : P.toMeasure (E γ) ≠ 0 := by
      intro hz
      change 0 < (P.toMeasure (E γ)).toReal at hp
      simp [hz] at hp
    have hmass : C γ Set.univ = 1 := by
      change cond P.toMeasure (E γ) Set.univ = 1
      rw [cond_apply (hE γ), Set.inter_univ, mul_comm,
        ENNReal.mul_inv_cancel hnz (measure_ne_top _ _)]
    rw [integral_congr_ae heq, integral_const]
    change (C γ Set.univ).toReal • f γ = f γ
    simp [hmass]
  have hzeroFiber (f : Ω → ℝ) (hf : Integrable f P.toMeasure)
      (hz : ∀ γ : Fin n → G, 0 < P.toMeasure.real (E γ) → (∫ ω, f ω ∂C γ) = 0) :
      (∫ ω, f ω ∂P.toMeasure) = 0 := by
    rw [hIntPart f hf]
    apply Finset.sum_eq_zero
    intro γ _
    by_cases hp : 0 < P.toMeasure.real (E γ)
    · rw [hz γ hp, mul_zero]
    · rw [le_antisymm (le_of_not_gt hp) (hnonneg γ), zero_mul]
  have hQmean : (∫ ω, Q ω ∂P.toMeasure) = 0 :=
    hzeroFiber Q hQI (fun γ hp => (hfiber γ hp).2.1)
  have hDQ : (∫ ω, D ω * Q ω ∂P.toMeasure) = 0 := by
    apply hzeroFiber _ hDQI
    intro γ hp
    have heq : (fun ω => D ω * Q ω) =ᶠ[ae (C γ)] fun ω => d γ * Q ω := by
      filter_upwards [hCE γ] with ω hω
      change d (alloc ω) * Q ω = d γ * Q ω
      rw [show alloc ω = γ from hω]
    rw [integral_congr_ae heq, integral_const_mul, (hfiber γ hp).2.1, mul_zero]
  have hQ2eq : (∫ ω, (Q ω)^2 ∂P.toMeasure) = ∫ ω, vQ (alloc ω) ∂P.toMeasure := by
    have hi : Integrable (fun ω => vQ (alloc ω)) P.toMeasure := hIntAlloc vQ
    rw [hIntPart _ hQ2I, hIntPart _ hi]
    apply Finset.sum_congr rfl
    intro γ _
    by_cases hp : 0 < P.toMeasure.real (E γ)
    · rw [(hfiber γ hp).2.2, hIntFiberConst vQ γ hp]
    · rw [le_antisymm (le_of_not_gt hp) (hnonneg γ), zero_mul, zero_mul]
  have hQavg (ω : Ω) : vQ (alloc ω) = ∑ g : G, (c g)^2 / (size g : ℝ) * H v g ω := by
    dsimp only [vQ, H]
    apply Finset.sum_congr rfl
    intro g _
    ring
  have hQ2 : (∫ ω, (Q ω)^2 ∂P.toMeasure) = vQbar := by
    rw [hQ2eq]
    simp_rw [hQavg]
    have hi (g : G) : Integrable (fun ω => (c g)^2 / (size g : ℝ) * H v g ω) P.toMeasure :=
      (hIntAlloc (fun γ => (∑ i ∈ assigned γ g, v g i) / (size g : ℝ))).const_mul _
    rw [integral_finset_sum _ (fun g _ => hi g)]
    simp only [integral_const_mul, hHm, vQbar]
    rfl
  let T (g : G) (ω : Ω) := c g * (H mu g ω - cltPopMean (mu g))
  have hTD (ω : Ω) : D ω = ∑ g : G, T g ω := by
    simp only [D, H, tau, T, mul_sub, Finset.sum_sub_distrib]
    rfl
  have hTi (g : G) : Integrable (T g) P.toMeasure :=
    hIntAlloc (fun γ => c g * ((∑ i ∈ assigned γ g, mu g i) / (size g : ℝ) - cltPopMean (mu g)))
  have hHi (g : G) : Integrable (H mu g) P.toMeasure :=
    hIntAlloc (fun γ => (∑ i ∈ assigned γ g, mu g i) / (size g : ℝ))
  have hDmean : (∫ ω, D ω ∂P.toMeasure) = 0 := by
    simp_rw [hTD]
    rw [integral_finset_sum _ (fun g _ => hTi g)]
    apply Finset.sum_eq_zero
    intro g _
    dsimp only [T]
    rw [integral_const_mul, integral_sub (hHi g) (integrable_const _), hHm,
      integral_const, measureReal_univ_eq_one, one_smul, sub_self, mul_zero]
  have hhatMean : (∫ ω, tauHat ω ∂P.toMeasure) = tau := by
    have hh : tauHat = fun ω => tau + (D ω + Q ω) := by
      funext ω
      linarith [hsplit ω]
    have hi : Integrable (fun ω => D ω + Q ω) P.toMeasure := hDI.add hQI
    rw [hh, integral_add (integrable_const _) hi, integral_add hDI hQI,
      integral_const, measureReal_univ_eq_one, one_smul, hDmean, hQmean]
    ring
  have hTTi (g h : G) : Integrable (fun ω => T g ω * T h ω) P.toMeasure :=
    hIntAlloc (fun γ =>
      (c g * ((∑ i ∈ assigned γ g, mu g i) / (size g : ℝ) - cltPopMean (mu g))) *
      (c h * ((∑ i ∈ assigned γ h, mu h i) / (size h : ℝ) - cltPopMean (mu h))))
  have hTT (g h : G) : (∫ ω, T g ω * T h ω ∂P.toMeasure) =
      c g * c h * covariance (H mu g) (H mu h) P.toMeasure := by
    have heq (ω : Ω) : T g ω * T h ω =
        (c g * c h) * ((H mu g ω - cltPopMean (mu g)) * (H mu h ω - cltPopMean (mu h))) := by
      dsimp only [T]
      ring
    simp_rw [heq, integral_const_mul]
    unfold covariance
    rw [hHm, hHm]
  have hD2 : (∫ ω, (D ω)^2 ∂P.toMeasure) = vA := by
    have hexp (ω : Ω) : (D ω)^2 = ∑ g : G, ∑ h : G, T g ω * T h ω := by
      rw [hTD, pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    have hi (g : G) : Integrable (fun ω => ∑ h : G, T g ω * T h ω) P.toMeasure :=
      hIntAlloc (fun γ => ∑ h : G,
        (c g * ((∑ i ∈ assigned γ g, mu g i) / (size g : ℝ) - cltPopMean (mu g))) *
        (c h * ((∑ i ∈ assigned γ h, mu h i) / (size h : ℝ) - cltPopMean (mu h))))
    simp_rw [hexp]
    rw [integral_finset_sum _ (fun g _ => hi g)]
    have hrow (g : G) :
        (∫ ω, ∑ h : G, T g ω * T h ω ∂P.toMeasure) =
        (c g)^2 / (size g : ℝ) * cltPopCov (mu g) (mu g) -
        (∑ h : G, c g * c h * cltPopCov (mu g) (mu h)) / (n : ℝ) := by
      rw [integral_finset_sum _ (fun h _ => hTTi g h)]
      have ht (h : G) : (∫ ω, T g ω * T h ω ∂P.toMeasure) =
          (if g = h then (c g)^2 / (size g : ℝ) * cltPopCov (mu g) (mu g) else 0) -
          (c g * c h * cltPopCov (mu g) (mu h)) / (n : ℝ) := by
        rw [hTT, hHcov]
        by_cases he : g = h
        · subst h
          simp only [if_true]
          ring
        · simp only [if_neg he]
          ring
      simp only [ht, Finset.sum_sub_distrib, Finset.sum_div]
      rw [Finset.sum_ite_eq (Finset.univ : Finset G) g
        (fun _ => (c g)^2 / (size g : ℝ) * cltPopCov (mu g) (mu g)),
        if_pos (Finset.mem_univ g)] <;> rfl
    simp_rw [hrow]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← hSU] <;> rfl
  have hvar : ProbabilityTheory.variance tauHat P.toMeasure = vA + vQbar := by
    rw [variance_eq_integral hhatM.aemeasurable, hhatMean]
    have hexp (ω : Ω) : (tauHat ω - tau)^2 = ((D ω)^2 + 2 * (D ω * Q ω)) + (Q ω)^2 := by
      rw [hsplit]
      ring
    have hi : Integrable (fun ω => 2 * (D ω * Q ω)) P.toMeasure := hDQI.const_mul 2
    have hj : Integrable (fun ω => (D ω)^2 + 2 * (D ω * Q ω)) P.toMeasure := hD2I.add hi
    simp_rw [hexp]
    rw [integral_add hj hQ2I, integral_add hD2I hi, integral_const_mul, hD2, hDQ, hQ2]
    ring
  exact ⟨hsplit, hDmean, fun γ hp => (hfiber γ hp).2, hD2, hQ2, hDQ, hhatMean, hvar, hSU⟩
  /- @proof-region region.target-node.session.c4319162f8805346 end -/

end

end Statlib.Imported

