import Lean
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Vocabulary
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Base
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.ProvedNodes.Node_1976828130_dc979086_5bc3f0cc
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.ProvedNodes.Node_350263499_44fc25e0_f2b02d96
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.ProvedNodes.Node_3535924877_2185d297_07c5b084
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.ProvedNodes.Node_3895808333_83c4dc10_de22ac52
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.ProvedNodes.Node_57289756_a1d67dca_2675d294

namespace PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f




open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
open _root_.PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
noncomputable section

set_option autoImplicit false in
theorem conditional_measurement_cf_6c7b4b69 : ∀ {S R : Type*} [DecidableEq S] [DecidableEq R]
    {arms : Finset (S × R)}
    {Y : ℕ → R → Type*} [∀ (k : ℕ) (r : R), Fintype (Y k r)]
    {Ω : ℕ → Type*} [∀ k : ℕ, MeasurableSpace (Ω k)]
    (n : ℕ → ℕ) (hnTwo : ∀ k : ℕ, 2 ≤ n k) (hn : Tendsto n atTop atTop)
    (size : ℕ → ATEArm arms → ℕ)
    (hsizePos : ∀ (k : ℕ) (g : ATEArm arms), 0 < size k g)
    (hsizeSum : ∀ k : ℕ, (∑ g : ATEArm arms, size k g) = n k)
    (pi : ATEArm arms → ℝ)
    (hpi : ∀ g : ATEArm arms, 0 < pi g ∧
      Tendsto (fun k : ℕ => (size k g : ℝ) / (n k : ℝ)) atTop (𝓝 (pi g)))
    (trial : (k : ℕ) → ATETrial arms (Y k) (n k) (Ω k))
    (hcomplete : ∀ k : ℕ, (trial k).completeRandomization (size k))
    (hconsistent : ∀ k : ℕ, (trial k).quantumConsistency)
    (hrandomized : ∀ k : ℕ, (trial k).randomizedAssignment)
    (hindep : ∀ k : ℕ, (trial k).conditionallyIndependent)
    (b : (k : ℕ) → (g : ATEArm arms) → Y k g.val.2 → ℝ)
    (c : ATEArm arms → ℝ)
    (hbounded : ∃ B : ℝ, 0 < B ∧ ∀ (k : ℕ) (i : Fin (n k)) (g : ATEArm arms),
      ∀ᵐ ω ∂(trial k).law.toMeasure, |b k g ((trial k).potential i g ω)| ≤ B)
    (q : ℝ) (hq : 0 ≤ q),
    let Allocation := fun k : ℕ => Fin (n k) → ATEArm arms
    letI : ∀ k : ℕ, MeasurableSpace (Allocation k) := fun _ => ⊤
    let P := fun k : ℕ => (trial k).law.toMeasure
    let A : (k : ℕ) → Measure (Allocation k) :=
      fun k => Measure.map (trial k).alloc (P k)
    let fiber := fun (k : ℕ) (gamma : Allocation k) =>
      ProbabilityTheory.cond (P k) ((trial k).allocEvent gamma)
    let W := fun (k : ℕ) (i : Fin (n k)) (ω : Ω k) => (trial k).score (b k) ω i
    let p := fun (k : ℕ) (i : Fin (n k)) (g : ATEArm arms) (y : Y k g.val.2) =>
      (P k).real ((trial k).potentialEvent i g y)
    let mu := fun (k : ℕ) (g : ATEArm arms) (i : Fin (n k)) =>
      ateWeightedMean (p k i g) (b k g)
    let Q := fun (k : ℕ) (ω : Ω k) => ∑ i : Fin (n k),
      (c ((trial k).alloc ω i) / (size k ((trial k).alloc ω i) : ℝ)) *
        (W k i ω - mu k ((trial k).alloc ω i) i)
    let VQ := fun (k : ℕ) (gamma : Allocation k) =>
      ProbabilityTheory.variance (Q k) (fiber k gamma)
    Tendsto (fun k : ℕ => (n k : ℝ) * (∫ gamma, VQ k gamma ∂(A k))) atTop (𝓝 q) →
    ∀ t : ℝ, Tendsto (fun k : ℕ => ∫ gamma,
      ‖(∫ ω, Complex.exp (Complex.I * ((t * Real.sqrt (n k : ℝ) * Q k ω : ℝ) : ℂ))
          ∂(fiber k gamma)) - Complex.exp ((-(t ^ (2 : ℕ) * q) / 2 : ℝ) : ℂ)‖ ∂(A k))
      atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.be72902afbaf1e9e begin -/
  classical
  intro S R _ _ arms Y _ Ω _ n hnTwo hn size hsizePos hsizeSum pi hpi trial
    hcomplete hconsistent hrandomized hindep b c hbounded q hq
  let Allocation := fun k : ℕ => Fin (n k) → ATEArm arms
  letI : ∀ k : ℕ, MeasurableSpace (Allocation k) := fun _ => ⊤
  let P := fun k => (trial k).law.toMeasure
  let A := fun k => Measure.map (trial k).alloc (P k)
  let fiber := fun (k : ℕ) (gamma : Allocation k) => cond (P k) ((trial k).allocEvent gamma)
  let W := fun (k : ℕ) (i : Fin (n k)) (ω : Ω k) => (trial k).score (b k) ω i
  let p := fun (k : ℕ) (i : Fin (n k)) (g : ATEArm arms) (y : Y k g.val.2) =>
    (P k).real ((trial k).potentialEvent i g y)
  let mu := fun (k : ℕ) (g : ATEArm arms) (i : Fin (n k)) => ateWeightedMean (p k i g) (b k g)
  let Q := fun (k : ℕ) (ω : Ω k) => ∑ i : Fin (n k),
    (c ((trial k).alloc ω i) / (size k ((trial k).alloc ω i) : ℝ)) *
      (W k i ω - mu k ((trial k).alloc ω i) i)
  let VQ := fun (k : ℕ) (gamma : Allocation k) => variance (Q k) (fiber k gamma)
  change Tendsto (fun k : ℕ => (n k : ℝ) * (∫ gamma, VQ k gamma ∂(A k))) atTop (𝓝 q) →
    ∀ t : ℝ, Tendsto (fun k : ℕ => ∫ gamma,
      ‖(∫ ω, Complex.exp (Complex.I * ((t * Real.sqrt (n k : ℝ) * Q k ω : ℝ) : ℂ))
          ∂(fiber k gamma)) - Complex.exp ((-(t ^ 2 * q) / 2 : ℝ) : ℂ)‖ ∂(A k))
      atTop (𝓝 (0 : ℝ))
  intro hV t
  obtain ⟨B, hB, hbound⟩ := hbounded
  let v := fun (k : ℕ) (g : ATEArm arms) (i : Fin (n k)) =>
    ateWeightedVar (p k i g) (b k g)
  let valid := fun (k : ℕ) (gamma : Allocation k) =>
    ∀ g : ATEArm arms, (ATETrial.assigned gamma g).card = size k g
  have hLaws := fun k => trial_fiber_laws_83c4dc10 (trial k) (size k) (hsizePos k)
    (hsizeSum k) (hcomplete k) (hconsistent k) (hrandomized k) (hindep k) (b k)
  have hRow := fun k => row_contrast_variance_2185d297 (hnTwo k) (trial k) (size k)
    (hsizePos k) (hsizeSum k) (hcomplete k) (hconsistent k) (hrandomized k) (hindep k) (b k) c
  have hBounds := fun k => (hLaws k).2.2.2.2.1 B hB.le (hbound k)
  have hPot : ∀ k g i, |mu k g i| ≤ B ∧ 0 ≤ v k g i ∧ v k g i ≤ B ^ 2 :=
    fun k g i => (hBounds k).2 i g
  have hFiber : ∀ k gamma, valid k gamma →
      IsProbabilityMeasure (fiber k gamma) ∧
      fiber k gamma ((trial k).allocEvent gamma) = 1 ∧
      iIndepFun (W k) (fiber k gamma) ∧
      (∀ i, (∫ ω, W k i ω ∂(fiber k gamma)) = mu k (gamma i) i ∧
        variance (W k i) (fiber k gamma) = v k (gamma i) i) ∧
      (∀ i, ∀ᵐ ω ∂(fiber k gamma), |W k i ω| ≤ B) := by
    intro k gamma hg
    have hm : gamma ∈ @Finset.filter (Allocation k) (valid k) (Classical.decPred (valid k))
        Finset.univ := (@Finset.mem_filter (Allocation k) (valid k)
          (Classical.decPred (valid k)) Finset.univ gamma).mpr ⟨Finset.mem_univ _, hg⟩
    have h := (hLaws k).2.2.2.1 gamma hm
    exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2, (hBounds k).1 gamma hm⟩
  have hnPos : ∀ k, 0 < (n k : ℝ) := by
    intro k
    exact_mod_cast (show 0 < n k from lt_of_lt_of_le (by decide) (hnTwo k))
  have hmPos : ∀ k g, 0 < (size k g : ℝ) := by
    intro k g
    exact_mod_cast hsizePos k g
  have hAlloc : ∀ k, Measurable (trial k).alloc := by
    intro k
    let Record := Σ g : ATEArm arms, Y k g.val.2
    have he : @Measurable (Fin (n k) → Record) (Allocation k) ⊤ ⊤ (fun r i => (r i).1) :=
      fun _ _ => MeasurableSpace.measurableSet_top
    exact he.comp (trial k).measurableRecord
  letI (k : ℕ) : IsProbabilityMeasure (P k) := by dsimp [P]; infer_instance
  letI (k : ℕ) : IsProbabilityMeasure (A k) :=
    Measure.isProbabilityMeasure_map (hAlloc k).aemeasurable
  have hValidAE : ∀ k, ∀ᵐ gamma ∂(A k), valid k gamma := by
    intro k
    have hs : (A k) {gamma | ¬valid k gamma} = 0 := by
      rw [Statlib.Causal.SCM.measure_eq_sum_singletons]
      apply Finset.sum_eq_zero
      intro gamma _
      by_cases hg : valid k gamma
      · simp [Set.indicator_of_notMem, hg]
      · have hnot : ¬ 0 < (A k).real {gamma} := by
          intro hh
          have hm := ((hLaws k).1 gamma).mp hh
          apply hg
          exact ((@Finset.mem_filter (Allocation k) (valid k)
            (Classical.decPred (valid k)) Finset.univ gamma).mp hm).2
        have hz : (A k).real {gamma} = 0 := le_antisymm (le_of_not_gt hnot) (by positivity)
        rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz, zero_mul]
    exact ae_iff.mpr hs
  have hScore : ∀ k i, Measurable (W k i) := by
    intro k i
    let Record := Σ g : ATEArm arms, Y k g.val.2
    have he : @Measurable (Fin (n k) → Record) ℝ ⊤ _
        (fun r => b k (r i).1 (r i).2) := fun _ _ => MeasurableSpace.measurableSet_top
    exact he.comp (trial k).measurableRecord
  have hAllocAE : ∀ k gamma, valid k gamma →
      ∀ᵐ ω ∂(fiber k gamma), (trial k).alloc ω = gamma := by
    intro k gamma hg
    letI := (hFiber k gamma hg).1
    have hm : MeasurableSet ((trial k).allocEvent gamma) := by
      change MeasurableSet ((trial k).alloc ⁻¹' {gamma})
      exact hAlloc k (by simp)
    rw [ae_iff]
    change fiber k gamma ((trial k).allocEvent gamma)ᶜ = 0
    rw [measure_compl hm (measure_ne_top _ _), (hFiber k gamma hg).2.1,
      IsProbabilityMeasure.measure_univ, tsub_self]
  have hFrac : ∀ᶠ k in atTop, ∀ g, pi g / 2 ≤ (size k g : ℝ) / (n k : ℝ) := by
    apply Filter.eventually_all.mpr
    intro g
    have hh : pi g / 2 < pi g := by linarith [(hpi g).1]
    filter_upwards [(hpi g).2.eventually (lt_mem_nhds hh)] with k hk
    exact hk.le
  have hnReal : Tendsto (fun k => (n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hnSqrt : Tendsto (fun k => Real.sqrt (n k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hnReal
  let C : ℝ := 4 * B * ∑ g : ATEArm arms, |c g| / pi g
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ =>
      div_nonneg (abs_nonneg _) (hpi g).1.le)
  let δ := fun k => C / Real.sqrt (n k : ℝ)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hnSqrt).const_mul C
  let scale := fun (k : ℕ) (g : ATEArm arms) =>
    Real.sqrt (n k : ℝ) * (c g / (size k g : ℝ))
  let X := fun (k : ℕ) (gamma : Allocation k) (i : Fin (n k)) (ω : Ω k) =>
    scale k (gamma i) * (W k i ω - mu k (gamma i) i)
  have hδnonneg : ∀ k, 0 ≤ δ k := fun k => div_nonneg hC (Real.sqrt_nonneg _)
  have hScale : ∀ᶠ k in atTop, ∀ g, |scale k g| * (2 * B) ≤ δ k := by
    filter_upwards [hFrac] with k hk g
    have hr := Real.sqrt_pos.2 (hnPos k)
    have hs := Real.sq_sqrt (hnPos k).le
    have hlow := (le_div_iff₀ (hnPos k)).mp (hk g)
    have hc : |c g| / pi g ≤ ∑ h : ATEArm arms, |c h| / pi h :=
      Finset.single_le_sum (f := fun h => |c h| / pi h)
        (fun h _ => div_nonneg (abs_nonneg _) (hpi h).1.le) (Finset.mem_univ g)
    dsimp [scale, δ]
    rw [abs_mul, abs_div, abs_of_pos hr, abs_of_pos (hmPos k g)]
    apply (le_div_iff₀ hr).mpr
    calc
      Real.sqrt (n k : ℝ) * (|c g| / (size k g : ℝ)) * (2 * B) *
          Real.sqrt (n k : ℝ) = (n k : ℝ) * (|c g| / (size k g : ℝ)) * (2 * B) := by
            calc
              _ = (Real.sqrt (n k : ℝ)) ^ 2 * (|c g| / (size k g : ℝ)) * (2 * B) := by ring
              _ = _ := by rw [hs]
      _ ≤ (4 * B) * (|c g| / pi g) := by
        have hp := (hpi g).1
        have hm := hmPos k g
        have hh := mul_le_mul_of_nonneg_right hlow (show 0 ≤ 4 * B * |c g| by positivity)
        apply (le_of_mul_le_mul_right ?_ (show 0 < (size k g : ℝ) * pi g from mul_pos hm hp))
        convert hh using 1 <;> field_simp <;> ring
      _ ≤ C := mul_le_mul_of_nonneg_left hc (by positivity)
  have hXMeas : ∀ k gamma i, Measurable (X k gamma i) := by
    intro k gamma i
    exact measurable_const.mul ((hScore k i).sub measurable_const)
  have hXIndep : ∀ k gamma, valid k gamma → iIndepFun (X k gamma) (fiber k gamma) := by
    intro k gamma hg
    exact (hFiber k gamma hg).2.2.1.comp
      (fun i x => scale k (gamma i) * (x - mu k (gamma i) i))
      (fun i => measurable_const.mul (measurable_id.sub measurable_const))
  have hXMean : ∀ k gamma, valid k gamma → ∀ i,
      (∫ ω, X k gamma i ω ∂(fiber k gamma)) = 0 := by
    intro k gamma hg i
    letI := (hFiber k gamma hg).1
    have hw : Integrable (W k i) (fiber k gamma) :=
      Integrable.of_bound (hScore k i).aestronglyMeasurable B (by
        simpa only [Real.norm_eq_abs] using (hFiber k gamma hg).2.2.2.2 i)
    dsimp only [X]
    rw [integral_const_mul, integral_sub hw (integrable_const _),
      ((hFiber k gamma hg).2.2.2.1 i).1]
    simp
  have hXBound : ∀ᶠ k in atTop, ∀ gamma, valid k gamma → ∀ i,
      ∀ᵐ ω ∂(fiber k gamma), |X k gamma i ω| ≤ δ k := by
    filter_upwards [hScale] with k hk gamma hg i
    filter_upwards [(hFiber k gamma hg).2.2.2.2 i] with ω hw
    dsimp only [X]
    rw [abs_mul]
    calc
      _ ≤ |scale k (gamma i)| * (2 * B) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have h := abs_sub_le (W k i ω) 0 (mu k (gamma i) i)
        rw [sub_zero, zero_sub, abs_neg] at h
        linarith [(hPot k (gamma i) i).1]
      _ ≤ δ k := hk _
  let U := fun k (gamma : Allocation k) => (n k : ℝ) * VQ k gamma
  let meanU := fun k => (n k : ℝ) * (∫ gamma, VQ k gamma ∂(A k))
  let H := fun k (g : ATEArm arms) (gamma : Allocation k) =>
    (∑ i : Fin (n k), (if gamma i = g then (1 : ℝ) else 0) * v k g i) / (size k g : ℝ)
  let d := fun k (g : ATEArm arms) => (n k : ℝ) * (c g ^ 2 / (size k g : ℝ))
  have hU : ∀ k gamma, valid k gamma → U k gamma = ∑ g, d k g * H k g gamma := by
    intro k gamma hg
    have he := (hRow k).2.2.2.2.2.2.1 gamma hg
    change VQ k gamma = _ at he
    dsimp only [U, d, H]
    rw [he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    have hm := (hmPos k g).ne'
    dsimp only
    field_simp <;> ring
  have hMeanU : ∀ k, meanU k = ∑ g, d k g * atePopMean (v k g) := by
    intro k
    have he := (hRow k).2.2.2.2.2.2.2.1
    change (∫ gamma, VQ k gamma ∂(A k)) = _ at he
    rw [show meanU k = (n k : ℝ) * (∫ gamma, VQ k gamma ∂(A k)) from rfl, he,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    dsimp only [d, v]
    rw [mul_assoc]
  have hSecond : ∀ k gamma, valid k gamma →
      (∑ i, ∫ ω, (X k gamma i ω) ^ 2 ∂(fiber k gamma)) = U k gamma := by
    intro k gamma hg
    have hi (i : Fin (n k)) : (∫ ω, (X k gamma i ω) ^ 2 ∂(fiber k gamma)) =
        scale k (gamma i) ^ 2 * v k (gamma i) i := by
      have hw := (hFiber k gamma hg).2.2.2.1 i
      rw [← hw.2, variance_eq_integral (hScore k i).aemeasurable, hw.1]
      simp only [X, mul_pow, integral_const_mul]
    have he := (hRow k).2.2.2.2.2.2.1 gamma hg
    change VQ k gamma = _ at he
    calc
      _ = (n k : ℝ) * ∑ i : Fin (n k), (c (gamma i) / (size k (gamma i) : ℝ)) ^ 2 *
          v k (gamma i) i := by
        simp only [hi, scale, mul_pow, Real.sq_sqrt (hnPos k).le, Finset.mul_sum, mul_assoc]
      _ = U k gamma := by
        unfold U
        apply congrArg (fun x : ℝ => (n k : ℝ) * x)
        rw [he]
        dsimp only
        simp only [Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (ATEArm arms)))]
        apply Finset.sum_congr rfl
        intro i _
        rw [show (∑ g : ATEArm arms, c g ^ 2 / (size k g : ℝ) ^ 2 *
            ((if gamma i = g then (1 : ℝ) else 0) * v k g i)) =
            ∑ g : ATEArm arms, if gamma i = g then c g ^ 2 / (size k g : ℝ) ^ 2 * v k g i else 0 by
          apply Finset.sum_congr rfl
          intro g _
          split_ifs <;> simp]
        simp [div_pow, v]
  let F := fun k (gamma : Allocation k) => ∫ ω,
    Complex.exp (Complex.I * ((t * Real.sqrt (n k : ℝ) * Q k ω : ℝ) : ℂ)) ∂(fiber k gamma)
  let G := fun x : ℝ => Complex.exp ((-(t ^ 2 * x) / 2 : ℝ) : ℂ)
  let K := fun k => |t| ^ 3 * δ k / 6 + t ^ 4 * δ k ^ 2 / 8
  have hK : Tendsto K atTop (𝓝 0) := by
    have h₁ := (hδ.const_mul (|t| ^ 3)).div_const 6
    have h₂ := ((hδ.pow 2).const_mul (t ^ 4)).div_const 8
    simpa [K] using h₁.add h₂
  have hApprox : ∀ᶠ k in atTop, ∀ᵐ gamma ∂(A k), ‖F k gamma - G (U k gamma)‖ ≤ K k * U k gamma := by
    filter_upwards [hXBound] with k hk
    filter_upwards [hValidAE k] with gamma hg
    letI := (hFiber k gamma hg).1
    have he := bounded_independent_cf_error_44fc25e0 (fiber k gamma) (X k gamma)
      (hXMeas k gamma) (hXIndep k gamma hg) (δ k) (hδnonneg k) (hk gamma hg)
      (hXMean k gamma hg) t
    dsimp only at he
    rw [hSecond k gamma hg] at he
    have hF : F k gamma = ∫ ω, Complex.exp
        (Complex.I * (t : ℂ) * ((∑ i, X k gamma i ω : ℝ) : ℂ)) ∂(fiber k gamma) := by
      apply integral_congr_ae
      filter_upwards [hAllocAE k gamma hg] with ω hω
      have hsum : (∑ i, X k gamma i ω) = Real.sqrt (n k : ℝ) * Q k ω := by
        simp [X, scale, Q, hω, Finset.mul_sum, mul_assoc]
      rw [hsum]
      push_cast
      ring_nf
    rw [hF]
    simpa only [G, K, neg_mul] using he
  have hUniform : ∀ k, A k = uniformOn {gamma : Allocation k | valid k gamma} := by
    intro k
    let s : Finset (Allocation k) := Finset.univ.filter (valid k)
    have hset : (↑s : Set (Allocation k)) = {gamma | valid k gamma} := by
      ext gamma
      simp [s]
    have hs (gamma : Allocation k) : (A k).real {gamma} =
        if valid k gamma then (s.card : ℝ)⁻¹ else 0 := by
      have he := hcomplete k gamma
      change (P k).real ((trial k).allocEvent gamma) = _ at he
      have hmap : (A k).real {gamma} = (P k).real ((trial k).allocEvent gamma) := by
        simp only [measureReal_def, A, Measure.map_apply (hAlloc k) (measurableSet_singleton _)]
        rfl
      rw [hmap]
      split_ifs at he ⊢ with hg
      · convert he using 2
      · exact he
    have hsingle (gamma : Allocation k) : A k {gamma} =
        uniformOn {gamma : Allocation k | valid k gamma} {gamma} := by
      have he : uniformOn {gamma : Allocation k | valid k gamma} {gamma} =
          if valid k gamma then (s.card : ENNReal)⁻¹ else 0 := by
        unfold uniformOn ProbabilityTheory.cond
        rw [Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton _),
          ← hset, Measure.count_apply_finset]
        by_cases hg : valid k gamma
        · rw [if_pos hg]
          have hi : ({gamma} : Set (Allocation k)) ∩ (↑s : Set (Allocation k)) = {gamma} := by
            rw [hset]
            ext a
            simp only [mem_inter_iff, mem_singleton_iff, mem_setOf_eq]
            exact ⟨And.left, fun h => ⟨h, h ▸ hg⟩⟩
          rw [hi, Measure.count_singleton]
          simp
        · rw [if_neg hg]
          have hi : ({gamma} : Set (Allocation k)) ∩ (↑s : Set (Allocation k)) = ∅ := by
            rw [hset]
            ext a
            simp only [mem_inter_iff, mem_singleton_iff, mem_setOf_eq, mem_empty_iff_false, iff_false]
            rintro ⟨rfl, hh⟩
            exact hg hh
          simp [hi]
      have hne : (uniformOn {gamma : Allocation k | valid k gamma} {gamma}) ≠ ⊤ := by
        rw [he]
        split_ifs with hg
        · have hm : gamma ∈ s := by simp [s, hg]
          simp [show s.card ≠ 0 from Nat.ne_of_gt (Finset.card_pos.mpr ⟨gamma, hm⟩)]
        · simp
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (A k) _) hne).mp
      rw [← measureReal_def, hs, he]
      split_ifs <;> simp [ENNReal.toReal_inv]
    ext E hE
    rw [Statlib.Causal.SCM.measure_eq_sum_singletons (A k),
      Statlib.Causal.SCM.measure_eq_sum_singletons (uniformOn _)]
    exact Finset.sum_congr rfl (fun gamma _ => by rw [hsingle gamma])
  have hMom (k : ℕ) := fixed_allocation_moments_a1d67dca arms (n k) (hnTwo k) (size k)
    (hsizePos k) (hsizeSum k) (⟨A k, inferInstance⟩ : ProbabilityMeasure (Allocation k))
    (hUniform k) (v k)
  have hHmean : ∀ k g, (∫ gamma, H k g gamma ∂(A k)) = atePopMean (v k g) :=
    fun k g => (hMom k).2.1 g
  have hHvar : ∀ k g, variance (H k g) (A k) =
      (1 / (size k g : ℝ) - 1 / (n k : ℝ)) * atePopCov (v k g) (v k g) := by
    intro k g
    have hm : Measurable (H k g) := fun _ _ => MeasurableSpace.measurableSet_top
    rw [← covariance_self hm.aemeasurable]
    have he := (hMom k).2.2 g g
    change covariance (H k g) (H k g) (A k) = _ at he
    simpa only [if_pos rfl] using he
  have hD (g : ATEArm arms) : Tendsto (fun k => d k g) atTop (𝓝 (c g ^ 2 / pi g)) := by
    have hh := tendsto_const_nhds.div (hpi g).2 (hpi g).1.ne'
      (f := fun _ : ℕ => c g ^ 2)
    have he : (fun k => d k g) = (fun k => c g ^ 2 / ((size k g : ℝ) / (n k : ℝ))) := by
      funext k
      dsimp only [d]
      have hm := (hmPos k g).ne'
      have hn₀ := (hnPos k).ne'
      field_simp <;> ring
    rw [he]
    exact hh
  have hInvSize (g : ATEArm arms) : Tendsto (fun k => 1 / (size k g : ℝ)) atTop (𝓝 0) := by
    have hInvN : Tendsto (fun k => (n k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hnReal
    have hRatio := (hpi g).2.inv₀ (hpi g).1.ne'
    have hh := hInvN.mul hRatio
    rw [zero_mul] at hh
    have he : (fun k => 1 / (size k g : ℝ)) =
        (fun k => (n k : ℝ)⁻¹ * ((size k g : ℝ) / (n k : ℝ))⁻¹) := by
      funext k
      have hm := (hmPos k g).ne'
      have hn₀ := (hnPos k).ne'
      field_simp
    rw [he]
    exact hh
  have hPopVar : ∀ k g, 0 ≤ atePopCov (v k g) (v k g) ∧
      atePopCov (v k g) (v k g) ≤ 2 * B ^ 4 := by
    intro k g
    have hn2 : 2 ≤ (n k : ℝ) := by exact_mod_cast hnTwo k
    have hn1 : 0 < (n k : ℝ) - 1 := by linarith
    have hs₀ : 0 ≤ ∑ i : Fin (n k), v k g i :=
      Finset.sum_nonneg fun i _ => (hPot k g i).2.1
    have hs₁ : (∑ i : Fin (n k), v k g i) ≤ (n k : ℝ) * B ^ 2 := by
      calc
        _ ≤ ∑ _i : Fin (n k), B ^ 2 := Finset.sum_le_sum fun i _ => (hPot k g i).2.2
        _ = _ := by simp
    have hm : 0 ≤ atePopMean (v k g) ∧ atePopMean (v k g) ≤ B ^ 2 := by
      change 0 ≤ (∑ i, v k g i) / (n k : ℝ) ∧ (∑ i, v k g i) / (n k : ℝ) ≤ B ^ 2
      exact ⟨div_nonneg hs₀ (hnPos k).le, (div_le_iff₀ (hnPos k)).mpr (by simpa [mul_comm] using hs₁)⟩
    have hs : (∑ i : Fin (n k), (v k g i - atePopMean (v k g)) ^ 2) ≤ (n k : ℝ) * B ^ 4 := by
      calc
        _ ≤ ∑ _i : Fin (n k), B ^ 4 := by
          apply Finset.sum_le_sum
          intro i _
          have hi := (hPot k g i).2
          have ha : |v k g i - atePopMean (v k g)| ≤ B ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hh := pow_le_pow_left₀ (abs_nonneg _) ha 2
          rwa [sq_abs, show (B ^ 2) ^ 2 = B ^ 4 by ring] at hh
        _ = _ := by simp
    change 0 ≤ (∑ i, (v k g i - atePopMean (v k g)) * (v k g i - atePopMean (v k g))) / ((n k : ℝ) - 1) ∧ _
    unfold atePopCov
    simp only [← sq]
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) hn1.le, (div_le_iff₀ hn1).mpr ?_⟩
    exact hs.trans (by nlinarith [mul_nonneg (show 0 ≤ (n k : ℝ) - 2 by linarith) (show 0 ≤ B ^ 4 by positivity)])
  let E := fun k (g : ATEArm arms) (gamma : Allocation k) =>
    |H k g gamma - atePopMean (v k g)|
  have hE : ∀ k g, (∫ gamma, E k g gamma ∂(A k)) ≤
      Real.sqrt ((2 * B ^ 4) * (1 / (size k g : ℝ))) := by
    intro k g
    let e := ∫ gamma, E k g gamma ∂(A k)
    have he : 0 ≤ e := integral_nonneg fun _ => abs_nonneg _
    have hvar : variance (H k g) (A k) = ∫ gamma, (E k g gamma) ^ 2 ∂(A k) := by
      have hm : Measurable (H k g) := fun _ _ => MeasurableSpace.measurableSet_top
      rw [variance_eq_integral hm.aemeasurable, hHmean]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun gamma => (sq_abs (H k g gamma - atePopMean (v k g))).symm)
    have hsq : e ^ 2 ≤ variance (H k g) (A k) := by
      have hh : (0 : ℝ) ≤ ∫ gamma, (E k g gamma - e) ^ 2 ∂(A k) :=
        integral_nonneg fun _ => sq_nonneg _
      have hid : (fun gamma => (E k g gamma - e) ^ 2) =
          (fun gamma => (E k g gamma) ^ 2 - (2 * e) * E k g gamma + e ^ 2) := by
        funext gamma
        ring
      rw [hid, integral_add Integrable.of_finite Integrable.of_finite,
        integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
        ← hvar] at hh
      have hc : (∫ _gamma : Allocation k, e ^ 2 ∂(A k)) = e ^ 2 := by
        rw [integral_const, measureReal_def, IsProbabilityMeasure.measure_univ]
        simp
      rw [hc] at hh
      change 0 ≤ variance (H k g) (A k) - 2 * e * e + e ^ 2 at hh
      nlinarith
    have hv : variance (H k g) (A k) ≤ (2 * B ^ 4) * (1 / (size k g : ℝ)) := by
      rw [hHvar]
      have hC₀ := (hPopVar k g).1
      have hC₁ := (hPopVar k g).2
      calc
        _ ≤ (1 / (size k g : ℝ)) * atePopCov (v k g) (v k g) :=
          mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hC₀
        _ ≤ (1 / (size k g : ℝ)) * (2 * B ^ 4) := mul_le_mul_of_nonneg_left hC₁ (by positivity)
        _ = _ := mul_comm _ _
    exact (Real.le_sqrt he (by positivity)).mpr (hsq.trans hv)
  let L := fun k => ∑ g : ATEArm arms,
    d k g * Real.sqrt ((2 * B ^ 4) * (1 / (size k g : ℝ)))
  have hL : Tendsto L atTop (𝓝 0) := by
    have ht (g : ATEArm arms) : Tendsto (fun k => d k g *
        Real.sqrt ((2 * B ^ 4) * (1 / (size k g : ℝ)))) atTop (𝓝 0) := by
      have hh := (hInvSize g).const_mul (2 * B ^ 4)
      rw [mul_zero] at hh
      have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hh
      simpa using (hD g).mul hs
    have hf (s : Finset (ATEArm arms)) : Tendsto (fun k => ∑ g ∈ s,
        d k g * Real.sqrt ((2 * B ^ 4) * (1 / (size k g : ℝ)))) atTop (𝓝 0) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert g s hg ih => simpa [Finset.sum_insert hg] using (ht g).add ih
    exact hf Finset.univ
  have hdNonneg : ∀ k g, 0 ≤ d k g := by
    intro k g
    dsimp [d]
    positivity
  have hCenterU : ∀ k, (∫ gamma, |U k gamma - meanU k| ∂(A k)) ≤ L k := by
    intro k
    calc
      _ ≤ ∫ gamma, ∑ g : ATEArm arms, d k g * E k g gamma ∂(A k) := by
        apply integral_mono_ae Integrable.of_finite Integrable.of_finite
        filter_upwards [hValidAE k] with gamma hg
        rw [hU k gamma hg, hMeanU k, ← Finset.sum_sub_distrib]
        simpa only [← mul_sub, abs_mul, abs_of_nonneg (hdNonneg k _), E] using
          Finset.abs_sum_le_sum_abs (fun g => d k g * H k g gamma -
            d k g * atePopMean (v k g)) Finset.univ
      _ = ∑ g : ATEArm arms, d k g * (∫ gamma, E k g gamma ∂(A k)) := by
        rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
        simp only [integral_const_mul]
      _ ≤ L k := Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hE k g) (hdNonneg k g)
  have hExpOrdered (a z : ℝ) (haz : a ≤ z) (hz : z ≤ 0) :
      Real.exp z - Real.exp a ≤ z - a := by
    have he : Real.exp a = Real.exp z * Real.exp (a - z) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    have hp : 0 ≤ 1 - Real.exp (a - z) := by
      have := Real.exp_le_one_iff.mpr (sub_nonpos.mpr haz)
      linarith
    calc
      _ = Real.exp z * (1 - Real.exp (a - z)) := by ring
      _ ≤ 1 * (1 - Real.exp (a - z)) := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hz) hp
      _ ≤ _ := by linarith [Real.add_one_le_exp (a - z)]
  have hExpLip (a z : ℝ) (ha : a ≤ 0) (hz : z ≤ 0) :
      |Real.exp a - Real.exp z| ≤ |a - z| := by
    rcases le_total a z with h | h
    · rw [abs_sub_comm (Real.exp a), abs_sub_comm a,
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
      exact hExpOrdered a z h hz
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
      exact hExpOrdered z a h ha
  let J : ℝ := t ^ 2 / 2
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hG (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : ‖G x - G y‖ ≤ J * |x - y| := by
    have he (u : ℝ) : -(t ^ 2 * u) / 2 = -J * u := by dsimp [J]; ring
    simp only [G, he, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |(-J) * x - (-J) * y| := hExpLip _ _
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hJ) hx)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hJ) hy)
      _ = _ := by rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg hJ]
  have hUnonneg (k : ℕ) (gamma : Allocation k) : 0 ≤ U k gamma :=
    mul_nonneg (hnPos k).le (variance_nonneg _ _)
  have hUpper : ∀ᶠ k in atTop,
      (∫ gamma, ‖F k gamma - G q‖ ∂(A k)) ≤
        K k * meanU k + J * (L k + |meanU k - q|) := by
    filter_upwards [hApprox] with k hk
    have hpoint : ∀ᵐ gamma ∂(A k), ‖F k gamma - G q‖ ≤
        K k * U k gamma + J * (|U k gamma - meanU k| + |meanU k - q|) := by
      filter_upwards [hk] with gamma hγ
      calc
        _ ≤ ‖F k gamma - G (U k gamma)‖ + ‖G (U k gamma) - G q‖ := by
          rw [← sub_add_sub_cancel (F k gamma) (G (U k gamma)) (G q)]
          exact norm_add_le _ _
        _ ≤ K k * U k gamma + J * |U k gamma - q| := add_le_add hγ (hG _ _ (hUnonneg k gamma) hq)
        _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) hJ)
    calc
      _ ≤ ∫ gamma, K k * U k gamma + J * (|U k gamma - meanU k| + |meanU k - q|) ∂(A k) :=
        integral_mono_ae Integrable.of_finite Integrable.of_finite hpoint
      _ = K k * meanU k + J * ((∫ gamma, |U k gamma - meanU k| ∂(A k)) + |meanU k - q|) := by
        rw [integral_add Integrable.of_finite Integrable.of_finite,
          integral_const_mul (K k) (U k),
          integral_const_mul J (fun gamma => |U k gamma - meanU k| + |meanU k - q|),
          integral_add Integrable.of_finite Integrable.of_finite]
        have hin : (∫ gamma, U k gamma ∂(A k)) = meanU k := integral_const_mul _ _
        have hc : (∫ _gamma : Allocation k, |meanU k - q| ∂(A k)) = |meanU k - q| := by
          rw [integral_const, measureReal_def, IsProbabilityMeasure.measure_univ]
          simp
        rw [hin, hc]
      _ ≤ _ := add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left (add_le_add (hCenterU k) (le_refl _)) hJ)
  have hV' : Tendsto meanU atTop (𝓝 q) := hV
  have hAbs : Tendsto (fun k => |meanU k - q|) atTop (𝓝 0) := by
    have he : Tendsto (fun k => meanU k - q) atTop (𝓝 (q - q)) :=
      hV'.sub tendsto_const_nhds
    simpa using he.abs
  have hLimit : Tendsto (fun k => K k * meanU k + J * (L k + |meanU k - q|)) atTop (𝓝 0) := by
    simpa using (hK.mul hV').add ((hL.add hAbs).const_mul J)
  change Tendsto (fun k => ∫ gamma, ‖F k gamma - G q‖ ∂(A k)) atTop (𝓝 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit
    (Filter.Eventually.of_forall fun k => integral_nonneg fun _ => norm_nonneg _) hUpper
  /- @proof-region region.target-node.session.be72902afbaf1e9e end -/

end

end Statlib.Imported

