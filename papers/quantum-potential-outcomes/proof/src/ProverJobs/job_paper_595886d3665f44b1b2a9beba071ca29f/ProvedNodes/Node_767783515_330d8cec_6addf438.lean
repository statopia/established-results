import Lean
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Vocabulary
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Base
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.ProvedNodes.Node_3535924877_2185d297_07c5b084
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.ProvedNodes.Node_3895808333_83c4dc10_de22ac52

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
theorem arm_sample_variance_consistency_330d8cec : ∀ {S R : Type*} [DecidableEq S] [DecidableEq R]
    {arms : Finset (S × R)} {Y : ℕ → R → Type*}
    [∀ (k : ℕ) (r : R), Fintype (Y k r)]
    {Ω : ℕ → Type*} [∀ k : ℕ, MeasurableSpace (Ω k)]
    {n : ℕ → ℕ} (hnTwo : ∀ k : ℕ, 2 ≤ n k) (hn : Tendsto n atTop atTop)
    (trial : (k : ℕ) → ATETrial arms (Y k) (n k) (Ω k))
    (size : ℕ → ATEArm arms → ℕ)
    (hsizePos : ∀ (k : ℕ) (g : ATEArm arms), 0 < size k g)
    (hsizeSum : ∀ k : ℕ, (∑ g : ATEArm arms, size k g) = n k)
    (hsizeTendsto : ∀ g : ATEArm arms, Tendsto (fun k : ℕ => size k g) atTop atTop)
    (hcomplete : ∀ k : ℕ, (trial k).completeRandomization (size k))
    (hconsistent : ∀ k : ℕ, (trial k).quantumConsistency)
    (hrandomized : ∀ k : ℕ, (trial k).randomizedAssignment)
    (hindep : ∀ k : ℕ, (trial k).conditionallyIndependent)
    (b : (k : ℕ) → (g : ATEArm arms) → Y k g.val.2 → ℝ)
    (hbounded : ∃ B : ℝ, 0 < B ∧ ∀ (k : ℕ) (i : Fin (n k)) (g : ATEArm arms),
      ∀ᵐ ω ∂(trial k).law.toMeasure, |b k g ((trial k).potential i g ω)| ≤ B),
    let P := fun k : ℕ => (trial k).law.toMeasure
    let p := fun (k : ℕ) (i : Fin (n k)) (g : ATEArm arms) (y : Y k g.val.2) =>
      (P k).real ((trial k).potentialEvent i g y)
    let mu := fun (k : ℕ) (g : ATEArm arms) (i : Fin (n k)) =>
      ateWeightedMean (p k i g) (b k g)
    let popVar := fun (k : ℕ) (g : ATEArm arms) => atePopCov (mu k g) (mu k g)
    let vbar := fun (k : ℕ) (g : ATEArm arms) =>
      atePopMean (fun i : Fin (n k) => ateWeightedVar (p k i g) (b k g))
    ∀ (g : ATEArm arms) (ε : ℝ), 0 < ε →
      Tendsto (fun k : ℕ => (P k).real {ω : Ω k |
        ε ≤ |(trial k).sampleVar (size k) (b k) g ω - (popVar k g + vbar k g)|})
        atTop (𝓝 0) := by
  /- @proof-region region.target-node.session.23c19801238e0e2d begin -/
  classical
  intro S R _ _ arms Y _ Ω _ n hnTwo hn trial size hsPos hsSum hsTop
    hcomplete hconsistent hrandomized hindep b hbounded
  dsimp only
  intro g ε hε
  obtain ⟨B, hB, bound⟩ := hbounded
  let P := fun k => (trial k).law.toMeasure
  let p := fun (k : ℕ) (i : Fin (n k)) (a : ATEArm arms) (y : Y k a.val.2) =>
    (P k).real ((trial k).potentialEvent i a y)
  let μ := fun (k : ℕ) (d : (a : ATEArm arms) → Y k a.val.2 → ℝ) (i : Fin (n k)) =>
    ateWeightedMean (p k i g) (d g)
  let v := fun (k : ℕ) (d : (a : ATEArm arms) → Y k a.val.2 → ℝ) (i : Fin (n k)) =>
    ateWeightedVar (p k i g) (d g)
  have moments (k : ℕ) (d : (a : ATEArm arms) → Y k a.val.2 → ℝ) :
      (∫ ω, (trial k).armMean (size k) d g ω ∂(P k)) = atePopMean (μ k d) ∧
      ProbabilityTheory.variance ((trial k).armMean (size k) d g) (P k) ≤
        (atePopCov (μ k d) (μ k d) + atePopMean (v k d)) / (size k g : ℝ) := by
    let c : ATEArm arms → ℝ := fun a => if a = g then 1 else 0
    have hc (f : ATEArm arms → ℝ) : (∑ a, c a * f a) = f g := by
      simp [c]
    have hc₂ (f : ATEArm arms → ℝ) :
        (∑ a, c a ^ (2 : ℕ) / (size k a : ℝ) * f a) = f g / (size k g : ℝ) := by
      calc
        _ = ∑ a, c a * (f a / (size k a : ℝ)) := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases h : a = g <;> simp [c, h, div_eq_mul_inv, mul_comm]
        _ = _ := hc _
    obtain ⟨_, _, _, _, hT, hVA, _, hVQ, _, hmean, hvar⟩ :=
      row_contrast_variance_2185d297 (hnTwo k) (trial k) (size k) (hsPos k) (hsSum k)
        (hcomplete k) (hconsistent k) (hrandomized k) (hindep k) d c
    simp only [hc, hc₂] at hT hVA hVQ hmean hvar
    change _ = atePopMean (μ k d) at hmean
    refine ⟨hmean, ?_⟩
    rw [hvar, hVA, hVQ, add_div]
    exact add_le_add_left (sub_le_self _ (div_nonneg hT (by positivity : 0 ≤ (n k : ℝ)))) _
  have unit_bounds (k : ℕ) (d : (a : ATEArm arms) → Y k a.val.2 → ℝ) (L : ℝ)
      (hL : 0 ≤ L) (hd : ∀ i a, ∀ᵐ ω ∂(P k), |d a ((trial k).potential i a ω)| ≤ L) :
      ∀ i, |μ k d i| ≤ L ∧ 0 ≤ v k d i ∧ v k d i ≤ L ^ 2 := by
    have hf := trial_fiber_laws_83c4dc10 (trial k) (size k) (hsPos k) (hsSum k)
      (hcomplete k) (hconsistent k) (hrandomized k) (hindep k) d
    exact fun i => ((hf.2.2.2.2.1 L hL hd).2 i g)
  have popmean_abs {N : ℕ} (x : Fin N → ℝ) {L : ℝ} (hL : 0 ≤ L)
      (hx : ∀ i, |x i| ≤ L) : |atePopMean x| ≤ L := by
    unfold atePopMean
    by_cases hN : N = 0
    · simp [hN, hL]
    have hN' : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    rw [abs_div, abs_of_pos hN', div_le_iff₀ hN']
    calc
      _ ≤ ∑ i : Fin N, |x i| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _i : Fin N, L := Finset.sum_le_sum (fun i _ => hx i)
      _ = _ := by simp [mul_comm]
  have popcov_bound (k : ℕ) (x : Fin (n k) → ℝ) {L : ℝ} (hL : 0 ≤ L)
      (hx : ∀ i, |x i| ≤ L) : 0 ≤ atePopCov x x ∧ atePopCov x x ≤ 8 * L ^ 2 := by
    unfold atePopCov
    have hN : (2 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast hnTwo k
    have hden : 0 < (n k : ℝ) - 1 := by linarith
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) hden.le, ?_⟩
    apply (div_le_iff₀ hden).2
    have hθ := popmean_abs x hL hx
    calc
      _ ≤ ∑ _i : Fin (n k), 4 * L ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi := abs_le.mp (hx i)
        have ht := abs_le.mp hθ
        have hl : 0 ≤ (2 * L - (x i - atePopMean x)) * (2 * L + (x i - atePopMean x)) :=
          mul_nonneg (by linarith [hi.2, ht.1]) (by linarith [hi.1, ht.2])
        nlinarith only [hl]
      _ = (n k : ℝ) * (4 * L ^ 2) := by simp
      _ ≤ _ := by
        have hh : 0 ≤ ((n k : ℝ) - 2) * L ^ 2 := mul_nonneg (sub_nonneg.mpr hN) (sq_nonneg _)
        nlinarith only [hh]
  have valid_ae (k : ℕ) : ∀ᵐ ω ∂(P k), (ATETrial.assigned ((trial k).alloc ω) g).card = size k g := by
    have hm := hcomplete k
    unfold ATETrial.completeRandomization at hm
    have hbad (γ : Fin (n k) → ATEArm arms) (hγ : (ATETrial.assigned γ g).card ≠ size k g) :
        P k ((trial k).allocEvent γ) = 0 := by
      apply (measureReal_eq_zero_iff (μ := P k)).1
      rw [hm γ, if_neg (fun h => hγ (h g))]
    have hγ (γ : Fin (n k) → ATEArm arms) :
        ∀ᵐ ω ∂(P k), (trial k).alloc ω = γ → (ATETrial.assigned γ g).card = size k g := by
      by_cases hg : (ATETrial.assigned γ g).card = size k g
      · exact Filter.Eventually.of_forall (fun _ _ => hg)
      · apply ae_iff.mpr
        convert hbad γ hg using 1
        congr 1
        ext ω
        change (¬ ((trial k).alloc ω = γ → (ATETrial.assigned γ g).card = size k g)) ↔ _
        simp [hg, ATETrial.allocEvent]
    filter_upwards [ae_all_iff.mpr hγ] with ω hω
    exact hω _ rfl
  let b₂ := fun (k : ℕ) (a : ATEArm arms) (y : Y k a.val.2) => (b k a y) ^ (2 : ℕ)
  let X := fun (k : ℕ) => (trial k).armMean (size k) (b k) g
  let Z := fun (k : ℕ) => (trial k).armMean (size k) (b₂ k) g
  let θ := fun k => atePopMean (μ k (b k))
  let q := fun k => atePopMean (μ k (b₂ k))
  let Sμ := fun k => atePopCov (μ k (b k)) (μ k (b k))
  let V := fun k => atePopMean (v k (b k))
  have local_var (k : ℕ) (ω : Ω k) (hcount : (ATETrial.assigned ((trial k).alloc ω) g).card = size k g) :
      (trial k).sampleVar (size k) (b k) g ω =
        (size k g : ℝ) / ((size k g : ℝ) - 1) * (Z k ω - (X k ω)^2) := by
    let s := ATETrial.assigned ((trial k).alloc ω) g
    let w := (trial k).score (b k) ω
    have hZ : Z k ω = (∑ i ∈ s, (w i)^2) / (size k g : ℝ) := by
      rfl
    have hX : (∑ i ∈ s, w i) = X k ω * (size k g : ℝ) := by
      exact (div_eq_iff (by exact_mod_cast (hsPos k g).ne' : (size k g : ℝ) ≠ 0)).mp
        (show (∑ i ∈ s, w i) / (size k g : ℝ) = X k ω from rfl)
    have hh : (∑ i ∈ s, (w i - X k ω)^2) = (size k g : ℝ) * (Z k ω - (X k ω)^2) := by
      calc
        _ = ∑ i ∈ s, ((w i)^2 - (2 * X k ω) * w i + (X k ω)^2) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hX]
          simp only [Finset.sum_const, nsmul_eq_mul]
          change s.card = size k g at hcount
          rw [hcount, hZ]
          field_simp [show (size k g : ℝ) ≠ 0 by exact_mod_cast (hsPos k g).ne']
          <;> ring
    change (∑ i ∈ s, (w i - X k ω)^2) / ((size k g : ℝ) - 1) = _
    rw [hh]
    ring
  have weighted_id (k : ℕ) (i : Fin (n k))
      (hs : ∑ y, p k i g y = 1) : μ k (b₂ k) i = (μ k (b k) i)^2 + v k (b k) i := by
    let t := μ k (b k) i
    let f := p k i g
    let x := b k g
    change ateWeightedMean f (fun y => x y ^ 2) = t ^ 2 + ateWeightedVar f x
    have ht : (∑ y, f y * x y) = t := by
      simp [t, f, x, μ, ateWeightedMean, mul_comm]
    change (∑ y, f y) = 1 at hs
    change (∑ y, x y ^ 2 * f y) = t ^ 2 + ∑ y, (x y - t)^2 * f y
    simp only [mul_comm _ (f _)]
    have hh : (∑ y, f y * (x y - t)^2) = (∑ y, f y * x y^2) - (2*t)*t + t^2 := by
      calc
        _ = ∑ y, (f y * x y^2 - (2*t) * (f y * x y) + t^2 * f y) := by
          apply Finset.sum_congr rfl
          intro y _
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ht, hs, mul_one]
    rw [hh]
    ring
  have pop_id (k : ℕ) (hs : ∀ i, ∑ y, p k i g y = 1) :
      q k - (θ k)^2 = Sμ k + V k - Sμ k / (n k : ℝ) := by
    let x := μ k (b k)
    let t := θ k
    let N := (n k : ℝ)
    have hN : 2 ≤ N := by dsimp [N]; exact_mod_cast hnTwo k
    have hN₀ : N ≠ 0 := by linarith
    have hN₁ : N - 1 ≠ 0 := by linarith
    have ht : (∑ i, x i) = t * N := by
      apply (div_eq_iff hN₀).mp
      rfl
    have hh : (∑ i, (x i - t) * (x i - t)) = (∑ i, x i ^ 2) - N * t ^ 2 := by
      calc
        _ = ∑ i : Fin (n k), (x i ^ 2 - (2*t) * x i + t^2) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ht]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          change _ + N * t ^ 2 = _
          ring
    change (∑ i, μ k (b₂ k) i) / N - t^2 =
      ((∑ i, (x i-t)*(x i-t)) / (N-1)) + (∑ i, v k (b k) i) / N -
      ((∑ i, (x i-t)*(x i-t)) / (N-1)) / N
    simp only [fun i => weighted_id k i (hs i), Finset.sum_add_distrib, hh]
    change ((∑ i, x i^2) + ∑ i, v k (b k) i) / N - t ^ 2 = _
    field_simp
    <;> ring
  have p_sum (k : ℕ) (i : Fin (n k)) : ∑ y, p k i g y = 1 := by
    letI : MeasurableSpace (Y k g.val.2) := ⊤
    letI : DiscreteMeasurableSpace (Y k g.val.2) := ⟨fun _ => trivial⟩
    have hm : Measurable ((trial k).potential i g) := (trial k).measurablePotential i g
    change (∑ y, (P k).real (((trial k).potential i g) ⁻¹' {y})) = 1
    rw [sum_measureReal_preimage_singleton Finset.univ (fun y _ => (measurableSet_singleton y).preimage hm)]
    simp [P]
  have mean_meas (k : ℕ) (d : (a : ATEArm arms) → Y k a.val.2 → ℝ) :
      Measurable ((trial k).armMean (size k) d g) := by
    let Record := Σ a : ATEArm arms, Y k a.val.2
    letI : MeasurableSpace Record := ⊤
    letI : DiscreteMeasurableSpace Record := ⟨fun _ => trivial⟩
    letI : MeasurableSpace (Fin (n k) → Record) := ⊤
    letI : DiscreteMeasurableSpace (Fin (n k) → Record) := ⟨fun _ => trivial⟩
    have hm : Measurable (fun ω (i : Fin (n k)) => ((trial k).record ω i : Record)) :=
      (trial k).measurableRecord
    have hrepr (ω : Ω k) : (trial k).armMean (size k) d g ω =
        (∑ i : Fin (n k), (fun r : Record => if r.1 = g then d r.1 r.2 else 0) ((trial k).record ω i)) /
          (size k g : ℝ) := by
      unfold ATETrial.armMean ATETrial.assigned
      rw [Finset.sum_filter]
      rfl
    rw [show (trial k).armMean (size k) d g = _ from funext hrepr]
    apply Measurable.div_const
    apply Finset.measurable_sum
    intro i _
    exact (Measurable.of_discrete (f := fun (r : Fin (n k) → Record) =>
      if (r i).1 = g then d (r i).1 (r i).2 else 0)).comp hm
  have mean_bound (k : ℕ) (d : (a : ATEArm arms) → Y k a.val.2 → ℝ) (L : ℝ)
      (hL : 0 ≤ L) (hd : ∀ i a, ∀ᵐ ω ∂(P k), |d a ((trial k).potential i a ω)| ≤ L) :
      ∀ᵐ ω ∂(P k), |(trial k).armMean (size k) d g ω| ≤ L := by
    have hf := trial_fiber_laws_83c4dc10 (trial k) (size k) (hsPos k) (hsSum k)
      (hcomplete k) (hconsistent k) (hrandomized k) (hindep k) d
    have hW (i : Fin (n k)) : ∀ᵐ ω ∂(P k), |(trial k).score d ω i| ≤ L := by
      apply ae_iff.mpr
      rw [show P k = _ from hf.2.2.1, Measure.finset_sum_apply]
      apply Finset.sum_eq_zero
      intro γ hγ
      rw [Measure.smul_apply, ae_iff.mp ((hf.2.2.2.2.1 L hL hd).1 γ hγ i), smul_zero]
    filter_upwards [valid_ae k, ae_all_iff.mpr hW] with ω hcount hw
    have hm : 0 < (size k g : ℝ) := by exact_mod_cast hsPos k g
    unfold ATETrial.armMean
    rw [abs_div, abs_of_pos hm, div_le_iff₀ hm]
    calc
      _ ≤ ∑ i ∈ ATETrial.assigned ((trial k).alloc ω) g, |(trial k).score d ω i| :=
        Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _i ∈ ATETrial.assigned ((trial k).alloc ω) g, L :=
        Finset.sum_le_sum (fun i _ => hw i)
      _ = _ := by simp [hcount, nsmul_eq_mul, mul_comm]
  have inv_size : Tendsto (fun k => (size k g : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (hsTop g))
  have concentrate (d : (k : ℕ) → (a : ATEArm arms) → Y k a.val.2 → ℝ) (L δ : ℝ)
      (hL : 0 ≤ L) (hδ : 0 < δ)
      (hd : ∀ k i a, ∀ᵐ ω ∂(P k), |d k a ((trial k).potential i a ω)| ≤ L) :
      Tendsto (fun k => (P k).real {ω | δ ≤ |(trial k).armMean (size k) (d k) g ω - atePopMean (μ k (d k))|})
        atTop (𝓝 0) := by
    have hlim : Tendsto (fun k => ((9 * L^2) / δ^2) * (size k g : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul inv_size
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun _ => measureReal_nonneg) (Filter.Eventually.of_forall fun k => ?_)
    let F := (trial k).armMean (size k) (d k) g
    have hLp : MemLp F 2 (P k) :=
      (memLp_top_of_bound (mean_meas k (d k)).aestronglyMeasurable L
        (by simpa only [Real.norm_eq_abs] using mean_bound k (d k) L hL (hd k))).mono_exponent le_top
    have hmean : (∫ ω, F ω ∂(P k)) = atePopMean (μ k (d k)) := (moments k (d k)).1
    have hcheb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hLp hδ)
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)), hmean] at hcheb
    have hu := unit_bounds k (d k) L hL (hd k)
    have hS := (popcov_bound k (μ k (d k)) hL (fun i => (hu i).1)).2
    have hV := popmean_abs (v k (d k)) (sq_nonneg L)
      (fun i => by rw [abs_of_nonneg (hu i).2.1]; exact (hu i).2.2)
    have hvar : ProbabilityTheory.variance F (P k) ≤ (9 * L^2) / (size k g : ℝ) := by
      refine (moments k (d k)).2.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      linarith only [hS, le_trans (le_abs_self _) hV]
    calc
      _ ≤ ProbabilityTheory.variance F (P k) / δ^2 := hcheb
      _ ≤ ((9 * L^2) / (size k g : ℝ)) / δ^2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
      _ = _ := by ring
  have hB₂ : ∀ k i a, ∀ᵐ ω ∂(P k), |b₂ k a ((trial k).potential i a ω)| ≤ B^2 := by
    intro k i a
    filter_upwards [bound k i a] with ω hw
    dsimp [b₂]
    rw [abs_of_nonneg (sq_nonneg _)]
    have hh := mul_nonneg (sub_nonneg.mpr hw)
      (add_nonneg hB.le (abs_nonneg (b k a ((trial k).potential i a ω))))
    nlinarith only [hh, sq_abs (b k a ((trial k).potential i a ω))]
  let δ := ε / (16 * B)
  let η := ε / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  let E₁ (k : ℕ) : Set (Ω k) := {ω | δ ≤ |X k ω - θ k|}
  let E₂ (k : ℕ) : Set (Ω k) := {ω | η ≤ |Z k ω - q k|}
  have tail₁ : Tendsto (fun k => (P k).real (E₁ k)) atTop (𝓝 0) :=
    concentrate b B δ hB.le hδ bound
  have tail₂ : Tendsto (fun k => (P k).real (E₂ k)) atTop (𝓝 0) :=
    concentrate b₂ (B^2) η (sq_nonneg _) hη hB₂
  have inv_n : Tendsto (fun k => (n k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn)
  have inv_m₁ : Tendsto (fun k => ((size k g : ℝ) - 1)⁻¹) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (hsTop g))
  let D := fun k => 16 * B^2 / (n k : ℝ) + 9 * B^2 / ((size k g : ℝ) - 1)
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa only [D, div_eq_mul_inv, mul_zero, add_zero] using
      (inv_n.const_mul (16 * B^2)).add (inv_m₁.const_mul (9 * B^2))
  have hm₂ : ∀ᶠ k in atTop, 2 ≤ size k g := tendsto_atTop.mp (hsTop g) 2
  have hηδ : 2 * (η + 2 * B * δ) = ε / 2 := by
    dsimp [η, δ]
    field_simp [hB.ne']
    <;> ring
  let E (k : ℕ) : Set (Ω k) := {ω | ε ≤ |(trial k).sampleVar (size k) (b k) g ω - (Sμ k + V k)|}
  change Tendsto (fun k => (P k).real (E k)) atTop (𝓝 0)
  have hlim := tail₁.add tail₂
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hm₂, hD.eventually_lt_const (show 0 < ε / 2 by positivity)] with k hk hDk
  apply le_trans _ (measureReal_union_le (E₁ k) (E₂ k))
  apply ENNReal.toReal_mono (measure_ne_top (P k) _)
  apply measure_mono_ae
  have hu := unit_bounds k (b k) B hB.le (bound k)
  have hθ : |θ k| ≤ B := popmean_abs _ hB.le (fun i => (hu i).1)
  have hS := popcov_bound k (μ k (b k)) hB.le (fun i => (hu i).1)
  have hV : |V k| ≤ B^2 := popmean_abs _ (sq_nonneg _) (fun i => by
    rw [abs_of_nonneg (hu i).2.1]; exact (hu i).2.2)
  have hp := pop_id k (p_sum k)
  have hm : (2 : ℝ) ≤ (size k g : ℝ) := by exact_mod_cast hk
  have hm₀ : 0 < (size k g : ℝ) - 1 := by linarith
  let A := (size k g : ℝ) / ((size k g : ℝ) - 1)
  have hA₀ : 0 ≤ A := by dsimp [A]; positivity
  have hA₂ : A ≤ 2 := (div_le_iff₀ hm₀).2 (by linarith)
  have hA₁ : A - 1 = 1 / ((size k g : ℝ) - 1) := by
    dsimp [A]
    field_simp [hm₀.ne']
    <;> ring
  filter_upwards [valid_ae k, mean_bound k (b k) B hB.le (bound k)] with ω hcount hX
  intro hE
  by_contra hbad
  have hx : |X k ω - θ k| ≤ δ := le_of_lt (lt_of_not_ge (fun h => hbad (Or.inl h)))
  have hz : |Z k ω - q k| ≤ η := le_of_lt (lt_of_not_ge (fun h => hbad (Or.inr h)))
  have hsq : |(X k ω)^2 - (θ k)^2| ≤ 2 * B * δ := by
    rw [show (X k ω)^2 - (θ k)^2 = (X k ω + θ k) * (X k ω - θ k) by ring, abs_mul]
    apply mul_le_mul _ hx (abs_nonneg _) (by positivity)
    linarith only [abs_add_le (X k ω) (θ k), hX, hθ]
  have hz' : |Z k ω - q k - ((X k ω)^2 - (θ k)^2) - Sμ k / (n k : ℝ)| ≤
      η + 2 * B * δ + 8 * B^2 / (n k : ℝ) := by
    have hSn : |Sμ k / (n k : ℝ)| ≤ 8 * B^2 / (n k : ℝ) := by
      rw [abs_of_nonneg (div_nonneg hS.1 (by positivity))]
      exact div_le_div_of_nonneg_right hS.2 (by positivity)
    linarith only [abs_sub (Z k ω - q k - ((X k ω)^2 - (θ k)^2)) (Sμ k / (n k : ℝ)),
      abs_sub (Z k ω - q k) ((X k ω)^2 - (θ k)^2), hSn, hsq, hz]
  have hv' : |Sμ k + V k| ≤ 9 * B^2 := by
    linarith only [abs_add_le (Sμ k) (V k), hV, hS.2, abs_of_nonneg hS.1]
  have hsplit : (trial k).sampleVar (size k) (b k) g ω - (Sμ k + V k) =
      A * (Z k ω - q k - ((X k ω)^2 - (θ k)^2) - Sμ k / (n k : ℝ)) +
      (A - 1) * (Sμ k + V k) := by
    rw [local_var k ω hcount]
    change A * _ - _ = _
    linear_combination A * hp
  have herr : |(trial k).sampleVar (size k) (b k) g ω - (Sμ k + V k)| ≤ ε / 2 + D k := by
    rw [hsplit]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ 2 * (η + 2 * B * δ + 8 * B^2 / (n k : ℝ)) +
          (1 / ((size k g : ℝ) - 1)) * (9 * B^2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hA₀, hA₁, abs_of_pos (one_div_pos.mpr hm₀)]
        exact add_le_add (mul_le_mul hA₂ hz' (abs_nonneg _) (by norm_num))
          (mul_le_mul_of_nonneg_left hv' (one_div_pos.mpr hm₀).le)
      _ = _ := by
        dsimp [D]
        rw [← hηδ]
        ring
  change ε ≤ _ at hE
  linarith only [hE, herr, hDk]
  /- @proof-region region.target-node.session.23c19801238e0e2d end -/

end

end Statlib.Imported

