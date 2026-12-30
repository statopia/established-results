import Lean
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Vocabulary
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Base
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.ProvedNodes.Node_1086127612_13858130_2bbe507f
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.ProvedNodes.Node_1702702632_11601c46_bca5c1fd
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.ProvedNodes.Node_2807175178_0280ed67_cc35f65e
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.ProvedNodes.Node_336890878_0a586c8c_d5926fbe
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.ProvedNodes.Node_445053525_cefde677_b8b35c93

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
theorem conditional_measurement_gaussian_limit_3a78d8eb : ∀ {S R : Type*} [DecidableEq S] [DecidableEq R]
    (arms : Finset (S × R)) (c : CLTArm arms → ℝ)
    (n : ℕ → ℕ) (hnTwo : ∀ k : ℕ, 2 ≤ n k) (hn : Tendsto n atTop atTop)
    (size : ℕ → CLTArm arms → ℕ)
    (hsizePos : ∀ (k : ℕ) (g : CLTArm arms), 0 < size k g)
    (hsizeSum : ∀ k : ℕ, (∑ g : CLTArm arms, size k g) = n k)
    (pi : CLTArm arms → ℝ)
    (hpi : ∀ g : CLTArm arms, 0 < pi g ∧
      Tendsto (fun k : ℕ => (size k g : ℝ) / (n k : ℝ)) atTop (𝓝 (pi g)))
    {Ω : ℕ → Type*} [∀ k : ℕ, MeasurableSpace (Ω k)]
    (P : (k : ℕ) → ProbabilityMeasure (Ω k))
    (alloc : (k : ℕ) → Ω k → Fin (n k) → CLTArm arms)
    (halloc : ∀ k : ℕ, @Measurable (Ω k) (Fin (n k) → CLTArm arms) _ ⊤ (alloc k))
    (hcomplete : by
      classical
      let valid : (k : ℕ) → (Fin (n k) → CLTArm arms) → Prop :=
        fun k gamma => ∀ g : CLTArm arms, (assigned gamma g).card = size k g
      exact ∀ (k : ℕ) (gamma : Fin (n k) → CLTArm arms),
        (P k).toMeasure.real {ω : Ω k | alloc k ω = gamma} =
          if valid k gamma then ((Finset.univ.filter (valid k)).card : ℝ)⁻¹ else 0)
    (Y : (k : ℕ) → Ω k → Fin (n k) → ℝ) (hY : ∀ k : ℕ, Measurable (Y k))
    (L : (k : ℕ) → Fin (n k) → CLTArm arms → ProbabilityMeasure ℝ)
    (B : ℝ) (hB : 0 < B)
    (hbounded : ∀ (k : ℕ) (i : Fin (n k)) (g : CLTArm arms),
      (L k i g).toMeasure (Icc (-B) B) = 1)
    (hproduct : ∀ (k : ℕ) (gamma : Fin (n k) → CLTArm arms),
      0 < (P k).toMeasure.real {ω : Ω k | alloc k ω = gamma} →
      Measure.map (Y k) (ProbabilityTheory.cond (P k).toMeasure
        {ω : Ω k | alloc k ω = gamma}) =
        Measure.pi (fun i : Fin (n k) => (L k i (gamma i)).toMeasure))
    (w : CLTArm arms → ℝ)
    (hVarLimit :
      let v := fun (k : ℕ) (g : CLTArm arms) (i : Fin (n k)) =>
        ProbabilityTheory.variance (fun y : ℝ => y) (L k i g).toMeasure
      ∀ g : CLTArm arms, Tendsto (fun k : ℕ => cltPopMean (v k g)) atTop (𝓝 (w g))),
    let mu := fun (k : ℕ) (g : CLTArm arms) (i : Fin (n k)) =>
      ∫ y : ℝ, y ∂(L k i g).toMeasure
    let aQ := ∑ g : CLTArm arms, (c g) ^ (2 : ℕ) / pi g * w g
    let Q := fun (k : ℕ) (ω : Ω k) =>
      ∑ i : Fin (n k),
        let g := alloc k ω i
        (c g / (size k g : ℝ)) * (Y k ω i - mu k g i)
    let F := fun (k : ℕ) (t : ℝ) (gamma : Fin (n k) → CLTArm arms) =>
      let fiber := {ω : Ω k | alloc k ω = gamma}
      if 0 < (P k).toMeasure.real fiber then
        ∫ ω, Complex.exp (Complex.I * ((t * Real.sqrt (n k : ℝ) * Q k ω : ℝ) : ℂ))
          ∂(ProbabilityTheory.cond (P k).toMeasure fiber)
      else (1 : ℂ)
    ∀ (t eps : ℝ), 0 < eps →
      Tendsto (fun k : ℕ => (P k).toMeasure.real {ω : Ω k |
        eps < dist (F k t (alloc k ω))
          (Complex.exp ((-(t ^ (2 : ℕ)) * aQ / 2 : ℝ) : ℂ))}) atTop (𝓝 0) := by
  /- @proof-region region.target-node.session.9b192e67ec8807b3 begin -/
  classical
  intro S R _ _ arms c n hnTwo hn size hsizePos hsizeSum pi hpi Ω _ P alloc halloc
    hcomplete Y hY L B hB hbounded hproduct w hVarLimit
  dsimp only
  intro t eps heps
  let v (k : ℕ) (g : CLTArm arms) (i : Fin (n k)) :=
    ProbabilityTheory.variance (fun y : ℝ => y) (L k i g).toMeasure
  let H (k : ℕ) (g : CLTArm arms) (ω : Ω k) :=
    (∑ i ∈ assigned (alloc k ω) g, v k g i) / (size k g : ℝ)
  let A (k : ℕ) (g : CLTArm arms) := (c g)^2 / ((size k g : ℝ) / (n k : ℝ))
  let V (k : ℕ) (ω : Ω k) := ∑ g : CLTArm arms, A k g * H k g ω
  let a : ℝ := ∑ g : CLTArm arms, (c g)^2 / pi g * w g
  have hrand (k : ℕ) := fixed_array_randomization_0a586c8c arms (n k) (hnTwo k)
    (size k) (hsizePos k) (hsizeSum k) (P k) (alloc k) (halloc k) (hcomplete k) (v k)
  have hA (g : CLTArm arms) : Tendsto (fun k => A k g) atTop (𝓝 ((c g)^2 / pi g)) :=
    tendsto_const_nhds.div (hpi g).2 (ne_of_gt (hpi g).1)
  have hnR (k : ℕ) : 0 < (n k : ℝ) := by
    exact_mod_cast (show 0 < n k from by have := hnTwo k; omega)
  have hsR (k : ℕ) (g : CLTArm arms) : 0 < (size k g : ℝ) := by
    exact_mod_cast hsizePos k g
  have hnInf : Tendsto (fun k => (n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hsInv (g : CLTArm arms) : Tendsto (fun k => (size k g : ℝ)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hnInf).div (hpi g).2 (ne_of_gt (hpi g).1)
    simp only [zero_div] at h
    apply h.congr
    intro k
    change (n k : ℝ)⁻¹ / ((size k g : ℝ) / (n k : ℝ)) = (size k g : ℝ)⁻¹
    field_simp [(hnR k).ne', (hsR k g).ne']
  have hv (k : ℕ) (g : CLTArm arms) (i : Fin (n k)) : v k g i ∈ Icc 0 (B^2) := by
    refine ⟨variance_nonneg _ _, ?_⟩
    have hs : ∀ᵐ x ∂(L k i g).toMeasure, x ∈ Icc (-B) B :=
      (mem_ae_iff_prob_eq_one measurableSet_Icc).2 (hbounded k i g)
    have h := variance_le_sq_of_bounded hs measurable_id.aemeasurable
    convert h using 1 <;> ring
  have hpMean (k : ℕ) (g : CLTArm arms) : cltPopMean (v k g) ∈ Icc 0 (B^2) := by
    unfold cltPopMean
    refine ⟨div_nonneg (Finset.sum_nonneg (fun i _ => (hv k g i).1)) (hnR k).le, ?_⟩
    apply (div_le_iff₀ (hnR k)).2
    calc
      _ ≤ ∑ i : Fin (n k), B^2 := Finset.sum_le_sum (fun i _ => (hv k g i).2)
      _ = _ := by simp [mul_comm]
  have hCov (k : ℕ) (g : CLTArm arms) :
      cltPopCov (v k g) (v k g) ∈ Icc 0 (2 * (B^2)^2) := by
    have hn2 : (2 : ℝ) ≤ n k := by exact_mod_cast hnTwo k
    have hden : 0 < (n k : ℝ) - 1 := by linarith
    unfold cltPopCov
    refine ⟨div_nonneg (Finset.sum_nonneg (fun i _ => mul_self_nonneg _)) hden.le, ?_⟩
    apply (div_le_iff₀ hden).2
    calc
      _ ≤ ∑ i : Fin (n k), (B^2)^2 := by
        apply Finset.sum_le_sum
        intro i _
        have := hv k g i
        have := hpMean k g
        have habs : |v k g i - cltPopMean (v k g)| ≤ B^2 := by
          rw [abs_le]
          constructor <;> linarith [this.1, this.2, (hv k g i).1, (hv k g i).2]
        calc
          _ = |v k g i - cltPopMean (v k g)| ^ 2 := by rw [sq_abs, pow_two]
          _ ≤ _ := by gcongr
      _ = (n k : ℝ) * (B^2)^2 := by simp
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ (n k : ℝ) - 2 by linarith) (sq_nonneg (B^2))]
  have hHm (k : ℕ) (g : CLTArm arms) : Measurable (H k g) := by
    intro s _
    exact halloc k (show @MeasurableSet _ ⊤ ((fun gamma : Fin (n k) → CLTArm arms =>
      (∑ i ∈ assigned gamma g, v k g i) / (size k g : ℝ)) ⁻¹' s) from trivial)
  have hHLp (k : ℕ) (g : CLTArm arms) : MemLp (H k g) 2 (P k).toMeasure := by
    apply MemLp.of_bound (hHm k g).aestronglyMeasurable ((n k : ℝ) * B^2 / (size k g : ℝ))
    apply Eventually.of_forall
    intro ω
    have hp : 0 ≤ H k g ω :=
      div_nonneg (Finset.sum_nonneg (fun i _ => (hv k g i).1)) (hsR k g).le
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    unfold H
    apply div_le_div_of_nonneg_right _ (hsR k g).le
    calc
      _ ≤ ∑ i ∈ assigned (alloc k ω) g, B^2 := Finset.sum_le_sum (fun i _ => (hv k g i).2)
      _ ≤ ∑ _i : Fin (n k), B^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg B)
      _ = _ := by simp
  have htail (g : CLTArm arms) (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun k => (P k).toMeasure.real {ω | δ < |H k g ω - cltPopMean (v k g)|})
        atTop (𝓝 0) := by
    have hlim : Tendsto (fun k => (2 * (B^2)^2 * (size k g : ℝ)⁻¹) / δ^2) atTop (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℕ => 2 * (B^2)^2) atTop (𝓝 (2 * (B^2)^2)) :=
        tendsto_const_nhds
      simpa using (hconst.mul (hsInv g)).div_const (δ^2)
    refine Tendsto.squeeze tendsto_const_nhds hlim (fun _ => measureReal_nonneg) ?_
    intro k
    have hmean : (∫ ω, H k g ω ∂(P k).toMeasure) = cltPopMean (v k g) := (hrand k).1 g
    have hcheb := meas_ge_le_variance_div_sq (hHLp k g) hδ
    rw [hmean] at hcheb
    have hr := ENNReal.toReal_mono (by simp : ENNReal.ofReal
      (variance (H k g) (P k).toMeasure / δ^2) ≠ ⊤) hcheb
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hr
    have hvar : variance (H k g) (P k).toMeasure =
        cltPopCov (v k g) (v k g) / (size k g : ℝ) - cltPopCov (v k g) (v k g) / (n k : ℝ) := by
      rw [← covariance_self (hHm k g).aemeasurable]
      simpa using (hrand k).2 g g
    calc
      (P k).toMeasure.real {ω | δ < |H k g ω - cltPopMean (v k g)|} ≤
          (P k).toMeasure.real {ω | δ ≤ |H k g ω - cltPopMean (v k g)|} :=
        measureReal_mono (by
          intro ω hω
          exact Set.mem_setOf_eq.mpr (le_of_lt (Set.mem_setOf_eq.mp hω)))
      _ ≤ _ := hr
      _ ≤ (2 * (B^2)^2 * (size k g : ℝ)⁻¹) / δ^2 := by
        rw [hvar, ← div_eq_mul_inv]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact le_trans (sub_le_self _ (div_nonneg (hCov k g).1 (hnR k).le))
          (div_le_div_of_nonneg_right (hCov k g).2 (hsR k g).le)
  have hsumlim (s : Finset (CLTArm arms)) (f : CLTArm arms → ℕ → ℝ) (l : CLTArm arms → ℝ)
      (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
      Tendsto (fun k => ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, l i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using
        (hf i (by simp)).add (ih fun j hj => hf j (by simp [hj]))
  have hVtail (r : ℝ) (hr : 0 < r) :
      Tendsto (fun k => (P k).toMeasure.real {ω | r < |V k ω - a|}) atTop (𝓝 0) := by
    let C : ℝ := 1 + ∑ g : CLTArm arms, (|c g ^ 2 / pi g| + 1)
    have hC : 0 < C := by
      exact add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun g _ => add_nonneg (abs_nonneg (c g ^ 2 / pi g)) zero_le_one)
    let δ : ℝ := (r / 2) / C
    have hδ : 0 < δ := div_pos (by linarith) hC
    let E (k : ℕ) (g : CLTArm arms) : Set (Ω k) := {ω | δ < |H k g ω - cltPopMean (v k g)|}
    have hlim : Tendsto (fun k => ∑ g : CLTArm arms, (P k).toMeasure.real (E k g)) atTop (𝓝 0) := by
      have hf (g : CLTArm arms) : Tendsto (fun k => (P k).toMeasure.real (E k g)) atTop (𝓝 0) :=
        htail g δ hδ
      simpa only [Finset.sum_const_zero] using hsumlim (Finset.univ : Finset (CLTArm arms))
        (fun g k => (P k).toMeasure.real (E k g)) (fun _ => 0) (fun g _ => hf g)
    have hAb : ∀ᶠ k in atTop, ∀ g, |A k g| ≤ |c g ^ 2 / pi g| + 1 := by
      apply eventually_all.mpr
      intro g
      filter_upwards [Metric.tendsto_nhds.mp (hA g) 1 zero_lt_one] with k hk
      rw [Real.dist_eq] at hk
      calc
        |A k g| = |A k g - c g ^ 2 / pi g + c g ^ 2 / pi g| := by rw [sub_add_cancel]
        _ ≤ |A k g - c g ^ 2 / pi g| + |c g ^ 2 / pi g| := abs_add_le _ _
        _ ≤ _ := by linarith
    let m (k : ℕ) := ∑ g : CLTArm arms, A k g * cltPopMean (v k g)
    have hm : Tendsto m atTop (𝓝 a) :=
      hsumlim Finset.univ (fun g k => A k g * cltPopMean (v k g))
        (fun g => c g ^ 2 / pi g * w g) (fun g _ => (hA g).mul (hVarLimit g))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hAb, Metric.tendsto_nhds.mp hm (r/2) (by linarith)] with k hkA hkM
    apply le_trans (measureReal_mono (μ := (P k).toMeasure)
      (s₂ := ⋃ g ∈ (Finset.univ : Finset (CLTArm arms)), E k g) ?_ (measure_lt_top _ _).ne)
      (measureReal_biUnion_finset_le _ _)
    intro ω hω
    by_contra hnE
    have hωg (g : CLTArm arms) : |H k g ω - cltPopMean (v k g)| ≤ δ := by
      by_contra! hg
      apply hnE
      exact Set.mem_iUnion.mpr ⟨g, Set.mem_iUnion.mpr ⟨Finset.mem_univ g, hg⟩⟩
    have heq : V k ω - m k = ∑ g : CLTArm arms, A k g * (H k g ω - cltPopMean (v k g)) := by
      simp only [V, m, mul_sub, Finset.sum_sub_distrib]
    have hdiff : |V k ω - m k| ≤ r / 2 := by
      rw [heq]
      calc
        _ ≤ ∑ g : CLTArm arms, |A k g * (H k g ω - cltPopMean (v k g))| := by
          exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ g : CLTArm arms, (|c g ^ 2 / pi g| + 1) * δ := by
          apply Finset.sum_le_sum
          intro g _
          rw [abs_mul]
          exact mul_le_mul (hkA g) (hωg g) (abs_nonneg _) (by positivity)
        _ ≤ C * δ := by
          rw [← Finset.sum_mul]
          apply mul_le_mul_of_nonneg_right _ hδ.le
          change (∑ g : CLTArm arms, (|c g ^ 2 / pi g| + 1)) ≤ 1 + ∑ g : CLTArm arms, (|c g ^ 2 / pi g| + 1)
          linarith
        _ = r / 2 := by dsimp [δ]; field_simp [hC.ne']
    rw [Real.dist_eq] at hkM
    change r < |V k ω - a| at hω
    have htri := abs_add_le (V k ω - m k) (m k - a)
    rw [show V k ω - m k + (m k - a) = V k ω - a by ring] at htri
    linarith
  let b (k : ℕ) (g : CLTArm arms) := Real.sqrt (n k : ℝ) * (c g / (size k g : ℝ))
  let D (k : ℕ) := ∑ g : CLTArm arms, 2 * B * |t * b k g|
  have hb0 (g : CLTArm arms) : Tendsto (fun k => b k g) atTop (𝓝 0) := by
    have hs := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hnInf)
    have hNum : Tendsto (fun k => c g * (Real.sqrt (n k : ℝ))⁻¹) atTop (𝓝 0) := by
      have hc : Tendsto (fun _ : ℕ => c g) atTop (𝓝 (c g)) := tendsto_const_nhds
      simpa only [mul_zero] using hc.mul hs
    have h := hNum.div (hpi g).2 (hpi g).1.ne'
    rw [zero_div] at h
    apply h.congr
    intro k
    change (c g * (Real.sqrt (n k : ℝ))⁻¹) / ((size k g : ℝ) / (n k : ℝ)) = b k g
    have hsqrt : 0 < Real.sqrt (n k : ℝ) := Real.sqrt_pos.2 (hnR k)
    have hsq := Real.sq_sqrt (hnR k).le
    unfold b
    conv_lhs => arg 2; arg 2; rw [← hsq]
    field_simp [hsqrt.ne', (hsR k g).ne'] <;> ring
  have hD0 : Tendsto D atTop (𝓝 0) := by
    have hf (g : CLTArm arms) : Tendsto (fun k => 2 * B * |t * b k g|) atTop (𝓝 0) := by
      have ht : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
      have hC : Tendsto (fun _ : ℕ => 2 * B) atTop (𝓝 (2 * B)) := tendsto_const_nhds
      simpa only [mul_zero, abs_zero] using hC.mul (ht.mul (hb0 g)).abs
    simpa only [Finset.sum_const_zero] using hsumlim Finset.univ
      (fun g k => 2 * B * |t * b k g|) (fun _ => 0) (fun g _ => hf g)
  have hDn (k : ℕ) : 0 ≤ D k := Finset.sum_nonneg fun g _ => by positivity
  have hDb (k : ℕ) (g : CLTArm arms) : 2 * B * |t * b k g| ≤ D k :=
    Finset.single_le_sum (f := fun g => 2 * B * |t * b k g|) (fun g _ => by positivity) (Finset.mem_univ g)
  have hscale (k : ℕ) (ω : Ω k) :
      (∑ i : Fin (n k), (t * b k (alloc k ω i))^2 * v k (alloc k ω i) i) = t^2 * V k ω := by
    let gamma := alloc k ω
    let f (i : Fin (n k)) := (t * b k (gamma i))^2 * v k (gamma i) i
    change (∑ i, f i) = _
    rw [← Finset.sum_fiberwise Finset.univ gamma f]
    unfold V
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    change (∑ i ∈ assigned gamma g, f i) = t^2 * (A k g * H k g ω)
    calc
      _ = ∑ i ∈ assigned gamma g, (t * b k g)^2 * v k g i := by
        apply Finset.sum_congr rfl
        intro i hi
        have he : gamma i = g := (Finset.mem_filter.mp hi).2
        simp only [f, he]
      _ = _ := by
        rw [← Finset.mul_sum]
        dsimp only [A, H, b]
        change (t * (Real.sqrt (n k : ℝ) * (c g / (size k g : ℝ))))^2 *
          (∑ i ∈ assigned gamma g, v k g i) = _
        rw [mul_pow, mul_pow, Real.sq_sqrt (hnR k).le]
        field_simp [(hnR k).ne', (hsR k g).ne'] <;> ring
  let m (k : ℕ) (g : CLTArm arms) (i : Fin (n k)) := ∫ y : ℝ, y ∂(L k i g).toMeasure
  let E (k : ℕ) (gamma : Fin (n k) → CLTArm arms) : Set (Ω k) := {ω | alloc k ω = gamma}
  let G (x : ℝ) := Complex.exp ((-(t^2) * x / 2 : ℝ) : ℂ)
  let F0 (k : ℕ) (gamma : Fin (n k) → CLTArm arms) : ℂ :=
    if 0 < (P k).toMeasure.real (E k gamma) then
      ∫ ω, Complex.exp (Complex.I * ((t * Real.sqrt (n k : ℝ) *
        (∑ i : Fin (n k), (c (alloc k ω i) / (size k (alloc k ω i) : ℝ)) *
          (Y k ω i - m k (alloc k ω i) i)) : ℝ) : ℂ)) ∂(cond (P k).toMeasure (E k gamma))
    else 1
  change Tendsto (fun k => (P k).toMeasure.real {ω | eps < dist (F0 k (alloc k ω)) (G a)}) atTop (𝓝 0)
  have hE (k : ℕ) (gamma : Fin (n k) → CLTArm arms) : MeasurableSet (E k gamma) :=
    halloc k (show @MeasurableSet _ ⊤ ({gamma} : Set (Fin (n k) → CLTArm arms)) from trivial)
  have hfiber (k : ℕ) (gamma : Fin (n k) → CLTArm arms)
      (hp : 0 < (P k).toMeasure.real (E k gamma)) :
      F0 k gamma = ∫ y : Fin (n k) → ℝ,
        Complex.exp (Complex.I * ((t * (∑ i : Fin (n k), b k (gamma i) *
          (y i - m k (gamma i) i)) : ℝ) : ℂ)) ∂Measure.pi (fun i => (L k i (gamma i)).toMeasure) := by
    let ν := cond (P k).toMeasure (E k gamma)
    let f (y : Fin (n k) → ℝ) := Complex.exp (Complex.I * ((t * (∑ i : Fin (n k),
      b k (gamma i) * (y i - m k (gamma i) i)) : ℝ) : ℂ))
    have hf : Measurable f := by
      apply Complex.continuous_exp.measurable.comp
      apply Measurable.const_mul
      apply Complex.continuous_ofReal.measurable.comp
      apply Measurable.const_mul
      exact Finset.measurable_sum _ (fun i _ => ((measurable_pi_apply i).sub_const _).const_mul _)
    change F0 k gamma = ∫ y, f y ∂Measure.pi (fun i => (L k i (gamma i)).toMeasure)
    have hmap : Measure.map (Y k) ν = Measure.pi (fun i => (L k i (gamma i)).toMeasure) :=
      hproduct k gamma hp
    rw [← hmap, integral_map (hY k).aemeasurable hf.aestronglyMeasurable]
    unfold F0
    rw [if_pos hp]
    apply integral_congr_ae
    have hAE : ∀ᵐ ω ∂ν, ω ∈ E k gamma := by
      have hle : ae ν ≤ ae ((P k).toMeasure.restrict (E k gamma)) := by
        unfold ν ProbabilityTheory.cond
        exact Measure.smul_absolutelyContinuous.ae_le
      exact hle (ae_restrict_mem (hE k gamma))
    filter_upwards [hAE] with ω hω
    have he : alloc k ω = gamma := hω
    simp only [he, f, b]
    rw [mul_assoc t, Finset.mul_sum]
    simp only [mul_assoc]
  have happ (k : ℕ) (ω : Ω k) (hp : 0 < (P k).toMeasure.real (E k (alloc k ω)))
      (hd : D k ≤ 1) :
      dist (F0 k (alloc k ω)) (G (V k ω)) ≤ (Real.exp 1 + 1) * D k * (t^2 * V k ω) := by
    let gamma := alloc k ω
    let M (i : Fin (n k)) := (L k i (gamma i)).toMeasure
    letI (i : Fin (n k)) : IsProbabilityMeasure (M i) := inferInstanceAs (IsProbabilityMeasure (L k i (gamma i)).toMeasure)
    have h := bounded_product_charfun_approx_0280ed67 M B hB (fun i => hbounded k i (gamma i))
      (fun i => b k (gamma i)) t (D k) (hDn k) hd (fun i => hDb k (gamma i))
    dsimp only at h
    have hvInt (i : Fin (n k)) :
        (∫ x : ℝ, (x - (∫ y : ℝ, y ∂(M i)))^2 ∂(M i)) = v k (gamma i) i :=
      (variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable).symm
    have h' : ‖(∫ y, Complex.exp (Complex.I * ((t * (∑ i : Fin (n k), b k (gamma i) *
        (y i - m k (gamma i) i)) : ℝ) : ℂ)) ∂Measure.pi M) -
      Complex.exp ((-(∑ i : Fin (n k), (t * b k (gamma i))^2 * v k (gamma i) i) / 2 : ℝ) : ℂ)‖ ≤
      (Real.exp 1 + 1) * D k * (∑ i : Fin (n k), (t * b k (gamma i))^2 * v k (gamma i) i) := by
      simpa only [hvInt] using h
    rw [hscale k ω] at h'
    rw [hfiber k gamma hp, Complex.dist_eq]
    simpa only [G, neg_mul] using h'
  let N (k : ℕ) : Set (Ω k) := ⋃ gamma ∈ (Finset.univ : Finset (Fin (n k) → CLTArm arms)),
    if 0 < (P k).toMeasure.real (E k gamma) then ∅ else E k gamma
  have hN (k : ℕ) : (P k).toMeasure.real (N k) = 0 := by
    apply le_antisymm _ measureReal_nonneg
    unfold N
    refine le_trans (measureReal_biUnion_finset_le _ _) ?_
    have hz (gamma : Fin (n k) → CLTArm arms) :
        (P k).toMeasure.real (if 0 < (P k).toMeasure.real (E k gamma) then ∅ else E k gamma) = 0 := by
      split_ifs with hg
      · simp
      · exact le_antisymm (le_of_not_gt hg) measureReal_nonneg
    simp only [hz, Finset.sum_const_zero, le_refl]
  have hpos (k : ℕ) (ω : Ω k) (hω : ω ∉ N k) : 0 < (P k).toMeasure.real (E k (alloc k ω)) := by
    by_contra hp
    apply hω
    apply Set.mem_iUnion.mpr
    refine ⟨alloc k ω, Set.mem_iUnion.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [if_neg hp]
    exact rfl
  have hG : Continuous G := by
    apply Complex.continuous_exp.comp
    apply Complex.continuous_ofReal.comp
    exact (continuous_const.mul continuous_id).div_const _
  obtain ⟨r, hr, hnear⟩ := Metric.continuousAt_iff.mp (hG.continuousAt (x := a)) (eps / 2) (by linarith)
  let δ := min 1 (r / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
  let C := (Real.exp 1 + 1) * (t^2 * (|a| + 1))
  have hC0 : Tendsto (fun k => D k * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hD0.mul_const C
  have hlim := hVtail δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [(tendsto_order.mp hD0).2 1 zero_lt_one,
    (tendsto_order.mp hC0).2 (eps / 2) (by linarith)] with k hkD hkC
  let T : Set (Ω k) := {ω | δ < |V k ω - a|}
  have hsub : {ω : Ω k | eps < dist (F0 k (alloc k ω)) (G a)} ⊆ N k ∪ T := by
    intro ω hω
    by_contra hnT
    have hnotN : ω ∉ N k := fun h => hnT (Or.inl h)
    have hbnd : |V k ω - a| ≤ δ := le_of_not_gt (fun h => hnT (Or.inr h))
    have hnear' : dist (G (V k ω)) (G a) < eps / 2 := by
      apply hnear
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hbnd.trans (min_le_right _ _)) (by linarith)
    have hVb : V k ω ≤ |a| + 1 := by
      have h₁ := le_abs_self (V k ω - a)
      have h₂ := le_abs_self a
      have h₃ : |V k ω - a| ≤ 1 := hbnd.trans (min_le_left _ _)
      linarith
    have hclose : dist (F0 k (alloc k ω)) (G (V k ω)) ≤ D k * C := by
      apply (happ k ω (hpos k ω hnotN) hkD.le).trans
      calc
        _ = ((Real.exp 1 + 1) * D k * t^2) * V k ω := by ring
        _ ≤ ((Real.exp 1 + 1) * D k * t^2) * (|a| + 1) :=
          mul_le_mul_of_nonneg_left hVb (by positivity [(hDn k), Real.exp_pos 1])
        _ = D k * C := by dsimp [C]; ring
    change eps < dist (F0 k (alloc k ω)) (G a) at hω
    have htri := dist_triangle (F0 k (alloc k ω)) (G (V k ω)) (G a)
    linarith
  calc
    _ ≤ (P k).toMeasure.real (N k ∪ T) := measureReal_mono hsub (measure_lt_top _ _).ne
    _ ≤ (P k).toMeasure.real (N k) + (P k).toMeasure.real T := measureReal_union_le _ _
    _ = _ := by rw [hN k, zero_add]
  /- @proof-region region.target-node.session.9b192e67ec8807b3 end -/

end

end Statlib.Imported

