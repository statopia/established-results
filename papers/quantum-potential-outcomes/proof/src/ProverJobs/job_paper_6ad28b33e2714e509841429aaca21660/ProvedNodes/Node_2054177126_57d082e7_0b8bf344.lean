import Lean
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Vocabulary
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Base
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.ProvedNodes.Node_1138241013_a95ead7d_0bdb8832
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
theorem neyman_variance_consistency_57d082e7 : ∀ {S R : Type*} [DecidableEq S] [DecidableEq R]
    (arms : Finset (S × R)) (c : CLTArm arms → ℝ)
    (n : ℕ → ℕ) (hnTwo : ∀ k : ℕ, 2 ≤ n k) (hn : Tendsto n atTop atTop)
    (size : ℕ → CLTArm arms → ℕ)
    (hsizePos : ∀ (k : ℕ) (g : CLTArm arms), 0 < size k g)
    (hsizeSum : ∀ k : ℕ, (∑ g : CLTArm arms, size k g) = n k)
    {Ω : ℕ → Type*} [∀ k : ℕ, MeasurableSpace (Ω k)]
    (P : (k : ℕ) → ProbabilityMeasure (Ω k))
    (alloc : (k : ℕ) → Ω k → Fin (n k) → CLTArm arms)
    (halloc : ∀ k : ℕ, @Measurable (Ω k) (Fin (n k) → CLTArm arms) _ ⊤ (alloc k))
    (hcomplete : by
      classical
      exact ∀ k : ℕ,
        let valid : (Fin (n k) → CLTArm arms) → Prop :=
          fun gamma => ∀ g : CLTArm arms, (assigned gamma g).card = size k g
        ∀ gamma : Fin (n k) → CLTArm arms,
          (P k).toMeasure.real {ω : Ω k | alloc k ω = gamma} =
            if valid gamma then ((Finset.univ.filter valid).card : ℝ)⁻¹ else 0)
    (pi : CLTArm arms → ℝ)
    (hpi : ∀ g : CLTArm arms, 0 < pi g ∧
      Tendsto (fun k : ℕ => (size k g : ℝ) / (n k : ℝ)) atTop (𝓝 (pi g)))
    (Y : (k : ℕ) → Ω k → Fin (n k) → ℝ) (hY : ∀ k : ℕ, Measurable (Y k))
    (L : (k : ℕ) → Fin (n k) → CLTArm arms → ProbabilityMeasure ℝ)
    (B : ℝ) (hB : 0 < B)
    (hbounded : ∀ (k : ℕ) (i : Fin (n k)) (g : CLTArm arms),
      (L k i g).toMeasure (Icc (-B) B) = 1)
    (hproduct : ∀ (k : ℕ) (gamma : Fin (n k) → CLTArm arms),
      0 < (P k).toMeasure.real {ω : Ω k | alloc k ω = gamma} →
      Measure.map (Y k)
          (ProbabilityTheory.cond (P k).toMeasure {ω : Ω k | alloc k ω = gamma}) =
        Measure.pi (fun i : Fin (n k) => (L k i (gamma i)).toMeasure))
    (s w : CLTArm arms → ℝ)
    (hs :
      let mu := fun (k : ℕ) (g : CLTArm arms) (i : Fin (n k)) =>
        ∫ y : ℝ, y ∂(L k i g).toMeasure
      ∀ g : CLTArm arms,
        Tendsto (fun k : ℕ => cltPopCov (mu k g) (mu k g)) atTop (𝓝 (s g)))
    (hw :
      let v := fun (k : ℕ) (g : CLTArm arms) (i : Fin (n k)) =>
        ProbabilityTheory.variance (fun y : ℝ => y) (L k i g).toMeasure
      ∀ g : CLTArm arms,
        Tendsto (fun k : ℕ => cltPopMean (v k g)) atTop (𝓝 (w g))),
    let mHat := fun (k : ℕ) (g : CLTArm arms) (ω : Ω k) =>
      (∑ i ∈ assigned (alloc k ω) g, Y k ω i) / (size k g : ℝ)
    let sHat := fun (k : ℕ) (g : CLTArm arms) (ω : Ω k) =>
      (∑ i ∈ assigned (alloc k ω) g, (Y k ω i - mHat k g ω) ^ (2 : ℕ)) /
        ((size k g : ℝ) - 1)
    let vHat := fun (k : ℕ) (ω : Ω k) => by
      classical
      exact ∑ g ∈ Finset.univ.filter (fun g : CLTArm arms => c g ≠ 0),
        (c g) ^ (2 : ℕ) * sHat k g ω / (size k g : ℝ)
    let vN := ∑ g : CLTArm arms, (c g) ^ (2 : ℕ) / pi g * (s g + w g)
    ∀ eps : ℝ, 0 < eps →
      Tendsto (fun k : ℕ => (P k).toMeasure.real
        {ω : Ω k | eps < |(n k : ℝ) * vHat k ω - vN|}) atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.a96610290ad83195 begin -/
  classical
  intro S R _ _ arms c n hnTwo hn size hsizePos hsizeSum Ω _ P alloc halloc
    hcomplete pi hpi Y hY L B hB hbounded hproduct s w hs hw mHat sHat vHat vN
  have hnR : Tendsto (fun k => (n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hnPos (k : ℕ) : 0 < (n k : ℝ) := by
    exact_mod_cast (show 0 < n k from by have := hnTwo k; omega)
  have hmPos (k : ℕ) (g : CLTArm arms) : 0 < (size k g : ℝ) := by
    exact_mod_cast hsizePos k g
  have hmR (g : CLTArm arms) : Tendsto (fun k => (size k g : ℝ)) atTop atTop := by
    convert hnR.atTop_mul_pos (hpi g).1 (hpi g).2 using 1
    ext k
    field_simp [(hnPos k).ne']
  have hnInv : Tendsto (fun k => (n k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnR
  have hmInv (g : CLTArm arms) : Tendsto (fun k => (size k g : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hmR g)
  let mu (k : ℕ) (g : CLTArm arms) (i : Fin (n k)) := ∫ y : ℝ, y ∂(L k i g).toMeasure
  let q (k : ℕ) (g : CLTArm arms) (i : Fin (n k)) := ∫ y : ℝ, y ^ 2 ∂(L k i g).toMeasure
  let v (k : ℕ) (g : CLTArm arms) (i : Fin (n k)) := variance (fun y : ℝ => y) (L k i g).toMeasure
  let theta (k : ℕ) (g : CLTArm arms) := cltPopMean (mu k g)
  let qbar (k : ℕ) (g : CLTArm arms) := cltPopMean (q k g)
  let qHat (k : ℕ) (g : CLTArm arms) (ω : Ω k) :=
    (∑ i ∈ assigned (alloc k ω) g, Y k ω i ^ 2) / (size k g : ℝ)
  let tail (X : (k : ℕ) → Ω k → ℝ) (ε : ℝ) (k : ℕ) :=
    (P k).toMeasure.real {ω | ε < |X k ω|}
  let conv (X : (k : ℕ) → Ω k → ℝ) := ∀ ε : ℝ, 0 < ε → Tendsto (tail X ε) atTop (𝓝 0)
  have hmono (k : ℕ) (a b : Set (Ω k)) (hab : ∀ᵐ ω ∂(P k).toMeasure, ω ∈ a → ω ∈ b) :
      (P k).toMeasure.real a ≤ (P k).toMeasure.real b := by
    exact ENNReal.toReal_mono (by finiteness) (measure_mono_ae hab)
  have hmom1 (k : ℕ) (g : CLTArm arms) := bounded_arm_sample_moment_a95ead7d
    arms (n k) (hnTwo k) (size k) (hsizePos k) (hsizeSum k) (P k) (alloc k)
    (halloc k) (hcomplete k) (Y k) (hY k) (L k) B hB (hbounded k) (hproduct k)
    g (fun x => x) measurable_id B hB (fun x hx => abs_le.mpr hx)
  have hmom2 (k : ℕ) (g : CLTArm arms) := bounded_arm_sample_moment_a95ead7d
    arms (n k) (hnTwo k) (size k) (hsizePos k) (hsizeSum k) (P k) (alloc k)
    (halloc k) (hcomplete k) (Y k) (hY k) (L k) B hB (hbounded k) (hproduct k)
    g (fun x => x ^ 2) (measurable_id.pow_const 2) (B ^ 2) (by positivity) (by
      intro x hx
      have h := abs_le.mpr hx
      rw [abs_of_nonneg (sq_nonneg x), ← sq_abs x]
      nlinarith [abs_nonneg x])
  have hboundConv (X : (k : ℕ) → Ω k → ℝ) (g : CLTArm arms) (A : ℝ)
      (hX : ∀ ε > 0, ∀ k, tail X ε k ≤ 9 * A ^ 2 / ((size k g : ℝ) * ε ^ 2)) : conv X := by
    intro ε hε
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall (hX ε hε))
    have h := tendsto_const_nhds (x := 9 * A ^ 2 / ε ^ 2) |>.mul (hmInv g)
    simp only [mul_zero] at h
    convert h using 1
    ext k
    field_simp [(hmPos k g).ne', hε.ne']
  have hdiff1 (g : CLTArm arms) : conv (fun k ω => mHat k g ω - theta k g) := by
    apply hboundConv _ g B
    intro ε hε k
    exact (hmom1 k g).2.2 ε hε
  have hdiff2 (g : CLTArm arms) : conv (fun k ω => qHat k g ω - qbar k g) := by
    apply hboundConv _ g (B ^ 2)
    intro ε hε k
    exact (hmom2 k g).2.2 ε hε
  have hvalid (k : ℕ) : ∀ᵐ ω ∂(P k).toMeasure,
      ∀ g : CLTArm arms, (assigned (alloc k ω) g).card = size k g := by
    have hf (γ : Fin (n k) → CLTArm arms) : ∀ᵐ ω ∂(P k).toMeasure,
        alloc k ω = γ → ∀ g : CLTArm arms, (assigned γ g).card = size k g := by
      by_cases hγ : ∀ g : CLTArm arms, (assigned γ g).card = size k g
      · exact Eventually.of_forall fun _ _ => hγ
      · rw [ae_iff]
        have he := hcomplete k γ
        dsimp only at he
        rw [if_neg hγ] at he
        have hz := (measureReal_eq_zero_iff (by finiteness)).mp he
        simpa only [_root_.not_imp, hγ, not_false_eq_true, and_true] using hz
    filter_upwards [ae_all_iff.mpr hf] with ω hω
    exact hω (alloc k ω) rfl
  have hq (k : ℕ) (g : CLTArm arms) (i : Fin (n k)) :
      q k g i = (mu k g i) ^ 2 + v k g i := by
    have hb : ∀ᵐ y ∂(L k i g).toMeasure, y ∈ Icc (-B) B := by
      rw [ae_iff]
      change (L k i g).toMeasure (Icc (-B) B)ᶜ = 0
      rw [measure_compl measurableSet_Icc (measure_ne_top _ _),
        IsProbabilityMeasure.measure_univ, hbounded, tsub_self]
    have hlp : MemLp (fun y : ℝ => y) 2 (L k i g).toMeasure := by
      apply MemLp.of_bound measurable_id.aestronglyMeasurable B
      filter_upwards [hb] with y hy
      exact (show ‖y‖ ≤ B by simpa only [Real.norm_eq_abs] using abs_le.mpr hy)
    have hv : v k g i = q k g i - (mu k g i)^2 := variance_eq_sub hlp
    linarith
  have hexpand {ι : Type} (I : Finset ι) (x : ι → ℝ) (a : ℝ) :
      (∑ i ∈ I, (x i - a)^2) = (∑ i ∈ I, (x i)^2) -
        2 * a * (∑ i ∈ I, x i) + (I.card : ℝ) * a^2 := by
    calc
      _ = ∑ i ∈ I, ((x i)^2 - (2*a)*x i + a^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                         Finset.sum_const, nsmul_eq_mul]
  have hpop (k : ℕ) (g : CLTArm arms) : qbar k g - (theta k g)^2 =
      (1 - (n k : ℝ)⁻¹) * cltPopCov (mu k g) (mu k g) + cltPopMean (v k g) := by
    have hne : (n k : ℝ) - 1 ≠ 0 := by
      have ht : (2 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast hnTwo k
      linarith
    have hsum : (∑ i : Fin (n k), mu k g i) = (n k : ℝ) * theta k g := by
      dsimp [theta, cltPopMean]
      field_simp [(hnPos k).ne']
    have hbar : qbar k g = (∑ i : Fin (n k), (mu k g i)^2) / (n k : ℝ) + cltPopMean (v k g) := by
      dsimp only [qbar, cltPopMean]
      simp only [hq, Finset.sum_add_distrib, add_div]
    rw [hbar, cltPopCov]
    simp only [← pow_two]
    change _ = (1 - (n k : ℝ)⁻¹) * ((∑ i : Fin (n k), (mu k g i - theta k g)^2) /
      ((n k : ℝ) - 1)) + _
    rw [hexpand, Finset.card_univ, Fintype.card_fin, hsum]
    field_simp [(hnPos k).ne', hne]
    <;> ring
  have hsample (k : ℕ) (g : CLTArm arms) : ∀ᵐ ω ∂(P k).toMeasure,
      sHat k g ω = ((size k g : ℝ) / ((size k g : ℝ) - 1)) * (qHat k g ω - (mHat k g ω)^2) := by
    filter_upwards [hvalid k] with ω hω
    have hsum : (∑ i ∈ assigned (alloc k ω) g, Y k ω i) = (size k g : ℝ) * mHat k g ω := by
      dsimp only [mHat]
      field_simp [(hmPos k g).ne']
    change (∑ i ∈ assigned (alloc k ω) g, (Y k ω i - mHat k g ω)^2) /
      ((size k g : ℝ) - 1) = _
    rw [hexpand, hω g, hsum]
    by_cases he : (size k g : ℝ) - 1 = 0
    · simp [he]
    · dsimp only [qHat]
      field_simp [(hmPos k g).ne', he]
      <;> ring
  have hdom (X Z : (k : ℕ) → Ω k → ℝ) (C : ℝ) (hC : 0 < C)
      (hXZ : ∀ᶠ k in atTop, ∀ᵐ ω ∂(P k).toMeasure, |X k ω| ≤ C * |Z k ω|)
      (hZ : conv Z) : conv X := by
    intro ε hε
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
      (hZ (ε / C) (div_pos hε hC))
    filter_upwards [hXZ] with k hk
    apply hmono k
    filter_upwards [hk] with ω hω
    intro hx
    change ε < |X k ω| at hx
    change ε / C < |Z k ω|
    exact (div_lt_iff₀ hC).mpr (by linarith)
  have hadd (X Z : (k : ℕ) → Ω k → ℝ) (hX : conv X) (hZ : conv Z) :
      conv (fun k ω => X k ω + Z k ω) := by
    intro ε hε
    have ht (k : ℕ) : tail (fun k ω => X k ω + Z k ω) ε k ≤
        tail X (ε / 2) k + tail Z (ε / 2) k := by
      calc
        _ ≤ (P k).toMeasure.real ({ω | ε / 2 < |X k ω|} ∪ {ω | ε / 2 < |Z k ω|}) := by
          refine measureReal_mono (fun ω hω => ?_) (by finiteness)
          change ε < |X k ω + Z k ω| at hω
          change ε / 2 < |X k ω| ∨ ε / 2 < |Z k ω|
          by_contra! h
          linarith [abs_add_le (X k ω) (Z k ω), h.1, h.2]
        _ ≤ _ := measureReal_union_le _ _
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall ht)
    simpa only [add_zero] using (hX (ε / 2) (by positivity)).add (hZ (ε / 2) (by positivity))
  have hdet (a : ℕ → ℝ) {b : ℝ} (ha : Tendsto a atTop (𝓝 b)) :
      conv (fun k _ => a k - b) := by
    intro ε hε
    have he := (Metric.tendsto_nhds.mp ha) ε hε
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with k hk
    rw [Real.dist_eq] at hk
    have hz : {ω : Ω k | ε < |a k - b|} = ∅ := by
      ext ω
      simp [not_lt.mpr hk.le]
    simp [tail, hz]
  have hmul (a : ℕ → ℝ) {b : ℝ} (ha : Tendsto a atTop (𝓝 b))
      (X : (k : ℕ) → Ω k → ℝ) (hX : conv X) : conv (fun k ω => a k * X k ω) := by
    apply hdom _ X (|b| + 1) (by positivity) _ hX
    filter_upwards [(Metric.tendsto_nhds.mp ha) 1 zero_lt_one] with k hk
    rw [Real.dist_eq] at hk
    have hb : |a k| ≤ |b| + 1 := by
      have ht := abs_add_le (a k - b) b
      rw [sub_add_cancel] at ht
      linarith
    exact Eventually.of_forall fun ω => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have hsq (g : CLTArm arms) : conv (fun k ω => (theta k g)^2 - (mHat k g ω)^2) := by
    apply hdom _ _ (2 * B) (by positivity) _ (hdiff1 g)
    apply Eventually.of_forall
    intro k
    filter_upwards [(hmom1 k g).1] with ω hω
    have hθ : |theta k g| ≤ B := (hmom1 k g).2.1
    have hω' : |mHat k g ω| ≤ B := hω
    have hsum : |theta k g + mHat k g ω| ≤ 2 * B := by
      linarith [abs_add_le (theta k g) (mHat k g ω)]
    rw [show (theta k g)^2 - (mHat k g ω)^2 =
        (theta k g + mHat k g ω) * (theta k g - mHat k g ω) by ring,
      abs_mul, abs_sub_comm (theta k g) (mHat k g ω)]
    exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
  let corr (k : ℕ) (g : CLTArm arms) := (size k g : ℝ) / ((size k g : ℝ) - 1)
  have hcorr (g : CLTArm arms) : Tendsto (fun k => corr k g) atTop (𝓝 1) := by
    have he : Tendsto (fun k => 1 - (size k g : ℝ)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero] using (hmInv g).const_sub 1
    have ht := he.inv₀ one_ne_zero
    simp only [inv_one] at ht
    apply ht.congr'
    filter_upwards [(hmR g).eventually_ge_atTop 2] with k hk
    have hne : (size k g : ℝ) - 1 ≠ 0 := by linarith
    have hne' : 1 - (size k g : ℝ)⁻¹ ≠ 0 := by
      intro hz
      have hz' : (size k g : ℝ) = 1 := by
        have ht' := congrArg (fun x : ℝ => x * (size k g : ℝ)) hz
        field_simp [(hmPos k g).ne'] at ht'
        linarith
      linarith
    dsimp [corr]
    field_simp [(hmPos k g).ne', hne, hne']
  have hpoplim (g : CLTArm arms) :
      Tendsto (fun k => qbar k g - (theta k g)^2) atTop (𝓝 (s g + w g)) := by
    have hfac : Tendsto (fun k => 1 - (n k : ℝ)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero] using hnInv.const_sub 1
    have ht := (hfac.mul (hs g)).add (hw g)
    simp only [one_mul] at ht
    exact ht.congr' (Eventually.of_forall fun k => (hpop k g).symm)
  have hsamplelim (g : CLTArm arms) : conv (fun k ω => sHat k g ω - (s g + w g)) := by
    have hst := hmul (fun k => corr k g) (hcorr g) _ (hadd _ _ (hdiff2 g) (hsq g))
    have hlim : Tendsto (fun k => corr k g * (qbar k g - (theta k g)^2)) atTop (𝓝 (s g + w g)) := by
      simpa only [one_mul] using (hcorr g).mul (hpoplim g)
    apply hdom _ _ 1 zero_lt_one _ (hadd _ _ hst (hdet _ hlim))
    apply Eventually.of_forall
    intro k
    filter_upwards [hsample k g] with ω hω
    rw [one_mul]
    apply le_of_eq
    congr 1
    change sHat k g ω - (s g + w g) =
      corr k g * ((qHat k g ω - qbar k g) + ((theta k g)^2 - (mHat k g ω)^2)) +
        (corr k g * (qbar k g - (theta k g)^2) - (s g + w g))
    rw [hω]
    change corr k g * (qHat k g ω - (mHat k g ω)^2) - (s g + w g) = _
    ring
  let a (k : ℕ) (g : CLTArm arms) := (c g)^2 * ((n k : ℝ) / (size k g : ℝ))
  let b (g : CLTArm arms) := (c g)^2 / pi g
  have ha (g : CLTArm arms) : Tendsto (fun k => a k g) atTop (𝓝 (b g)) := by
    have ht := ((hpi g).2.inv₀ (hpi g).1.ne').const_mul ((c g)^2)
    change Tendsto (fun k => (c g)^2 * ((size k g : ℝ) / (n k : ℝ))⁻¹)
      atTop (𝓝 (b g)) at ht
    apply ht.congr'
    apply Eventually.of_forall
    intro k
    simp [a, inv_div]
  have harm (g : CLTArm arms) : conv (fun k ω => a k g * sHat k g ω - b g * (s g + w g)) := by
    have ht := hmul (fun k => a k g) (ha g) _ (hsamplelim g)
    have hd : Tendsto (fun k => a k g * (s g + w g)) atTop (𝓝 (b g * (s g + w g))) :=
      (ha g).mul tendsto_const_nhds
    apply hdom _ _ 1 zero_lt_one _ (hadd _ _ ht (hdet _ hd))
    exact Eventually.of_forall fun k => Eventually.of_forall fun ω => by
      rw [one_mul]
      apply le_of_eq
      congr 1
      ring
  have hsum (I : Finset (CLTArm arms)) : conv (fun k ω =>
      ∑ g ∈ I, (a k g * sHat k g ω - b g * (s g + w g))) := by
    induction I using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty, sub_self] using
        hdet (fun _ => (0 : ℝ)) (b := 0) tendsto_const_nhds
    | @insert g I hg ih =>
      simpa only [Finset.sum_insert hg] using hadd _ _ (harm g) ih
  have hfinal : conv (fun k ω => (n k : ℝ) * vHat k ω - vN) := by
    apply hdom _ _ 1 zero_lt_one _ (hsum Finset.univ)
    exact Eventually.of_forall fun k => Eventually.of_forall fun ω => by
      rw [one_mul]
      apply le_of_eq
      congr 1
      dsimp only [vHat, vN, b]
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      by_cases hc : c g = 0
      · simp [hc, a]
      · rw [if_pos hc]
        dsimp only [a]
        ring
  exact hfinal
  /- @proof-region region.target-node.session.a96610290ad83195 end -/

end

end Statlib.Imported

