import Lean
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.ExternalNodes.Node_6515c10a3b2a6920f75d
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Vocabulary
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.ProvedNodes
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Base

namespace PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f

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

theorem paper_595886d3665f44b1b2a9beba071ca29f
    {S R : Type*} [Finite S] [Finite R] [DecidableEq S] [DecidableEq R]
    (Y : ℕ → R → Type*) [∀ (k : ℕ) (r : R), Fintype (Y k r)]
    (arms : Finset (S × R))
    (c : ATEArm arms → ℝ)
    (d n : ℕ → ℕ) (hnTwo : ∀ k : ℕ, 2 ≤ n k)
    (hn : Tendsto n atTop atTop)
    (size : ℕ → ATEArm arms → ℕ)
    (hsizePos : ∀ (k : ℕ) (g : ATEArm arms), 0 < size k g)
    (hsizeSum : ∀ k : ℕ, (∑ g : ATEArm arms, size k g) = n k)
    (rho : (k : ℕ) → Fin (n k) → S → ATEMatrix (d k))
    (hrho : ∀ (k : ℕ) (i : Fin (n k)) (a : S),
      (rho k i a).PosSemidef ∧ Matrix.trace (rho k i a) = 1)
    (M : (k : ℕ) → (r : R) → Y k r → ATEMatrix (d k))
    (hMPos : ∀ (k : ℕ) (r : R) (y : Y k r), (M k r y).PosSemidef)
    (hMSum : ∀ (k : ℕ) (r : R), (∑ y : Y k r, M k r y) = (1 : ATEMatrix (d k)))
    (b : (k : ℕ) → (g : ATEArm arms) → Y k g.val.2 → ℝ)
    {Ω : ℕ → Type*} [∀ k : ℕ, MeasurableSpace (Ω k)]
    (trial : (k : ℕ) → ATETrial arms (Y k) (n k) (Ω k))
    (hcomplete : ∀ k : ℕ, (trial k).completeRandomization (size k))
    (hborn : ∀ (k : ℕ) (i : Fin (n k)) (g : ATEArm arms) (y : Y k g.val.2),
      (trial k).law.toMeasure.real ((trial k).potentialEvent i g y) =
        ateBorn (M k g.val.2 y) (rho k i g.val.1))
    (hconsistent : ∀ k : ℕ, (trial k).quantumConsistency)
    (hrandomized : ∀ k : ℕ, (trial k).randomizedAssignment)
    (hindep : ∀ k : ℕ, (trial k).conditionallyIndependent)
    (pi : ATEArm arms → ℝ)
    (hpi : ∀ g : ATEArm arms, 0 < pi g ∧ pi g ≤ 1 ∧
      Tendsto (fun k : ℕ => (size k g : ℝ) / (n k : ℝ)) atTop (𝓝 (pi g)))
    (covStar : ATEArm arms → ATEArm arms → ℝ) (vStar : ATEArm arms → ℝ)
    (sigmaSq : ℝ) (hsigma : 0 < sigmaSq) :
    let P := fun k : ℕ => (trial k).law
    let p := fun (k : ℕ) (i : Fin (n k)) (g : ATEArm arms) (y : Y k g.val.2) =>
      ateBorn (M k g.val.2 y) (rho k i g.val.1)
    let mu := fun (k : ℕ) (g : ATEArm arms) (i : Fin (n k)) =>
      ateWeightedMean (p k i g) (b k g)
    let vbar := fun (k : ℕ) (g : ATEArm arms) =>
      atePopMean (fun i : Fin (n k) => ateWeightedVar (p k i g) (b k g))
    let theta := fun (k : ℕ) (g : ATEArm arms) => atePopMean (mu k g)
    let tauUnit := fun (k : ℕ) (i : Fin (n k)) => ∑ g : ATEArm arms, c g * mu k g i
    let tau := fun k : ℕ => ∑ g : ATEArm arms, c g * theta k g
    let tauVar := fun k : ℕ => atePopCov (tauUnit k) (tauUnit k)
    let estimate := fun (k : ℕ) (ω : Ω k) =>
      ∑ g : ATEArm arms, c g * (trial k).armMean (size k) (b k) g ω
    let exactVar := fun k : ℕ => ProbabilityTheory.variance (estimate k) (P k).toMeasure
    (∀ g h : ATEArm arms,
      Tendsto (fun k : ℕ => atePopCov (mu k g) (mu k h)) atTop (𝓝 (covStar g h))) →
    (∀ g : ATEArm arms, Tendsto (fun k : ℕ => vbar k g) atTop (𝓝 (vStar g))) →
    (∃ B : ℝ, 0 < B ∧ ∀ (k : ℕ) (i : Fin (n k)) (g : ATEArm arms),
      ∀ᵐ ω ∂(P k).toMeasure, |b k g ((trial k).potential i g ω)| ≤ B) →
    Tendsto (fun k : ℕ => (n k : ℝ) * exactVar k) atTop (𝓝 sigmaSq) →
    let vhat := fun (k : ℕ) (ω : Ω k) =>
      ateContrastNeymanVar (trial k) (size k) (b k) c ω
    let tauStar := ∑ g : ATEArm arms, ∑ h : ATEArm arms, c g * c h * covStar g h
    let vN := ∑ g : ATEArm arms, c g ^ (2 : ℕ) / pi g * (covStar g g + vStar g)
    let kappaSq := sigmaSq / vN
    ateNormalLimit P (fun k ω => (estimate k ω - tau k) / Real.sqrt (exactVar k)) 1 ∧
    Tendsto tauVar atTop (𝓝 tauStar) ∧
    (∀ᶠ k in atTop, ∀ g : ATEArm arms, c g ≠ 0 → 2 ≤ size k g) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun k : ℕ =>
      (P k).toMeasure.real {ω : Ω k | ε ≤ |(n k : ℝ) * vhat k ω - vN|}) atTop (𝓝 0)) ∧
    0 < vN ∧
    kappaSq = 1 - tauStar / vN ∧ 0 < kappaSq ∧ kappaSq ≤ 1 ∧
    ateNormalLimit P (fun k ω => (estimate k ω - tau k) / Real.sqrt (vhat k ω))
      (Real.toNNReal kappaSq) ∧
    ∀ alpha : ℝ, 0 < alpha → alpha < 1 →
      let z : ℝ := sInf {x : ℝ | 1 - alpha / 2 ≤ ateGaussianCDF 1 x}
      let coverage := fun k : ℕ => (P k).toMeasure.real {ω : Ω k |
        tau k ∈ Icc (estimate k ω - z * Real.sqrt (vhat k ω))
          (estimate k ω + z * Real.sqrt (vhat k ω))}
      1 - alpha ≤ Filter.liminf coverage atTop
:= by
  /- @proof-region region.root.f2c82a276d74 begin -/
  classical
  intro P p mu vbar theta tauUnit tau tauVar estimate exactVar hcov hv hbounded hvar
  intro vhat tauStar vN kappaSq
  have hnpos (k : ℕ) : (0 : ℝ) < n k := by
    exact_mod_cast (show 0 < n k by have := hnTwo k; omega)
  have hpi' (g : ATEArm arms) : 0 < pi g ∧
      Tendsto (fun k => (size k g : ℝ) / (n k : ℝ)) atTop (𝓝 (pi g)) :=
    ⟨(hpi g).1, (hpi g).2.2⟩
  have hsizeInf (g : ATEArm arms) : Tendsto (fun k => size k g) atTop atTop := by
    refine Filter.tendsto_atTop.2 fun m => ?_
    have hm : ∃ L : ℕ, (m : ℝ) / (pi g / 2) < L := exists_nat_gt _
    obtain ⟨L, hL⟩ := hm
    have hfrac := ((hpi' g).2).eventually_const_lt (show pi g / 2 < pi g by
      linarith [(hpi' g).1])
    filter_upwards [hfrac, hn.eventually_ge_atTop L] with k hk hkn
    have hkn' : (L : ℝ) ≤ n k := by exact_mod_cast hkn
    have hhalf : 0 < pi g / 2 := by linarith [(hpi' g).1]
    have hmk := (div_lt_iff₀ hhalf).mp (hL.trans_le hkn')
    have hk' := (lt_div_iff₀ (hnpos k)).mp hk
    exact_mod_cast (show (m : ℝ) ≤ size k g by linarith)
  have hsizeTwo : ∀ᶠ k in atTop, ∀ g : ATEArm arms, c g ≠ 0 → 2 ≤ size k g :=
    Filter.eventually_all.2 fun g => ((hsizeInf g).eventually_ge_atTop 2).mono fun _ hk _ => hk
  have hp (k : ℕ) (i : Fin (n k)) (g : ATEArm arms) (y : Y k g.val.2) :
      (P k).toMeasure.real ((trial k).potentialEvent i g y) = p k i g y := hborn k i g y
  have hsample (g : ATEArm arms) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun k => (P k).toMeasure.real {ω : Ω k |
        ε ≤ |(trial k).sampleVar (size k) (b k) g ω -
          (atePopCov (mu k g) (mu k g) + vbar k g)|}) atTop (𝓝 0) := by
    simpa only [hp, mu, vbar, P] using
      arm_sample_variance_consistency_330d8cec hnTwo hn trial size hsizePos hsizeSum
        hsizeInf hcomplete hconsistent hrandomized hindep b hbounded g ε hε
  let Alloc := fun k => Fin (n k) → ATEArm arms
  letI : ∀ k, MeasurableSpace (Alloc k) := fun _ => ⊤
  let A (k : ℕ) : Measure (Alloc k) := Measure.map (trial k).alloc (P k).toMeasure
  let F (k : ℕ) (γ : Alloc k) := ProbabilityTheory.cond (P k).toMeasure ((trial k).allocEvent γ)
  let T (k : ℕ) (γ : Alloc k) : ℝ := ∑ g, (c g / (size k g : ℝ)) *
    (∑ i ∈ ATETrial.assigned γ g, mu k g i)
  let Q (k : ℕ) (ω : Ω k) : ℝ := ∑ i : Fin (n k),
    (c ((trial k).alloc ω i) / (size k ((trial k).alloc ω i) : ℝ)) *
      ((trial k).score (b k) ω i - mu k ((trial k).alloc ω i) i)
  let VQ (k : ℕ) := ∫ γ, ProbabilityTheory.variance (Q k) (F k γ) ∂(A k)
  have hrow (k : ℕ) :
      (∀ ω, estimate k ω - tau k = T k ((trial k).alloc ω) - tau k + Q k ω) ∧
      ((n k : ℝ) * ProbabilityTheory.variance (T k) (A k) =
        (∑ g, c g ^ 2 * ((n k : ℝ) / (size k g : ℝ)) * atePopCov (mu k g) (mu k g)) - tauVar k) ∧
      ((n k : ℝ) * VQ k = ∑ g, c g ^ 2 * ((n k : ℝ) / (size k g : ℝ)) * vbar k g) ∧
      exactVar k = ProbabilityTheory.variance (T k) (A k) + VQ k := by
    simpa only [A, F, T, Q, VQ, hp, mu, vbar, tau, theta, tauVar, tauUnit, estimate, exactVar, P] using
      row_contrast_variance_59c6bc29 (hnTwo k) (trial k) (size k) (hsizePos k)
        (hsizeSum k) (hcomplete k) (hconsistent k) (hrandomized k) (hindep k) (b k) c
  have hInvSize (g : ATEArm arms) : Tendsto (fun k => (n k : ℝ) / (size k g : ℝ)) atTop
      (𝓝 ((pi g)⁻¹)) := by
    simpa only [inv_div] using ((hpi' g).2).inv₀ (ne_of_gt (hpi' g).1)
  have hsumLim (s : Finset (ATEArm arms)) (u : ATEArm arms → ℕ → ℝ) (l : ATEArm arms → ℝ)
      (hu : ∀ i, Tendsto (u i) atTop (𝓝 (l i))) :
      Tendsto (fun k => ∑ i ∈ s, u i k) atTop (𝓝 (∑ i ∈ s, l i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hu i).add ih
  have hTauRow (k : ℕ) : tauVar k =
      ∑ g, ∑ h, c g * c h * atePopCov (mu k g) (mu k h) := by
    have hmean : atePopMean (tauUnit k) = ∑ g, c g * atePopMean (mu k g) := by
      simp only [atePopMean, tauUnit, Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [tauVar, atePopCov, hmean, tauUnit, ← Finset.sum_sub_distrib,
      ← mul_sub, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hTauLim : Tendsto tauVar atTop (𝓝 tauStar) := by
    have h (inner_g : ATEArm arms) : Tendsto
        (fun k => ∑ h, c inner_g * c h * atePopCov (mu k inner_g) (mu k h)) atTop
        (𝓝 (∑ h, c inner_g * c h * covStar inner_g h)) :=
      hsumLim (Finset.univ : Finset (ATEArm arms))
        (fun j k => c inner_g * c j * atePopCov (mu k inner_g) (mu k j))
        (fun j => c inner_g * c j * covStar inner_g j)
        (fun j => tendsto_const_nhds.mul (hcov inner_g j))
    exact (hsumLim (Finset.univ : Finset (ATEArm arms)) _ _ h).congr' (Eventually.of_forall fun k => (hTauRow k).symm)
  have hTauNonneg : 0 ≤ tauStar := by
    apply ge_of_tendsto hTauLim
    exact Eventually.of_forall fun k => by
      simp only [tauVar, atePopCov]
      exact div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (by
        first
        | exact sub_nonneg.mpr (show (1 : ℝ) ≤ n k by
            have hk : (2 : ℝ) ≤ n k := by exact_mod_cast hnTwo k
            linarith)
        | exact Nat.cast_nonneg _)
  let aStar := (∑ g, c g ^ 2 * (pi g)⁻¹ * covStar g g) - tauStar
  let qStar := ∑ g, c g ^ 2 * (pi g)⁻¹ * vStar g
  have haLim : Tendsto (fun k => (n k : ℝ) * ProbabilityTheory.variance (T k) (A k))
      atTop (𝓝 aStar) := by
    have ht := hsumLim (Finset.univ : Finset (ATEArm arms)) (fun g k => c g ^ 2 * ((n k : ℝ) / (size k g : ℝ)) *
        atePopCov (mu k g) (mu k g)) (fun g => c g ^ 2 * (pi g)⁻¹ * covStar g g)
        (fun g => (tendsto_const_nhds.mul (hInvSize g)).mul (hcov g g))
    exact (ht.sub hTauLim).congr' (Eventually.of_forall fun k => (hrow k).2.1.symm)
  have hqLim : Tendsto (fun k => (n k : ℝ) * VQ k) atTop (𝓝 qStar) := by
    have ht := hsumLim (Finset.univ : Finset (ATEArm arms)) (fun g k => c g ^ 2 * ((n k : ℝ) / (size k g : ℝ)) *
        vbar k g) (fun g => c g ^ 2 * (pi g)⁻¹ * vStar g)
        (fun g => (tendsto_const_nhds.mul (hInvSize g)).mul (hv g))
    exact ht.congr' (Eventually.of_forall fun k => (hrow k).2.2.1.symm)
  have hqNonneg : 0 ≤ qStar := by
    apply ge_of_tendsto hqLim
    exact Eventually.of_forall fun k => mul_nonneg (hnpos k).le
      (integral_nonneg fun γ => ProbabilityTheory.variance_nonneg _ _)
  have hsumVar : aStar + qStar = sigmaSq := by
    apply tendsto_nhds_unique ((haLim.add hqLim).congr' ?_) hvar
    exact Eventually.of_forall fun k => by
      change (n k : ℝ) * ProbabilityTheory.variance (T k) (A k) + (n k : ℝ) * VQ k =
        (n k : ℝ) * exactVar k
      rw [(hrow k).2.2.2, mul_add]
  have hvNId : vN = sigmaSq + tauStar := by
    rw [← hsumVar]
    simp only [vN, aStar, qStar, div_eq_mul_inv, mul_add, Finset.sum_add_distrib]
    ring
  have hvNPos : 0 < vN := by rw [hvNId]; linarith
  have hkId : kappaSq = 1 - tauStar / vN := by
    dsimp [kappaSq]
    apply (div_eq_iff (ne_of_gt hvNPos)).2
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hvNPos), one_mul]
    linarith [hvNId]
  have hkPos : 0 < kappaSq := div_pos hsigma hvNPos
  have hkLe : kappaSq ≤ 1 := by rw [hkId]; linarith [div_nonneg hTauNonneg hvNPos.le]
  have hresCF : ∀ t : ℝ, Tendsto (fun k => ∫ γ,
      ‖(∫ ω, Complex.exp (Complex.I * ((t * Real.sqrt (n k : ℝ) * Q k ω : ℝ) : ℂ))
          ∂(F k γ)) - Complex.exp ((-(t ^ (2 : ℕ) * qStar) / 2 : ℝ) : ℂ)‖ ∂(A k))
      atTop (𝓝 (0 : ℝ)) := by
    have hf := conditional_measurement_cf_6c7b4b69 n hnTwo hn size hsizePos hsizeSum pi hpi'
      trial hcomplete hconsistent hrandomized hindep b c hbounded qStar hqNonneg
    simp only [hp, Q, mu, F, A, P, VQ] at hf hqLim ⊢
    exact hf hqLim
  let InProb (X : (k : ℕ) → Ω k → ℝ) (x : ℝ) := ∀ ε : ℝ, 0 < ε →
    Tendsto (fun k => (P k).toMeasure.real {ω | ε ≤ |X k ω - x|}) atTop (𝓝 0)
  have hTailBound (X : ℕ → ℝ) (Z : ℕ → ℝ)
      (hZ : Tendsto Z atTop (𝓝 0)) (h₀ : ∀ k, 0 ≤ X k)
      (hXZ : ∀ᶠ k in atTop, X k ≤ Z k) : Tendsto X atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZ
      (Eventually.of_forall h₀) hXZ
  have hInAdd (X Y' : (k : ℕ) → Ω k → ℝ) (x y : ℝ)
      (hX : InProb X x) (hY : InProb Y' y) : InProb (fun k ω => X k ω + Y' k ω) (x + y) := by
    intro ε hε
    have hε' : 0 < ε / 2 := by positivity
    have ht := (hX (ε / 2) hε').add (hY (ε / 2) hε')
    rw [zero_add] at ht
    apply hTailBound _ _ ht (fun _ => measureReal_nonneg)
    apply Eventually.of_forall
    intro k
    refine (measureReal_mono (s₂ := {ω | ε / 2 ≤ |X k ω - x|} ∪
      {ω | ε / 2 ≤ |Y' k ω - y|}) ?_ (by finiteness)).trans (measureReal_union_le _ _)
    intro ω hω
    by_contra hbad
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hbad
    change ε ≤ |X k ω + Y' k ω - (x + y)| at hω
    rw [show X k ω + Y' k ω - (x + y) = (X k ω - x) + (Y' k ω - y) by ring] at hω
    linarith [abs_add_le (X k ω - x) (Y' k ω - y), hbad.1, hbad.2]
  have hInSample (g : ATEArm arms) : InProb (fun k => (trial k).sampleVar (size k) (b k) g)
      (covStar g g + vStar g) := by
    intro ε hε
    have hε' : 0 < ε / 2 := by positivity
    apply hTailBound _ _ (hsample g (ε / 2) hε') (fun _ => measureReal_nonneg)
    have ht := Metric.tendsto_nhds.mp ((hcov g g).add (hv g)) (ε / 2) hε'
    filter_upwards [ht] with k hk
    refine measureReal_mono ?_ (by finiteness)
    intro ω hω
    rw [Real.dist_eq] at hk
    change ε ≤ |(trial k).sampleVar (size k) (b k) g ω - (covStar g g + vStar g)| at hω
    change ε / 2 ≤ |(trial k).sampleVar (size k) (b k) g ω -
      (atePopCov (mu k g) (mu k g) + vbar k g)|
    set Sg := (trial k).sampleVar (size k) (b k) g ω
    set M := atePopCov (mu k g) (mu k g) + vbar k g
    set L := covStar g g + vStar g
    have ha := abs_add_le (Sg - M) (M - L)
    rw [show Sg - M + (M - L) = Sg - L by ring] at ha
    linarith
  have hInScale (X : (k : ℕ) → Ω k → ℝ) (x : ℝ) (f : ℕ → ℝ) (a : ℝ)
      (hX : InProb X x) (hf : Tendsto f atTop (𝓝 a)) :
      InProb (fun k ω => f k * X k ω) (a * x) := by
    intro ε hε
    let δ := ε / (2 * (|a| + 1))
    let η := min 1 (ε / (2 * (|x| + 1)))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hη : 0 < η := by dsimp [η]; positivity
    apply hTailBound _ _ (hX δ hδ) (fun _ => measureReal_nonneg)
    filter_upwards [Metric.tendsto_nhds.mp hf η hη] with k hk
    rw [Real.dist_eq] at hk
    have hfa : |f k - a| < 1 := hk.trans_le (min_le_left _ _)
    have hfx : |f k - a| < ε / (2 * (|x| + 1)) := hk.trans_le (min_le_right _ _)
    have hfk : |f k| ≤ |a| + 1 := by
      have H := abs_add_le (f k - a) a
      rw [sub_add_cancel] at H
      linarith
    refine measureReal_mono ?_ (by finiteness)
    intro ω hω
    change ε ≤ |f k * X k ω - a * x| at hω
    change δ ≤ |X k ω - x|
    by_contra! hbad
    have h₁ : |f k| * |X k ω - x| < ε / 2 := by
      calc
        _ ≤ (|a| + 1) * |X k ω - x| := mul_le_mul_of_nonneg_right hfk (abs_nonneg _)
        _ < (|a| + 1) * δ := mul_lt_mul_of_pos_left hbad (by positivity)
        _ = ε / 2 := by dsimp [δ]; field_simp
    have h₂ : |f k - a| * |x| < ε / 2 := by
      calc
        _ ≤ |f k - a| * (|x| + 1) := by gcongr; linarith
        _ < (ε / (2 * (|x| + 1))) * (|x| + 1) := mul_lt_mul_of_pos_right hfx (by positivity)
        _ = ε / 2 := by field_simp
    rw [show f k * X k ω - a * x = f k * (X k ω - x) + (f k - a) * x by ring] at hω
    have H := abs_add_le (f k * (X k ω - x)) ((f k - a) * x)
    rw [abs_mul, abs_mul] at H
    linarith
  have hInNeyman : InProb (fun k ω => (n k : ℝ) * vhat k ω) vN := by
    let f (g : ATEArm arms) (k : ℕ) := c g ^ 2 * ((n k : ℝ) / (size k g : ℝ))
    let X (g : ATEArm arms) (k : ℕ) (ω : Ω k) := f g k * (trial k).sampleVar (size k) (b k) g ω
    let L (g : ATEArm arms) := c g ^ 2 / pi g * (covStar g g + vStar g)
    have hX (g : ATEArm arms) : InProb (X g) (L g) := by
      simp only [X, L, div_eq_mul_inv]
      exact hInScale _ _ (f g) _ (hInSample g) (tendsto_const_nhds.mul (hInvSize g))
    have hS (s : Finset (ATEArm arms)) :
        InProb (fun k ω => ∑ g ∈ s, X g k ω) (∑ g ∈ s, L g) := by
      induction s using Finset.induction_on with
      | empty =>
        intro ε hε
        simpa [Finset.sum_empty, not_le_of_gt hε] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      | @insert g s hg ih =>
        simp only [Finset.sum_insert hg]
        exact hInAdd _ _ _ _ (hX g) ih
    have hEq (k : ℕ) (ω : Ω k) : (n k : ℝ) * vhat k ω = ∑ g, X g k ω := by
      simp only [vhat, ateContrastNeymanVar, Finset.mul_sum, Finset.sum_filter, X, f]
      apply Finset.sum_congr rfl
      intro g _
      by_cases hg : c g = 0
      · simp [hg]
      · rw [if_pos hg]
        simp only [div_eq_mul_inv]
        ring
    intro ε hε
    simpa only [hEq, vN, L] using hS Finset.univ ε hε
  have hmuBound : ∃ B : ℝ, 0 < B ∧ ∀ k g i, |mu k g i| ≤ B := by
    obtain ⟨B, hB, hb⟩ := hbounded
    refine ⟨B, hB, ?_⟩
    intro k g i
    letI : MeasurableSpace (Y k g.val.2) := ⊤
    letI : DiscreteMeasurableSpace (Y k g.val.2) := ⟨fun _ => trivial⟩
    have hm : Measurable ((trial k).potential i g) := (trial k).measurablePotential i g
    have hsum : ∑ y, p k i g y = 1 := by
      simp only [← hp k i g]
      change (∑ y, (P k).toMeasure.real (((trial k).potential i g) ⁻¹' {y})) = 1
      rw [sum_measureReal_preimage_singleton Finset.univ (fun y _ => (measurableSet_singleton y).preimage hm)]
      simp
    have hpoint (y : Y k g.val.2) : |p k i g y * b k g y| ≤ p k i g y * B := by
      have hpos : 0 ≤ p k i g y := by rw [← hp]; exact measureReal_nonneg
      rw [abs_mul, abs_of_nonneg hpos]
      by_cases hy : |b k g y| ≤ B
      · exact mul_le_mul_of_nonneg_left hy hpos
      · have he : (P k).toMeasure ((trial k).potentialEvent i g y) = 0 := by
          apply measure_mono_null _ (ae_iff.mp (hb k i g))
          intro ω hω
          change (trial k).potential i g ω = y at hω
          simpa only [Set.mem_setOf_eq, hω] using hy
        rw [← hp, Measure.real, he]
        simp
    simp only [mu, ateWeightedMean, mul_comm (b k g _)]
    calc
      _ ≤ ∑ y, |p k i g y * b k g y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, p k i g y * B := Finset.sum_le_sum fun y _ => hpoint y
      _ = B := by rw [← Finset.sum_mul, hsum, one_mul]
  have hMax (g : ATEArm arms) : Tendsto (fun k =>
      (⨆ i : Fin (n k), |mu k g i - theta k g| ^ 2) / (n k : ℝ)) atTop (𝓝 0) := by
    obtain ⟨B, hB, hb⟩ := hmuBound
    have hnR : Tendsto (fun k => (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
    apply hTailBound _ _ (hnR.const_div_atTop ((2 * B) ^ 2))
    · intro k
      let i : Fin (n k) := ⟨0, by have := hnTwo k; omega⟩
      exact div_nonneg ((sq_nonneg _).trans (Finite.le_ciSup
        (fun j : Fin (n k) => |mu k g j - theta k g| ^ 2) i)) (hnpos k).le
    · apply Eventually.of_forall
      intro k
      letI : Nonempty (Fin (n k)) := ⟨⟨0, by have := hnTwo k; omega⟩⟩
      apply div_le_div_of_nonneg_right _ (hnpos k).le
      apply ciSup_le
      intro i
      have ht : |theta k g| ≤ B := by
        change |(∑ j : Fin (n k), mu k g j) / (n k : ℝ)| ≤ B
        rw [abs_div, abs_of_pos (hnpos k), div_le_iff₀ (hnpos k)]
        calc
          _ ≤ ∑ j, |mu k g j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin (n k), B := Finset.sum_le_sum fun j _ => hb k g j
          _ = B * (n k : ℝ) := by simp [mul_comm]
      have hdiff : |mu k g i - theta k g| ≤ 2 * B := by
        have hh := abs_add_le (mu k g i) (-theta k g)
        rw [abs_neg, ← sub_eq_add_neg] at hh
        linarith [hb k g i]
      gcongr
  let Rec (k : ℕ) := Σ g : ATEArm arms, Y k g.val.2
  letI : ∀ k, MeasurableSpace (Rec k) := fun _ => ⊤
  letI : ∀ k, MeasurableSpace (Fin (n k) → Rec k) := fun _ => ⊤
  letI (k : ℕ) : DiscreteMeasurableSpace (Fin (n k) → Rec k) := ⟨fun _ => trivial⟩
  letI (k : ℕ) : DiscreteMeasurableSpace (Alloc k) := ⟨fun _ => trivial⟩
  have hRec (k : ℕ) : Measurable (fun ω i => ((trial k).record ω i : Rec k)) :=
    (trial k).measurableRecord
  have hAlloc (k : ℕ) : Measurable ((trial k).alloc : Ω k → Alloc k) := by
    exact (Measurable.of_discrete (f := fun (r : Fin (n k) → Rec k) i => (r i).1)).comp (hRec k)
  have hEst (k : ℕ) : Measurable (estimate k) := by
    let f (r : Fin (n k) → Rec k) : ℝ := ∑ g, c g *
      ((∑ i ∈ ATETrial.assigned (fun j => (r j).1) g, b k (r i).1 (r i).2) / (size k g : ℝ))
    have hf : Measurable f := Measurable.of_discrete
    have he : estimate k = f ∘ (trial k).record := rfl
    rw [he]
    exact hf.comp (hRec k)
  have hQ (k : ℕ) : Measurable (Q k) := by
    let f (r : Fin (n k) → Rec k) : ℝ := ∑ i,
      (c (r i).1 / (size k (r i).1 : ℝ)) * (b k (r i).1 (r i).2 - mu k (r i).1 i)
    have hf : Measurable f := Measurable.of_discrete
    have he : Q k = f ∘ (trial k).record := rfl
    rw [he]
    exact hf.comp (hRec k)
  let U (k : ℕ) (ω : Ω k) := Real.sqrt (n k : ℝ) * (estimate k ω - tau k)
  have hU (k : ℕ) : Measurable (U k) := (hEst k |>.sub_const (tau k)).const_mul _
  let m := Fintype.card (ATEArm arms)
  let e : ATEArm arms ≃ Fin m := Fintype.equivFin _
  let aFin (k : ℕ) (ω : Ω k) (i : Fin (n k)) := e ((trial k).alloc ω i)
  have haFin (k : ℕ) : Measurable (aFin k) :=
    (Measurable.of_discrete (f := fun γ : Alloc k => fun i => e (γ i))).comp (hAlloc k)
  let AF (k : ℕ) := (P k).map (haFin k).aemeasurable
  have hFinSize (k : ℕ) : (∑ q : Fin m, size k (e.symm q)) = n k :=
    (e.symm.sum_comp (size k)).trans (hsizeSum k)
  have hUniform (k : ℕ) (l : Fin (n k) → Fin m) :
      let valid := Finset.univ.filter (fun a : Fin (n k) → Fin m =>
        ∀ q : Fin m, (Finset.univ.filter (fun i : Fin (n k) => a i = q)).card = size k (e.symm q))
      (AF k).toMeasure.real {l} = if l ∈ valid then (1 : ℝ) / valid.card else 0 := by
    let encode (γ : Alloc k) : Fin (n k) → Fin m := fun i => e (γ i)
    let decode (l' : Fin (n k) → Fin m) : Alloc k := fun i => e.symm (l' i)
    have hd (γ : Alloc k) : decode (encode γ) = γ := by funext i; exact e.symm_apply_apply _
    have he (l' : Fin (n k) → Fin m) : encode (decode l') = l' := by funext i; exact e.apply_symm_apply _
    have hvalid (l' : Fin (n k) → Fin m) :
        (∀ q : Fin m, (Finset.univ.filter (fun i : Fin (n k) => l' i = q)).card = size k (e.symm q)) ↔
          ∀ g : ATEArm arms, (ATETrial.assigned (decode l') g).card = size k g := by
      have hfilter (g : ATEArm arms) : ATETrial.assigned (decode l') g =
          Finset.univ.filter (fun i : Fin (n k) => l' i = e g) := by
        ext i
        simp only [ATETrial.assigned, Finset.mem_filter, Finset.mem_univ, true_and, decode]
        rw [← e.apply_eq_iff_eq, e.apply_symm_apply]
      constructor
      · intro h g
        rw [hfilter, ← e.symm_apply_apply g]
        simpa only [e.apply_symm_apply] using h (e g)
      · intro h q
        simpa only [hfilter, e.apply_symm_apply] using h (e.symm q)
    let validF := Finset.univ.filter (fun a : Fin (n k) → Fin m =>
      ∀ q : Fin m, (Finset.univ.filter (fun i : Fin (n k) => a i = q)).card = size k (e.symm q))
    let validA := Finset.univ.filter (fun γ : Alloc k =>
      ∀ g : ATEArm arms, (ATETrial.assigned γ g).card = size k g)
    have hcard : validA.card = validF.card := by
      refine Finset.card_bij' (fun γ _ => encode γ) (fun l' _ => decode l') ?_ ?_ (fun γ _ => hd γ) (fun l' _ => he l')
      · intro γ hg
        simp only [validA, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        simp only [validF, Finset.mem_filter, Finset.mem_univ, true_and]
        apply (hvalid (encode γ)).2
        rw [hd γ]
        exact hg
      · intro l' hl
        simp only [validF, Finset.mem_filter, Finset.mem_univ, true_and] at hl
        simp only [validA, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hvalid _).1 hl
    have hpre : (aFin k) ⁻¹' {l} = (trial k).allocEvent (decode l) := by
      ext ω
      change encode ((trial k).alloc ω) = l ↔ (trial k).alloc ω = decode l
      constructor
      · intro h
        rw [← hd ((trial k).alloc ω), h]
      · intro h
        rw [h, he]
    change (AF k).toMeasure.real {l} = if l ∈ validF then _ else _
    dsimp only [AF]
    rw [ProbabilityMeasure.toMeasure_map, Measure.real, Measure.map_apply (haFin k) (measurableSet_singleton _), hpre]
    change (P k).toMeasure.real ((trial k).allocEvent (decode l)) = _
    have hh := hcomplete k
    unfold ATETrial.completeRandomization at hh
    rw [hh]
    change (if (∀ g : ATEArm arms, (ATETrial.assigned (decode l) g).card = size k g)
      then ((validA.card : ℝ)⁻¹) else 0) = _
    rw [hcard]
    have hmem : l ∈ validF ↔ ∀ g : ATEArm arms,
        (ATETrial.assigned (decode l) g).card = size k g := by
      simpa only [validF, Finset.mem_filter, Finset.mem_univ, true_and] using hvalid l
    by_cases hl : l ∈ validF
    · rw [if_pos (hmem.mp hl), if_pos hl, one_div]
    · rw [if_neg (fun h => hl (hmem.mpr h)), if_neg hl]
  let TF (k : ℕ) (l : Fin (n k) → Fin m) := ∑ q : Fin m, c (e.symm q) *
    ((∑ i ∈ Finset.univ.filter (fun i : Fin (n k) => l i = q), mu k (e.symm q) i) / (size k (e.symm q) : ℝ))
  have hTF (k : ℕ) (l : Fin (n k) → Fin m) : TF k l = T k (fun i => e.symm (l i)) := by
    unfold TF
    rw [← e.sum_comp (fun q : Fin m => c (e.symm q) *
      ((∑ i ∈ Finset.univ.filter (fun i : Fin (n k) => l i = q), mu k (e.symm q) i) / (size k (e.symm q) : ℝ)))]
    simp only [e.symm_apply_apply, T]
    apply Finset.sum_congr rfl
    intro g _
    have heq : Finset.univ.filter (fun i : Fin (n k) => l i = e g) =
        ATETrial.assigned (fun i => e.symm (l i)) g := by
      ext i
      simp only [ATETrial.assigned, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← e.apply_eq_iff_eq (x := e.symm (l i)) (y := g), e.apply_symm_apply]
    rw [heq]
    ring
  have hTFMeas (k : ℕ) : Measurable (TF k) := Measurable.of_discrete
  have hTMeas (k : ℕ) : Measurable (T k) := Measurable.of_discrete
  have hCovFin (k : ℕ) : ProbabilityTheory.covariance (TF k) (TF k) (AF k).toMeasure =
      ProbabilityTheory.variance (T k) (A k) := by
    have heq : TF k ∘ aFin k = T k ∘ (trial k).alloc := by
      funext ω
      change TF k (aFin k ω) = T k ((trial k).alloc ω)
      rw [hTF]
      simp only [aFin, e.symm_apply_apply]
    have h₁ := ProbabilityTheory.covariance_map (hTFMeas k).aestronglyMeasurable
      (hTFMeas k).aestronglyMeasurable (haFin k).aemeasurable (μ := (P k).toMeasure)
    have h₂ := ProbabilityTheory.covariance_map (hTMeas k).aestronglyMeasurable
      (hTMeas k).aestronglyMeasurable (hAlloc k).aemeasurable (μ := (P k).toMeasure)
    simp only [AF, ProbabilityMeasure.toMeasure_map]
    rw [h₁, heq, ← h₂]
    exact ProbabilityTheory.covariance_self (hTMeas k).aemeasurable
  obtain ⟨V, G, hV, hG, hGlim⟩ := ext_complete_randomization_central_limit_theorem_li_6515c10a
    m 1 n hnTwo hn (fun k q => size k (e.symm q)) (fun k q => hsizePos k (e.symm q)) hFinSize
    (fun k i q => mu k (e.symm q) i) (fun q _ => c (e.symm q)) AF hUniform
    (fun q => pi (e.symm q)) (fun q => hpi' (e.symm q))
    (fun q r => covStar (e.symm q) (e.symm r)) (fun q r => hcov (e.symm q) (e.symm r))
    (fun q => hMax (e.symm q))
  have hV00 : V 0 0 = aStar := by
    have hEval : Continuous (fun W : Matrix (Fin 1) (Fin 1) ℝ => W 0 0) :=
      (continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))
    have hh := (hEval.continuousAt.tendsto).comp hV
    change Tendsto (fun k => (n k : ℝ) * ProbabilityTheory.covariance (TF k) (TF k) (AF k).toMeasure)
      atTop (𝓝 (V 0 0)) at hh
    simp only [hCovFin] at hh
    exact tendsto_nhds_unique hh haLim
  have haNonneg : 0 ≤ aStar := ge_of_tendsto haLim (Eventually.of_forall fun k =>
    mul_nonneg (hnpos k).le (ProbabilityTheory.variance_nonneg _ _))
  let D (k : ℕ) (γ : Alloc k) := Real.sqrt (n k : ℝ) * (T k γ - tau k)
  let ev : C(Fin 1 → ℝ, ℝ) := ⟨fun x => x 0, continuous_apply 0⟩
  let G0 := G.map ev.continuous.measurable.aemeasurable
  have hG0 : (G0 : Measure ℝ) = gaussianReal 0 (Real.toNNReal aStar) := by
    have hs := hG.posSemidef_symmetrizedCovariance (by decide : 1 ≤ 1)
    have hvv : ((2 : ℝ)⁻¹ • (V + V.transpose) : Matrix (Fin 1) (Fin 1) ℝ) = V := by
      ext i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
      ring
    rw [hvv] at hs
    have hm := StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector.map_linearCombination
      G.toMeasure (fun x : Fin 1 → ℝ => x) V hG hs (fun _ : Fin 1 => 1)
    simp only [Fin.sum_univ_one, one_mul, mul_one, hV00] at hm
    change ((G.map ev.continuous.measurable.aemeasurable).toMeasure) = _
    rw [ProbabilityMeasure.toMeasure_map]
    change Measure.map (fun x : Fin 1 → ℝ => x 0) G.toMeasure = _
    refine hm.trans (congrArg (gaussianReal 0) ?_)
    apply Subtype.ext
    exact (Real.coe_toNNReal _ haNonneg).symm
  have hDIntegral (f : BoundedContinuousFunction ℝ ℝ) : Tendsto
      (fun k => ∫ γ, f (D k γ) ∂(A k)) atTop (𝓝 (∫ x, f x ∂(gaussianReal 0 (Real.toNNReal aStar)))) := by
    have ht := hGlim (f.compContinuous ev)
    have htau (k : ℕ) : (∑ q : Fin m, c (e.symm q) * theta k (e.symm q)) = tau k :=
      e.symm.sum_comp (fun g => c g * theta k g)
    have hmapG : (∫ x, f (ev x) ∂G.toMeasure) = ∫ x, f x ∂(gaussianReal 0 (Real.toNNReal aStar)) := by
      rw [← hG0]
      change _ = ∫ x, f x ∂((G.map ev.continuous.measurable.aemeasurable).toMeasure)
      rw [ProbabilityMeasure.toMeasure_map]
      exact (integral_map ev.continuous.measurable.aemeasurable
        f.continuous.measurable.aestronglyMeasurable).symm
    have hfrow (k : ℕ) : (∫ l, f (Real.sqrt (n k : ℝ) * (TF k l - tau k)) ∂(AF k).toMeasure) =
        ∫ γ, f (D k γ) ∂(A k) := by
      have hf₁ : Measurable (fun l => f (Real.sqrt (n k : ℝ) * (TF k l - tau k))) :=
        f.continuous.measurable.comp (((hTFMeas k).sub_const _).const_mul _)
      have hf₂ : Measurable (fun γ => f (D k γ)) :=
        f.continuous.measurable.comp (((hTMeas k).sub_const _).const_mul _)
      change (∫ l, f (Real.sqrt (n k : ℝ) * (TF k l - tau k)) ∂(AF k).toMeasure) =
        ∫ γ, f (D k γ) ∂Measure.map (trial k).alloc (P k).toMeasure
      simp only [AF, ProbabilityMeasure.toMeasure_map]
      rw [integral_map (haFin k).aemeasurable hf₁.aestronglyMeasurable,
        integral_map (hAlloc k).aemeasurable hf₂.aestronglyMeasurable]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ω
      change f (Real.sqrt (n k : ℝ) * (TF k (aFin k ω) - tau k)) = f (D k ((trial k).alloc ω))
      rw [hTF]
      simp only [aFin, e.symm_apply_apply, D]
    change Tendsto (fun k => ∫ l, f (Real.sqrt (n k : ℝ) * (TF k l -
      ∑ q : Fin m, c (e.symm q) * theta k (e.symm q))) ∂(AF k).toMeasure) atTop
      (𝓝 (∫ x, f (ev x) ∂G.toMeasure)) at ht
    simpa only [htau, hfrow, hmapG] using ht
  let E (t x : ℝ) : ℂ := Complex.exp (Complex.I * ((t * x : ℝ) : ℂ))
  have hECont (t : ℝ) : Continuous (E t) := by
    unfold E
    fun_prop
  have hENorm (t x : ℝ) : ‖E t x‖ = 1 := by
    simp [E, Complex.norm_exp, Complex.mul_re]
  have hACF (t : ℝ) : Tendsto (fun k => ∫ γ, E t (D k γ) ∂(A k)) atTop
      (𝓝 (Complex.exp ((-(t ^ 2 * aStar) / 2 : ℝ) : ℂ))) := by
    let fr : BoundedContinuousFunction ℝ ℝ :=
      ⟨⟨fun x => (E t x).re, Complex.continuous_re.comp (hECont t)⟩, 2, fun x y => by
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans (by
          have hx := Complex.abs_re_le_norm (E t x)
          have hy := Complex.abs_re_le_norm (E t y)
          rw [hENorm] at hx hy
          linarith)⟩
    let fi : BoundedContinuousFunction ℝ ℝ :=
      ⟨⟨fun x => (E t x).im, Complex.continuous_im.comp (hECont t)⟩, 2, fun x y => by
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans (by
          have hx := Complex.abs_im_le_norm (E t x)
          have hy := Complex.abs_im_le_norm (E t y)
          rw [hENorm] at hx hy
          linarith)⟩
    let ga := gaussianReal 0 (Real.toNNReal aStar)
    have hiG : Integrable (E t) ga := Integrable.of_bound (hECont t).measurable.aestronglyMeasurable
      1 (Eventually.of_forall fun x => (hENorm t x).le)
    have hiA (k : ℕ) : Integrable (fun γ => E t (D k γ)) (A k) := by
      let AP := (P k).map (hAlloc k).aemeasurable
      have heq : (AP : Measure (Alloc k)) = A k := ProbabilityMeasure.toMeasure_map _ _
      rw [← heq]
      exact Integrable.of_bound (Measurable.of_discrete (f := fun γ => E t (D k γ))).aestronglyMeasurable
        1 (Eventually.of_forall fun γ => (hENorm t (D k γ)).le)
    have hInt : Tendsto (fun k => ∫ γ, E t (D k γ) ∂(A k)) atTop (𝓝 (∫ x, E t x ∂ga)) := by
      have hr := hDIntegral fr
      have hi := hDIntegral fi
      change Tendsto (fun k => ∫ γ, (E t (D k γ)).re ∂(A k)) atTop
        (𝓝 (∫ x, (E t x).re ∂ga)) at hr
      change Tendsto (fun k => ∫ γ, (E t (D k γ)).im ∂(A k)) atTop
        (𝓝 (∫ x, (E t x).im ∂ga)) at hi
      have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hi).mul tendsto_const_nhds (b := Complex.I))
      have heq : ((↑(∫ x, (E t x).re ∂ga) : ℂ) + ↑(∫ x, (E t x).im ∂ga) * Complex.I) =
          ∫ x, E t x ∂ga := integral_re_add_im hiG
      rw [heq] at ht
      exact ht.congr' (Eventually.of_forall fun k => integral_re_add_im (hiA k))
    have hval : (∫ x, E t x ∂ga) = Complex.exp ((-(t ^ 2 * aStar) / 2 : ℝ) : ℂ) := by
      calc
        _ = charFun ga t := by
          rw [charFun_apply_real]
          apply integral_congr_ae
          apply Eventually.of_forall
          intro x
          simp only [E, Complex.ofReal_mul]
          congr 1
          ring
        _ = _ := by
          rw [ProbabilityTheory.charFun_gaussianReal]
          simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Real.coe_toNNReal _ haNonneg,
            Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
          congr 1
          ring
    rwa [hval] at hInt
  let AP (k : ℕ) : ProbabilityMeasure (Alloc k) := (P k).map (hAlloc k).aemeasurable
  have hAP (k : ℕ) : (AP k).toMeasure = A k := ProbabilityMeasure.toMeasure_map _ _
  have hFiberSet (k : ℕ) (γ : Alloc k) : MeasurableSet ((trial k).allocEvent γ) :=
    (measurableSet_singleton γ).preimage (hAlloc k)
  have hRestrict (k : ℕ) (γ : Alloc k) :
      (P k).toMeasure.restrict ((trial k).allocEvent γ) = (A k) {γ} • F k γ := by
    let s := (trial k).allocEvent γ
    have hmass : A k {γ} = (P k).toMeasure s :=
      Measure.map_apply (hAlloc k) (measurableSet_singleton γ)
    rw [hmass]
    change (P k).toMeasure.restrict s = (P k).toMeasure s •
      ((P k).toMeasure s)⁻¹ • (P k).toMeasure.restrict s
    by_cases hz : (P k).toMeasure s = 0
    · rw [hz, zero_smul, Measure.restrict_eq_zero.mpr hz]
    · rw [smul_smul, ENNReal.mul_inv_cancel hz (by finiteness), one_smul]
  have hPartition (k : ℕ) : (P k).toMeasure =
      ∑ γ : Alloc k, (P k).toMeasure.restrict ((trial k).allocEvent γ) := by
    have hd : Pairwise (Function.onFun Disjoint (trial k).allocEvent) := by
      intro i j hij
      refine Set.disjoint_left.mpr ?_
      intro ω hi hj
      exact hij ((show (trial k).alloc ω = i from hi).symm.trans (show (trial k).alloc ω = j from hj))
    have hu : (⋃ γ : Alloc k, (trial k).allocEvent γ) = Set.univ := by
      ext ω
      exact iff_true_intro (Set.mem_iUnion.mpr ⟨(trial k).alloc ω, rfl⟩)
    have hh := Measure.restrict_iUnion (μ := (P k).toMeasure) hd (hFiberSet k)
    rw [hu, Measure.restrict_univ, Measure.sum_fintype] at hh
    exact hh
  let RCF (t : ℝ) (k : ℕ) (γ : Alloc k) :=
    ∫ ω, E t (Real.sqrt (n k : ℝ) * Q k ω) ∂(F k γ)
  have hMix (t : ℝ) (k : ℕ) : (∫ ω, E t (U k ω) ∂(P k).toMeasure) =
      ∫ γ, E t (D k γ) * RCF t k γ ∂(A k) := by
    have h₁ (γ : Alloc k) : Integrable (fun ω => E t (U k ω))
        ((P k).toMeasure.restrict ((trial k).allocEvent γ)) :=
      Integrable.of_bound ((hECont t).measurable.comp (hU k)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => (hENorm t (U k ω)).le)
    have h₂ : Integrable (fun γ => E t (D k γ) * RCF t k γ) (A k) := by
      rw [← hAP]
      letI : IsFiniteMeasure (AP k).toMeasure := inferInstance
      apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
        (∑ γ : Alloc k, ‖E t (D k γ) * RCF t k γ‖)
      exact Eventually.of_forall fun γ => Finset.single_le_sum
        (f := fun η : Alloc k => ‖E t (D k η) * RCF t k η‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ γ)
    rw [hPartition k, integral_finset_sum_measure (fun γ _ => h₁ γ), integral_fintype _ h₂]
    apply Finset.sum_congr rfl
    intro γ _
    rw [hRestrict, integral_smul_measure]
    change (A k).real {γ} • (∫ ω, E t (U k ω) ∂F k γ) = _
    congr 1
    dsimp only [RCF]
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply ae_cond_of_forall_mem (hFiberSet k γ)
    intro ω hω
    have ha : (trial k).alloc ω = γ := hω
    have hu : U k ω = D k γ + Real.sqrt (n k : ℝ) * Q k ω := by
      dsimp [U, D]
      rw [(hrow k).1 ω, ha, mul_add]
    change E t (U k ω) = E t (D k γ) * E t (Real.sqrt (n k : ℝ) * Q k ω)
    rw [hu]
    simp only [E, mul_add, Complex.ofReal_add, Complex.exp_add]
  let GS : ProbabilityMeasure ℝ := ⟨gaussianReal 0 sigmaSq.toNNReal, inferInstance⟩
  let PU (k : ℕ) := (P k).map (hU k).aemeasurable
  have hFinInt (k : ℕ) (f : Alloc k → ℂ) : Integrable f (A k) := by
    rw [← hAP]
    apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ γ, ‖f γ‖)
    exact Eventually.of_forall fun γ => Finset.single_le_sum
      (f := fun η : Alloc k => ‖f η‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ γ)
  have hUCF (t : ℝ) : Tendsto (fun k => charFun (PU k).toMeasure t) atTop
      (𝓝 (charFun GS.toMeasure t)) := by
    let r := Complex.exp ((-(t ^ 2 * qStar) / 2 : ℝ) : ℂ)
    let z (k : ℕ) := ∫ γ, E t (D k γ) * RCF t k γ ∂(A k)
    let w (k : ℕ) := r * (∫ γ, E t (D k γ) ∂(A k))
    have hz (k : ℕ) : charFun (PU k).toMeasure t = z k := by
      simp only [PU, ProbabilityMeasure.toMeasure_map, charFun_apply_real]
      rw [integral_map (hU k).aemeasurable (by fun_prop)]
      change _ = ∫ γ, E t (D k γ) * RCF t k γ ∂(A k)
      rw [← hMix t k]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ω
      simp only [E, Complex.ofReal_mul]
      congr 1
      ring
    have hab : Tendsto (fun k => ∫ γ, ‖RCF t k γ - r‖ ∂(A k)) atTop (𝓝 0) := by
      simpa only [RCF, E, r, mul_assoc] using hresCF t
    have hd : Tendsto (fun k => dist (z k) (w k)) atTop (𝓝 0) := by
      apply hTailBound _ _ hab (fun _ => dist_nonneg)
      apply Eventually.of_forall
      intro k
      have hsub : z k - w k = ∫ γ, E t (D k γ) * (RCF t k γ - r) ∂(A k) := by
        dsimp only [z, w]
        rw [← integral_const_mul, ← integral_sub (hFinInt k _) (hFinInt k _)]
        apply integral_congr_ae
        apply Eventually.of_forall
        intro γ
        ring
      rw [dist_eq_norm, hsub]
      exact (norm_integral_le_integral_norm _).trans (le_of_eq (by simp only [Complex.norm_mul, hENorm, one_mul]))
    have hval : r * Complex.exp ((-(t ^ 2 * aStar) / 2 : ℝ) : ℂ) = charFun GS.toMeasure t := by
      change _ = charFun (gaussianReal 0 sigmaSq.toNNReal) t
      rw [ProbabilityTheory.charFun_gaussianReal]
      simp only [r, ← Complex.exp_add, ← Complex.ofReal_add, Real.coe_toNNReal _ hsigma.le,
        Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
      congr 1
      push_cast
      have hh : (aStar : ℂ) + (qStar : ℂ) = (sigmaSq : ℂ) := by exact_mod_cast hsumVar
      rw [← hh]
      ring
    have hw : Tendsto w atTop (𝓝 (charFun GS.toMeasure t)) := by
      rw [← hval]
      exact tendsto_const_nhds.mul (hACF t)
    have hd' : Tendsto (fun k => z k - w k) atTop (𝓝 (0 : ℂ)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simpa only [dist_eq_norm, sub_zero] using hd
    have ht := hd'.add hw
    simp only [zero_add, sub_add_cancel] at ht
    simpa only [hz] using ht
  have hULim : Tendsto PU atTop (𝓝 GS) := by
    have hc : Continuous (charFun GS.toMeasure) := by
      change Continuous (charFun (gaussianReal 0 sigmaSq.toNNReal))
      have hcf : charFun (gaussianReal 0 sigmaSq.toNNReal) = fun t : ℝ =>
          Complex.exp ((t : ℂ) * (0 : ℂ) * Complex.I - (sigmaSq.toNNReal : ℝ) * (t : ℂ) ^ 2 / 2) :=
        funext ProbabilityTheory.charFun_gaussianReal
      rw [hcf]
      fun_prop
    obtain ⟨_, L, hL, ht⟩ := statopia_math_node_3369883055_3356a3fa PU _ hUCF hc.continuousAt
    have he : L = GS := ProbabilityMeasure.toMeasure_injective (Measure.ext_of_charFun (funext hL))
    rwa [he] at ht
  have hLawConst (X : (k : ℕ) → Ω k → ℝ) (x : ℝ) (hX : ∀ k, Measurable (X k))
      (h : InProb X x) : Tendsto (fun k => (P k).map (hX k).aemeasurable) atTop
        (𝓝 (⟨Measure.dirac x, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have hf (k : ℕ) : (∫ y, f y ∂((P k).map (hX k).aemeasurable).toMeasure) =
        ∫ ω, f (X k ω) ∂(P k).toMeasure := by
      rw [ProbabilityMeasure.toMeasure_map, integral_map (hX k).aemeasurable f.continuous.measurable.aestronglyMeasurable]
    simp only [hf]
    change Tendsto (fun k => ∫ ω, f (X k ω) ∂(P k).toMeasure) atTop
      (𝓝 (∫ y, f y ∂Measure.dirac x))
    rw [integral_dirac]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hε' : 0 < ε / 2 := by positivity
    obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp
      (f.continuous.continuousAt : ContinuousAt f x) (ε / 2) hε'
    let C : ℝ := 2 * ‖f‖ + 1
    have hC : 0 < C := by dsimp [C]; positivity
    have ht := Metric.tendsto_nhds.mp (h δ hδ) (ε / (2 * C)) (by positivity)
    filter_upwards [ht] with k hk
    let s : Set (Ω k) := {ω | δ ≤ |X k ω - x|}
    have hs : MeasurableSet s := by
      exact measurableSet_le measurable_const ((hX k).sub_const x).abs
    have hsmall : (P k).toMeasure.real s < ε / (2 * C) := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, s] using hk
    have hInt : Integrable (fun ω => f (X k ω)) (P k).toMeasure :=
      Integrable.of_bound (f.continuous.measurable.comp (hX k)).aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun ω => f.norm_coe_le_norm (X k ω))
    have hb (ω : Ω k) : ‖f (X k ω) - f x‖ ≤ ε / 2 + s.indicator (fun _ => C) ω := by
      by_cases hw : ω ∈ s
      · rw [Set.indicator_of_mem hw]
        have hh := norm_sub_le (f (X k ω)) (f x)
        linarith [f.norm_coe_le_norm (X k ω), f.norm_coe_le_norm x]
      · rw [Set.indicator_of_notMem hw, add_zero]
        have hw' : dist (X k ω) x < δ := by rw [Real.dist_eq]; exact lt_of_not_ge hw
        simpa only [Real.dist_eq, Real.norm_eq_abs] using (hc hw').le
    have hM := integral_mono (hInt.sub (integrable_const (f x))).norm
      ((integrable_const (ε / 2)).add ((integrable_const C).indicator hs)) hb
    change (∫ ω, ‖f (X k ω) - f x‖ ∂(P k).toMeasure) ≤
      ∫ ω, ε / 2 + s.indicator (fun _ => C) ω ∂(P k).toMeasure at hM
    rw [integral_add (integrable_const (ε / 2)) ((integrable_const C).indicator hs),
      integral_indicator hs, integral_const, integral_const] at hM
    have hre : ((P k).toMeasure.restrict s).real Set.univ = (P k).toMeasure.real s := by
      simp only [Measure.real, Measure.restrict_apply_univ]
    simp only [hre, measureReal_univ_eq_one, smul_eq_mul, one_mul] at hM
    have hnorm := norm_integral_le_integral_norm (μ := (P k).toMeasure) (fun ω => f (X k ω) - f x)
    rw [integral_sub hInt (integrable_const (f x)), integral_const, measureReal_univ_eq_one, one_smul] at hnorm
    rw [dist_eq_norm]
    have hh := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp hsmall
    apply hnorm.trans_lt
    apply hM.trans_lt
    change ε / 2 + (P k).toMeasure.real s * C < ε
    rw [show (P k).toMeasure.real s * (2 * C) = 2 * ((P k).toMeasure.real s * C) by ring] at hh
    linarith only [hh]
  have hInCont (X : (k : ℕ) → Ω k → ℝ) (x : ℝ) (f : ℝ → ℝ)
      (hf : ContinuousAt f x) (hX : InProb X x) : InProb (fun k ω => f (X k ω)) (f x) := by
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hf ε hε
    apply hTailBound _ _ (hX δ hδ) (fun _ => measureReal_nonneg)
    apply Eventually.of_forall
    intro k
    refine measureReal_mono ?_ (by finiteness)
    intro ω hω
    change ε ≤ |f (X k ω) - f x| at hω
    change δ ≤ |X k ω - x|
    by_contra! hh
    have ht := hδ' (show dist (X k ω) x < δ by rwa [Real.dist_eq])
    rw [Real.dist_eq] at ht
    exact (not_lt_of_ge hω) ht
  have hInDet (f : ℕ → ℝ) (a : ℝ) (hf : Tendsto f atTop (𝓝 a)) :
      InProb (fun k _ => f k) a := by
    intro ε hε
    apply tendsto_const_nhds.congr'
    filter_upwards [Metric.tendsto_nhds.mp hf ε hε] with k hk
    rw [Real.dist_eq] at hk
    simp [not_le_of_gt hk]
  have hVhat (k : ℕ) : Measurable (vhat k) := by
    let f (r : Fin (n k) → Rec k) : ℝ :=
      ∑ g ∈ Finset.univ.filter (fun g => c g ≠ 0), c g ^ 2 *
        ((∑ i ∈ ATETrial.assigned (fun j => (r j).1) g,
            (b k (r i).1 (r i).2 -
              ((∑ j ∈ ATETrial.assigned (fun j => (r j).1) g, b k (r j).1 (r j).2) /
                (size k g : ℝ))) ^ 2) / ((size k g : ℝ) - 1)) / (size k g : ℝ)
    have hf : Measurable f := Measurable.of_discrete
    have he : vhat k = f ∘ (trial k).record := by
      funext ω
      simp only [vhat, ateContrastNeymanVar, f, Function.comp_apply, ATETrial.sampleVar,
        ATETrial.armMean, ATETrial.score, ATETrial.alloc]
      simp only [ATETrial.record, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro g _
      by_cases hg : c g ≠ 0
      · rw [if_pos hg, if_pos hg]
      · rw [if_neg hg, if_neg hg]
    rw [he]
    exact hf.comp (hRec k)
  have hNormLaw (W : (k : ℕ) → Ω k → ℝ) (w : ℝ) (hw : 0 < w)
      (hm : ∀ k, Measurable (W k)) (hW : InProb (fun k ω => (n k : ℝ) * W k ω) w) :
      ∃ hZ : ∀ k, AEMeasurable (fun ω => (estimate k ω - tau k) / Real.sqrt (W k ω)) (P k).toMeasure,
        Tendsto (fun k => (P k).map (hZ k)) atTop
          (𝓝 (⟨gaussianReal 0 (Real.toNNReal (sigmaSq / w)), inferInstance⟩ : ProbabilityMeasure ℝ)) := by
    let Z (k : ℕ) (ω : Ω k) := (estimate k ω - tau k) / Real.sqrt (W k ω)
    let f (x : ℝ) := (Real.sqrt x)⁻¹
    let J (k : ℕ) (ω : Ω k) := f ((n k : ℝ) * W k ω)
    have hJ (k : ℕ) : Measurable (J k) := by dsimp [J, f]; fun_prop
    have hf : ContinuousAt f w := Real.continuous_sqrt.continuousAt.inv₀ (ne_of_gt (Real.sqrt_pos.2 hw))
    have hj := hLawConst J (f w) hJ (hInCont (fun k ω => (n k : ℝ) * W k ω) w f hf hW)
    have hid : GS.map (measurable_id.aemeasurable : AEMeasurable (id : ℝ → ℝ) GS.toMeasure) = GS := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_id]
    have ht := statopia_math_node_3116797891_11daab62 P GS U J id (f w)
      (fun k => (hU k).aemeasurable) (fun k => (hJ k).aemeasurable)
      measurable_id.aemeasurable (by simpa only [hid] using hULim) hj
    have he (k : ℕ) : (fun ω => U k ω * J k ω) = Z k := by
      funext ω
      dsimp only [U, J, Z, f]
      rw [Real.sqrt_mul (hnpos k).le, mul_inv]
      have hne : Real.sqrt (n k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hnpos k))
      rw [div_eq_mul_inv]
      field_simp [hne]
    have hGscale : GS.map ((measurable_const (a := f w)).aemeasurable.mul
        (measurable_id.aemeasurable : AEMeasurable (id : ℝ → ℝ) GS.toMeasure)) =
        (⟨gaussianReal 0 (Real.toNNReal (sigmaSq / w)), inferInstance⟩ : ProbabilityMeasure ℝ) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      change Measure.map (fun x : ℝ => f w * x) (gaussianReal 0 sigmaSq.toNNReal) = _
      rw [show (fun x : ℝ => f w * x) = (fun x : ℝ => x * f w) from funext fun x => mul_comm _ _,
        ProbabilityTheory.gaussianReal_map_mul_const, mul_zero]
      congr 1
      apply Subtype.ext
      change (f w) ^ 2 * (sigmaSq.toNNReal : ℝ) = ((sigmaSq / w).toNNReal : ℝ)
      rw [Real.coe_toNNReal _ hsigma.le, Real.coe_toNNReal _ (div_nonneg hsigma.le hw.le)]
      simp only [f, inv_pow, Real.sq_sqrt hw.le, div_eq_mul_inv, mul_comm]
    rw [hGscale] at ht
    have hZm (k : ℕ) : AEMeasurable (Z k) (P k).toMeasure := he k ▸ ((hU k).mul (hJ k)).aemeasurable
    refine ⟨hZm, ?_⟩
    exact ht.congr' (Eventually.of_forall fun k => by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      exact congrArg (fun f : Ω k → ℝ => Measure.map f (P k).toMeasure) (he k))
  obtain ⟨hExactMeas, hExactLim⟩ := hNormLaw (fun k _ => exactVar k) sigmaSq hsigma
    (fun _ => measurable_const) (hInDet _ _ hvar)
  obtain ⟨hNeyMeas, hNeyLim⟩ := hNormLaw vhat vN hvNPos hVhat hInNeyman
  have hEventLim (X : (k : ℕ) → Ω k → ℝ) (hX : ∀ k, AEMeasurable (X k) (P k).toMeasure)
      (v : NNReal) (hL : Tendsto (fun k => (P k).map (hX k)) atTop
        (𝓝 (⟨gaussianReal 0 v, inferInstance⟩ : ProbabilityMeasure ℝ)))
      (s : Set ℝ) (hs : MeasurableSet s) (hnull : gaussianReal 0 v (frontier s) = 0) :
      Tendsto (fun k => (P k).toMeasure.real (X k ⁻¹' s)) atTop
        (𝓝 ((gaussianReal 0 v).real s)) := by
    have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hL (E := s) hnull
    have hh := (ENNReal.continuousAt_toReal (x := gaussianReal 0 v s) (by finiteness)).tendsto.comp ht
    have he (k : ℕ) : ((P k).map (hX k)).toMeasure s = (P k).toMeasure (X k ⁻¹' s) := by
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply_of_aemeasurable (hX k) hs]
    simpa only [Function.comp_def, he, Measure.real] using hh
  have hNormal (X : (k : ℕ) → Ω k → ℝ) (hX : ∀ k, AEMeasurable (X k) (P k).toMeasure)
      (v : NNReal) (hv : v ≠ 0) (hL : Tendsto (fun k => (P k).map (hX k)) atTop
        (𝓝 (⟨gaussianReal 0 v, inferInstance⟩ : ProbabilityMeasure ℝ))) : ateNormalLimit P X v := by
    unfold ateNormalLimit
    intro x
    haveI := ProbabilityTheory.noAtoms_gaussianReal (μ := 0) hv
    have ht := hEventLim X hX v hL (Iic x) measurableSet_Iic (by rw [frontier_Iic]; simp)
    simpa only [ateGaussianCDF, ProbabilityTheory.cdf_eq_real] using ht
  have hNeyPos : kappaSq.toNNReal ≠ 0 := by
    intro h
    have hh := Real.coe_toNNReal kappaSq hkPos.le
    rw [h] at hh
    exact (ne_of_gt hkPos) hh.symm
  refine ⟨?_, hTauLim, hsizeTwo, hInNeyman, hvNPos, hkId, hkPos, hkLe, ?_, ?_⟩
  · apply hNormal _ hExactMeas 1 one_ne_zero
    simpa only [div_self (ne_of_gt hsigma), Real.toNNReal_one] using hExactLim
  · exact hNormal _ hNeyMeas _ hNeyPos hNeyLim
  · intro alpha ha ha1 z coverage
    let G1 := gaussianReal 0 1
    let Φ := ateGaussianCDF 1
    haveI : NoAtoms G1 := ProbabilityTheory.noAtoms_gaussianReal one_ne_zero
    have hΦ (x : ℝ) : Φ x = G1.real (Iic x) := by
      simp only [Φ, ateGaussianCDF, ProbabilityTheory.cdf_eq_real, G1]
    have hΦeq : Φ = fun x => cdf G1 x := by
      funext x
      rw [hΦ, ProbabilityTheory.cdf_eq_real]
    have hΦc : Continuous Φ := by
      rw [hΦeq]
      exact StatFoundation.Convergence.cdf_continuous_of_noAtoms G1 inferInstance inferInstance
    have hmono : StrictMono Φ := by
      intro a b hab
      rw [hΦ, hΦ]
      have he : Iic b \ Iic a = Ioc a b := by ext x; simp [and_comm, not_le]
      have hd := measureReal_diff (μ := G1) (show Iic a ⊆ Iic b from fun x hx => hx.trans hab.le)
        measurableSet_Iic (by finiteness)
      rw [he] at hd
      have hpos : 0 < G1.real (Ioc a b) := by
        apply ENNReal.toReal_pos _ (by finiteness)
        change gaussianReal 0 1 (Ioc a b) ≠ 0
        rw [ProbabilityTheory.gaussianReal_apply 0 one_ne_zero]
        apply ne_of_gt
        apply (lintegral_pos_iff_support (ProbabilityTheory.measurable_gaussianPDF 0 1)).2
        have hs : Function.support (gaussianPDF 0 1) = univ := by
          ext x
          simp [Function.support, ne_of_gt (ProbabilityTheory.gaussianPDF_pos 0 one_ne_zero x)]
        rw [hs, Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.ofReal_pos]
        linarith
      linarith
    have hsym (x : ℝ) : G1.real (Iio (-x)) = 1 - Φ x := by
      have hm : Measure.map (fun y : ℝ => -y) G1 = G1 := by
        simp only [G1, ProbabilityTheory.gaussianReal_map_neg, neg_zero]
      have hp' : (fun y : ℝ => -y) ⁻¹' Iio (-x) = (Iic x)ᶜ := by
        ext y
        simp
      have hmap := Measure.map_apply (show Measurable (fun y : ℝ => -y) by fun_prop)
        (measurableSet_Iio (a := -x)) (μ := G1)
      rw [hm, hp'] at hmap
      unfold Measure.real
      rw [hmap]
      change G1.real (Iic x)ᶜ = 1 - Φ x
      rw [measureReal_compl measurableSet_Iic, ← hΦ]
      simp
    have hmid : Φ 0 = 1 / 2 := by
      have he : Iic (0 : ℝ) \ ({0} : Set ℝ) = Iio 0 := by
        ext x
        simp only [mem_diff, mem_Iic, mem_singleton_iff, mem_Iio]
        exact lt_iff_le_and_ne.symm
      have hd := measureReal_diff (μ := G1) (show ({0} : Set ℝ) ⊆ Iic 0 by simp)
        (measurableSet_singleton 0) (by finiteness)
      rw [he] at hd
      have hz : G1.real ({0} : Set ℝ) = 0 := by simp [Measure.real]
      rw [hz, sub_zero, ← hΦ] at hd
      have hh := hsym 0
      rw [neg_zero, hd] at hh
      linarith
    let pα := 1 - alpha / 2
    have hp1 : pα < 1 := by dsimp [pα]; linarith
    have hp0 : Φ 0 < pα := by rw [hmid]; dsimp [pα]; linarith
    have ht : Tendsto Φ atTop (𝓝 1) := by
      rw [hΦeq]
      exact ProbabilityTheory.tendsto_cdf_atTop G1
    obtain ⟨u, hu0, hu⟩ : ∃ u : ℝ, 0 ≤ u ∧ pα < Φ u := by
      exact (((ht.eventually_const_lt hp1).and (eventually_ge_atTop (0 : ℝ))).exists).imp
        (fun _ h => ⟨h.2, h.1⟩)
    obtain ⟨x, hx, hxf⟩ := intermediate_value_Icc hu0 hΦc.continuousOn
      (show pα ∈ Icc (Φ 0) (Φ u) from ⟨hp0.le, hu.le⟩)
    have hxpos : 0 < x := by
      by_contra! h
      exact (not_le_of_gt hp0) (hxf ▸ hmono.monotone h)
    have hz : z = x := by
      have he : {y | pα ≤ Φ y} = Ici x := by
        ext y
        change pα ≤ Φ y ↔ x ≤ y
        rw [← hxf]
        exact hmono.le_iff_le
      change sInf {y | pα ≤ Φ y} = x
      rw [he, csInf_Ici]
    have hzpos : 0 < z := hz ▸ hxpos
    have hzc : Φ z = pα := hz.symm ▸ hxf
    have hstd : G1.real (Icc (-z) z) = 1 - alpha := by
      have hsub : Iio (-z) ⊆ Iic z := fun y hy => (show y < -z from hy).le.trans (by linarith)
      rw [← Set.Iic_diff_Iio, measureReal_diff (μ := G1) hsub measurableSet_Iio (by finiteness), ← hΦ, hsym, hzc]
      dsimp [pα]
      ring
    let Gκ := gaussianReal 0 kappaSq.toNNReal
    let κ := Real.sqrt kappaSq
    have hκp : 0 < κ := Real.sqrt_pos.2 hkPos
    have hκl : κ ≤ 1 := by
      have hsq := Real.sq_sqrt hkPos.le
      nlinarith [sq_nonneg (κ - 1)]
    have hscale : Measure.map (fun x : ℝ => x * κ) G1 = Gκ := by
      change Measure.map (fun x : ℝ => x * κ) (gaussianReal 0 1) = gaussianReal 0 kappaSq.toNNReal
      rw [ProbabilityTheory.gaussianReal_map_mul_const, mul_zero, mul_one]
      congr 1
      apply Subtype.ext
      exact (Real.sq_sqrt hkPos.le).trans (Real.coe_toNNReal _ hkPos.le).symm
    have hcons : 1 - alpha ≤ Gκ.real (Icc (-z) z) := by
      rw [← hstd, ← hscale]
      have he := Measure.map_apply (show Measurable (fun x : ℝ => x * κ) by fun_prop)
        (measurableSet_Icc (a := -z) (b := z)) (μ := G1)
      rw [show (Measure.map (fun x : ℝ => x * κ) G1).real (Icc (-z) z) =
        G1.real ((fun x : ℝ => x * κ) ⁻¹' Icc (-z) z) from congrArg ENNReal.toReal he]
      refine measureReal_mono ?_ (by finiteness)
      intro x hx
      change -z ≤ x * κ ∧ x * κ ≤ z
      constructor
      · calc
          -z = -z * 1 := by ring
          _ ≤ -z * κ := mul_le_mul_of_nonpos_left hκl (by linarith)
          _ ≤ x * κ := mul_le_mul_of_nonneg_right hx.1 hκp.le
      · exact (mul_le_mul_of_nonneg_right hx.2 hκp.le).trans
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hκl hzpos.le)
    let Z (k : ℕ) (ω : Ω k) := (estimate k ω - tau k) / Real.sqrt (vhat k ω)
    let good (k : ℕ) := Z k ⁻¹' Icc (-z) z
    let bad (k : ℕ) : Set (Ω k) := {ω | vhat k ω ≤ 0}
    have hgood : Tendsto (fun k => (P k).toMeasure.real (good k)) atTop (𝓝 (Gκ.real (Icc (-z) z))) := by
      haveI : NoAtoms Gκ := ProbabilityTheory.noAtoms_gaussianReal hNeyPos
      apply hEventLim Z hNeyMeas _ hNeyLim _ measurableSet_Icc
      change Gκ (frontier (Icc (-z) z)) = 0
      rw [frontier_Icc (by linarith : -z ≤ z)]
      change Gκ (({-z} : Set ℝ) ∪ {z}) = 0
      exact measure_union_null (show Gκ {-z} = 0 by simp) (show Gκ {z} = 0 by simp)
    have hbad : Tendsto (fun k => (P k).toMeasure.real (bad k)) atTop (𝓝 0) := by
      apply hTailBound _ _ (hInNeyman vN hvNPos) (fun _ => measureReal_nonneg)
      apply Eventually.of_forall
      intro k
      refine measureReal_mono ?_ (by finiteness)
      intro ω hω
      change vhat k ω ≤ 0 at hω
      change vN ≤ |(n k : ℝ) * vhat k ω - vN|
      have h := mul_nonpos_of_nonneg_of_nonpos (hnpos k).le hω
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hlow (k : ℕ) : (P k).toMeasure.real (good k) - (P k).toMeasure.real (bad k) ≤ coverage k := by
      let s : Set (Ω k) := {ω | tau k ∈ Icc (estimate k ω - z * Real.sqrt (vhat k ω))
        (estimate k ω + z * Real.sqrt (vhat k ω))}
      change _ ≤ (P k).toMeasure.real s
      have hs : good k ⊆ s ∪ bad k := by
        intro ω hω
        by_cases h : vhat k ω ≤ 0
        · exact Or.inr h
        · left
          have hsqrt := Real.sqrt_pos.2 (lt_of_not_ge h)
          change -z ≤ Z k ω ∧ Z k ω ≤ z at hω
          change estimate k ω - z * Real.sqrt (vhat k ω) ≤ tau k ∧
            tau k ≤ estimate k ω + z * Real.sqrt (vhat k ω)
          have hl := (le_div_iff₀ hsqrt).mp hω.1
          have hr := (div_le_iff₀ hsqrt).mp hω.2
          constructor <;> linarith
      have hh := (measureReal_mono (μ := (P k).toMeasure) hs (by finiteness)).trans (measureReal_union_le s (bad k))
      linarith
    have hlim := hgood.sub hbad
    rw [sub_zero] at hlim
    refine hcons.trans ?_
    rw [← hlim.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall hlow) ?_ ?_
    · apply isBoundedUnder_of
      refine ⟨-1, fun k => ?_⟩
      have h₁ : 0 ≤ (P k).toMeasure.real (good k) := measureReal_nonneg
      have h₂ : (P k).toMeasure.real (bad k) ≤ 1 := measureReal_le_one
      change -1 ≤ (P k).toMeasure.real (good k) - (P k).toMeasure.real (bad k)
      linarith
    · exact (isBoundedUnder_of (f := atTop) (r := (· ≤ ·)) (u := coverage)
        ⟨1, fun k => show coverage k ≤ 1 from measureReal_le_one⟩).isCoboundedUnder_flip
  /- @proof-region region.root.f2c82a276d74 end -/

end

end Statlib.Imported

