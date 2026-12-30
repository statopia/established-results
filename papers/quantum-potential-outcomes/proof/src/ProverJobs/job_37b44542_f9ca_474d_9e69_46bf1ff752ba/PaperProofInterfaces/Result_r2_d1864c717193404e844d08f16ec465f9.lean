import Lean
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Vocabulary
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.ProvedNodes
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Base

namespace PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660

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

theorem paper_6ad28b33e2714e509841429aaca21660
    {S R : Type*} [Fintype S] [Fintype R] [DecidableEq S] [DecidableEq R]
    (Y : R → Type*)
    (arms : Finset (S × R)) (c : CLTArm arms → ℝ)
    (d : ℕ) (n : ℕ → ℕ) (hnTwo : ∀ k : ℕ, 2 ≤ n k) (hn : Tendsto n atTop atTop)
    (size : ℕ → CLTArm arms → ℕ)
    (hsizePos : ∀ (k : ℕ) (g : CLTArm arms), 0 < size k g)
    (hsizeSum : ∀ k : ℕ, (∑ g : CLTArm arms, size k g) = n k)
    (rho : (k : ℕ) → Fin (n k) → S → CLTMatrix d)
    (hrho : ∀ (k : ℕ) (i : Fin (n k)) (a : S),
      (rho k i a).PosSemidef ∧ Matrix.trace (rho k i a) = 1)
    (M : (k : ℕ) → (r : R) → Y r → CLTMatrix d)
    (hMPos : ∀ (k : ℕ) (r : R) (y : Y r), (M k r y).PosSemidef)
    (hMSum : ∀ (k : ℕ) (r : R), HasSum (M k r) (1 : CLTMatrix d))
    (b : (k : ℕ) → (g : CLTArm arms) → Y g.val.2 → ℝ)
    {Ω : ℕ → Type*} [∀ k : ℕ, MeasurableSpace (Ω k)]
    (trial : (k : ℕ) → CLTTrial arms Y (n k) (Ω k))
    (hcomplete : ∀ k : ℕ, (trial k).completeRandomization (size k))
    (hborn : ∀ (k : ℕ) (i : Fin (n k)) (g : CLTArm arms) (y : Y g.val.2),
      (trial k).law.toMeasure.real ((trial k).potentialEvent i g y) =
        cltBorn (M k g.val.2 y) (rho k i g.val.1))
    (hconsistent : ∀ k : ℕ, (trial k).quantumConsistency)
    (hrandomized : ∀ k : ℕ, (trial k).randomizedAssignment)
    (hindep : ∀ k : ℕ, (trial k).conditionallyIndependent)
    (pi : CLTArm arms → ℝ)
    (hpi : ∀ g : CLTArm arms, 0 < pi g ∧ pi g ≤ 1 ∧
      Tendsto (fun k : ℕ => (size k g : ℝ) / (n k : ℝ)) atTop (𝓝 (pi g)))
    (covLimit : CLTArm arms → CLTArm arms → ℝ) (vbarLimit : CLTArm arms → ℝ)
    (hbounded : ∃ B : ℝ, 0 < B ∧ ∀ (k : ℕ) (i : Fin (n k)) (g : CLTArm arms),
      ∀ᵐ ω ∂((trial k).law.toMeasure), |b k g ((trial k).potential i g ω)| ≤ B)
    (sigma_sq : ℝ) (hsigma : 0 < sigma_sq) :
    let p := fun (k : ℕ) (i : Fin (n k)) (g : CLTArm arms) (y : Y g.val.2) =>
      cltBorn (M k g.val.2 y) (rho k i g.val.1)
    let mu := fun (k : ℕ) (g : CLTArm arms) (i : Fin (n k)) =>
      cltWeightedMean (p k i g) (b k g)
    let vbar := fun (k : ℕ) (g : CLTArm arms) =>
      cltPopMean (fun i : Fin (n k) => cltWeightedVar (p k i g) (b k g))
    let sMu := fun (k : ℕ) (g h : CLTArm arms) => cltPopCov (mu k g) (mu k h)
    let P := fun k : ℕ => (trial k).law
    let tauHat := fun (k : ℕ) (ω : Ω k) => (trial k).estimate (size k) (b k) c ω
    let trueVar := fun k : ℕ => ProbabilityTheory.variance (tauHat k) (P k).toMeasure
    (∀ g h : CLTArm arms, Tendsto (fun k : ℕ => sMu k g h) atTop (𝓝 (covLimit g h))) →
    (∀ g : CLTArm arms, Tendsto (fun k : ℕ => vbar k g) atTop (𝓝 (vbarLimit g))) →
    Tendsto (fun k : ℕ => (n k : ℝ) * trueVar k) atTop (𝓝 sigma_sq) →
    let tauUnit := fun (k : ℕ) (i : Fin (n k)) => ∑ g : CLTArm arms, c g * mu k g i
    let tau := fun k : ℕ => ∑ g : CLTArm arms, c g * cltPopMean (mu k g)
    let tauVar := fun k : ℕ => cltPopCov (tauUnit k) (tauUnit k)
    let tauStar := limUnder atTop tauVar
    let vHat := fun (k : ℕ) (ω : Ω k) => (trial k).neymanVar (size k) (b k) c ω
    let vN := ∑ g : CLTArm arms, (c g) ^ (2 : ℕ) / pi g * (covLimit g g + vbarLimit g)
    let kappa_sq := sigma_sq / vN
    cltNormalLimit P (fun k ω => (tauHat k ω - tau k) / Real.sqrt (trueVar k)) 1 ∧
    Tendsto tauVar atTop (𝓝 tauStar) ∧
    vN = sigma_sq + tauStar ∧
    (0 < kappa_sq ∧ kappa_sq ≤ 1) ∧
    cltNormalLimit P (fun k ω => (tauHat k ω - tau k) / Real.sqrt (vHat k ω))
      (Real.toNNReal kappa_sq) ∧
    ∀ alpha : ℝ, 0 < alpha → alpha < 1 →
      let z := sInf {x : ℝ | 1 - alpha / 2 ≤ cltGaussianCDF 1 x}
      let coverage := fun k : ℕ => (P k).toMeasure.real {ω |
        tau k ∈ Icc (tauHat k ω - z * Real.sqrt (vHat k ω))
          (tauHat k ω + z * Real.sqrt (vHat k ω))}
      let coverageLimit := limUnder atTop coverage
      Tendsto coverage atTop (𝓝 coverageLimit) ∧ 1 - alpha ≤ coverageLimit
:= by
  /- @proof-region region.root.50b98a9e4b6d begin -/
  classical
  intro p mu vbar sMu P tauHat trueVar hCov hVbar hTrue
  intro tauUnit tau tauVar tauStar vHat vN kappa_sq
  obtain ⟨B, hB, hb⟩ := hbounded
  let A := fun k => (trial k).alloc
  let W := fun k => (trial k).score (b k)
  let f := fun k i g (ω : Ω k) => b k g ((trial k).potential i g ω)
  have hf : ∀ k i g, Measurable (f k i g) := by
    intro k i g
    exact (@measurable_from_top (Y g.val.2) ℝ _ (b k g)).comp
      ((trial k).measurablePotential i g)
  let L := fun k i g => (P k).map (hf k i g).aemeasurable
  have hLmap (k : ℕ) (i : Fin (n k)) (g : CLTArm arms) :
      (L k i g).toMeasure = Measure.map (f k i g) (P k).toMeasure :=
    ProbabilityMeasure.toMeasure_map _ _
  have hA : ∀ k, @Measurable (Ω k) (Fin (n k) → CLTArm arms) _ ⊤ (A k) := by
    intro k
    exact (@measurable_from_top (Fin (n k) → Σ g : CLTArm arms, Y g.val.2)
      (Fin (n k) → CLTArm arms) ⊤ (fun r i => (r i).1)).comp
      (trial k).measurableRecord
  have hW : ∀ k, Measurable (W k) := by
    intro k
    exact (@measurable_from_top (Fin (n k) → Σ g : CLTArm arms, Y g.val.2)
      (Fin (n k) → ℝ) _ (fun r i => b k (r i).1 (r i).2)).comp
      (trial k).measurableRecord
  have hRow (k : ℕ) := allocated_score_law_c5c11145 (trial k) (rho k)
    (fun i a => (hrho k i a).2) (M k) (hMSum k) (b k) (hborn k)
    (hconsistent k) (hrandomized k) (hindep k) B hB (hb k)
  have hMom (k : ℕ) (i : Fin (n k)) (g : CLTArm arms) :
      (L k i g).toMeasure (Icc (-B) B) = 1 ∧
      (∫ y : ℝ, y ∂(L k i g).toMeasure) = mu k g i ∧
      variance (fun y : ℝ => y) (L k i g).toMeasure = cltWeightedVar (p k i g) (b k g) := by
    rw [hLmap]
    exact (hRow k).1 i g
  have hProd (k : ℕ) (γ : Fin (n k) → CLTArm arms)
      (hγ : 0 < (P k).toMeasure.real {ω | A k ω = γ}) :
      Measure.map (W k) (ProbabilityTheory.cond (P k).toMeasure {ω | A k ω = γ}) =
        Measure.pi (fun i : Fin (n k) => (L k i (γ i)).toMeasure) := by
    simp only [hLmap]
    exact (hRow k).2 γ hγ
  have hPi : ∀ g, 0 < pi g ∧ Tendsto (fun k => (size k g : ℝ) / (n k : ℝ)) atTop (𝓝 (pi g)) :=
    fun g => ⟨(hpi g).1, (hpi g).2.2⟩
  have hMeans (k : ℕ) (g : CLTArm arms) (i : Fin (n k)) :
      (∫ y : ℝ, y ∂(L k i g).toMeasure) = mu k g i := (hMom k i g).2.1
  have hVarL : ∀ g, Tendsto (fun k => cltPopMean (fun i =>
      variance (fun y : ℝ => y) (L k i g).toMeasure)) atTop (𝓝 (vbarLimit g)) := by
    intro g
    simpa only [fun k i => (hMom k i g).2.2] using hVbar g
  have hCovL : ∀ g, Tendsto (fun k => cltPopCov
      (fun i => ∫ y : ℝ, y ∂(L k i g).toMeasure)
      (fun i => ∫ y : ℝ, y ∂(L k i g).toMeasure)) atTop (𝓝 (covLimit g g)) := by
    intro g
    simpa only [hMeans] using hCov g g
  have hLbound : ∀ k i g, (L k i g).toMeasure (Icc (-B) B) = 1 :=
    fun k i g => (hMom k i g).1
  have hMuBound (k : ℕ) (g : CLTArm arms) (i : Fin (n k)) : |mu k g i| ≤ B := by
    rw [← hMeans k g i]
    have ha : ∀ᵐ y : ℝ ∂(L k i g).toMeasure, y ∈ Icc (-B) B :=
      (ae_mem_iff_measure_eq measurableSet_Icc.nullMeasurableSet).2 (by
        simpa using hLbound k i g)
    have hnorm : ∀ᵐ y : ℝ ∂(L k i g).toMeasure, ‖y‖ ≤ B := by
      filter_upwards [ha] with y hy
      exact abs_le.mpr hy
    simpa using norm_integral_le_of_norm_le_const hnorm
  have hNprob : ∀ eps : ℝ, 0 < eps → Tendsto (fun k => (P k).toMeasure.real
      {ω | eps < |(n k : ℝ) * vHat k ω - vN|}) atTop (𝓝 (0 : ℝ)) :=
    neyman_variance_consistency_57d082e7 arms c n hnTwo hn size hsizePos hsizeSum
      P A hA hcomplete pi hPi W hW L B hB hLbound hProd (fun g => covLimit g g) vbarLimit
      hCovL hVarL
  have hSumLim (s : Finset (CLTArm arms)) (X : CLTArm arms → ℕ → ℝ) (x : CLTArm arms → ℝ)
      (h : ∀ j ∈ s, Tendsto (X j) atTop (𝓝 (x j))) :
      Tendsto (fun k => ∑ j ∈ s, X j k) atTop (𝓝 (∑ j ∈ s, x j)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    | @insert j s hj ih =>
      simpa only [Finset.sum_insert hj] using
        (h j (by simp)).add (ih (fun l hl => h l (by simp [hl])))
  have hTauMean (k : ℕ) : cltPopMean (tauUnit k) = tau k := by
    change (∑ i : Fin (n k), ∑ g : CLTArm arms, c g * mu k g i) / (n k : ℝ) =
      ∑ g : CLTArm arms, c g * ((∑ i : Fin (n k), mu k g i) / (n k : ℝ))
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro g _
    rw [← Finset.mul_sum]
    ring
  have hCentered (k : ℕ) (i : Fin (n k)) : tauUnit k i - cltPopMean (tauUnit k) =
      ∑ g : CLTArm arms, c g * (mu k g i - cltPopMean (mu k g)) := by
    rw [hTauMean]
    dsimp only [tauUnit, tau]
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hTauExp (k : ℕ) : tauVar k = ∑ g, ∑ h, c g * c h * sMu k g h := by
    change (∑ i : Fin (n k), (tauUnit k i - cltPopMean (tauUnit k)) *
      (tauUnit k i - cltPopMean (tauUnit k))) / ((n k : ℝ) - 1) = _
    simp only [hCentered, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp only [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    dsimp only [sMu, cltPopCov]
    rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ring
  let T := ∑ g : CLTArm arms, ∑ h : CLTArm arms, c g * c h * covLimit g h
  have hTauLim : Tendsto tauVar atTop (𝓝 T) := by
    have hl (g h : CLTArm arms) : Tendsto (fun k => c g * c h * sMu k g h)
        atTop (𝓝 (c g * c h * covLimit g h)) := tendsto_const_nhds.mul (hCov g h)
    have heq : tauVar = fun k => ∑ g, ∑ h, c g * c h * sMu k g h := funext hTauExp
    rw [heq]
    exact hSumLim Finset.univ _ _ (fun g _ => hSumLim Finset.univ _ _ (fun h _ => hl g h))
  have hStar : tauStar = T := hTauLim.limUnder_eq
  have hTauStar : Tendsto tauVar atTop (𝓝 tauStar) := hStar ▸ hTauLim
  have hnpos (k : ℕ) : 0 < (n k : ℝ) := by exact_mod_cast (show 0 < n k by have := hnTwo k; omega)
  have hTauNonneg : 0 ≤ tauStar := by
    apply ge_of_tendsto hTauStar
    apply Eventually.of_forall
    intro k
    change 0 ≤ cltPopCov (tauUnit k) (tauUnit k)
    unfold cltPopCov
    apply div_nonneg
    · exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    · have hh : (2 : ℝ) ≤ n k := by exact_mod_cast hnTwo k
      linarith
  let D₀ := fun (k : ℕ) (γ : Fin (n k) → CLTArm arms) =>
    ∑ g, c g * ((∑ i ∈ CLTTrial.assigned γ g, mu k g i) / (size k g : ℝ) - cltPopMean (mu k g))
  let D := fun k ω => D₀ k (A k ω)
  have hExact (k : ℕ) :
      variance (D k) (P k).toMeasure = (∑ g, c g ^ 2 * sMu k g g / (size k g : ℝ)) -
        tauVar k / (n k : ℝ) ∧
      trueVar k = variance (D k) (P k).toMeasure +
        (∑ g, c g ^ 2 * vbar k g / (size k g : ℝ)) := by
    have hh := fixed_size_exact_contrast_variances_8d649ce6 arms (n k) (hnTwo k) (size k)
      (hsizePos k) (hsizeSum k) c (P k) (A k) (hA k) (hcomplete k) (W k) (hW k)
      (L k) B hB (hLbound k) (hProd k)
    dsimp only at hh
    have hv (i : Fin (n k)) (g : CLTArm arms) :
        variance id (L k i g).toMeasure = cltWeightedVar (p k i g) (b k g) :=
      (hMom k i g).2.2
    simp only [hMeans, hv] at hh
    exact hh
  have hInv (g : CLTArm arms) : Tendsto (fun k => (n k : ℝ) / (size k g : ℝ)) atTop
      (𝓝 (pi g)⁻¹) := by
    simpa only [inv_div] using ((hPi g).2.inv₀ (hPi g).1.ne')
  have hWeight (g : CLTArm arms) : Tendsto
      (fun k => c g ^ 2 * ((n k : ℝ) / (size k g : ℝ))) atTop (𝓝 (c g ^ 2 / pi g)) := by
    simpa only [div_eq_mul_inv] using tendsto_const_nhds.mul (hInv g)
  let aD := (∑ g, c g ^ 2 / pi g * covLimit g g) - tauStar
  let aQ := ∑ g, c g ^ 2 / pi g * vbarLimit g
  have hScaleSum (k : ℕ) (z : CLTArm arms → ℝ) :
      (n k : ℝ) * (∑ g, c g ^ 2 * z g / (size k g : ℝ)) =
        ∑ g, (c g ^ 2 * ((n k : ℝ) / (size k g : ℝ))) * z g := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    ring
  have hDLim : Tendsto (fun k => (n k : ℝ) * variance (D k) (P k).toMeasure) atTop (𝓝 aD) := by
    have he (k : ℕ) : (n k : ℝ) * variance (D k) (P k).toMeasure =
        (∑ g, (c g ^ 2 * ((n k : ℝ) / (size k g : ℝ))) * sMu k g g) - tauVar k := by
      rw [(hExact k).1, mul_sub, hScaleSum]
      have hcancel : (n k : ℝ) * (tauVar k / (n k : ℝ)) = tauVar k := by
        field_simp [(hnpos k).ne']
      rw [hcancel]
    simp_rw [he]
    exact (hSumLim Finset.univ _ _ (fun g _ => (hWeight g).mul (hCov g g))).sub hTauStar
  have hDnonneg : 0 ≤ aD := ge_of_tendsto hDLim (Eventually.of_forall (fun k =>
    mul_nonneg (hnpos k).le (variance_nonneg _ _)))
  have hQLim : Tendsto (fun k => (n k : ℝ) * (∑ g, c g ^ 2 * vbar k g / (size k g : ℝ)))
      atTop (𝓝 aQ) := by
    simp_rw [hScaleSum]
    exact hSumLim Finset.univ _ _ (fun g _ => (hWeight g).mul (hVbar g))
  have hSigma : aD + aQ = sigma_sq := by
    apply tendsto_nhds_unique _ hTrue
    have he (k : ℕ) : (n k : ℝ) * trueVar k = (n k : ℝ) * variance (D k) (P k).toMeasure +
        (n k : ℝ) * (∑ g, c g ^ 2 * vbar k g / (size k g : ℝ)) := by
      rw [(hExact k).2, mul_add]
    simp_rw [he]
    exact hDLim.add hQLim
  have hVN : vN = sigma_sq + tauStar := by
    have he : vN = aD + aQ + tauStar := by
      dsimp only [vN, aD, aQ]
      simp only [mul_add, Finset.sum_add_distrib]
      ring
    rwa [hSigma] at he
  have hVNpos : 0 < vN := by rw [hVN]; linarith
  have hKappa : 0 < kappa_sq ∧ kappa_sq ≤ 1 := by
    exact ⟨div_pos hsigma hVNpos, (div_le_one hVNpos).2 (by rw [hVN]; linarith)⟩
  let Q := fun k (ω : Ω k) => ∑ i : Fin (n k),
    (c (A k ω i) / (size k (A k ω i) : ℝ)) * (W k ω i - mu k (A k ω i) i)
  let F := fun k (t : ℝ) (γ : Fin (n k) → CLTArm arms) =>
    let fiber := {ω : Ω k | A k ω = γ}
    if 0 < (P k).toMeasure.real fiber then
      ∫ ω, Complex.exp (Complex.I * ((t * Real.sqrt (n k : ℝ) * Q k ω : ℝ) : ℂ))
        ∂(ProbabilityTheory.cond (P k).toMeasure fiber)
    else (1 : ℂ)
  have hF : ∀ t eps : ℝ, 0 < eps → Tendsto (fun k => (P k).toMeasure.real
      {ω | eps < dist (F k t (A k ω)) (Complex.exp ((-(t ^ 2) * aQ / 2 : ℝ) : ℂ))})
        atTop (𝓝 0) := by
    have hh := conditional_measurement_gaussian_limit_3a78d8eb arms c n hnTwo hn size
      hsizePos hsizeSum pi hPi P A hA hcomplete W hW L B hB hLbound hProd vbarLimit hVarL
    dsimp only at hh
    simp only [hMeans] at hh
    exact hh
  have hDA : ∀ t : ℝ, Tendsto (fun k => ∫ ω : Ω k,
      Complex.exp (Complex.I * ((t * Real.sqrt (n k : ℝ) * D k ω : ℝ) : ℂ)) ∂(P k).toMeasure)
      atTop (𝓝 (Complex.exp ((-(t ^ 2) * aD / 2 : ℝ) : ℂ))) := by
    intro t
    have hh := assignment_gaussian_limit_44654b8e arms n hnTwo hn size hsizePos hsizeSum
      P A hA hcomplete pi hPi mu ⟨B, hB, hMuBound⟩ covLimit hCov c aD hDnonneg hDLim t
    simpa only [mul_comm Complex.I, mul_assoc, neg_mul] using hh
  let U := fun k (ω : Ω k) => tauHat k ω - tau k
  have hSplit (k : ℕ) (ω : Ω k) : U k ω = D k ω + Q k ω := by
    have hgroup (z : CLTArm arms → Fin (n k) → ℝ) :
        (∑ g, c g * ((∑ i ∈ CLTTrial.assigned (A k ω) g, z g i) / (size k g : ℝ))) =
          ∑ i, (c (A k ω i) / (size k (A k ω i) : ℝ)) * z (A k ω i) i := by
      simp only [CLTTrial.assigned, Finset.sum_filter, ← mul_div_assoc, Finset.mul_sum,
        Finset.sum_div]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      have he (g : CLTArm arms) : c g * (if A k ω i = g then z g i else 0) / (size k g : ℝ) =
          if A k ω i = g then (c g / (size k g : ℝ)) * z g i else 0 := by
        split_ifs <;> ring
      simp only [he, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    change (∑ g, c g * ((∑ i ∈ CLTTrial.assigned (A k ω) g, W k ω i) / (size k g : ℝ))) -
        tau k = D k ω + Q k ω
    dsimp only [D, D₀, Q, tau]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hgroup (fun _ i => W k ω i), hgroup (fun g i => mu k g i)]
    ring
  have hMeasMean (k : ℕ) (g : CLTArm arms) :
      Measurable ((trial k).armMean (size k) (b k) g) := by
    change Measurable (fun ω => (∑ i ∈ CLTTrial.assigned (A k ω) g, W k ω i) / (size k g : ℝ))
    simp only [CLTTrial.assigned, Finset.sum_filter]
    apply Measurable.div _ measurable_const
    apply Finset.measurable_sum
    intro i _
    apply Measurable.ite _ ((measurable_pi_apply i).comp (hW k)) measurable_const
    exact hA k (show @MeasurableSet (Fin (n k) → CLTArm arms) ⊤ {γ | γ i = g} from trivial)
  have hU (k : ℕ) : Measurable (U k) := by
    apply Measurable.sub _ measurable_const
    apply Finset.measurable_sum
    intro g _
    exact measurable_const.mul (hMeasMean k g)
  have hVHat (k : ℕ) : Measurable (vHat k) := by
    apply Finset.measurable_sum
    intro g _
    apply Measurable.div (Measurable.mul measurable_const _) measurable_const
    change Measurable (fun ω => (∑ i ∈ CLTTrial.assigned (A k ω) g,
      (W k ω i - (trial k).armMean (size k) (b k) g ω) ^ 2) / ((size k g : ℝ) - 1))
    simp only [CLTTrial.assigned, Finset.sum_filter]
    apply Measurable.div _ measurable_const
    apply Finset.measurable_sum
    intro i _
    apply Measurable.ite _ (((measurable_pi_apply i).comp (hW k)).sub (hMeasMean k g) |>.pow_const 2)
      measurable_const
    exact hA k (show @MeasurableSet (Fin (n k) → CLTArm arms) ⊤ {γ | γ i = g} from trivial)
  have hVHatNonneg (k : ℕ) (ω : Ω k) : 0 ≤ vHat k ω := by
    change 0 ≤ (trial k).neymanVar (size k) (b k) c ω
    unfold CLTTrial.neymanVar
    apply Finset.sum_nonneg
    intro g _
    apply div_nonneg (mul_nonneg (sq_nonneg _) _) (by positivity)
    unfold CLTTrial.sampleVar
    apply div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hg : (1 : ℝ) ≤ size k g := by exact_mod_cast (hsizePos k g)
    linarith
  let X := fun k (ω : Ω k) => Real.sqrt (n k : ℝ) * U k ω
  have hX (k : ℕ) : Measurable (X k) := measurable_const.mul (hU k)
  let G (v : NNReal) : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v, inferInstance⟩
  have hCDF (Z : (k : ℕ) → Ω k → ℝ) (hZ : ∀ k, Measurable (Z k)) (v : NNReal)
      (hv : v ≠ 0) (hlim : Tendsto (fun k => (P k).map (hZ k).aemeasurable) atTop (𝓝 (G v))) :
      cltNormalLimit P Z v := by
    intro x
    haveI := noAtoms_gaussianReal (μ := 0) hv
    have hf : (G v).toMeasure (frontier (Iic x)) = 0 := by
      change gaussianReal 0 v (frontier (Iic x)) = 0
      rw [frontier_Iic]
      simp
    have hr := NNReal.continuous_coe.continuousAt.tendsto.comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hlim (E := Iic x) (by
        change ((G v).toMeasure (frontier (Iic x))).toNNReal = 0
        rw [hf]
        rfl))
    change Tendsto (fun k => (P k).toMeasure.real {ω | Z k ω ≤ x}) atTop
      (𝓝 ((G v).toMeasure.real (Iic x)))
    change Tendsto (fun k => ((P k).toMeasure {ω | Z k ω ≤ x}).toReal) atTop
      (𝓝 (((G v).toMeasure (Iic x)).toReal))
    change Tendsto (fun k => (((P k).map (hZ k).aemeasurable).toMeasure (Iic x)).toReal)
      atTop (𝓝 (((G v).toMeasure (Iic x)).toReal)) at hr
    have he (k : ℕ) : (((P k).map (hZ k).aemeasurable).toMeasure (Iic x)).toReal =
        ((P k).toMeasure {ω | Z k ω ≤ x}).toReal := by
      rw [ProbabilityMeasure.toMeasure_map,
        Measure.map_apply_of_aemeasurable (hZ k).aemeasurable measurableSet_Iic]
      rfl
    simpa only [he] using hr
  let Rhat := fun k (ω : Ω k) => Real.sqrt (vHat k ω)
  have hRhat (k : ℕ) : Measurable (Rhat k) := (hVHat k).sqrt
  have hFinish (hStandard : cltNormalLimit P (fun k ω => U k ω / Real.sqrt (trueVar k)) 1)
      (hStudent : cltNormalLimit P (fun k ω => U k ω / Rhat k ω) kappa_sq.toNNReal)
      (hZero : Tendsto (fun k => (P k).toMeasure.real {ω | Rhat k ω = 0}) atTop (𝓝 0)) :
      cltNormalLimit P (fun k ω => U k ω / Real.sqrt (trueVar k)) 1 ∧
      Tendsto tauVar atTop (𝓝 tauStar) ∧ vN = sigma_sq + tauStar ∧
      (0 < kappa_sq ∧ kappa_sq ≤ 1) ∧
      cltNormalLimit P (fun k ω => U k ω / Rhat k ω) kappa_sq.toNNReal ∧
      ∀ alpha : ℝ, 0 < alpha → alpha < 1 →
        let z := sInf {x : ℝ | 1 - alpha / 2 ≤ cltGaussianCDF 1 x}
        let coverage := fun k => (P k).toMeasure.real {ω |
          tau k ∈ Icc (tauHat k ω - z * Rhat k ω) (tauHat k ω + z * Rhat k ω)}
        Tendsto coverage atTop (𝓝 (limUnder atTop coverage)) ∧ 1 - alpha ≤ limUnder atTop coverage := by
    refine ⟨hStandard, hTauStar, hVN, hKappa, hStudent, ?_⟩
    intro alpha ha ha' z coverage
    have hh := gaussian_wald_coverage_ee403bc3 P U Rhat hU hRhat
      (fun k => Eventually.of_forall (fun ω => Real.sqrt_nonneg (vHat k ω))) hZero
      kappa_sq hKappa.1 hKappa.2 hStudent alpha ha ha'
    dsimp only at hh
    have he (k : ℕ) : {ω | -z * Rhat k ω ≤ U k ω ∧ U k ω ≤ z * Rhat k ω} =
        {ω | tau k ∈ Icc (tauHat k ω - z * Rhat k ω) (tauHat k ω + z * Rhat k ω)} := by
      ext ω
      change (-z * Rhat k ω ≤ tauHat k ω - tau k ∧ tauHat k ω - tau k ≤ z * Rhat k ω) ↔
        (tauHat k ω - z * Rhat k ω ≤ tau k ∧ tau k ≤ tauHat k ω + z * Rhat k ω)
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    change Tendsto (fun k => (P k).toMeasure.real
      {ω | -z * Rhat k ω ≤ U k ω ∧ U k ω ≤ z * Rhat k ω}) atTop
      (𝓝 (2 * cltGaussianCDF 1 (z / Real.sqrt kappa_sq) - 1)) ∧
        1 - alpha ≤ 2 * cltGaussianCDF 1 (z / Real.sqrt kappa_sq) - 1 at hh
    simp only [he] at hh
    have ht : Tendsto coverage atTop (𝓝 (2 * cltGaussianCDF 1 (z / Real.sqrt kappa_sq) - 1)) := hh.1
    rw [ht.limUnder_eq]
    exact ⟨ht, hh.2⟩
  have hDmeas (k : ℕ) : Measurable (D k) :=
    (@measurable_from_top (Fin (n k) → CLTArm arms) ℝ _ (D₀ k)).comp (hA k)
  have hQmeas (k : ℕ) : Measurable (Q k) := by
    have he : Q k = fun ω => U k ω - D k ω := by
      funext ω
      rw [hSplit]
      ring
    rw [he]
    exact (hU k).sub (hDmeas k)
  let E := fun (t x : ℝ) => Complex.exp (Complex.I * ((t * x : ℝ) : ℂ))
  have hEnorm (t x : ℝ) : ‖E t x‖ = 1 := by
    simp [E, Complex.norm_exp, Complex.mul_re]
  have hEmeas (t : ℝ) : Measurable (E t) := by
    dsimp [E]
    fun_prop
  have hEadd (t x y : ℝ) : E t (x + y) = E t x * E t y := by
    simp only [E, mul_add, Complex.ofReal_add, Complex.exp_add]
  have hFbound (k : ℕ) (t : ℝ) (γ : Fin (n k) → CLTArm arms) : ‖F k t γ‖ ≤ 1 := by
    dsimp only [F]
    split_ifs with hγ
    · haveI := cond_isProbabilityMeasure (μ := (P k).toMeasure)
        (s := {ω | A k ω = γ}) (by
          intro hz
          have hz' : (P k).toMeasure.real {ω | A k ω = γ} = 0 := by simp [Measure.real, hz]
          linarith)
      have hbd : ∀ᵐ ω ∂ProbabilityTheory.cond (P k).toMeasure {ω | A k ω = γ},
          ‖Complex.exp (Complex.I * ((t * Real.sqrt (n k : ℝ) * Q k ω : ℝ) : ℂ))‖ ≤ 1 :=
        Eventually.of_forall (fun ω => by simpa only [E, mul_assoc] using (hEnorm t (Real.sqrt (n k : ℝ) * Q k ω)).le)
      simpa using norm_integral_le_of_norm_le_const hbd
    · simp
  have hFactor (k : ℕ) (t : ℝ) : (∫ ω, E t (X k ω) ∂(P k).toMeasure) =
      ∫ ω, E t (Real.sqrt (n k : ℝ) * D k ω) * F k t (A k ω) ∂(P k).toMeasure := by
    let s := fun γ : Fin (n k) → CLTArm arms => {ω : Ω k | A k ω = γ}
    let Z := fun ω => E t (X k ω)
    let J := fun ω => E t (Real.sqrt (n k : ℝ) * D k ω) * F k t (A k ω)
    have hm (γ) : MeasurableSet (s γ) := hA k (show @MeasurableSet _ ⊤ {γ' | γ' = γ} from trivial)
    have hdisj : Pairwise (Function.onFun Disjoint s) := by
      intro γ δ hne
      change Disjoint (s γ) (s δ)
      rw [Set.disjoint_left]
      intro ω hγ hδ
      change A k ω = γ at hγ
      change A k ω = δ at hδ
      exact hne (hγ.symm.trans hδ)
    have hu : (⋃ γ, s γ) = univ := by
      ext ω
      simp only [mem_iUnion, mem_univ, iff_true]
      exact ⟨A k ω, rfl⟩
    have hZint : Integrable Z (P k).toMeasure :=
      Integrable.of_bound ((hEmeas t).comp (hX k)).aestronglyMeasurable 1
        (Eventually.of_forall (fun ω => (hEnorm t (X k ω)).le))
    have hJm : Measurable J :=
      ((hEmeas t).comp (measurable_const.mul (hDmeas k))).mul
        ((@measurable_from_top (Fin (n k) → CLTArm arms) ℂ _ (F k t)).comp (hA k))
    have hJint : Integrable J (P k).toMeasure :=
      Integrable.of_bound hJm.aestronglyMeasurable 1 (Eventually.of_forall (fun ω => by
        change ‖E t (Real.sqrt (n k : ℝ) * D k ω) * F k t (A k ω)‖ ≤ 1
        simpa only [norm_mul, hEnorm, one_mul] using hFbound k t (A k ω)))
    have hp (H : Ω k → ℂ) (hH : Integrable H (P k).toMeasure) :
        (∫ ω, H ω ∂(P k).toMeasure) = ∑ γ, ∫ ω in s γ, H ω ∂(P k).toMeasure := by
      have hh := integral_iUnion hm hdisj hH.integrableOn
      simpa only [hu, Measure.restrict_univ, tsum_fintype] using hh
    change (∫ ω, Z ω ∂(P k).toMeasure) = ∫ ω, J ω ∂(P k).toMeasure
    rw [hp Z hZint, hp J hJint]
    apply Finset.sum_congr rfl
    intro γ _
    let w := (P k).toMeasure.real (s γ)
    by_cases hw : 0 < w
    · let K := E t (Real.sqrt (n k : ℝ) * D₀ k γ)
      let H := fun ω => E t (Real.sqrt (n k : ℝ) * Q k ω)
      have hZeq : Set.EqOn Z (fun ω => K * H ω) (s γ) := by
        intro ω hω
        have hγ : A k ω = γ := hω
        change E t (Real.sqrt (n k : ℝ) * U k ω) = K * H ω
        rw [hSplit, mul_add, hEadd]
        simp only [D, hγ, K, H]
      have hJeq : Set.EqOn J (fun _ => K * F k t γ) (s γ) := by
        intro ω hω
        have hγ : A k ω = γ := hω
        simp only [J, D, hγ, K]
      rw [setIntegral_congr_fun (hm γ) hZeq, setIntegral_congr_fun (hm γ) hJeq,
        integral_const_mul, setIntegral_const]
      have hval : F k t γ = w⁻¹ • (∫ ω in s γ, H ω ∂(P k).toMeasure) := by
        change (if 0 < w then _ else _) = _
        rw [if_pos hw]
        change (∫ ω, Complex.exp (Complex.I * ((t * Real.sqrt (n k : ℝ) * Q k ω : ℝ) : ℂ))
          ∂((P k).toMeasure (s γ))⁻¹ • (P k).toMeasure.restrict (s γ)) = _
        rw [integral_smul_measure, ENNReal.toReal_inv]
        simp only [E, H, mul_assoc, w, Measure.real]
      change K * (∫ ω in s γ, H ω ∂(P k).toMeasure) = w • (K * F k t γ)
      rw [hval, Complex.real_smul, Complex.real_smul, Complex.ofReal_inv]
      have hz : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
      field_simp
    · have hz : w = 0 := le_antisymm (le_of_not_gt hw) measureReal_nonneg
      have hz' : (P k).toMeasure (s γ) = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).1 hz).resolve_right (measure_ne_top _ _)
      rw [Measure.restrict_eq_zero.2 hz']
      simp
  have hBoundIntegral {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
      [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [CompleteSpace H]
      (Z : (k : ℕ) → Ω k → H) (hZ : ∀ k, Measurable (Z k))
      (C : ℝ) (hC : 0 ≤ C) (hbd : ∀ k ω, ‖Z k ω‖ ≤ C)
      (hprob : ∀ e > 0, Tendsto (fun k => (P k).toMeasure.real {ω | e < ‖Z k ω‖}) atTop (𝓝 0)) :
      Tendsto (fun k => ∫ ω, Z k ω ∂(P k).toMeasure) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro e he
    let δ := e / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have ht : Tendsto (fun k => δ + C * (P k).toMeasure.real {ω | δ < ‖Z k ω‖}) atTop (𝓝 δ) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (hprob δ hδ))
    filter_upwards [ht.eventually_lt tendsto_const_nhds (show δ < e by dsimp [δ]; linarith)] with k hk
    let s := {ω | δ < ‖Z k ω‖}
    have hs : MeasurableSet s := by
      change MeasurableSet {ω | δ < ‖Z k ω‖}
      exact measurableSet_lt measurable_const (hZ k).norm
    have hi : Integrable (fun ω => ‖Z k ω‖) (P k).toMeasure :=
      Integrable.of_bound (hZ k).norm.aestronglyMeasurable C
        (Eventually.of_forall (fun ω => by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hbd k ω))
    have hj : Integrable (s.indicator (fun _ => C)) (P k).toMeasure := (integrable_const C).indicator hs
    have hupper : (∫ ω, ‖Z k ω‖ ∂(P k).toMeasure) ≤ δ + C * (P k).toMeasure.real s := by
      calc
        _ ≤ ∫ ω, δ + s.indicator (fun _ => C) ω ∂(P k).toMeasure := by
          apply integral_mono_ae hi ((integrable_const δ).add hj)
          apply Eventually.of_forall
          intro ω
          change ‖Z k ω‖ ≤ δ + s.indicator (fun _ => C) ω
          by_cases hw : ω ∈ s
          · rw [Set.indicator_of_mem hw]
            linarith [hbd k ω]
          · rw [Set.indicator_of_notMem hw, add_zero]
            exact le_of_not_gt hw
        _ = _ := by
          rw [integral_add (integrable_const δ) hj, integral_indicator hs, setIntegral_const]
          simp [smul_eq_mul, mul_comm]
    rw [dist_zero_right]
    exact (le_trans (norm_integral_le_integral_norm _) hupper).trans_lt hk
  have hQnonneg : 0 ≤ aQ := by
    apply ge_of_tendsto hQLim
    apply Eventually.of_forall
    intro k
    apply mul_nonneg (hnpos k).le (Finset.sum_nonneg (fun g _ => ?_))
    apply div_nonneg (mul_nonneg (sq_nonneg _) _) (by positivity)
    change 0 ≤ cltPopMean (fun i => cltWeightedVar (p k i g) (b k g))
    unfold cltPopMean
    apply div_nonneg (Finset.sum_nonneg (fun i _ => ?_)) (hnpos k).le
    rw [← (hMom k i g).2.2]
    exact variance_nonneg _ _
  have hChar (t : ℝ) : Tendsto (fun k => ∫ ω, E t (X k ω) ∂(P k).toMeasure) atTop
      (𝓝 (Complex.exp ((-(t ^ 2) * sigma_sq / 2 : ℝ) : ℂ))) := by
    let q := Complex.exp ((-(t ^ 2) * aQ / 2 : ℝ) : ℂ)
    let dₜ := fun k (ω : Ω k) => E t (Real.sqrt (n k : ℝ) * D k ω)
    let J := fun k (ω : Ω k) => F k t (A k ω)
    let Z := fun k (ω : Ω k) => dₜ k ω * (J k ω - q)
    have hd (k : ℕ) : Measurable (dₜ k) := (hEmeas t).comp (measurable_const.mul (hDmeas k))
    have hj (k : ℕ) : Measurable (J k) :=
      (@measurable_from_top (Fin (n k) → CLTArm arms) ℂ _ (F k t)).comp (hA k)
    have hq : ‖q‖ ≤ 1 := by
      simp only [q, Complex.norm_exp, Complex.ofReal_re]
      have harg : -(t ^ 2) * aQ / 2 ≤ 0 := by
        have hh := mul_nonneg (sq_nonneg t) hQnonneg
        linarith
      simpa using Real.exp_le_exp.mpr harg
    have hZnorm (k : ℕ) (ω : Ω k) : ‖Z k ω‖ = dist (J k ω) q := by
      simp only [Z, dₜ, norm_mul, hEnorm, one_mul, dist_eq_norm]
    have hZbound (k : ℕ) (ω : Ω k) : ‖Z k ω‖ ≤ 2 := by
      rw [hZnorm, dist_eq_norm]
      have h₁ : ‖J k ω‖ ≤ 1 := hFbound k t (A k ω)
      linarith [norm_sub_le (J k ω) q]
    have ht := hBoundIntegral Z (fun k => (hd k).mul ((hj k).sub measurable_const))
      2 (by norm_num) hZbound (by intro e he; simpa only [hZnorm] using hF t e he)
    have hrow (k : ℕ) : (∫ ω, E t (X k ω) ∂(P k).toMeasure) =
        (∫ ω, Z k ω ∂(P k).toMeasure) + q * (∫ ω, dₜ k ω ∂(P k).toMeasure) := by
      have hi : Integrable (Z k) (P k).toMeasure := Integrable.of_bound
        ((hd k).mul ((hj k).sub measurable_const)).aestronglyMeasurable 2
          (Eventually.of_forall (hZbound k))
      have hi' : Integrable (fun ω => q * dₜ k ω) (P k).toMeasure := Integrable.of_bound
        (measurable_const.mul (hd k)).aestronglyMeasurable 1 (Eventually.of_forall (fun ω => by
          change ‖q * E t (Real.sqrt (n k : ℝ) * D k ω)‖ ≤ 1
          simpa only [norm_mul, hEnorm, mul_one] using hq))
      rw [hFactor, ← integral_const_mul, ← integral_add hi hi']
      apply integral_congr_ae
      exact Eventually.of_forall (fun ω => by change dₜ k ω * J k ω = Z k ω + q * dₜ k ω; dsimp only [Z]; ring)
    have hda : Tendsto (fun k => ∫ ω, dₜ k ω ∂(P k).toMeasure) atTop
        (𝓝 (Complex.exp ((-(t ^ 2) * aD / 2 : ℝ) : ℂ))) := by
      simpa only [dₜ, E, mul_assoc] using hDA t
    have hend : q * Complex.exp ((-(t ^ 2) * aD / 2 : ℝ) : ℂ) =
        Complex.exp ((-(t ^ 2) * sigma_sq / 2 : ℝ) : ℂ) := by
      dsimp only [q]
      rw [← Complex.exp_add, ← Complex.ofReal_add, ← hSigma]
      congr 2
      ring
    have hc : Tendsto (fun _ : ℕ => q) atTop (𝓝 q) := tendsto_const_nhds
    simp_rw [hrow]
    simpa only [zero_add, hend] using ht.add (hc.mul hda)
  let vσ := sigma_sq.toNNReal
  let laws := fun k => (P k).map (hX k).aemeasurable
  have hGChar (t : ℝ) : charFun (G vσ).toMeasure t =
      Complex.exp ((-(t ^ 2) * sigma_sq / 2 : ℝ) : ℂ) := by
    change charFun (gaussianReal 0 vσ) t = _
    rw [charFun_gaussianReal]
    have hv : (vσ : ℝ) = sigma_sq := Real.coe_toNNReal _ hsigma.le
    push_cast [hv]
    congr 1
    ring
  have hWeak : Tendsto laws atTop (𝓝 (G vσ)) := by
    have ht (t : ℝ) : Tendsto (fun k => charFun (laws k).toMeasure t) atTop
        (𝓝 (Complex.exp ((-(t ^ 2) * sigma_sq / 2 : ℝ) : ℂ))) := by
      have he (k : ℕ) : charFun (laws k).toMeasure t = ∫ ω, E t (X k ω) ∂(P k).toMeasure := by
        rw [charFun_apply_real, ProbabilityMeasure.toMeasure_map]
        have hm : Measurable (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) := by fun_prop
        rw [integral_map (hX k).aemeasurable hm.aestronglyMeasurable]
        apply integral_congr_ae
        apply Eventually.of_forall
        intro ω
        simp only [E, Complex.ofReal_mul, mul_comm Complex.I]
      simpa only [he] using hChar t
    have hc : ContinuousAt (fun t : ℝ => Complex.exp ((-(t ^ 2) * sigma_sq / 2 : ℝ) : ℂ)) 0 := by
      apply Continuous.continuousAt
      fun_prop
    obtain ⟨_, limitLaw, hlim, _, hu⟩ := (statopia_math_node_1086127612_13858130 laws).2 _ ht hc
    rw [hu (G vσ) hGChar]
    exact hlim
  have hDirac (V : (k : ℕ) → Ω k → ℝ) (hV : ∀ k, Measurable (V k)) (v : ℝ)
      (hTail : ∀ e > 0, Tendsto (fun k => (P k).toMeasure.real {ω | e < |V k ω - v|})
        atTop (𝓝 0)) : Tendsto (fun k => (P k).map (hV k).aemeasurable) atTop (𝓝 (diracProba v)) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
    intro φ
    let Z := fun k (ω : Ω k) => φ (V k ω) - φ v
    have hm (k : ℕ) : Measurable (Z k) := (φ.continuous.measurable.comp (hV k)).sub measurable_const
    have hbZ (k : ℕ) (ω : Ω k) : ‖Z k ω‖ ≤ 2 * ‖φ‖ := by
      have h₁ := φ.norm_coe_le_norm (V k ω)
      have h₂ := φ.norm_coe_le_norm v
      exact (norm_sub_le _ _).trans (by linarith)
    have hp (e : ℝ) (he : 0 < e) : Tendsto (fun k => (P k).toMeasure.real {ω | e < ‖Z k ω‖})
        atTop (𝓝 0) := by
      obtain ⟨δ, hδ, hφ⟩ := Metric.continuousAt_iff.1 φ.continuous.continuousAt e he
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hTail (δ / 2) (by positivity))
      · intro k
        exact measureReal_nonneg
      · intro k
        refine measureReal_mono (μ := (P k).toMeasure) ?_ (measure_ne_top _ _)
        intro ω hω
        change e < ‖Z k ω‖ at hω
        change δ / 2 < |V k ω - v|
        by_contra! h
        have h' : dist (V k ω) v < δ := by rw [Real.dist_eq]; linarith
        have hh := hφ h'
        rw [Real.dist_eq] at hh
        exact (not_lt_of_ge hω.le) hh
    have hz := hBoundIntegral Z hm (2 * ‖φ‖) (by positivity) hbZ hp
    have hrow (k : ℕ) : (∫ y, φ y ∂((P k).map (hV k).aemeasurable).toMeasure) =
        (∫ ω, Z k ω ∂(P k).toMeasure) + φ v := by
      rw [ProbabilityMeasure.toMeasure_map, integral_map (hV k).aemeasurable
        φ.continuous.measurable.aestronglyMeasurable]
      have hi : Integrable (fun ω => φ (V k ω)) (P k).toMeasure := Integrable.of_bound
        (φ.continuous.measurable.comp (hV k)).aestronglyMeasurable ‖φ‖
          (Eventually.of_forall (fun ω => φ.norm_coe_le_norm (V k ω)))
      dsimp only [Z]
      rw [integral_sub hi (integrable_const _)]
      simp
    have hd : (∫ y, φ y ∂(diracProba v).toMeasure) = φ v := integral_dirac _ _
    simp_rw [hrow, hd]
    simpa only [zero_add] using hz.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => φ v) atTop (𝓝 (φ v)))
  have hNormalize (V : (k : ℕ) → Ω k → ℝ) (hV : ∀ k, Measurable (V k))
      (hVnonneg : ∀ k ω, 0 ≤ V k ω) (v : ℝ) (hv : 0 < v)
      (hTail : ∀ e > 0, Tendsto (fun k => (P k).toMeasure.real
        {ω | e < |(n k : ℝ) * V k ω - v|}) atTop (𝓝 0)) :
      cltNormalLimit P (fun k ω => U k ω / Real.sqrt (V k ω)) (sigma_sq / v).toNNReal ∧
      Tendsto (fun k => (P k).toMeasure.real {ω | Real.sqrt (V k ω) = 0}) atTop (𝓝 0) := by
    let Sₙ := fun k (ω : Ω k) => Real.sqrt ((n k : ℝ) * V k ω)
    have hm (k : ℕ) : Measurable (Sₙ k) := (measurable_const.mul (hV k)).sqrt
    have hS := hDirac Sₙ hm (Real.sqrt v) (by
      intro e he
      obtain ⟨δ, hδ, hsc⟩ := Metric.continuousAt_iff.1
        (Real.continuous_sqrt.continuousAt (x := v)) e he
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hTail (δ / 2) (by positivity))
      · intro k
        exact measureReal_nonneg
      · intro k
        refine measureReal_mono (μ := (P k).toMeasure) ?_ (measure_ne_top _ _)
        intro ω hω
        change e < |Sₙ k ω - Real.sqrt v| at hω
        change δ / 2 < |(n k : ℝ) * V k ω - v|
        by_contra! h
        have h' : dist ((n k : ℝ) * V k ω) v < δ := by rw [Real.dist_eq]; linarith
        have hh := hsc h'
        rw [Real.dist_eq] at hh
        exact (not_lt_of_ge hω.le) hh)
    have hds (k : ℕ) (ω : Ω k) : Sₙ k ω = Real.sqrt (n k : ℝ) * Real.sqrt (V k ω) :=
      Real.sqrt_mul (hnpos k).le _
    let Z := fun k (ω : Ω k) => U k ω / Real.sqrt (V k ω)
    have hZ (k : ℕ) : Measurable (Z k) := (hU k).div (hV k).sqrt
    have hnum (k : ℕ) (ω : Ω k) : Z k ω = X k ω / Sₙ k ω := by
      rw [hds]
      exact (mul_div_mul_left _ _ (Real.sqrt_pos.2 (hnpos k)).ne').symm
    have hId : AEMeasurable (id : ℝ → ℝ) (G vσ).toMeasure := measurable_id.aemeasurable
    have hIdMap : (G vσ).map hId = G vσ := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      simp
    have hlim : Tendsto laws atTop (𝓝 ((G vσ).map hId)) := hIdMap.symm ▸ hWeak
    have hs' := (statopia_math_node_2213528921_9e46ac2d P (G vσ) X Sₙ id (Real.sqrt v)
      (fun k => (hX k).aemeasurable) (fun k => (hm k).aemeasurable) hId hlim hS).2
        (Real.sqrt_pos.2 hv).ne'
    have hZero : Tendsto (fun k => (P k).toMeasure.real {ω | Real.sqrt (V k ω) = 0})
        atTop (𝓝 0) := by
      have he (k : ℕ) : {ω | Sₙ k ω = 0} = {ω | Real.sqrt (V k ω) = 0} := by
        ext ω
        change Sₙ k ω = 0 ↔ Real.sqrt (V k ω) = 0
        rw [hds, mul_eq_zero]
        simp [(Real.sqrt_pos.2 (hnpos k)).ne']
      simpa only [he] using hs'.1
    refine ⟨?_, hZero⟩
    have hq := hs'.2 Z (fun k => (hZ k).aemeasurable)
      (fun k => Eventually.of_forall (fun ω _ => hnum k ω))
    have hNormLaw : (G vσ).map (hId.div (aemeasurable_const :
        AEMeasurable (fun _ : ℝ => Real.sqrt v) (G vσ).toMeasure)) = G (sigma_sq / v).toNNReal := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      change Measure.map (fun x : ℝ => x / Real.sqrt v) (gaussianReal 0 vσ) =
        gaussianReal 0 (sigma_sq / v).toNNReal
      have he : (fun x : ℝ => x / Real.sqrt v) = fun x => (Real.sqrt v)⁻¹ * x := by
        funext x
        rw [div_eq_mul_inv, mul_comm]
      rw [he, gaussianReal_map_const_mul, mul_zero]
      congr 1
      apply NNReal.eq
      change ((Real.sqrt v)⁻¹ ^ 2) * (vσ : ℝ) = ((sigma_sq / v).toNNReal : ℝ)
      rw [inv_pow, Real.sq_sqrt hv.le, Real.coe_toNNReal _ hsigma.le,
        Real.coe_toNNReal _ (div_pos hsigma hv).le, div_eq_mul_inv, mul_comm]
    rw [hNormLaw] at hq
    exact hCDF Z hZ _ (Real.toNNReal_pos.mpr (div_pos hsigma hv)).ne' hq
  have hTrueTail : ∀ e > 0, Tendsto (fun k => (P k).toMeasure.real
      {ω | e < |(n k : ℝ) * trueVar k - sigma_sq|}) atTop (𝓝 0) := by
    intro e he
    apply tendsto_const_nhds.congr'
    filter_upwards [Metric.tendsto_nhds.1 hTrue e he] with k hk
    rw [Real.dist_eq] at hk
    have hset : {ω : Ω k | e < |(n k : ℝ) * trueVar k - sigma_sq|} = ∅ := by
      ext ω
      simp [not_lt_of_ge hk.le]
    simp [hset]
  have hStandard := (hNormalize (fun k _ => trueVar k) (fun _ => measurable_const)
    (fun k _ => variance_nonneg _ _) sigma_sq hsigma hTrueTail).1
  have hOne : (sigma_sq / sigma_sq).toNNReal = 1 := by simp [hsigma.ne']
  rw [hOne] at hStandard
  obtain ⟨hStudent, hZero⟩ := hNormalize vHat hVHat hVHatNonneg vN hVNpos hNprob
  exact hFinish hStandard hStudent hZero
  /- @proof-region region.root.50b98a9e4b6d end -/

end

end Statlib.Imported

-- Paper root revision 8456dcf3-e556-4f8d-9dbb-8840704fc866

