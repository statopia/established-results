import Lean
import ProverJobs.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.ExternalNodes.Node_49281c5e3e9f4116b5b9
import ProverJobs.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Vocabulary
import ProverJobs.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.ProvedNodes
import ProverJobs.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Base

namespace PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba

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

theorem Asymptotic_normality_of_the_ATE_estimator
    {S R : Type*} [Fintype S] [Fintype R] [DecidableEq S] [DecidableEq R]
    (Y : R → Type*) [∀ r : R, Fintype (Y r)]
    (arms : Finset (S × R)) (s t : S) (hst : s ≠ t)
    (hs : ∃ r : R, (s, r) ∈ arms) (ht : ∃ r : R, (t, r) ∈ arms)
    (d : ℕ) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (size : ℕ → ATEArm arms → ℕ)
    (hsizePos : ∀ (k : ℕ) (g : ATEArm arms), 0 < size k g)
    (hsizeSum : ∀ k : ℕ, (∑ g : ATEArm arms, size k g) = n k)
    (F : ATEMatrix d) (hF : F.IsHermitian)
    (rho : (k : ℕ) → Fin (n k) → S → ATEMatrix d)
    (hrho : ∀ (k : ℕ) (i : Fin (n k)) (a : S),
      (rho k i a).PosSemidef ∧ Matrix.trace (rho k i a) = 1)
    (M : (r : R) → Y r → ATEMatrix d)
    (hMPos : ∀ (r : R) (y : Y r), (M r y).PosSemidef)
    (hMSum : ∀ r : R, (∑ y : Y r, M r y) = 1)
    (b : (g : ATEArm arms) → Y g.val.2 → ℝ)
    (hb : ∀ a : S, (a = s ∨ a = t) →
      F = ∑ g ∈ ateArmsFor arms a, ∑ y : Y g.val.2, (b g y : ℂ) • M g.val.2 y)
    {Ω : ℕ → Type*} [∀ k : ℕ, MeasurableSpace (Ω k)]
    (trial : (k : ℕ) → ATETrial arms Y (n k) (Ω k))
    (hcomplete : ∀ k : ℕ, (trial k).completeRandomization (size k))
    (hborn : ∀ (k : ℕ) (i : Fin (n k)) (g : ATEArm arms) (y : Y g.val.2),
      (trial k).law.toMeasure.real ((trial k).potentialEvent i g y) =
        ateBorn (M g.val.2 y) (rho k i g.val.1))
    (hconsistent : ∀ k : ℕ, (trial k).quantumConsistency)
    (hrandomized : ∀ k : ℕ, (trial k).randomizedAssignment)
    (hpositivity : ∀ (k : ℕ) (i : Fin (n k)) (g : ATEArm arms),
      0 < (trial k).law.toMeasure.real {ω | (trial k).alloc ω i = g})
    (hindep : ∀ k : ℕ, (trial k).conditionallyIndependent)
    (pi : ATEArm arms → ℝ)
    (hpi : ∀ g : ATEArm arms, 0 < pi g ∧ pi g < 1 ∧
      Tendsto (fun k : ℕ => (size k g : ℝ) / (n k : ℝ)) atTop (𝓝 (pi g)))
    (sigma_sq : ℝ) (hsigma : 0 < sigma_sq) :
    let relevant := ateComparison arms s t
    let p := fun (k : ℕ) (i : Fin (n k)) (g : ATEArm arms) (y : Y g.val.2) =>
      ateBorn (M g.val.2 y) (rho k i g.val.1)
    let mu := fun (k : ℕ) (g : ATEArm arms) (i : Fin (n k)) =>
      ateWeightedMean (p k i g) (b g)
    let vbar := fun (k : ℕ) (g : ATEArm arms) =>
      atePopMean (fun i : Fin (n k) => ateWeightedVar (p k i g) (b g))
    let estimate := fun (k : ℕ) (ω : Ω k) => (trial k).estimate (size k) b s t ω
    let P := fun k : ℕ => (trial k).law
    let trueVar := fun k : ℕ => ProbabilityTheory.variance (estimate k) (P k).toMeasure
    (∀ g ∈ relevant, ∀ g' ∈ relevant, ∃ c : ℝ,
      Tendsto (fun k : ℕ => atePopCov (mu k g) (mu k g')) atTop (𝓝 c)) →
    (∀ g ∈ relevant, ∃ v : ℝ, Tendsto (fun k : ℕ => vbar k g) atTop (𝓝 v)) →
    (∃ B : ℝ, 0 < B ∧ ∀ (k : ℕ) (i : Fin (n k)) (g : ATEArm arms), g ∈ relevant →
      ∀ᵐ ω ∂((P k).toMeasure), |b g ((trial k).potential i g ω)| ≤ B) →
    Tendsto (fun k : ℕ => (n k : ℝ) * trueVar k) atTop (𝓝 sigma_sq) →
    let tau := fun (k : ℕ) (i : Fin (n k)) => ateUnitEffect F (rho k i s) (rho k i t)
    let delta := fun k : ℕ => atePopMean (tau k)
    let tauVar := fun k : ℕ => atePopCov (tau k) (tau k)
    let tauStar := limUnder atTop tauVar
    let kappa_sq := sigma_sq / (sigma_sq + tauStar)
    let vhat := fun (k : ℕ) (ω : Ω k) => (trial k).neymanVar (size k) b s t ω
    ateNormalLimit P (fun k ω => (estimate k ω - delta k) / Real.sqrt (trueVar k)) 1 ∧
    Tendsto tauVar atTop (𝓝 tauStar) ∧
    0 < kappa_sq ∧ kappa_sq ≤ 1 ∧
    ateNormalLimit P (fun k ω => (estimate k ω - delta k) / Real.sqrt (vhat k ω))
      (Real.toNNReal kappa_sq) ∧
    ∀ alpha : ℝ, 0 < alpha → alpha < 1 →
      let z := sInf {x : ℝ | 1 - alpha / 2 ≤ ateGaussianCDF 1 x}
      let coverage := fun k : ℕ => (P k).toMeasure.real {ω |
        delta k ∈ Icc (estimate k ω - z * Real.sqrt (vhat k ω))
          (estimate k ω + z * Real.sqrt (vhat k ω))}
      let coverageLimit := limUnder atTop coverage
      Tendsto coverage atTop (𝓝 coverageLimit) ∧
        1 - alpha ≤ coverageLimit ∧ (tauStar = 0 → coverageLimit = 1 - alpha)
:= by
  /- @proof-region region.root.f1e8b61903bc begin -/
  classical
  intro relevant p mu vbar estimate P trueVar hcov hv hbound hvar tau delta tauVar tauStar kappa_sq vhat
  have hnTwo : ∀ k, 2 ≤ n k := by
    obtain ⟨rs, hrs⟩ := hs
    obtain ⟨rt, hrt⟩ := ht
    let gs : ATEArm arms := ⟨(s, rs), hrs⟩
    let gt : ATEArm arms := ⟨(t, rt), hrt⟩
    have hne : gs ≠ gt := fun h => hst (congrArg (fun g : ATEArm arms => g.val.1) h)
    intro k
    calc
      2 ≤ size k gs + size k gt := by have := hsizePos k gs; have := hsizePos k gt; omega
      _ = ∑ g ∈ ({gs, gt} : Finset (ATEArm arms)), size k g := by simp [hne]
      _ ≤ ∑ g : ATEArm arms, size k g := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intros
        omega
      _ = n k := hsizeSum k
  let b₀ : (g : ATEArm arms) → Y g.val.2 → ℝ := fun g y => if g ∈ relevant then b g y else 0
  let c : ATEArm arms → ℝ := fun g => if g.val.1 = s then 1 else if g.val.1 = t then -1 else 0
  have hmem (g : ATEArm arms) : g ∈ relevant ↔ g.val.1 = s ∨ g.val.1 = t := by
    simp [relevant, ateComparison]
  let mu₀ := fun k (g : ATEArm arms) (i : Fin (n k)) => ateWeightedMean (p k i g) (b₀ g)
  let vbar₀ := fun k (g : ATEArm arms) =>
    atePopMean (fun i : Fin (n k) => ateWeightedVar (p k i g) (b₀ g))
  have hmu₀ (k : ℕ) (g : ATEArm arms) : mu₀ k g = if g ∈ relevant then mu k g else 0 := by
    split_ifs with hg
    · funext i
      simp [mu₀, mu, b₀, hg]
    · funext i
      simp [mu₀, b₀, hg, ateWeightedMean]
  have hvbar₀ (k : ℕ) (g : ATEArm arms) : vbar₀ k g = if g ∈ relevant then vbar k g else 0 := by
    split_ifs with hg <;> simp [vbar₀, vbar, b₀, hg, ateWeightedMean, ateWeightedVar, atePopMean]
  have hcov₀ : ∀ g h, ∃ L : ℝ, Tendsto (fun k => atePopCov (mu₀ k g) (mu₀ k h)) atTop (𝓝 L) := by
    intro g h
    by_cases hg : g ∈ relevant <;> by_cases hh : h ∈ relevant
    · simpa only [hmu₀, if_pos hg, if_pos hh] using hcov g hg h hh
    all_goals
      refine ⟨0, ?_⟩
      simpa [hmu₀, hg, hh, atePopCov, atePopMean] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hv₀ : ∀ g, ∃ L : ℝ, Tendsto (fun k => vbar₀ k g) atTop (𝓝 L) := by
    intro g
    by_cases hg : g ∈ relevant
    · simpa only [hvbar₀, if_pos hg] using hv g hg
    · exact ⟨0, by simpa only [hvbar₀, if_neg hg] using tendsto_const_nhds⟩
  choose covLimit hcovLimit using hcov₀
  choose vbarLimit hvbarLimit using hv₀
  have hbound₀ : ∃ B : ℝ, 0 < B ∧ ∀ k i g,
      ∀ᵐ ω ∂((P k).toMeasure), |b₀ g ((trial k).potential i g ω)| ≤ B := by
    obtain ⟨B, hB, hbnd⟩ := hbound
    refine ⟨B, hB, ?_⟩
    intro k i g
    by_cases hg : g ∈ relevant
    · simpa [b₀, hg] using hbnd k i g hg
    · exact Filter.Eventually.of_forall (fun ω => by simp [b₀, hg, hB.le])
  have hcontrast (f : ATEArm arms → ℝ) :
      (∑ g, c g * f g) = (∑ g ∈ ateArmsFor arms s, f g) - ∑ g ∈ ateArmsFor arms t, f g := by
    simp only [ateArmsFor, Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hgs : g.val.1 = s
    · have hgt : g.val.1 ≠ t := fun h => hst (hgs.symm.trans h)
      simp [c, hgs, hgt, hst]
    · by_cases hgt : g.val.1 = t <;> simp [c, hgs, hgt, Ne.symm hst]
  have htrace (k : ℕ) (i : Fin (n k)) (a : S) (ha : a = s ∨ a = t) :
      (Matrix.trace (F * rho k i a)).re = ∑ g ∈ ateArmsFor arms a, mu k g i := by
    rw [hb a ha, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro g hg
    have hga : g.val.1 = a := by simpa [ateArmsFor] using hg
    simp only [mu, p, ateWeightedMean, ateBorn, hga, Matrix.sum_mul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro y _
    change ((b g y : ℂ) * Matrix.trace (M g.val.2 y * rho k i a)).re = _
    simp [Complex.mul_re]
  have hunit (k : ℕ) (i : Fin (n k)) : (∑ g, c g * mu₀ k g i) = tau k i := by
    rw [hcontrast]
    have hside (a : S) (ha : a = s ∨ a = t) :
        (∑ g ∈ ateArmsFor arms a, mu₀ k g i) = (Matrix.trace (F * rho k i a)).re := by
      rw [htrace k i a ha]
      apply Finset.sum_congr rfl
      intro g hg
      have hga : g.val.1 = a := by simpa [ateArmsFor] using hg
      rw [hmu₀, if_pos ((hmem g).2 (hga ▸ ha))]
    rw [hside s (Or.inl rfl), hside t (Or.inr rfl)]
    simp only [tau, ateUnitEffect, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  let E (k : ℕ) : PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.CLTTrial arms Y (n k) (Ω k) :=
    ⟨(trial k).law, (trial k).alloc, (trial k).obs, (trial k).potential,
      (trial k).measurableRecord, (trial k).measurablePotential⟩
  have hEstimate : (fun k ω => (E k).estimate (size k) b₀ c ω) = estimate := by
    funext k ω
    unfold PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.CLTTrial.estimate
    rw [hcontrast]
    change _ = (trial k).estimate (size k) b s t ω
    unfold ATETrial.estimate
    congr 1 <;> (apply Finset.sum_congr rfl; intro g hg)
    all_goals
      have hg₀ : g ∈ relevant := by
        apply (hmem g).2
        first | exact Or.inl (by simpa [ateArmsFor] using hg) | exact Or.inr (by simpa [ateArmsFor] using hg)
      unfold PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.CLTTrial.armMean ATETrial.armMean
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have heq : (trial k).alloc ω i = g := by
        change i ∈ ATETrial.assigned ((trial k).alloc ω) g at hi
        simpa [ATETrial.assigned] using hi
      change b₀ ((trial k).alloc ω i) ((trial k).obs ω i) =
        b ((trial k).alloc ω i) ((trial k).obs ω i)
      simp only [b₀, if_pos (heq.symm ▸ hg₀)]
  have hEstimateRow (k : ℕ) : (fun ω => (E k).estimate (size k) b₀ c ω) = estimate k :=
    congrFun hEstimate k
  have hExt := PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.paper_6ad28b33e2714e509841429aaca21660
    Y arms c d n hnTwo hn size hsizePos hsizeSum rho hrho (fun _ => M)
    (fun _ => hMPos) (fun k r => by simpa only [hMSum] using (hasSum_fintype (M r)))
    (fun _ => b₀) E (fun k => hcomplete k) (fun k => hborn k)
    (fun k => hconsistent k) (fun k => hrandomized k) (fun k => hindep k)
    pi (fun g => ⟨(hpi g).1, (hpi g).2.1.le, (hpi g).2.2⟩) covLimit vbarLimit
    hbound₀ sigma_sq hsigma
    (by
      intro g h
      simpa [PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltPopCov,
        PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltPopMean,
        PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltWeightedMean,
        PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltBorn,
        atePopCov, atePopMean, ateWeightedMean, ateBorn, mu₀, p] using hcovLimit g h)
    (by
      intro g
      simpa [PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltPopMean,
        PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltWeightedVar,
        PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltWeightedMean,
        PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltBorn,
        atePopMean, ateWeightedVar, ateWeightedMean, ateBorn, vbar₀, p] using hvbarLimit g)
    (by simpa only [hEstimateRow] using hvar)
  dsimp only at hExt
  obtain ⟨hNormalExt, hRest⟩ := hExt
  have hCenter (k : ℕ) : (∑ g, c g * atePopMean (mu₀ k g)) = delta k := by
    change _ = atePopMean (tau k)
    simp only [atePopMean, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    simp only [hunit]
  have hNormal : ateNormalLimit P (fun k ω => (estimate k ω - delta k) / Real.sqrt (trueVar k)) 1 := by
    simpa only [PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltNormalLimit,
      PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltPopMean,
      PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltWeightedMean,
      PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltBorn,
      PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltGaussianCDF,
      tsum_fintype, ateGaussianCDF, ateNormalLimit, atePopMean, ateWeightedMean, ateBorn, hEstimateRow,
      show ∀ k, (∑ g, c g * ((∑ i : Fin (n k), ∑ y, b₀ g y * (Matrix.trace (M g.val.2 y * rho k i g.val.1)).re) / (n k : ℝ))) = delta k from hCenter] using hNormalExt
  refine ⟨hNormal, ?_⟩
  obtain ⟨hTauExt, hScaleExt, ⟨hkposExt, hkleExt⟩, hStudentExt, hCoverageExt⟩ := hRest
  have hTauExtRow (k : ℕ) :
      (fun i => ∑ g, c g * PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltWeightedMean
        (fun y => PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltBorn
          (M g.val.2 y) (rho k i g.val.1)) (b₀ g)) = tau k := by
    funext i
    simpa [PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltWeightedMean,
      PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltBorn,
      mu₀, p, ateWeightedMean, ateBorn, tsum_fintype] using hunit k i
  have hCovExtRow (k : ℕ) :
      PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltPopCov (tau k) (tau k) = tauVar k := by
    simp [PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltPopCov,
      PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltPopMean,
      tauVar, atePopCov, atePopMean]
  have hTau : Tendsto tauVar atTop (𝓝 tauStar) := by
    simpa only [hTauExtRow, hCovExtRow] using hTauExt
  have hScale : (∑ g, c g ^ 2 / pi g * (covLimit g g + vbarLimit g)) = sigma_sq + tauStar := by
    simpa only [hTauExtRow, hCovExtRow] using hScaleExt
  have hkpos : 0 < kappa_sq := by simpa only [hScale] using hkposExt
  have hkle : kappa_sq ≤ 1 := by simpa only [hScale] using hkleExt
  have hSample (k : ℕ) (ω : Ω k) (g : ATEArm arms) (hg : g ∈ relevant) :
      (E k).sampleVar (size k) b₀ g ω = (trial k).sampleVar (size k) b g ω := by
    have hScore (i : Fin (n k)) (hi : i ∈ ATETrial.assigned ((trial k).alloc ω) g) :
        (E k).score b₀ ω i = (trial k).score b ω i := by
      have heq : (trial k).alloc ω i = g := by simpa [ATETrial.assigned] using hi
      change b₀ ((trial k).alloc ω i) ((trial k).obs ω i) = b ((trial k).alloc ω i) ((trial k).obs ω i)
      simp only [b₀, if_pos (heq.symm ▸ hg)]
    have hMean : (E k).armMean (size k) b₀ g ω = (trial k).armMean (size k) b g ω := by
      unfold PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.CLTTrial.armMean ATETrial.armMean
      congr 1
      exact Finset.sum_congr rfl hScore
    unfold PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.CLTTrial.sampleVar ATETrial.sampleVar
    rw [hMean]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hScore i hi]
  have hNeyman (k : ℕ) (ω : Ω k) : (E k).neymanVar (size k) b₀ c ω = vhat k ω := by
    unfold PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.CLTTrial.neymanVar
    change _ = ∑ g ∈ relevant, (trial k).sampleVar (size k) b g ω / (size k g : ℝ)
    change _ = ∑ g ∈ Finset.univ.filter (fun g : ATEArm arms => g.val.1 = s ∨ g.val.1 = t), _
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hgs : g.val.1 = s
    · rw [hSample k ω g ((hmem g).2 (Or.inl hgs))]
      simp [c, hgs]
    · by_cases hgt : g.val.1 = t
      · rw [hSample k ω g ((hmem g).2 (Or.inr hgt))]
        simp [c, hgt, Ne.symm hst]
      · simp [c, hgs, hgt]
  have hStudent : ateNormalLimit P (fun k ω => (estimate k ω - delta k) / Real.sqrt (vhat k ω)) kappa_sq.toNNReal := by
    simpa only [PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltNormalLimit,
      PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltPopMean,
      PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltWeightedMean,
      PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltBorn,
      PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltGaussianCDF,
      tsum_fintype, ateGaussianCDF, ateNormalLimit, hEstimateRow, hNeyman, hScale,
      show ∀ k, (∑ g, c g * ((∑ i : Fin (n k), ∑ y, b₀ g y * (Matrix.trace (M g.val.2 y * rho k i g.val.1)).re) / (n k : ℝ))) = delta k from hCenter] using hStudentExt
  have hMeas (k : ℕ) : Measurable (estimate k) ∧ Measurable (vhat k) := by
    let Rec := Fin (n k) → Σ g : ATEArm arms, Y g.val.2
    letI : MeasurableSpace Rec := ⊤
    haveI : DiscreteMeasurableSpace Rec := ⟨fun _ => trivial⟩
    let recd : Ω k → Rec := fun ω i => (trial k).record ω i
    have hr : Measurable recd := (trial k).measurableRecord
    let mean (r : Rec) (g : ATEArm arms) :=
      (∑ i ∈ ATETrial.assigned (fun i => (r i).1) g, b (r i).1 (r i).2) / (size k g : ℝ)
    let H (r : Rec) := (∑ g ∈ ateArmsFor arms s, mean r g) - ∑ g ∈ ateArmsFor arms t, mean r g
    let W (r : Rec) := ∑ g ∈ relevant,
      ((∑ i ∈ ATETrial.assigned (fun i => (r i).1) g, (b (r i).1 (r i).2 - mean r g) ^ 2) /
        ((size k g : ℝ) - 1)) / (size k g : ℝ)
    have hH : Measurable H := Measurable.of_discrete
    have hW : Measurable W := Measurable.of_discrete
    change Measurable (H ∘ recd) ∧ Measurable (W ∘ recd)
    exact ⟨hH.comp hr, hW.comp hr⟩
  have hWpos : Tendsto (fun k => (P k).toMeasure.real {ω | 0 < vhat k ω}) atTop (𝓝 (1 : ℝ)) := by
    let T (k : ℕ) (ω : Ω k) := (estimate k ω - delta k) / Real.sqrt (vhat k ω)
    let q := kappa_sq.toNNReal
    have hq : 0 < q := Real.toNNReal_pos.mpr hkpos
    have hT (k : ℕ) : Measurable (T k) := by
      have hH := (hMeas k).1
      have hW := (hMeas k).2
      unfold T
      fun_prop
    have hcont : Continuous (ateGaussianCDF q) := by
      simpa only [cdf_eq_real, ateGaussianCDF] using
        Statlib.StatFoundation.Convergence.cdf_continuous_of_noAtoms
          (gaussianReal 0 q) inferInstance (noAtoms_gaussianReal hq.ne')
    apply tendsto_order.2
    constructor
    · intro a ha
      have he : 0 < (1 - a) / 2 := by linarith
      obtain ⟨r, hr, hnear⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ((1 - a) / 2) he
      have hneg := hnear (x := -(r / 2)) (by rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith)]; linarith)
      have hsmall : ateGaussianCDF q 0 - ateGaussianCDF q (-(r / 2)) < 1 - a := by
        rw [Real.dist_eq, abs_lt] at hneg
        linarith
      have hlim := (hStudent 0).sub (hStudent (-(r / 2)))
      have hevent := (tendsto_order.1 hlim).2 (1 - a) hsmall
      filter_upwards [hevent] with k hk
      let μk : Measure (Ω k) := (P k).toMeasure
      let A : Set (Ω k) := {ω | T k ω ≤ 0}
      let B : Set (Ω k) := {ω | T k ω ≤ -(r / 2)}
      let C : Set (Ω k) := {ω | 0 < vhat k ω}
      have hBA : B ⊆ A := by
        intro ω hω
        change T k ω ≤ -(r / 2) at hω
        change T k ω ≤ 0
        exact hω.trans (by linarith)
      have hB : MeasurableSet B := measurableSet_le (hT k) measurable_const
      have hC : MeasurableSet C := measurableSet_lt measurable_const (hMeas k).2
      have hsub : Cᶜ ⊆ A \ B := by
        intro ω hω
        have hw : vhat k ω ≤ 0 := le_of_not_gt hω
        have ht0 : T k ω = 0 := by simp [T, Real.sqrt_eq_zero_of_nonpos hw]
        exact ⟨ht0.le, fun h => by change T k ω ≤ -(r / 2) at h; linarith⟩
      haveI : IsProbabilityMeasure μk := by dsimp [μk]; infer_instance
      have hle : μk.real Cᶜ ≤ μk.real (A \ B) := measureReal_mono hsub
      rw [measureReal_compl hC, measureReal_univ_eq_one, measureReal_diff hBA hB] at hle
      change μk.real A - μk.real B < 1 - a at hk
      change a < μk.real C
      linarith
    · intro a ha
      apply Filter.Eventually.of_forall
      intro k
      have hle : (P k).toMeasure.real {ω | 0 < vhat k ω} ≤ (P k).toMeasure.real Set.univ :=
        measureReal_mono (Set.subset_univ _)
      rw [measureReal_univ_eq_one] at hle
      exact hle.trans_lt ha
  refine ⟨hTau, hkpos, hkle, hStudent, ?_⟩
  intro alpha ha ha'
  have hC := hCoverageExt alpha ha ha'
  simp only [PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltPopMean,
    PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltWeightedMean,
    PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltBorn,
    PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.cltGaussianCDF,
    tsum_fintype, hEstimateRow, hNeyman,
    show ∀ k, (∑ g, c g * ((∑ i : Fin (n k), ∑ y, b₀ g y * (Matrix.trace (M g.val.2 y * rho k i g.val.1)).re) / (n k : ℝ))) = delta k from hCenter] at hC
  intro z coverage coverageLimit
  have hC' : Tendsto coverage atTop (𝓝 coverageLimit) ∧ 1 - alpha ≤ coverageLimit := hC
  refine ⟨hC'.1, hC'.2, ?_⟩
  intro hZero
  have hq : kappa_sq.toNNReal = 1 := by
    change (sigma_sq / (sigma_sq + tauStar)).toNNReal = 1
    rw [hZero, add_zero, div_self hsigma.ne', Real.toNNReal_one]
  have hqle : kappa_sq.toNNReal ≤ 1 := by
    simpa only [Real.toNNReal_one] using Real.toNNReal_le_toNNReal hkle
  have hwald := ate_gaussian_wald_coverage_164c3515 P estimate vhat delta
    (fun k => (hMeas k).1) (fun k => (hMeas k).2) hWpos kappa_sq.toNNReal
    (Real.toNNReal_pos.mpr hkpos) hqle hStudent alpha ha ha'
  dsimp only at hwald
  change coverageLimit = 1 - alpha
  exact hwald.1.limUnder_eq.trans (hwald.2.2 hq)
  /- @proof-region region.root.f1e8b61903bc end -/

end

end Statlib.Imported

