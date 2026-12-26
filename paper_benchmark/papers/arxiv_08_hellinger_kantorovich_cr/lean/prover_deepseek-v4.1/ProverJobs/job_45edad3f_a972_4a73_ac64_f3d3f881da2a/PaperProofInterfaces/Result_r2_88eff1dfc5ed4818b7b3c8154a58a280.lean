import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped ContDiff

theorem paper_f356811b86344d2789bba2787d7b171c
    {m : ℕ}
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : ℝ → Measure (DataSpace m))
    (ξ : ℝ → DataSpace m → ℝ)
    (v : ℝ → DataSpace m → DataSpace m)
    (hAC : HK_AC2 lam μ)
    (hsol : IsProp26Solution lam μ ξ v)
    (hmu_ac : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      μ t ≪ (volume : Measure (DataSpace m)))
    (f : DataSpace m → ℝ)
    (hf_lip : LocallyLipschitz f)
    (hf_i : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal |f x| ∂(μ t) < ⊤)
    (hf_ii : ∫⁻ t in Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂(μ t) ∂volume < ⊤)
    (hf_iii : ∫⁻ t in Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal (gradSq f x) ∂(μ t) ∂volume < ⊤) :
    AbsolutelyContinuousOnInterval (fun t : ℝ => ∫ x, f x ∂(μ t)) 0 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        HasDerivAt (fun s : ℝ => ∫ x, f x ∂(μ s))
          ((1 - lam) * (∫ x, gradDotField f (v t) x ∂(μ t)) +
           lam * (∫ x, f x * ξ t x ∂(μ t))) t
:= by
  /- @proof-region region.root.f3f998a32dad begin -/
  have hprob : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ r) := by
    intro r hr
    exact (hAC.1 r hr).1
  obtain ⟨hmeas, henergy0, _, hsolSrc⟩ := hsol
  have hnorm_nonneg : ∀ r x, 0 ≤ euclidNormSq (v r x) := by
    intro r x
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hpoint : ∀ r x,
      ENNReal.ofReal ((lam * ξ r x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v r x))
        ≤ ENNReal.ofReal (lam * (ξ r x) ^ 2 + (1 - lam) * euclidNormSq (v r x)) := by
    intro r x
    apply ENNReal.ofReal_le_ofReal
    have hξ2 : 0 ≤ (ξ r x) ^ 2 := sq_nonneg _
    have hv2 : 0 ≤ euclidNormSq (v r x) := hnorm_nonneg r x
    have h1 : lam ^ 2 ≤ lam := by nlinarith
    have h2 : (1 - lam) ^ 2 ≤ 1 - lam := by nlinarith
    have hlamξ : lam ^ 2 * (ξ r x) ^ 2 ≤ lam * (ξ r x) ^ 2 :=
      mul_le_mul_of_nonneg_right h1 hξ2
    have hv : (1 - lam) ^ 2 * euclidNormSq (v r x)
        ≤ (1 - lam) * euclidNormSq (v r x) :=
      mul_le_mul_of_nonneg_right h2 hv2
    rw [mul_pow]
    nlinarith
  have hinner : ∀ r,
      ∫⁻ x, ENNReal.ofReal ((lam * ξ r x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v r x)) ∂(μ r)
        ≤ ∫⁻ x, ENNReal.ofReal (lam * (ξ r x) ^ 2 + (1 - lam) * euclidNormSq (v r x)) ∂(μ r) := by
    intro r
    exact lintegral_mono fun x => hpoint r x
  have henergy :
      ∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x : DataSpace m,
          ENNReal.ofReal ((lam * ξ r x) ^ 2 + (1 - lam) ^ 2 * euclidNormSq (v r x)) ∂(μ r) ∂volume < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun r => hinner r) ?_
    simpa [hkEnergy, hkNormSqPair] using henergy0
  let h : ℝ → ℝ := fun r =>
    (1 - lam) * (∫ x : DataSpace m, gradDotField f (v r) x ∂(μ r)) +
      lam * (∫ x : DataSpace m, f x * ξ r x ∂(μ r))
  have hmain := local_lipschitz_transport_identity_c696913a
    m lam hlam0 hlam1 μ ξ v hprob hmu_ac hmeas hsolSrc henergy f hf_lip hf_i hf_ii hf_iii
  have hInt : IntervalIntegrable h volume 0 1 := by
    simpa [h] using hmain.1
  have hId : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      (∫ x : DataSpace m, f x ∂(μ t)) - (∫ x : DataSpace m, f x ∂(μ s))
        = ∫ r in s..t, h r := by
    intro s t hs hst ht
    simpa [h] using hmain.2 s t hs hst ht
  let F : ℝ → ℝ := fun s => ∫ x : DataSpace m, f x ∂(μ s)
  have hF_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      F t = F 0 + ∫ r in (0 : ℝ)..t, h r := by
    intro t ht
    have hdiff := hId 0 t (by norm_num) (by simpa using ht.1) ht.2
    dsimp [F] at hdiff ⊢
    linarith
  constructor
  · let g : ℝ → ℝ := fun x => ∫ r in (0 : ℝ)..x, h r
    have hzero : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by norm_num)]
      exact Set.left_mem_Icc.mpr (by norm_num)
    have hGAC : AbsolutelyContinuousOnInterval g 0 1 :=
      hInt.absolutelyContinuousOnInterval_intervalIntegral (c := 0) hzero
    rw [absolutelyContinuousOnInterval_iff] at hGAC ⊢
    intro ε hε
    rcases hGAC ε hε with ⟨δ, hδ, hG⟩
    refine ⟨δ, hδ, ?_⟩
    intro E hE hlen
    have hsum : (∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2)) =
        ∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hiE : i < E.1 := Finset.mem_range.mp hi
      have hEmem := hE.1 i hi
      have hx : (E.2 i).1 ∈ Set.Icc (0 : ℝ) 1 := by
        rw [← Set.uIcc_of_le (by norm_num)]
        exact hEmem.1
      have hy : (E.2 i).2 ∈ Set.Icc (0 : ℝ) 1 := by
        rw [← Set.uIcc_of_le (by norm_num)]
        exact hEmem.2
      have hFx := hF_eq (E.2 i).1 hx
      have hFy := hF_eq (E.2 i).2 hy
      dsimp [g]
      rw [hFx, hFy]
      have hcancel : (F 0 + ∫ r in (0 : ℝ)..(E.2 i).1, h r) -
            (F 0 + ∫ r in (0 : ℝ)..(E.2 i).2, h r) =
          (∫ r in (0 : ℝ)..(E.2 i).1, h r) - ∫ r in (0 : ℝ)..(E.2 i).2, h r := by
        ring
      rw [Real.dist_eq, hcancel, Real.dist_eq]
    rw [hsum]
    exact hG E hE hlen
  · change ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), HasDerivAt F (h t) t
    have hae := ae_restrict_of_ae (s := Set.Ioo (0 : ℝ) 1) hInt.ae_hasDerivAt_integral
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t htInt htIoo
    have htU : t ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by norm_num)]
      exact Set.Ioo_subset_Icc_self htIoo
    have hzero : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by norm_num)]
      exact Set.left_mem_Icc.mpr (by norm_num)
    have hderivInt : HasDerivAt (fun x : ℝ => ∫ r in (0 : ℝ)..x, h r) (h t) t :=
      htInt htU 0 hzero
    have hderiv : HasDerivAt (fun x : ℝ => F 0 + ∫ r in (0 : ℝ)..x, h r) (h t) t :=
      hderivInt.const_add (F 0)
    have hEqNhd : F =ᶠ[𝓝 t] (fun x : ℝ => F 0 + ∫ r in (0 : ℝ)..x, h r) := by
      filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with s hs
      exact hF_eq s (Set.Ioo_subset_Icc_self hs)
    exact hderiv.congr_of_eventuallyEq hEqNhd
  /- @proof-region region.root.f3f998a32dad end -/

end Statlib.Imported

-- Paper root revision d97e1443-b766-4d14-ae25-73ae8f125144

