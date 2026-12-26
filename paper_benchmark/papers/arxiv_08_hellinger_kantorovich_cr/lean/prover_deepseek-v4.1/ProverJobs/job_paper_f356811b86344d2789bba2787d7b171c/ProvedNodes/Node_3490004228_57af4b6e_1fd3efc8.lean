import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_2328327365_d70f2673_08dba98a
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ExternalNodes.Node_09d644dca8f0a8aeedfc

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c.Statlib.Imported
open MeasureTheory Filter Topology
open scoped ContDiff

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped ContDiff

set_option autoImplicit false in
theorem weighted_pairing_slice_measurability_57af4b6e : ∀ {m : ℕ} (lam : ℝ)
    (μ : ℝ → Measure (DataSpace m))
    (ξ : ℝ → DataSpace m → ℝ)
    (v : ℝ → DataSpace m → DataSpace m)
    (hprob : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ r))
    (hmu_ac : ∀ r ∈ Set.Icc (0 : ℝ) 1, μ r ≪ (volume : Measure (DataSpace m)))
    (hmeas : Measurable (fun p : ℝ × DataSpace m => (ξ p.1 p.2, v p.1 p.2)))
    (hsol : SolvesTransportSource lam μ ξ v)
    (f : DataSpace m → ℝ) (hf_lip : LocallyLipschitz f)
    (fR : ℝ → DataSpace m → ℝ)
    (hfR_lip : ∀ R : ℝ, 1 ≤ R → LocallyLipschitz (fR R)),
    AEStronglyMeasurable
        (fun r : ℝ => ∫⁻ x : DataSpace m,
          ENNReal.ofReal ((lam * ξ r x) ^ 2) ∂(μ r))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    AEStronglyMeasurable
        (fun r : ℝ => ∫⁻ x : DataSpace m,
          ENNReal.ofReal (euclidNormSq ((1 - lam) • (v r x))) ∂(μ r))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    AEStronglyMeasurable
        (fun r : ℝ => ∫⁻ x : DataSpace m,
          ENNReal.ofReal ((1 - lam) ^ 2 * euclidNormSq (v r x)) ∂(μ r))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    AEStronglyMeasurable
        (fun r : ℝ => ∫⁻ x : DataSpace m,
          ENNReal.ofReal ((f x) ^ 2) ∂(μ r))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    AEStronglyMeasurable
        (fun r : ℝ => ∫⁻ x : DataSpace m,
          ENNReal.ofReal (gradSq f x) ∂(μ r))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    (∀ R : ℝ, 1 ≤ R →
      AEStronglyMeasurable
        (fun r : ℝ => ∫⁻ x : DataSpace m,
          ENNReal.ofReal ((fR R x - f x) ^ 2) ∂(μ r))
        (volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
    (∀ R : ℝ, 1 ≤ R →
      AEStronglyMeasurable
        (fun r : ℝ => ∫⁻ x : DataSpace m,
          ENNReal.ofReal (euclidNormSq (gradVec (fR R) x - gradVec f x)) ∂(μ r))
        (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  /- @proof-region region.target-node.session.2d5a27114eed36d2 begin -/
  intro m lam μ ξ v hprob hmu_ac hmeas hsol f hf_lip fR hfR_lip
  classical
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  have hparam : ∀ (Φ : ℝ → DataSpace m → ENNReal),
      Measurable (Function.uncurry Φ) →
      AEStronglyMeasurable (fun r : ℝ => ∫⁻ x, Φ r x ∂(μ r)) (volume.restrict I) := by
    intro Φ hΦ
    simpa [I] using (parameterized_slice_lintegral_measurable_d70f2673 lam μ ξ v hprob hsol).2 Φ hΦ
  have hcont_norm : Continuous (euclidNormSq : DataSpace m → ℝ) := by
    unfold euclidNormSq
    continuity
  have hξv : Measurable (fun p : ℝ × DataSpace m => (ξ p.1 p.2, v p.1 p.2)) := hmeas
  have hΦ1 : Measurable (Function.uncurry fun r x =>
      ENNReal.ofReal ((lam * ξ r x) ^ 2)) := by
    have hcont : Continuous (fun y : ℝ × DataSpace m => (lam * y.1) ^ 2) := by
      continuity
    exact ENNReal.measurable_ofReal.comp (hcont.measurable.comp hξv)
  have hΦ2 : Measurable (Function.uncurry fun r x =>
      ENNReal.ofReal (euclidNormSq ((1 - lam) • v r x))) := by
    have hcont : Continuous (fun y : ℝ × DataSpace m =>
        euclidNormSq ((1 - lam) • y.2)) := by
      exact hcont_norm.comp (continuous_snd.const_smul (1 - lam))
    exact ENNReal.measurable_ofReal.comp (hcont.measurable.comp hξv)
  have hΦ3 : Measurable (Function.uncurry fun r x =>
      ENNReal.ofReal ((1 - lam) ^ 2 * euclidNormSq (v r x))) := by
    have hcont : Continuous (fun y : ℝ × DataSpace m =>
        (1 - lam) ^ 2 * euclidNormSq y.2) := by
      exact continuous_const.mul (hcont_norm.comp continuous_snd)
    exact ENNReal.measurable_ofReal.comp (hcont.measurable.comp hξv)
  have hf_cont : Continuous f := hf_lip.continuous
  have hf_Φ : Measurable (Function.uncurry fun (_ : ℝ) (x : DataSpace m) =>
      ENNReal.ofReal ((f x) ^ 2)) := by
    have h2 : Measurable (fun x : DataSpace m => ENNReal.ofReal ((f x) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hf_cont.pow 2).measurable)
    simpa [Function.uncurry] using h2.comp measurable_snd
  have borelGrad : ∀ (g : DataSpace m → ℝ), LocallyLipschitz g →
      ∃ G : DataSpace m → DataSpace m, Measurable G ∧
        ∀ x, DifferentiableAt ℝ g x → G x = gradVec g x := by
    intro g hg
    let e : Fin m → DataSpace m := fun a => (Pi.single a (1 : ℝ) : DataSpace m)
    let hn : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
    let D : Fin m → ℕ → DataSpace m → ℝ := fun a n x =>
      (g (x + hn n • e a) - g x) / hn n
    refine ⟨fun x a => Filter.liminf (fun n => D a n x) atTop, ?_, ?_⟩
    · have hg_cont : Continuous g := hg.continuous
      apply measurable_pi_lambda
      intro a
      refine Measurable.liminf ?_
      intro n
      have hcont : Continuous (fun x : DataSpace m => D a n x) := by
        dsimp [D]
        continuity
      exact hcont.measurable
    · intro x hx
      funext a
      have hline : HasDerivAt (fun t : ℝ => x + t • e a) (e a) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e a)).const_add x
      have hcurve : HasDerivAt (fun t : ℝ => g (x + t • e a))
          (fderiv ℝ g x (e a)) 0 :=
        hx.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
      have hzero : Tendsto hn atTop (𝓝 (0 : ℝ)) := by
        simpa [hn] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hpos : ∀ᶠ n in atTop, hn n ∈ Set.Ioi (0 : ℝ) := by
        refine Filter.Eventually.of_forall ?_
        intro n
        dsimp [hn]
        change (0 : ℝ) < 1 / ((n : ℝ) + 1)
        positivity
      have ht : Tendsto hn atTop (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hzero, hpos⟩
      have hright := hcurve.tendsto_slope_zero_right.comp ht
      have hD : Tendsto (fun n => D a n x) atTop
          (𝓝 (pderiv g x a)) := by
        simpa [D, e, pderiv, div_eq_mul_inv, mul_comm] using hright
      simpa using hD.liminf_eq
  have hae_diff : ∀ (g : DataSpace m → ℝ), LocallyLipschitz g →
      ∀ᵐ x ∂(volume : Measure (DataSpace m)), DifferentiableAt ℝ g x := by
    intro g hg
    by_cases hm0 : m = 0
    · subst m
      refine Filter.Eventually.of_forall ?_
      intro x
      have hconst : g = fun _ => g (0 : DataSpace 0) := by
        funext y
        have hy : y = (0 : DataSpace 0) := by
          ext a
          exact Fin.elim0 a
        simp [hy]
      rw [hconst]
      exact differentiableAt_const (g 0)
    · have hm : 1 ≤ m := by omega
      let E := EuclideanSpace ℝ (Fin m)
      let toX : E ≃L[ℝ] (DataSpace m) := EuclideanSpace.equiv (Fin m) ℝ
      let toE : (DataSpace m) ≃L[ℝ] E := toX.symm
      let v0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (Pi.single (0 : Fin 1) (1 : ℝ))
      let L1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight v0
      let gE : E → ℝ := fun y => g (toX y)
      let gEvec : E → EuclideanSpace ℝ (Fin 1) := fun y => L1 (gE y)
      have hgE_lip : LocallyLipschitz gE :=
        hg.comp (((toX : E →L[ℝ] (DataSpace m))).lipschitz.locallyLipschitz)
      have hgEvec_lipOn : LocallyLipschitzOn Set.univ gEvec :=
        ((L1.lipschitz.locallyLipschitz).comp hgE_lip).locallyLipschitzOn
      obtain ⟨N, -, hNvol, hNdiff⟩ :=
        ExternalRevision_3288312300d98705f1e482d95de3c0da34efe52895a7cd409c68bedc829ceac3.citation
          m 1 hm (by norm_num) Set.univ isOpen_univ ⟨0, trivial⟩ gEvec hgEvec_lipOn
      let bad : Set (DataSpace m) := toE ⁻¹' N
      have htoE_mp : MeasurePreserving toE volume volume := by
        simpa [toE, toX, E] using (PiLp.volume_preserving_toLp (Fin m))
      have hbad : volume bad = 0 := htoE_mp.preimage_null hNvol
      have hae_bad : ∀ᵐ x ∂(volume : Measure (DataSpace m)), x ∉ bad := by
        rw [MeasureTheory.ae_iff]
        simpa [bad] using hbad
      refine hae_bad.mono ?_
      intro x hx
      have hxN : toE x ∉ N := by simpa [bad] using hx
      have hvec : DifferentiableAt ℝ gEvec (toE x) :=
        hNdiff (toE x) ⟨trivial, hxN⟩
      have hcomp0 : DifferentiableAt ℝ
          ((EuclideanSpace.proj (0 : Fin 1)) ∘ gEvec) (toE x) :=
        (ContinuousLinearMap.differentiableAt (EuclideanSpace.proj (0 : Fin 1))).comp
          (toE x) hvec
      have hcomp : DifferentiableAt ℝ
          (fun z : E => (EuclideanSpace.proj (0 : Fin 1)) (gEvec z)) (toE x) := by
        simpa [Function.comp] using hcomp0
      have hproj_single : ∀ t : ℝ, (EuclideanSpace.proj (0 : Fin 1)) (L1 t) = t := by
        intro t
        change (t • v0).ofLp (0 : Fin 1) = t
        simp [v0]
      have hgE_eq : gE = fun z : E =>
          (EuclideanSpace.proj (0 : Fin 1)) (gEvec z) := by
        funext z
        dsimp [gEvec]
        exact (hproj_single (gE z)).symm
      have hscalar : DifferentiableAt ℝ gE (toE x) := by
        simpa [hgE_eq] using hcomp
      have hx_comp : DifferentiableAt ℝ (gE ∘ toE) x :=
        hscalar.comp x (ContinuousLinearMap.differentiableAt (toE : (DataSpace m) →L[ℝ] E))
      simpa [Function.comp, gE, toE, toX] using hx_comp
  have hgradNorm : ∀ (g h : DataSpace m → ℝ),
      LocallyLipschitz g → LocallyLipschitz h →
      AEStronglyMeasurable
        (fun r : ℝ => ∫⁻ x : DataSpace m,
          ENNReal.ofReal (euclidNormSq (gradVec g x - gradVec h x)) ∂(μ r))
        (volume.restrict I) := by
    intro g h hg hh
    obtain ⟨G, hGmeas, hGdiff⟩ := borelGrad g hg
    obtain ⟨H, hHmeas, hHdiff⟩ := borelGrad h hh
    let Ψ : DataSpace m → ENNReal := fun x =>
      ENNReal.ofReal (euclidNormSq (G x - H x))
    have hΨ_meas : Measurable Ψ := by
      have hGH : Measurable (fun x : DataSpace m => G x - H x) :=
        hGmeas.sub hHmeas
      exact ENNReal.measurable_ofReal.comp (hcont_norm.measurable.comp hGH)
    have hΦ : Measurable (Function.uncurry fun (_ : ℝ) (x : DataSpace m) => Ψ x) := by
      simpa [Function.uncurry] using hΨ_meas.comp measurable_snd
    have hconst := hparam (fun (_ : ℝ) (x : DataSpace m) => Ψ x) hΦ
    refine hconst.congr ?_
    refine (ae_restrict_mem (measurableSet_Icc (a := (0 : ℝ)) (b := 1))).mono ?_
    intro r hr
    have hg_ae : ∀ᵐ x ∂(μ r), DifferentiableAt ℝ g x :=
      (hmu_ac r hr).ae_le (hae_diff g hg)
    have hh_ae : ∀ᵐ x ∂(μ r), DifferentiableAt ℝ h x :=
      (hmu_ac r hr).ae_le (hae_diff h hh)
    have hint : (∫⁻ x : DataSpace m,
          ENNReal.ofReal (euclidNormSq (gradVec g x - gradVec h x)) ∂(μ r)) =
        ∫⁻ x : DataSpace m, Ψ x ∂(μ r) := by
      apply MeasureTheory.lintegral_congr_ae
      apply (hg_ae.and hh_ae).mono
      intro x hx
      have hGx := hGdiff x hx.1
      have hHx := hHdiff x hx.2
      simp [Ψ, hGx, hHx]
    exact hint.symm
  have hzero_lip : LocallyLipschitz (fun _ : DataSpace m => (0 : ℝ)) :=
    (LipschitzWith.const (0 : ℝ)).locallyLipschitz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hparam _ hΦ1
  · exact hparam _ hΦ2
  · exact hparam _ hΦ3
  · exact hparam _ hf_Φ
  · simpa [gradSq, gradVec, euclidNormSq, pderiv] using
      hgradNorm f (fun _ => (0 : ℝ)) hf_lip hzero_lip
  · intro R hR
    have hfR_cont : Continuous (fR R) := (hfR_lip R hR).continuous
    have hRΦ : Measurable (Function.uncurry fun (_ : ℝ) (x : DataSpace m) =>
        ENNReal.ofReal ((fR R x - f x) ^ 2)) := by
      have h2 : Measurable (fun x : DataSpace m =>
          ENNReal.ofReal ((fR R x - f x) ^ 2)) :=
        ENNReal.measurable_ofReal.comp (((hfR_cont.sub hf_cont).pow 2).measurable)
      simpa [Function.uncurry] using h2.comp measurable_snd
    exact hparam _ hRΦ
  · intro R hR
    exact hgradNorm (fR R) f (hfR_lip R hR) hf_lip
  /- @proof-region region.target-node.session.2d5a27114eed36d2 end -/

end Statlib.Imported

