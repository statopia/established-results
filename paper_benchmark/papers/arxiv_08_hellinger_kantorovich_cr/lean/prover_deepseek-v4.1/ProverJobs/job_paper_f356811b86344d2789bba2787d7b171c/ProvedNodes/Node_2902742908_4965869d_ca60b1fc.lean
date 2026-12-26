import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base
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
theorem weighted_pairing_combined_integrable_slices_4965869d : ∀ {m : ℕ}
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : ℝ → Measure (DataSpace m))
    (ξ : ℝ → DataSpace m → ℝ)
    (v : ℝ → DataSpace m → DataSpace m)
    (hμ : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      IsProbabilityMeasure (μ r) ∧ μ r ≪ (volume : Measure (DataSpace m)))
    (hξ_meas : Measurable (fun p : ℝ × DataSpace m => ξ p.1 p.2))
    (hv_meas : Measurable (fun p : ℝ × DataSpace m => v p.1 p.2))
    (f : DataSpace m → ℝ) (hf_lip : LocallyLipschitz f)
    (fR : ℝ → DataSpace m → ℝ)
    (hfR_lip : ∀ R : ℝ, 1 ≤ R → LocallyLipschitz (fR R))
    (hfin_xi : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal ((lam * ξ r x) ^ 2) ∂(μ r) ∂volume < ⊤)
    (hfin_v : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal (euclidNormSq ((1 - lam) • v r x)) ∂(μ r) ∂volume < ⊤)
    (hfin_f : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂(μ r) ∂volume < ⊤)
    (hfin_gradf : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal (gradSq f x) ∂(μ r) ∂volume < ⊤)
    (hfin_diff : ∀ R : ℝ, 1 ≤ R →
      ∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x, ENNReal.ofReal ((fR R x - f x) ^ 2) ∂(μ r) ∂volume < ⊤)
    (hfin_graddiff : ∀ R : ℝ, 1 ≤ R →
      ∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x, ENNReal.ofReal (euclidNormSq (gradVec (fR R) x - gradVec f x))
          ∂(μ r) ∂volume < ⊤)
    (hmeas_xi : AEStronglyMeasurable
      (fun r : ℝ => ∫⁻ x, ENNReal.ofReal ((lam * ξ r x) ^ 2) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hmeas_v : AEStronglyMeasurable
      (fun r : ℝ => ∫⁻ x, ENNReal.ofReal (euclidNormSq ((1 - lam) • v r x)) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hmeas_f : AEStronglyMeasurable
      (fun r : ℝ => ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hmeas_gradf : AEStronglyMeasurable
      (fun r : ℝ => ∫⁻ x, ENNReal.ofReal (gradSq f x) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hmeas_diff : ∀ R : ℝ, 1 ≤ R → AEStronglyMeasurable
      (fun r : ℝ => ∫⁻ x, ENNReal.ofReal ((fR R x - f x) ^ 2) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hmeas_graddiff : ∀ R : ℝ, 1 ≤ R → AEStronglyMeasurable
      (fun r : ℝ =>
        ∫⁻ x, ENNReal.ofReal (euclidNormSq (gradVec (fR R) x - gradVec f x)) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1))),
    ∀ R : ℝ, 1 ≤ R →
      ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        Integrable (fun x : DataSpace m =>
          (1 - lam) * gradDotField (fR R) (v r) x + lam * fR R x * ξ r x) (μ r) := by
  /- @proof-region region.target-node.session.248691251eba07ed begin -/
  intro m lam hlam0 hlam1 μ ξ v hμ hξ_meas hv_meas f hf_lip fR hfR_lip
    hfin_xi hfin_v hfin_f hfin_gradf hfin_diff hfin_graddiff
    hmeas_xi hmeas_v hmeas_f hmeas_gradf hmeas_diff hmeas_graddiff R hR
  classical
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let e1 : ℝ → ENNReal := fun r =>
    ∫⁻ x, ENNReal.ofReal ((lam * ξ r x) ^ 2) ∂(μ r)
  let e2 : ℝ → ENNReal := fun r =>
    ∫⁻ x, ENNReal.ofReal (euclidNormSq ((1 - lam) • v r x)) ∂(μ r)
  let e3 : ℝ → ENNReal := fun r =>
    ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂(μ r)
  let e4 : ℝ → ENNReal := fun r =>
    ∫⁻ x, ENNReal.ofReal (gradSq f x) ∂(μ r)
  let e5 : ℝ → ENNReal := fun r =>
    ∫⁻ x, ENNReal.ofReal ((fR R x - f x) ^ 2) ∂(μ r)
  let e6 : ℝ → ENNReal := fun r =>
    ∫⁻ x, ENNReal.ofReal (euclidNormSq (gradVec (fR R) x - gradVec f x)) ∂(μ r)
  have hfin1 : ∫⁻ r in I, e1 r < ⊤ := by simpa [I, e1] using hfin_xi
  have hfin2 : ∫⁻ r in I, e2 r < ⊤ := by simpa [I, e2] using hfin_v
  have hfin3 : ∫⁻ r in I, e3 r < ⊤ := by simpa [I, e3] using hfin_f
  have hfin4 : ∫⁻ r in I, e4 r < ⊤ := by simpa [I, e4] using hfin_gradf
  have hfin5 : ∫⁻ r in I, e5 r < ⊤ := by simpa [I, e5] using hfin_diff R hR
  have hfin6 : ∫⁻ r in I, e6 r < ⊤ := by simpa [I, e6] using hfin_graddiff R hR
  have hmeas1 : AEStronglyMeasurable e1 (volume.restrict I) := by
    simpa [I, e1] using hmeas_xi
  have hmeas2 : AEStronglyMeasurable e2 (volume.restrict I) := by
    simpa [I, e2] using hmeas_v
  have hmeas3 : AEStronglyMeasurable e3 (volume.restrict I) := by
    simpa [I, e3] using hmeas_f
  have hmeas4 : AEStronglyMeasurable e4 (volume.restrict I) := by
    simpa [I, e4] using hmeas_gradf
  have hmeas5 : AEStronglyMeasurable e5 (volume.restrict I) := by
    simpa [I, e5] using hmeas_diff R hR
  have hmeas6 : AEStronglyMeasurable e6 (volume.restrict I) := by
    simpa [I, e6] using hmeas_graddiff R hR
  have hlt1 : ∀ᵐ r ∂(volume.restrict I), e1 r < ⊤ :=
    ae_lt_top' hmeas1.aemeasurable (ne_of_lt hfin1)
  have hlt2 : ∀ᵐ r ∂(volume.restrict I), e2 r < ⊤ :=
    ae_lt_top' hmeas2.aemeasurable (ne_of_lt hfin2)
  have hlt3 : ∀ᵐ r ∂(volume.restrict I), e3 r < ⊤ :=
    ae_lt_top' hmeas3.aemeasurable (ne_of_lt hfin3)
  have hlt4 : ∀ᵐ r ∂(volume.restrict I), e4 r < ⊤ :=
    ae_lt_top' hmeas4.aemeasurable (ne_of_lt hfin4)
  have hlt5 : ∀ᵐ r ∂(volume.restrict I), e5 r < ⊤ :=
    ae_lt_top' hmeas5.aemeasurable (ne_of_lt hfin5)
  have hlt6 : ∀ᵐ r ∂(volume.restrict I), e6 r < ⊤ :=
    ae_lt_top' hmeas6.aemeasurable (ne_of_lt hfin6)
  have hmemI : ∀ᵐ r ∂(volume.restrict I), r ∈ I :=
    ae_restrict_mem (by simp [I])
  have hall : ∀ᵐ r ∂(volume.restrict I),
      r ∈ I ∧ e1 r < ⊤ ∧ e2 r < ⊤ ∧ e3 r < ⊤ ∧
        e4 r < ⊤ ∧ e5 r < ⊤ ∧ e6 r < ⊤ := by
    filter_upwards [hmemI, hlt1, hlt2, hlt3, hlt4, hlt5, hlt6]
      with r hrI h1 h2 h3 h4 h5 h6
    exact ⟨hrI, h1, h2, h3, h4, h5, h6⟩
  filter_upwards [hall] with r hr
  rcases hr with ⟨hrI, he1, he2, he3, he4, he5, he6⟩
  have hprob : IsProbabilityMeasure (μ r) := (hμ r hrI).1
  have hac : μ r ≪ (volume : Measure (DataSpace m)) := (hμ r hrI).2
  have hf_cont : Continuous f := hf_lip.continuous
  have hfR_cont : Continuous (fR R) := (hfR_lip R hR).continuous
  have hpair_meas : Measurable (fun x : DataSpace m => ((r, x) : ℝ × DataSpace m)) := by
    measurability
  have hξ_r_meas : Measurable (fun x : DataSpace m => ξ r x) :=
    hξ_meas.comp hpair_meas
  have hv_r_meas : Measurable (fun x : DataSpace m => v r x) :=
    hv_meas.comp hpair_meas
  have hae_diff : ∀ g : DataSpace m → ℝ, LocallyLipschitz g →
      ∀ᵐ x ∂(volume : Measure (DataSpace m)), DifferentiableAt ℝ g x := by
    intro g hg
    have hloc : ∀ x : DataSpace m, ∃ U : Set (DataSpace m),
        IsOpen U ∧ x ∈ U ∧ ∃ C : NNReal, LipschitzOnWith C g U := by
      intro x
      have hx := hg x
      unfold LocallyLipschitz at hx
      rcases hx with ⟨C, U, hU, hC⟩
      rw [Metric.mem_nhds_iff] at hU
      rcases hU with ⟨ε, hε, hball⟩
      exact ⟨Metric.ball x ε, Metric.isOpen_ball, Metric.mem_ball_self hε, C,
        hC.mono hball⟩
    choose U hU using hloc
    have hU_open : ∀ x, IsOpen (U x) := fun x => (hU x).1
    have hxU : ∀ x, x ∈ U x := fun x => (hU x).2.1
    have hU_lip : ∀ x, ∃ C : NNReal, LipschitzOnWith C g (U x) := by
      intro x
      exact (hU x).2.2
    have hunc := TopologicalSpace.isOpen_iUnion_countable U hU_open
    rcases hunc with ⟨T, hTcount, hTunion⟩
    have hcover : ∀ y : DataSpace m, ∃ i ∈ T, y ∈ U i := by
      intro y
      have hy : y ∈ ⋃ i, U i := Set.mem_iUnion.2 ⟨y, hxU y⟩
      rw [← hTunion] at hy
      simpa using hy
    have hbad_zero : ∀ i ∈ T,
        volume {x : DataSpace m | x ∈ U i ∧ ¬ DifferentiableAt ℝ g x} = 0 := by
      intro i hi
      have hwithin : ∀ᵐ x ∂(volume.restrict (U i)),
          DifferentiableWithinAt ℝ g (U i) x := by
        obtain ⟨C, hC⟩ := hU_lip i
        exact LipschitzOnWith.ae_differentiableWithinAt (μ := (volume : Measure (DataSpace m)))
          hC (hU_open i).measurableSet
      have h_at : ∀ᵐ x ∂(volume.restrict (U i)), DifferentiableAt ℝ g x := by
        filter_upwards [hwithin, ae_restrict_mem (hU_open i).measurableSet]
          with x hx hxmem
        exact hx.differentiableAt ((hU_open i).mem_nhds hxmem)
      have hglob : ∀ᵐ x ∂(volume : Measure (DataSpace m)),
          x ∈ U i → DifferentiableAt ℝ g x :=
        (ae_restrict_iff' (hU_open i).measurableSet).1 h_at
      simpa only [_root_.not_imp] using (ae_iff.1 hglob)
    have hnull_union :
        volume (⋃ i ∈ T, {x : DataSpace m | x ∈ U i ∧ ¬ DifferentiableAt ℝ g x}) = 0 :=
      (measure_biUnion_null_iff hTcount).2 hbad_zero
    have hnull_bad : volume {x : DataSpace m | ¬ DifferentiableAt ℝ g x} = 0 := by
      refine measure_mono_null ?_ hnull_union
      intro x hx
      obtain ⟨i, hiT, hxi⟩ := hcover x
      exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨hiT, ⟨hxi, hx⟩⟩⟩
    exact ae_iff.2 hnull_bad
  have hae_diff_f := hae_diff f hf_lip
  have hae_diff_fR := hae_diff (fR R) (hfR_lip R hR)
  have hae_diff_f_μ : ∀ᵐ x ∂(μ r), DifferentiableAt ℝ f x := by
    exact ae_iff.2 (hac (ae_iff.1 hae_diff_f))
  have hae_diff_fR_μ : ∀ᵐ x ∂(μ r), DifferentiableAt ℝ (fR R) x := by
    exact ae_iff.2 (hac (ae_iff.1 hae_diff_fR))
  have hpderiv_ae : ∀ (g : DataSpace m → ℝ) (a : Fin m),
      Continuous g → (∀ᵐ x ∂(μ r), DifferentiableAt ℝ g x) →
      AEStronglyMeasurable (fun x => pderiv g x a) (μ r) := by
    intro g a hg_cont hgdiff
    let e : DataSpace m := Pi.single a (1 : ℝ)
    let q : ℕ → DataSpace m → ℝ := fun n x =>
      (((n + 1 : ℕ) : ℝ)) *
        (g (x + ((((n + 1 : ℕ) : ℝ))⁻¹) • e) - g x)
    have hq_cont : ∀ n : ℕ, Continuous (q n) := by
      intro n
      dsimp [q, e]
      continuity
    have hq_meas : ∀ n : ℕ, AEStronglyMeasurable (q n) (μ r) :=
      fun n => (hq_cont n).aestronglyMeasurable
    have hpoint : ∀ x : DataSpace m, DifferentiableAt ℝ g x →
        Tendsto (fun n : ℕ => q n x) atTop (nhds (pderiv g x a)) := by
      intro x hdx
      let γ : ℝ → ℝ := fun t => g (x + t • e)
      have hline : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
        have h1 : HasDerivAt (fun t : ℝ => t • e) e 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
        simpa using h1.const_add x
      have hF : HasFDerivAt g (fderiv ℝ g x) x := hdx.hasFDerivAt
      have hF' : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • e) := by
        simpa using hF
      have hγ : HasDerivAt γ (pderiv g x a) 0 := by
        have hcomp := hF'.comp_hasDerivAt (0 : ℝ) hline
        simpa [γ, e, pderiv] using hcomp
      have hslope := hγ.tendsto_slope_zero
      let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
      have ht0 : Tendsto t atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have htnz : ∀ᶠ n : ℕ in atTop, t n ∈ ({0} : Set ℝ)ᶜ := by
        refine Filter.Eventually.of_forall ?_
        intro n
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, t]
        exact ne_of_gt (by positivity)
      have ht_within : Tendsto t atTop (nhdsWithin 0 ({0} : Set ℝ)ᶜ) :=
        (tendsto_nhdsWithin_iff).2 ⟨ht0, htnz⟩
      have hcomp := hslope.comp ht_within
      simpa [Function.comp_def, γ, q, t, e, smul_eq_mul] using hcomp
    have hlim : ∀ᵐ x ∂(μ r),
        ∃ l : ℝ, Tendsto (fun n : ℕ => q n x) atTop (nhds l) := by
      filter_upwards [hgdiff] with x hdx
      exact ⟨pderiv g x a, hpoint x hdx⟩
    obtain ⟨glim, hglim_strong, hglim_tendsto⟩ :=
      exists_stronglyMeasurable_limit_of_tendsto_ae (μ := μ r) hq_meas hlim
    have heq : (fun x => pderiv g x a) =ᵐ[μ r] glim := by
      filter_upwards [hgdiff, hglim_tendsto] with x hdx hxlim
      exact tendsto_nhds_unique (hpoint x hdx) hxlim
    exact ⟨glim, hglim_strong, heq⟩
  have hpderiv_f_meas : ∀ a : Fin m,
      AEStronglyMeasurable (fun x => pderiv f x a) (μ r) :=
    fun a => hpderiv_ae f a hf_cont hae_diff_f_μ
  have hpderiv_fR_meas : ∀ a : Fin m,
      AEStronglyMeasurable (fun x => pderiv (fR R) x a) (μ r) :=
    fun a => hpderiv_ae (fR R) a hfR_cont hae_diff_fR_μ
  have hgradSq_meas : ∀ {g : DataSpace m → ℝ},
      (∀ a : Fin m, AEStronglyMeasurable (fun x => pderiv g x a) (μ r)) →
      AEStronglyMeasurable (fun x => gradSq g x) (μ r) := by
    intro g hg
    have hsum := Finset.aestronglyMeasurable_sum (μ := μ r) (s := Finset.univ)
      (f := fun a : Fin m => fun x : DataSpace m => (pderiv g x a) ^ 2)
      (by
        intro a ha
        simpa [pow_two] using (hg a).mul (hg a))
    simp only [gradSq]
    have hfun : (fun x : DataSpace m => ∑ a : Fin m, (pderiv g x a) ^ 2) =
        (∑ a : Fin m, fun x : DataSpace m => (pderiv g x a) ^ 2) := by
      exact (Finset.sum_fn Finset.univ
        (fun a : Fin m => fun x : DataSpace m => (pderiv g x a) ^ 2)).symm
    rw [hfun]
    exact hsum
  have hgradSq_f_meas : AEStronglyMeasurable (fun x => gradSq f x) (μ r) :=
    hgradSq_meas hpderiv_f_meas
  have hgradSq_fR_meas : AEStronglyMeasurable (fun x => gradSq (fR R) x) (μ r) :=
    hgradSq_meas hpderiv_fR_meas
  have hgradDiff_meas : AEStronglyMeasurable
      (fun x => euclidNormSq (gradVec (fR R) x - gradVec f x)) (μ r) := by
    have hsum := Finset.aestronglyMeasurable_sum (μ := μ r) (s := Finset.univ)
      (f := fun a : Fin m => fun x : DataSpace m =>
        (pderiv (fR R) x a - pderiv f x a) ^ 2)
      (by
        intro a ha
        have hsub := (hpderiv_fR_meas a).sub (hpderiv_f_meas a)
        simpa [pow_two] using hsub.mul hsub)
    simp only [euclidNormSq, gradVec, Pi.sub_apply]
    have hfun : (fun x : DataSpace m => ∑ a : Fin m,
        (pderiv (fR R) x a - pderiv f x a) ^ 2) =
        (∑ a : Fin m, fun x : DataSpace m =>
          (pderiv (fR R) x a - pderiv f x a) ^ 2) := by
      exact (Finset.sum_fn Finset.univ
        (fun a : Fin m => fun x : DataSpace m =>
          (pderiv (fR R) x a - pderiv f x a) ^ 2)).symm
    rw [hfun]
    exact hsum
  have lintegral_add_fin : ∀ (A B : DataSpace m → ℝ),
      (∀ x, 0 ≤ A x) → (∀ x, 0 ≤ B x) →
      AEStronglyMeasurable A (μ r) → AEStronglyMeasurable B (μ r) →
      (∫⁻ x, ENNReal.ofReal (A x) ∂(μ r)) < ⊤ →
      (∫⁻ x, ENNReal.ofReal (B x) ∂(μ r)) < ⊤ →
      (∫⁻ x, ENNReal.ofReal (A x + B x) ∂(μ r)) < ⊤ := by
    intro A B hA0 hB0 hAmeas hBmeas hAfin hBfin
    calc
      ∫⁻ x, ENNReal.ofReal (A x + B x) ∂(μ r)
          = ∫⁻ x, ENNReal.ofReal (A x) + ENNReal.ofReal (B x) ∂(μ r) := by
              exact lintegral_congr fun x => ENNReal.ofReal_add (hA0 x) (hB0 x)
      _ = (∫⁻ x, ENNReal.ofReal (A x) ∂(μ r)) +
            (∫⁻ x, ENNReal.ofReal (B x) ∂(μ r)) := by
              rw [lintegral_add_left' (hAmeas.aemeasurable.ennreal_ofReal)]
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨hAfin, hBfin⟩
  have hf_sq_meas : AEStronglyMeasurable (fun x => (f x) ^ 2) (μ r) :=
    (hf_cont.pow 2).aestronglyMeasurable
  have hdiff_sq_meas : AEStronglyMeasurable
      (fun x => (fR R x - f x) ^ 2) (μ r) :=
    ((hfR_cont.sub hf_cont).pow 2).aestronglyMeasurable
  have hdiff_fin : (∫⁻ x, ENNReal.ofReal ((fR R x - f x) ^ 2) ∂(μ r)) < ⊤ := he5
  have hf_sq_fin : (∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂(μ r)) < ⊤ := he3
  have hsum_fin : (∫⁻ x, ENNReal.ofReal
      ((fR R x - f x) ^ 2 + (f x) ^ 2) ∂(μ r)) < ⊤ :=
    lintegral_add_fin _ _ (fun x => sq_nonneg _) (fun x => sq_nonneg _)
      hdiff_sq_meas hf_sq_meas hdiff_fin hf_sq_fin
  have hsum2_fin : (∫⁻ x, ENNReal.ofReal
      (((fR R x - f x) ^ 2 + (f x) ^ 2) +
        ((fR R x - f x) ^ 2 + (f x) ^ 2)) ∂(μ r)) < ⊤ :=
    lintegral_add_fin _ _
      (fun x => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun x => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (hdiff_sq_meas.add hf_sq_meas) (hdiff_sq_meas.add hf_sq_meas)
      hsum_fin hsum_fin
  have hfR_sq_fin : (∫⁻ x, ENNReal.ofReal ((fR R x) ^ 2) ∂(μ r)) < ⊤ := by
    refine lt_of_le_of_lt ?_ hsum2_fin
    refine lintegral_mono ?_
    intro x
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg (fR R x - 2 * f x)]
  have heuclid_nonneg : ∀ y : DataSpace m, 0 ≤ euclidNormSq y := by
    intro y
    simp only [euclidNormSq]
    exact Finset.sum_nonneg fun a _ => sq_nonneg (y a)
  have hgrad_nonneg : ∀ g : DataSpace m → ℝ, ∀ x, 0 ≤ gradSq g x := by
    intro g x
    simp only [gradSq]
    exact Finset.sum_nonneg fun a _ => sq_nonneg (pderiv g x a)
  have hgrad_sum_fin : (∫⁻ x, ENNReal.ofReal
      (euclidNormSq (gradVec (fR R) x - gradVec f x) + gradSq f x) ∂(μ r)) < ⊤ :=
    lintegral_add_fin _ _
      (fun x => heuclid_nonneg (gradVec (fR R) x - gradVec f x))
      (fun x => hgrad_nonneg f x)
      hgradDiff_meas hgradSq_f_meas he6 he4
  have hgrad_sum2_fin : (∫⁻ x, ENNReal.ofReal
      ((euclidNormSq (gradVec (fR R) x - gradVec f x) + gradSq f x) +
        (euclidNormSq (gradVec (fR R) x - gradVec f x) + gradSq f x))
      ∂(μ r)) < ⊤ :=
    lintegral_add_fin _ _
      (fun x => add_nonneg (heuclid_nonneg _) (hgrad_nonneg f x))
      (fun x => add_nonneg (heuclid_nonneg _) (hgrad_nonneg f x))
      (hgradDiff_meas.add hgradSq_f_meas) (hgradDiff_meas.add hgradSq_f_meas)
      hgrad_sum_fin hgrad_sum_fin
  have hgradSq_fR_fin : (∫⁻ x, ENNReal.ofReal (gradSq (fR R) x) ∂(μ r)) < ⊤ := by
    refine lt_of_le_of_lt ?_ hgrad_sum2_fin
    refine lintegral_mono ?_
    intro x
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [gradSq, euclidNormSq, gradVec, Pi.sub_apply]
    have hcoord : ∀ a ∈ (Finset.univ : Finset (Fin m)),
        (pderiv (fR R) x a) ^ 2 ≤
          ((pderiv (fR R) x a - pderiv f x a) ^ 2 + (pderiv f x a) ^ 2) +
            ((pderiv (fR R) x a - pderiv f x a) ^ 2 + (pderiv f x a) ^ 2) := by
      intro a ha
      nlinarith [sq_nonneg (pderiv (fR R) x a - 2 * pderiv f x a)]
    have hsum := Finset.sum_le_sum hcoord
    simpa only [Finset.sum_add_distrib] using hsum
  have integrable_of_abs_fin : ∀ A : DataSpace m → ℝ,
      AEStronglyMeasurable A (μ r) →
      (∫⁻ x, ENNReal.ofReal |A x| ∂(μ r)) < ⊤ →
      Integrable A (μ r) := by
    intro A hAmeas hAfin
    refine ⟨hAmeas, ?_⟩
    simpa [HasFiniteIntegral, Real.enorm_eq_ofReal_abs] using hAfin
  have hξ_sq_meas : AEStronglyMeasurable
      (fun x => (lam * ξ r x) ^ 2) (μ r) := by
    have hlamxi : AEStronglyMeasurable (fun x => lam * ξ r x) (μ r) :=
      continuous_const.aestronglyMeasurable.mul hξ_r_meas.aestronglyMeasurable
    simpa [pow_two] using hlamxi.mul hlamxi
  have hfR_sq_meas : AEStronglyMeasurable (fun x => (fR R x) ^ 2) (μ r) :=
    (hfR_cont.pow 2).aestronglyMeasurable
  have h_scalar_bound_fin : (∫⁻ x, ENNReal.ofReal
      ((fR R x) ^ 2 + (lam * ξ r x) ^ 2) ∂(μ r)) < ⊤ :=
    lintegral_add_fin _ _ (fun x => sq_nonneg _) (fun x => sq_nonneg _)
      hfR_sq_meas hξ_sq_meas hfR_sq_fin he1
  have h_scalar_abs_fin : (∫⁻ x, ENNReal.ofReal
      |lam * fR R x * ξ r x| ∂(μ r)) < ⊤ := by
    refine lt_of_le_of_lt ?_ h_scalar_bound_fin
    refine lintegral_mono ?_
    intro x
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show lam * fR R x * ξ r x = fR R x * (lam * ξ r x) by ring]
    rw [abs_mul]
    nlinarith [sq_nonneg (|fR R x| - |lam * ξ r x|), abs_nonneg (fR R x),
      abs_nonneg (lam * ξ r x), sq_abs (fR R x), sq_abs (lam * ξ r x)]
  have h_scalar_meas : AEStronglyMeasurable
      (fun x => lam * fR R x * ξ r x) (μ r) :=
    (continuous_const.mul hfR_cont).aestronglyMeasurable.mul
      hξ_r_meas.aestronglyMeasurable
  have h_scalar_int : Integrable (fun x => lam * fR R x * ξ r x) (μ r) :=
    integrable_of_abs_fin _ h_scalar_meas h_scalar_abs_fin
  have hvcoord_meas : ∀ a : Fin m,
      AEStronglyMeasurable (fun x => v r x a) (μ r) := by
    intro a
    exact ((continuous_apply a).measurable.comp hv_r_meas).aestronglyMeasurable
  have hscaledv_coord_meas : ∀ a : Fin m,
      AEStronglyMeasurable (fun x => (1 - lam) * v r x a) (μ r) := by
    intro a
    exact continuous_const.aestronglyMeasurable.mul (hvcoord_meas a)
  have hscaledv_norm_meas : AEStronglyMeasurable
      (fun x => euclidNormSq ((1 - lam) • v r x)) (μ r) := by
    have hsum := Finset.aestronglyMeasurable_sum (μ := μ r) (s := Finset.univ)
      (f := fun a : Fin m => fun x : DataSpace m =>
        ((1 - lam) * v r x a) ^ 2)
      (by
        intro a ha
        simpa [pow_two] using
          (hscaledv_coord_meas a).mul (hscaledv_coord_meas a))
    simp only [euclidNormSq, Pi.smul_apply, smul_eq_mul]
    have hfun : (fun x : DataSpace m => ∑ a : Fin m,
        ((1 - lam) * v r x a) ^ 2) =
        (∑ a : Fin m, fun x : DataSpace m =>
          ((1 - lam) * v r x a) ^ 2) :=
      (Finset.sum_fn Finset.univ
        (fun a : Fin m => fun x : DataSpace m =>
          ((1 - lam) * v r x a) ^ 2)).symm
    rw [hfun]
    exact hsum
  have hgradDot_meas : AEStronglyMeasurable
      (fun x => gradDotField (fR R) (v r) x) (μ r) := by
    have hsum := Finset.aestronglyMeasurable_sum (μ := μ r) (s := Finset.univ)
      (f := fun a : Fin m => fun x : DataSpace m =>
        pderiv (fR R) x a * v r x a)
      (by
        intro a ha
        exact (hpderiv_fR_meas a).mul (hvcoord_meas a))
    simp only [gradDotField]
    have hfun : (fun x : DataSpace m => ∑ a : Fin m,
        pderiv (fR R) x a * v r x a) =
        (∑ a : Fin m, fun x : DataSpace m =>
          pderiv (fR R) x a * v r x a) :=
      (Finset.sum_fn Finset.univ
        (fun a : Fin m => fun x : DataSpace m =>
          pderiv (fR R) x a * v r x a)).symm
    rw [hfun]
    exact hsum
  have hgrad_term_meas : AEStronglyMeasurable
      (fun x => (1 - lam) * gradDotField (fR R) (v r) x) (μ r) :=
    continuous_const.aestronglyMeasurable.mul hgradDot_meas
  have h_grad_bound_fin : (∫⁻ x, ENNReal.ofReal
      (gradSq (fR R) x + euclidNormSq ((1 - lam) • v r x)) ∂(μ r)) < ⊤ :=
    lintegral_add_fin _ _
      (fun x => hgrad_nonneg (fR R) x)
      (fun x => heuclid_nonneg ((1 - lam) • v r x))
      hgradSq_fR_meas hscaledv_norm_meas hgradSq_fR_fin he2
  have hgrad_abs_fin : (∫⁻ x, ENNReal.ofReal
      |(1 - lam) * gradDotField (fR R) (v r) x| ∂(μ r)) < ⊤ := by
    refine lt_of_le_of_lt ?_ h_grad_bound_fin
    refine lintegral_mono ?_
    intro x
    refine ENNReal.ofReal_le_ofReal ?_
    have hre : (1 - lam) * gradDotField (fR R) (v r) x =
        ∑ a : Fin m, pderiv (fR R) x a *
          (((1 - lam) • v r x) a) := by
      simp only [gradDotField, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro a ha
      ring
    rw [hre]
    calc
      |∑ a : Fin m, pderiv (fR R) x a * (((1 - lam) • v r x) a)|
          ≤ ∑ a : Fin m,
              |pderiv (fR R) x a * (((1 - lam) • v r x) a)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin m,
            ((pderiv (fR R) x a) ^ 2 +
              (((1 - lam) • v r x) a) ^ 2) := by
            refine Finset.sum_le_sum ?_
            intro a ha
            rw [abs_mul]
            nlinarith [sq_nonneg (|pderiv (fR R) x a| -
                |((1 - lam) • v r x) a|),
              abs_nonneg (pderiv (fR R) x a),
              abs_nonneg (((1 - lam) • v r x) a),
              sq_abs (pderiv (fR R) x a),
              sq_abs (((1 - lam) • v r x) a)]
      _ = gradSq (fR R) x + euclidNormSq ((1 - lam) • v r x) := by
            simp [gradSq, euclidNormSq, Finset.sum_add_distrib]
  have h_grad_int : Integrable
      (fun x => (1 - lam) * gradDotField (fR R) (v r) x) (μ r) :=
    integrable_of_abs_fin _ hgrad_term_meas hgrad_abs_fin
  exact h_grad_int.add h_scalar_int
  /- @proof-region region.target-node.session.248691251eba07ed end -/

end Statlib.Imported

