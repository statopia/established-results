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
theorem weighted_pairing_aebc_core_acf2487f : ∀ {m : ℕ} (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : ℝ → Measure (DataSpace m))
    (ξ : ℝ → DataSpace m → ℝ)
    (v : ℝ → DataSpace m → DataSpace m)
    (hmu_prob : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ r))
    (hmu_ac : ∀ r ∈ Set.Icc (0 : ℝ) 1, μ r ≪ (volume : Measure (DataSpace m)))
    (hmeas : Measurable (fun p : ℝ × DataSpace m => (ξ p.1 p.2, v p.1 p.2)))
    (f : DataSpace m → ℝ) (hf_lip : LocallyLipschitz f)
    (fR : ℝ → DataSpace m → ℝ)
    (hfR_lip : ∀ R : ℝ, 1 ≤ R → LocallyLipschitz (fR R))
    (hAE_v : AEStronglyMeasurable
      (fun r : ℝ => ∫⁻ x, ENNReal.ofReal (euclidNormSq ((1 - lam) • v r x)) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hInt_v : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      (∫⁻ x, ENNReal.ofReal (euclidNormSq ((1 - lam) • v r x)) ∂(μ r)) ∂volume < ⊤)
    (hAE_xi : AEStronglyMeasurable
      (fun r : ℝ => ∫⁻ x, ENNReal.ofReal ((lam * ξ r x) ^ 2) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hInt_xi : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      (∫⁻ x, ENNReal.ofReal ((lam * ξ r x) ^ 2) ∂(μ r)) ∂volume < ⊤)
    (hAE_f : AEStronglyMeasurable
      (fun r : ℝ => ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hInt_f : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      (∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂(μ r)) ∂volume < ⊤)
    (hAE_gradf : AEStronglyMeasurable
      (fun r : ℝ => ∫⁻ x, ENNReal.ofReal (gradSq f x) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hInt_gradf : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      (∫⁻ x, ENNReal.ofReal (gradSq f x) ∂(μ r)) ∂volume < ⊤)
    (hAE_fR_diff : ∀ R : ℝ, 1 ≤ R → AEStronglyMeasurable
      (fun r : ℝ => ∫⁻ x, ENNReal.ofReal ((fR R x - f x) ^ 2) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hInt_fR_diff : ∀ R : ℝ, 1 ≤ R → ∫⁻ r in Set.Icc (0 : ℝ) 1,
      (∫⁻ x, ENNReal.ofReal ((fR R x - f x) ^ 2) ∂(μ r)) ∂volume < ⊤)
    (hAE_grad_fR_diff : ∀ R : ℝ, 1 ≤ R → AEStronglyMeasurable
      (fun r : ℝ => ∫⁻ x, ENNReal.ofReal (euclidNormSq (gradVec (fR R) x - gradVec f x)) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hInt_grad_fR_diff : ∀ R : ℝ, 1 ≤ R → ∫⁻ r in Set.Icc (0 : ℝ) 1,
      (∫⁻ x, ENNReal.ofReal (euclidNormSq (gradVec (fR R) x - gradVec f x)) ∂(μ r)) ∂volume < ⊤)
    (hTend_fR_diff : Tendsto
      (fun R : ℝ => ∫⁻ r in Set.Icc (0 : ℝ) 1,
        (∫⁻ x, ENNReal.ofReal ((fR R x - f x) ^ 2) ∂(μ r)) ∂volume)
      atTop (𝓝 (0 : ENNReal)))
    (hTend_grad_fR_diff : Tendsto
      (fun R : ℝ => ∫⁻ r in Set.Icc (0 : ℝ) 1,
        (∫⁻ x, ENNReal.ofReal (euclidNormSq (gradVec (fR R) x - gradVec f x)) ∂(μ r)) ∂volume)
      atTop (𝓝 (0 : ENNReal)))
    (hR_int : ∀ R : ℝ, 1 ≤ R → ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      Integrable (fun x : DataSpace m =>
        (1 - lam) * gradDotField (fR R) (v r) x + lam * fR R x * ξ r x) (μ r))
    (hR_interval : ∀ R : ℝ, 1 ≤ R → IntervalIntegrable
      (fun r : ℝ => ∫ x,
        ((1 - lam) * gradDotField (fR R) (v r) x + lam * fR R x * ξ r x) ∂(μ r))
      volume (0 : ℝ) 1),
    (let h_R : ℝ → ℝ → ℝ := fun R r =>
        ∫ x, ((1 - lam) * gradDotField (fR R) (v r) x + lam * fR R x * ξ r x) ∂(μ r);
      let h_f : ℝ → ℝ := fun r =>
        ∫ x, ((1 - lam) * gradDotField f (v r) x + lam * f x * ξ r x) ∂(μ r);
      (∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        Integrable (fun x : DataSpace m =>
          (1 - lam) * gradDotField f (v r) x + lam * f x * ξ r x) (μ r)) ∧
      AEStronglyMeasurable h_f (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      IntegrableOn h_f (Set.Icc (0 : ℝ) 1) volume ∧
      IntervalIntegrable h_f volume (0 : ℝ) 1 ∧
      Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..1, |h_R R r - h_f r|)
        atTop (𝓝 (0 : ℝ)) ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
        Tendsto (fun R : ℝ => ∫ r in s..t, h_R R r)
          atTop (𝓝 (∫ r in s..t, h_f r))) := by
  /- @proof-region region.target-node.session.fbb0d183df91086e begin -/
  intro m lam hlam0 hlam1 μ ξ v hmu_prob hmu_ac hmeas f hf_lip fR hfR_lip
    hAE_v hInt_v hAE_xi hInt_xi hAE_f hInt_f hAE_gradf hInt_gradf
    hAE_fR_diff hInt_fR_diff hAE_grad_fR_diff hInt_grad_fR_diff
    hTend_fR_diff hTend_grad_fR_diff hR_int hR_interval
  let hR : ℝ → ℝ → ℝ := fun R r =>
    ∫ x, ((1 - lam) * gradDotField (fR R) (v r) x + lam * fR R x * ξ r x) ∂(μ r)
  let hf : ℝ → ℝ := fun r =>
    ∫ x, ((1 - lam) * gradDotField f (v r) x + lam * f x * ξ r x) ∂(μ r)
  change (∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      Integrable (fun x : DataSpace m =>
        (1 - lam) * gradDotField f (v r) x + lam * f x * ξ r x) (μ r)) ∧
    AEStronglyMeasurable hf (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    IntegrableOn hf (Set.Icc (0 : ℝ) 1) volume ∧
    IntervalIntegrable hf volume (0 : ℝ) 1 ∧
    Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..1, |hR R r - hf r|)
      atTop (𝓝 (0 : ℝ)) ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      Tendsto (fun R : ℝ => ∫ r in s..t, hR R r)
        atTop (𝓝 (∫ r in s..t, hf r))
  have hpderiv_meas : ∀ (g : DataSpace m → ℝ) (a : Fin m),
      Measurable (fun x : DataSpace m => pderiv g x a) := by
    intro g a
    simpa [pderiv] using measurable_fderiv_apply_const ℝ g (Pi.single a (1 : ℝ))
  have ae_lt_top_of_lintegral : ∀ (ν : Measure ℝ) (F : ℝ → ENNReal),
      AEStronglyMeasurable F ν → ∫⁻ r, F r ∂ν < ⊤ → ∀ᵐ r ∂ν, F r < ⊤ := by
    intro ν F hAE hInt
    rcases hAE with ⟨G, hGmeas, hFG⟩
    have hGint : ∫⁻ r, G r ∂ν < ⊤ := by
      rw [← lintegral_congr_ae hFG]
      exact hInt
    have hGlt : ∀ᵐ r ∂ν, G r < ⊤ :=
      ae_lt_top hGmeas.measurable (ne_of_lt hGint)
    filter_upwards [hGlt, hFG] with r hr h_eq
    simpa [h_eq] using hr
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hVfin : ∀ᵐ r ∂ν,
      (∫⁻ x, ENNReal.ofReal (euclidNormSq ((1 - lam) • v r x)) ∂(μ r)) < ⊤ :=
    ae_lt_top_of_lintegral ν _ hAE_v (by simpa [ν] using hInt_v)
  have hXfin : ∀ᵐ r ∂ν,
      (∫⁻ x, ENNReal.ofReal ((lam * ξ r x) ^ 2) ∂(μ r)) < ⊤ :=
    ae_lt_top_of_lintegral ν _ hAE_xi (by simpa [ν] using hInt_xi)
  have hFfin : ∀ᵐ r ∂ν,
      (∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂(μ r)) < ⊤ :=
    ae_lt_top_of_lintegral ν _ hAE_f (by simpa [ν] using hInt_f)
  have hGfin : ∀ᵐ r ∂ν,
      (∫⁻ x, ENNReal.ofReal (gradSq f x) ∂(μ r)) < ⊤ :=
    ae_lt_top_of_lintegral ν _ hAE_gradf (by simpa [ν] using hInt_gradf)
  let EV : ℝ → ENNReal := fun r =>
    ∫⁻ x, ENNReal.ofReal (euclidNormSq ((1 - lam) • v r x)) ∂(μ r)
  let EX : ℝ → ENNReal := fun r =>
    ∫⁻ x, ENNReal.ofReal ((lam * ξ r x) ^ 2) ∂(μ r)
  let EG : ℝ → ℝ → ENNReal := fun R r =>
    ∫⁻ x, ENNReal.ofReal (euclidNormSq (gradVec (fR R) x - gradVec f x)) ∂(μ r)
  let EF : ℝ → ℝ → ENNReal := fun R r =>
    ∫⁻ x, ENNReal.ofReal ((fR R x - f x) ^ 2) ∂(μ r)
  have hEVfin : ∀ᵐ r ∂ν, EV r < ⊤ := by simpa [EV] using hVfin
  have hEXfin : ∀ᵐ r ∂ν, EX r < ⊤ := by simpa [EX] using hXfin
  have hEGfin : ∀ R : ℝ, 1 ≤ R → ∀ᵐ r ∂ν, EG R r < ⊤ := by
    intro R hR
    exact ae_lt_top_of_lintegral ν (EG R) (hAE_grad_fR_diff R hR)
      (by simpa [ν, EG] using hInt_grad_fR_diff R hR)
  have hEFfin : ∀ R : ℝ, 1 ≤ R → ∀ᵐ r ∂ν, EF R r < ⊤ := by
    intro R hR
    exact ae_lt_top_of_lintegral ν (EF R) (hAE_fR_diff R hR)
      (by simpa [ν, EF] using hInt_fR_diff R hR)
  have integrable_mul_of_sq_fin : ∀ (ρ : Measure (DataSpace m))
      (g h : DataSpace m → ℝ),
      AEStronglyMeasurable g ρ → AEStronglyMeasurable h ρ →
      (∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂ρ) < ⊤ →
      (∫⁻ x, ENNReal.ofReal ((h x) ^ 2) ∂ρ) < ⊤ →
      Integrable (fun x => g x * h x) ρ := by
    intro ρ g h hg hh hg2 hh2
    have hgnorm : (fun x : DataSpace m => ‖g x‖ₑ ^ 2) =
        fun x => ENNReal.ofReal ((g x) ^ 2) := by
      funext x
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow, sq_abs]
      exact abs_nonneg _
    have hhnorm : (fun x : DataSpace m => ‖h x‖ₑ ^ 2) =
        fun x => ENNReal.ofReal ((h x) ^ 2) := by
      funext x
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow, sq_abs]
      exact abs_nonneg _
    have hg_sq_int : Integrable (fun x => (g x) ^ 2) ρ := by
      refine ⟨?_, ?_⟩
      · simpa [sq] using hg.mul hg
      · simpa [HasFiniteIntegral, hgnorm] using hg2
    have hh_sq_int : Integrable (fun x => (h x) ^ 2) ρ := by
      refine ⟨?_, ?_⟩
      · simpa [sq] using hh.mul hh
      · simpa [HasFiniteIntegral, hhnorm] using hh2
    have hmaj : Integrable (fun x => (g x) ^ 2 + (h x) ^ 2) ρ :=
      hg_sq_int.add hh_sq_int
    refine hmaj.mono (hg.mul hh) ?_
    filter_upwards with x
    have hnonneg : 0 ≤ (g x) ^ 2 + (h x) ^ 2 := by positivity
    simp only [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hsq : 2 * |g x * h x| ≤ (g x) ^ 2 + (h x) ^ 2 := by
      have ha := sq_nonneg (|g x| - |h x|)
      have hsqg : |g x| ^ 2 = (g x) ^ 2 := sq_abs (g x)
      have hsqh : |h x| ^ 2 = (h x) ^ 2 := sq_abs (h x)
      rw [abs_mul] at *
      nlinarith
    nlinarith [sq_nonneg (g x), sq_nonneg (h x)]
  have finset_cs : ∀ {n : ℕ} (g w : Fin n → ℝ),
      (∑ i : Fin n, g i * w i) ^ 2 ≤
        (∑ i : Fin n, (g i) ^ 2) * (∑ i : Fin n, (w i) ^ 2) := by
    intro n g w
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g w
  have option_cs : ∀ {n : ℕ} (g w : Fin n → ℝ) (c d : ℝ),
      ((∑ i : Fin n, g i * w i) + c * d) ^ 2 ≤
        ((∑ i : Fin n, (g i) ^ 2) + c ^ 2) *
          ((∑ i : Fin n, (w i) ^ 2) + d ^ 2) := by
    intro n g w c d
    let G : Option (Fin n) → ℝ := fun o => Option.rec c g o
    let W : Option (Fin n) → ℝ := fun o => Option.rec d w o
    have h := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Option (Fin n))) G W
    simpa [G, W, add_comm, add_left_comm, add_assoc] using h
  have ennreal_ofReal_sqrt_rpow_two : ∀ a : ℝ, 0 ≤ a →
      (ENNReal.ofReal (Real.sqrt a)) ^ (2 : ℝ) = ENNReal.ofReal a := by
    intro a ha
    rw [ENNReal.rpow_two, sq, ← ENNReal.ofReal_mul (Real.sqrt_nonneg a)]
    congr 1
    exact Real.mul_self_sqrt ha
  have ennreal_rpow_half_two : ∀ x : ENNReal,
      (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := by
    intro x
    rw [← ENNReal.rpow_mul]
    norm_num
  have hf_integrable_ae : ∀ᵐ r ∂ν, Integrable (fun x : DataSpace m =>
      (1 - lam) * gradDotField f (v r) x + lam * f x * ξ r x) (μ r) := by
    filter_upwards [hVfin, hXfin, hFfin, hGfin] with r hV hX hF hG
    have hslice : Measurable (fun x : DataSpace m => (ξ r x, v r x)) := by
      have hpair : Measurable (fun x : DataSpace m => (r, x)) := by measurability
      exact hmeas.comp hpair
    have hxi_meas : Measurable (fun x : DataSpace m => ξ r x) := hslice.fst
    have hv_meas : ∀ a : Fin m, Measurable (fun x : DataSpace m => v r x a) := by
      intro a
      exact (measurable_pi_apply a).comp hslice.snd
    have hf_meas : Measurable f := hf_lip.continuous.measurable
    have hcoord_grad : ∀ a : Fin m,
        ∫⁻ x, ENNReal.ofReal ((pderiv f x a) ^ 2) ∂(μ r) < ⊤ := by
      intro a
      refine lt_of_le_of_lt ?_ hG
      refine lintegral_mono ?_
      intro x
      refine ENNReal.ofReal_le_ofReal ?_
      unfold gradSq
      exact Finset.single_le_sum
        (f := fun b : Fin m => (pderiv f x b) ^ 2)
        (fun b _ => sq_nonneg (pderiv f x b)) (Finset.mem_univ a)
    have hcoord_v : ∀ a : Fin m,
        ∫⁻ x, ENNReal.ofReal (((1 - lam) * v r x a) ^ 2) ∂(μ r) < ⊤ := by
      intro a
      refine lt_of_le_of_lt ?_ hV
      refine lintegral_mono ?_
      intro x
      refine ENNReal.ofReal_le_ofReal ?_
      have h := Finset.single_le_sum
        (f := fun b : Fin m => (((1 - lam) • v r x) b) ^ 2)
        (fun b _ => sq_nonneg (((1 - lam) • v r x) b)) (Finset.mem_univ a)
      simpa [euclidNormSq, Pi.smul_apply, smul_eq_mul] using h
    have hgrad_term : ∀ a : Fin m, Integrable
        (fun x : DataSpace m => pderiv f x a * ((1 - lam) * v r x a)) (μ r) := by
      intro a
      exact integrable_mul_of_sq_fin (μ r) _ _
        (hpderiv_meas f a).aestronglyMeasurable
        ((hv_meas a).const_mul (1 - lam)).aestronglyMeasurable
        (hcoord_grad a) (hcoord_v a)
    have hsum_int : Integrable
        (fun x : DataSpace m => ∑ a : Fin m,
          pderiv f x a * ((1 - lam) * v r x a)) (μ r) := by
      have hsum_aux : ∀ S : Finset (Fin m), Integrable
          (fun x : DataSpace m => ∑ a ∈ S,
            pderiv f x a * ((1 - lam) * v r x a)) (μ r) := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
            simpa using (integrable_zero (μ := μ r) :
              Integrable (fun _ : DataSpace m => (0 : ℝ)) (μ r))
        | insert a S ha ih =>
            have hstep := (hgrad_term a).add ih
            simpa [Finset.sum_insert ha] using hstep
      simpa using hsum_aux Finset.univ
    have hxi_int : Integrable (fun x : DataSpace m => f x * (lam * ξ r x)) (μ r) := by
      exact integrable_mul_of_sq_fin (μ r) f (fun x => lam * ξ r x)
        hf_meas.aestronglyMeasurable
        (hxi_meas.const_mul lam).aestronglyMeasurable hF hX
    have heq : (fun x : DataSpace m =>
        (1 - lam) * gradDotField f (v r) x + lam * f x * ξ r x) =
        fun x => (∑ a : Fin m, pderiv f x a * ((1 - lam) * v r x a)) +
          f x * (lam * ξ r x) := by
      funext x
      simp only [gradDotField, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl ?_
        intro a _
        ring
      · ring
    rw [heq]
    exact hsum_int.add hxi_int
  have euclid_nonneg : ∀ z : DataSpace m, 0 ≤ euclidNormSq z := by
    intro z
    unfold euclidNormSq
    exact Finset.sum_nonneg (fun a _ => sq_nonneg (z a))
  have euclid_cont : Continuous (fun z : DataSpace m => euclidNormSq z) := by
    unfold euclidNormSq
    fun_prop
  have slice_l1_bound : ∀ (R : ℝ), 1 ≤ R → ∀ r : ℝ,
      Integrable (fun x : DataSpace m =>
        (1 - lam) * gradDotField (fR R) (v r) x + lam * fR R x * ξ r x) (μ r) →
      Integrable (fun x : DataSpace m =>
        (1 - lam) * gradDotField f (v r) x + lam * f x * ξ r x) (μ r) →
      EG R r < ⊤ → EF R r < ⊤ → EV r < ⊤ → EX r < ⊤ →
      ENNReal.ofReal |hR R r - hf r| ≤
        (EG R r + EF R r) ^ (1 / 2 : ℝ) * (EV r + EX r) ^ (1 / 2 : ℝ) := by
    intro R hRge r hFRint hFfint hEGtop hEFtop hEVtop hEXtop
    let FR : DataSpace m → ℝ := fun x =>
      (1 - lam) * gradDotField (fR R) (v r) x + lam * fR R x * ξ r x
    let Ff : DataSpace m → ℝ := fun x =>
      (1 - lam) * gradDotField f (v r) x + lam * f x * ξ r x
    let D : DataSpace m → ℝ := fun x => FR x - Ff x
    let U : DataSpace m → ℝ := fun x =>
      euclidNormSq (gradVec (fR R) x - gradVec f x) + (fR R x - f x) ^ 2
    let W : DataSpace m → ℝ := fun x =>
      euclidNormSq ((1 - lam) • v r x) + (lam * ξ r x) ^ 2
    have hD_point : ∀ x : DataSpace m,
        D x = (∑ a : Fin m,
          (pderiv (fR R) x a - pderiv f x a) * ((1 - lam) * v r x a)) +
          (fR R x - f x) * (lam * ξ r x) := by
      intro x
      have h1 : D x =
          ((∑ a : Fin m, (1 - lam) * (pderiv (fR R) x a * v r x a)) -
            (∑ a : Fin m, (1 - lam) * (pderiv f x a * v r x a))) +
            (lam * fR R x * ξ r x - lam * f x * ξ r x) := by
        simp only [D, FR, Ff, gradDotField, Finset.mul_sum]
        ring
      rw [h1, ← Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl ?_
        intro a _
        ring
      · ring
    have hD_sq_le : ∀ x : DataSpace m, (D x) ^ 2 ≤ U x * W x := by
      intro x
      rw [hD_point x]
      have hcs := option_cs
        (g := fun a : Fin m => pderiv (fR R) x a - pderiv f x a)
        (w := fun a : Fin m => (1 - lam) * v r x a)
        (c := fR R x - f x) (d := lam * ξ r x)
      simpa [U, W, euclidNormSq, gradVec, Pi.sub_apply] using hcs
    have hU_nonneg : ∀ x, 0 ≤ U x := by
      intro x
      exact add_nonneg (euclid_nonneg _) (sq_nonneg _)
    have hW_nonneg : ∀ x, 0 ≤ W x := by
      intro x
      exact add_nonneg (euclid_nonneg _) (sq_nonneg _)
    have hpt : ∀ x : DataSpace m,
        |D x| ≤ Real.sqrt (U x) * Real.sqrt (W x) := by
      intro x
      have hDabs : |D x| = Real.sqrt ((D x) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs]
      rw [hDabs]
      have hle := Real.sqrt_le_sqrt (hD_sq_le x)
      simpa [Real.sqrt_mul (hU_nonneg x)] using hle
    have hslice : Measurable (fun x : DataSpace m => (ξ r x, v r x)) := by
      have hpair : Measurable (fun x : DataSpace m => (r, x)) := by measurability
      exact hmeas.comp hpair
    have hxi_meas : Measurable (fun x : DataSpace m => ξ r x) := hslice.fst
    have hv_meas : Measurable (fun x : DataSpace m => v r x) := hslice.snd
    have hf_meas : Measurable f := hf_lip.continuous.measurable
    have hfR_meas : Measurable (fR R) := (hfR_lip R hRge).continuous.measurable
    have hgrad_diff_meas : Measurable
        (fun x : DataSpace m => gradVec (fR R) x - gradVec f x) := by
      rw [measurable_pi_iff]
      intro a
      exact (hpderiv_meas (fR R) a).sub (hpderiv_meas f a)
    have hvscaled_meas : Measurable
        (fun x : DataSpace m => (1 - lam) • v r x) := by
      rw [measurable_pi_iff]
      intro a
      simpa [Pi.smul_apply, smul_eq_mul] using
        ((measurable_pi_apply a).comp hv_meas).const_mul (1 - lam)
    have hEU_meas : Measurable
        (fun x : DataSpace m => euclidNormSq (gradVec (fR R) x - gradVec f x)) :=
      euclid_cont.measurable.comp hgrad_diff_meas
    have hEV_meas : Measurable
        (fun x : DataSpace m => euclidNormSq ((1 - lam) • v r x)) :=
      euclid_cont.measurable.comp hvscaled_meas
    have hfdiff_meas : Measurable (fun x : DataSpace m => fR R x - f x) :=
      hfR_meas.sub hf_meas
    have hxiscaled_meas : Measurable (fun x : DataSpace m => lam * ξ r x) :=
      hxi_meas.const_mul lam
    have hsq_cont : Continuous (fun t : ℝ => t ^ 2) := by fun_prop
    have hU_meas : Measurable U := by
      dsimp [U]
      exact hEU_meas.add (hsq_cont.measurable.comp hfdiff_meas)
    have hW_meas : Measurable W := by
      dsimp [W]
      exact hEV_meas.add (hsq_cont.measurable.comp hxiscaled_meas)
    have hDint : Integrable D (μ r) := hFRint.sub hFfint
    have hDabs_int : Integrable (fun x : DataSpace m => |D x|) (μ r) := by
      simpa [Real.norm_eq_abs] using hDint.norm
    have hRval : hR R r = ∫ x, FR x ∂(μ r) := rfl
    have hfval : hf r = ∫ x, Ff x ∂(μ r) := rfl
    have hdiff_int_formula : hR R r - hf r = ∫ x, D x ∂(μ r) := by
      rw [hRval, hfval]
      exact (integral_sub hFRint hFfint).symm
    have h_int_abs : |hR R r - hf r| ≤ ∫ x, |D x| ∂(μ r) := by
      rw [hdiff_int_formula]
      exact abs_integral_le_integral_abs
    have h1 : ENNReal.ofReal |hR R r - hf r| ≤
        ∫⁻ x, ENNReal.ofReal |D x| ∂(μ r) := by
      refine (ENNReal.ofReal_le_ofReal h_int_abs).trans ?_
      exact (ofReal_integral_eq_lintegral_ofReal hDabs_int
        (Filter.Eventually.of_forall (fun _ => abs_nonneg _))).le
    let fsqrt : DataSpace m → ENNReal := fun x =>
      ENNReal.ofReal (Real.sqrt (U x))
    let gsqrt : DataSpace m → ENNReal := fun x =>
      ENNReal.ofReal (Real.sqrt (W x))
    have hfsqrt_meas : Measurable fsqrt := by
      dsimp [fsqrt]
      exact ENNReal.measurable_ofReal.comp
        (Real.continuous_sqrt.measurable.comp hU_meas)
    have hgsqrt_meas : Measurable gsqrt := by
      dsimp [gsqrt]
      exact ENNReal.measurable_ofReal.comp
        (Real.continuous_sqrt.measurable.comp hW_meas)
    have h2 : (∫⁻ x, ENNReal.ofReal |D x| ∂(μ r)) ≤
        ∫⁻ x, fsqrt x * gsqrt x ∂(μ r) := by
      refine lintegral_mono ?_
      intro x
      have hnonneg := mul_nonneg (Real.sqrt_nonneg (U x)) (Real.sqrt_nonneg (W x))
      calc ENNReal.ofReal |D x|
          ≤ ENNReal.ofReal (Real.sqrt (U x) * Real.sqrt (W x)) :=
            ENNReal.ofReal_le_ofReal (hpt x)
        _ = fsqrt x * gsqrt x := by
            simp only [fsqrt, gsqrt]
            exact ENNReal.ofReal_mul (Real.sqrt_nonneg (U x))
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ r)
      (p := (2 : ℝ)) (q := (2 : ℝ)) Real.HolderConjugate.two_two
      hfsqrt_meas.aemeasurable hgsqrt_meas.aemeasurable
    have hfsq : (fun x : DataSpace m => fsqrt x ^ (2 : ℝ)) =
        fun x => ENNReal.ofReal (U x) := by
      funext x
      exact ennreal_ofReal_sqrt_rpow_two (U x) (hU_nonneg x)
    have hgsq : (fun x : DataSpace m => gsqrt x ^ (2 : ℝ)) =
        fun x => ENNReal.ofReal (W x) := by
      funext x
      exact ennreal_ofReal_sqrt_rpow_two (W x) (hW_nonneg x)
    rw [hfsq, hgsq] at hholder
    have hEUEnn_meas : Measurable
        (fun x : DataSpace m => ENNReal.ofReal
          (euclidNormSq (gradVec (fR R) x - gradVec f x))) :=
      ENNReal.measurable_ofReal.comp hEU_meas
    have hEVEnn_meas : Measurable
        (fun x : DataSpace m => ENNReal.ofReal
          (euclidNormSq ((1 - lam) • v r x))) :=
      ENNReal.measurable_ofReal.comp hEV_meas
    have hU_int_eq : (∫⁻ x, ENNReal.ofReal (U x) ∂(μ r)) = EG R r + EF R r := by
      have hsplit : (fun x : DataSpace m => ENNReal.ofReal (U x)) =
          fun x => ENNReal.ofReal
              (euclidNormSq (gradVec (fR R) x - gradVec f x)) +
            ENNReal.ofReal ((fR R x - f x) ^ 2) := by
        funext x
        exact ENNReal.ofReal_add (euclid_nonneg _) (sq_nonneg _)
      rw [hsplit, lintegral_add_left hEUEnn_meas]
    have hW_int_eq : (∫⁻ x, ENNReal.ofReal (W x) ∂(μ r)) = EV r + EX r := by
      have hsplit : (fun x : DataSpace m => ENNReal.ofReal (W x)) =
          fun x => ENNReal.ofReal (euclidNormSq ((1 - lam) • v r x)) +
            ENNReal.ofReal ((lam * ξ r x) ^ 2) := by
        funext x
        exact ENNReal.ofReal_add (euclid_nonneg _) (sq_nonneg _)
      rw [hsplit, lintegral_add_left hEVEnn_meas]
    rw [hU_int_eq, hW_int_eq] at hholder
    exact h1.trans (h2.trans hholder)
  have outer_l1_bound : ∀ (R : ℝ), 1 ≤ R →
      (∫⁻ r, ENNReal.ofReal |hR R r - hf r| ∂ν) ≤
        (∫⁻ r, (EG R r + EF R r) ∂ν) ^ (1 / 2 : ℝ) *
          (∫⁻ r, (EV r + EX r) ∂ν) ^ (1 / 2 : ℝ) := by
    intro R hRge
    have hEG_aem : AEMeasurable (EG R) ν := by
      simpa [EG] using (hAE_grad_fR_diff R hRge).aemeasurable
    have hEF_aem : AEMeasurable (EF R) ν := by
      simpa [EF] using (hAE_fR_diff R hRge).aemeasurable
    have hEV_aem : AEMeasurable EV ν := by
      simpa [EV] using hAE_v.aemeasurable
    have hEX_aem : AEMeasurable EX ν := by
      simpa [EX] using hAE_xi.aemeasurable
    have hdiff_aem : AEMeasurable (fun r => EG R r + EF R r) ν :=
      hEG_aem.add hEF_aem
    have hbase_aem : AEMeasurable (fun r => EV r + EX r) ν :=
      hEV_aem.add hEX_aem
    have hdiff_half_aem : AEMeasurable
        (fun r => (EG R r + EF R r) ^ (1 / 2 : ℝ)) ν := by
      measurability
    have hbase_half_aem : AEMeasurable
        (fun r => (EV r + EX r) ^ (1 / 2 : ℝ)) ν := by
      measurability
    have hpt_ae : (fun r => ENNReal.ofReal |hR R r - hf r|) ≤ᵐ[ν]
        fun r => (EG R r + EF R r) ^ (1 / 2 : ℝ) *
          (EV r + EX r) ^ (1 / 2 : ℝ) := by
      filter_upwards [hf_integrable_ae, hR_int R hRge, hEVfin, hEXfin,
        hEGfin R hRge, hEFfin R hRge] with r hfint hRint hEV hEX hEG hEF
      exact slice_l1_bound R hRge r hRint hfint hEG hEF hEV hEX
    have hstep := lintegral_mono_ae hpt_ae
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν
      (p := (2 : ℝ)) (q := (2 : ℝ)) Real.HolderConjugate.two_two
      hdiff_half_aem hbase_half_aem
    have hsq1 : (fun r => ((EG R r + EF R r) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) =
        fun r => EG R r + EF R r := by
      funext r
      exact ennreal_rpow_half_two _
    have hsq2 : (fun r => ((EV r + EX r) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) =
        fun r => EV r + EX r := by
      funext r
      exact ennreal_rpow_half_two _
    rw [hsq1, hsq2] at hholder
    exact hstep.trans hholder
  let TG : ℝ → ENNReal := fun R => ∫⁻ r, EG R r ∂ν
  let TF : ℝ → ENNReal := fun R => ∫⁻ r, EF R r ∂ν
  let TV : ENNReal := ∫⁻ r, EV r ∂ν
  let TX : ENNReal := ∫⁻ r, EX r ∂ν
  have hTG_tend : Tendsto TG atTop (𝓝 (0 : ENNReal)) := by
    simpa [TG, ν] using hTend_grad_fR_diff
  have hTF_tend : Tendsto TF atTop (𝓝 (0 : ENNReal)) := by
    simpa [TF, ν] using hTend_fR_diff
  have hTG_TF_tend : Tendsto (fun R => TG R + TF R) atTop (𝓝 (0 : ENNReal)) := by
    simpa using hTG_tend.add hTF_tend
  have hchoose : ∀ n : ℕ, ∃ N : ℕ, ∀ R : ℝ, (N : ℝ) ≤ R →
      TG R + TF R < ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    intro n
    have hposR : 0 < (1 / 2 : ℝ) ^ n := by positivity
    have hpos : (0 : ENNReal) < ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
      ENNReal.ofReal_pos.mpr hposR
    have hev : ∀ᶠ R in atTop, TG R + TF R < ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
      hTG_TF_tend.eventually (Iio_mem_nhds hpos)
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨a, ha⟩
    obtain ⟨N, hN⟩ := exists_nat_gt a
    refine ⟨N, ?_⟩
    intro R hR
    exact ha R (le_trans (le_of_lt hN) hR)
  let Nseq : ℕ → ℕ := fun n => Classical.choose (hchoose n)
  have hNspec : ∀ n : ℕ, ∀ R : ℝ, (Nseq n : ℝ) ≤ R →
      TG R + TF R < ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
    fun n => Classical.choose_spec (hchoose n)
  let Rseq : ℕ → ℝ := fun n =>
    max (1 : ℝ) (max (n : ℝ) (Nseq n : ℝ))
  have hRseq_ge1 : ∀ n : ℕ, 1 ≤ Rseq n := fun n => le_max_left _ _
  have hRseq_ge_n : ∀ n : ℕ, (n : ℝ) ≤ Rseq n := by
    intro n
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hRseq_ge_N : ∀ n : ℕ, (Nseq n : ℝ) ≤ Rseq n := by
    intro n
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hRseq_tend : Tendsto Rseq atTop atTop := by
    exact tendsto_atTop_mono (fun n : ℕ => hRseq_ge_n n)
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  let Eseq : ℕ → ℝ → ENNReal := fun n r => EG (Rseq n) r + EF (Rseq n) r
  have hEseq_aem : ∀ n : ℕ, AEMeasurable (Eseq n) ν := by
    intro n
    have h1 : AEMeasurable (EG (Rseq n)) ν := by
      simpa [EG] using (hAE_grad_fR_diff (Rseq n) (hRseq_ge1 n)).aemeasurable
    have h2 : AEMeasurable (EF (Rseq n)) ν := by
      simpa [EF] using (hAE_fR_diff (Rseq n) (hRseq_ge1 n)).aemeasurable
    exact h1.add h2
  have hEint_eq : ∀ n : ℕ,
      (∫⁻ r, Eseq n r ∂ν) = TG (Rseq n) + TF (Rseq n) := by
    intro n
    have h1 : AEMeasurable (EG (Rseq n)) ν := by
      simpa [EG] using (hAE_grad_fR_diff (Rseq n) (hRseq_ge1 n)).aemeasurable
    dsimp [Eseq, TG, TF]
    rw [lintegral_add_left' h1]
  have hsum_fin : (∑' n : ℕ, ∫⁻ r, Eseq n r ∂ν) < ⊤ := by
    have hle : ∀ n : ℕ, (∫⁻ r, Eseq n r ∂ν) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
      intro n
      rw [hEint_eq n]
      exact (hNspec n (Rseq n) (hRseq_ge_N n)).le
    calc (∑' n : ℕ, ∫⁻ r, Eseq n r ∂ν)
        ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
          ENNReal.tsum_le_tsum hle
      _ < ⊤ := Summable.tsum_ofReal_lt_top summable_geometric_two
  have hsum_lin_fin : (∫⁻ r, ∑' n : ℕ, Eseq n r ∂ν) < ⊤ := by
    rw [lintegral_tsum hEseq_aem]
    exact hsum_fin
  have htsum_aem : AEMeasurable (fun r : ℝ => ∑' n : ℕ, Eseq n r) ν :=
    AEMeasurable.ennreal_tsum hEseq_aem
  have hsum_ae_lt : ∀ᵐ r ∂ν, (∑' n : ℕ, Eseq n r) < ⊤ :=
    ae_lt_top' htsum_aem (ne_of_lt hsum_lin_fin)
  have hR_seq_int_ae : ∀ᵐ r ∂ν, ∀ n : ℕ,
      Integrable (fun x : DataSpace m =>
        (1 - lam) * gradDotField (fR (Rseq n)) (v r) x +
          lam * fR (Rseq n) x * ξ r x) (μ r) :=
    MeasureTheory.ae_all_iff.mpr
      (fun n => hR_int (Rseq n) (hRseq_ge1 n))
  have hconv_seq : ∀ᵐ r ∂ν,
      Tendsto (fun n : ℕ => hR (Rseq n) r) atTop (𝓝 (hf r)) := by
    filter_upwards [hsum_ae_lt, hEVfin, hEXfin, hf_integrable_ae,
      hR_seq_int_ae] with r hsumr hEVr hEXr hfint hRints
    have hE_tend : Tendsto (fun n : ℕ => Eseq n r) atTop (𝓝 (0 : ENNReal)) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top (ne_of_lt hsumr)
    have hE_lt : ∀ n : ℕ, Eseq n r < ⊤ := by
      intro n
      exact lt_of_le_of_lt (ENNReal.le_tsum n) hsumr
    have hE_toReal : Tendsto (fun n : ℕ => (Eseq n r).toReal) atTop (𝓝 (0 : ℝ)) := by
      have h := (ENNReal.tendsto_toReal (by norm_num : (0 : ENNReal) ≠ ⊤)).comp hE_tend
      simpa using h
    have hsqrt_toReal : Tendsto
        (fun n : ℕ => ((Eseq n r) ^ (1 / 2 : ℝ)).toReal) atTop (𝓝 (0 : ℝ)) := by
      have h := (Real.continuous_rpow_const (q := (1 / 2 : ℝ)) (by norm_num)).tendsto 0 |>.comp hE_toReal
      have h' : Tendsto (fun n : ℕ => (Eseq n r).toReal ^ (1 / 2 : ℝ))
          atTop (𝓝 (0 : ℝ)) := by
        simpa [Function.comp_apply] using h
      have heq : (fun n : ℕ => (Eseq n r).toReal ^ (1 / 2 : ℝ)) =
          fun n : ℕ => ((Eseq n r) ^ (1 / 2 : ℝ)).toReal := by
        funext n
        exact ENNReal.toReal_rpow _ _
      rw [heq] at h'
      exact h'
    have hbase_lt : EV r + EX r < ⊤ := ENNReal.add_lt_top.mpr ⟨hEVr, hEXr⟩
    have hbase_half_lt : (EV r + EX r) ^ (1 / 2 : ℝ) < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt hbase_lt)
    have hupper : Tendsto
        (fun n : ℕ => ((Eseq n r) ^ (1 / 2 : ℝ)).toReal *
          ((EV r + EX r) ^ (1 / 2 : ℝ)).toReal) atTop (𝓝 (0 : ℝ)) := by
      simpa using hsqrt_toReal.mul_const (((EV r + EX r) ^ (1 / 2 : ℝ)).toReal)
    have hbound_real : ∀ n : ℕ,
        |hR (Rseq n) r - hf r| ≤
          ((Eseq n r) ^ (1 / 2 : ℝ)).toReal *
            ((EV r + EX r) ^ (1 / 2 : ℝ)).toReal := by
      intro n
      have hpair := ENNReal.add_lt_top.mp (hE_lt n)
      have hle := slice_l1_bound (Rseq n) (hRseq_ge1 n) r
        (hRints n) hfint hpair.1 hpair.2 hEVr hEXr
      have hEhalf_lt : (Eseq n r) ^ (1 / 2 : ℝ) < ⊤ :=
        ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt (hE_lt n))
      have hprod_ne : ((Eseq n r) ^ (1 / 2 : ℝ) *
          (EV r + EX r) ^ (1 / 2 : ℝ)) ≠ ⊤ :=
        ne_of_lt (ENNReal.mul_lt_top hEhalf_lt hbase_half_lt)
      have hto := ENNReal.toReal_mono hprod_ne hle
      simpa [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul] using hto
    have habs_tend : Tendsto (fun n : ℕ => |hR (Rseq n) r - hf r|)
        atTop (𝓝 (0 : ℝ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun n => abs_nonneg _) hbound_real
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using habs_tend
  have hR_interval_int : ∀ (R : ℝ), 1 ≤ R →
      IntegrableOn (hR R) (Set.Icc (0 : ℝ) 1) volume := by
    intro R hRge
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le
      (show (0 : ℝ) ≤ 1 by norm_num)).mp (hR_interval R hRge)
  have hR_seq_meas : ∀ n : ℕ, AEStronglyMeasurable (hR (Rseq n)) ν := by
    intro n
    simpa [ν, IntegrableOn] using
      (hR_interval_int (Rseq n) (hRseq_ge1 n)).aestronglyMeasurable
  have hf_ae_meas : AEStronglyMeasurable hf ν :=
    aestronglyMeasurable_of_tendsto_ae atTop hR_seq_meas hconv_seq
  let BL : ENNReal := ∫⁻ r, EV r + EX r ∂ν
  have hTV_fin : TV < ⊤ := by simpa [TV, EV, ν] using hInt_v
  have hTX_fin : TX < ⊤ := by simpa [TX, EX, ν] using hInt_xi
  have hTG_fin : ∀ (R : ℝ), 1 ≤ R → TG R < ⊤ := by
    intro R hRge
    simpa [TG, ν] using hInt_grad_fR_diff R hRge
  have hTF_fin : ∀ (R : ℝ), 1 ≤ R → TF R < ⊤ := by
    intro R hRge
    simpa [TF, ν] using hInt_fR_diff R hRge
  have hDsum_eq : ∀ (R : ℝ), 1 ≤ R →
      (∫⁻ r, EG R r + EF R r ∂ν) = TG R + TF R := by
    intro R hRge
    have hEG_aem : AEMeasurable (EG R) ν := by
      simpa [EG] using (hAE_grad_fR_diff R hRge).aemeasurable
    dsimp [TG, TF]
    rw [lintegral_add_left' hEG_aem]
  have hBL_eq : BL = TV + TX := by
    have hEV_aem : AEMeasurable EV ν := by
      simpa [EV] using hAE_v.aemeasurable
    dsimp [BL, TV, TX]
    rw [lintegral_add_left' hEV_aem]
  have hBL_fin : BL < ⊤ := by
    rw [hBL_eq]
    exact ENNReal.add_lt_top.mpr ⟨hTV_fin, hTX_fin⟩
  have hL1_bound_fin : (∫⁻ r, ENNReal.ofReal |hR 1 r - hf r| ∂ν) < ⊤ := by
    have hle := outer_l1_bound (1 : ℝ) le_rfl
    have hTfin : TG (1 : ℝ) + TF (1 : ℝ) < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨hTG_fin 1 le_rfl, hTF_fin 1 le_rfl⟩
    have hThalf_lt : (TG (1 : ℝ) + TF (1 : ℝ)) ^ (1 / 2 : ℝ) < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt hTfin)
    have hBLhalf_lt : BL ^ (1 / 2 : ℝ) < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt hBL_fin)
    have hprod_lt : (TG (1 : ℝ) + TF (1 : ℝ)) ^ (1 / 2 : ℝ) *
        BL ^ (1 / 2 : ℝ) < ⊤ :=
      ENNReal.mul_lt_top hThalf_lt hBLhalf_lt
    have hle' : (∫⁻ r, ENNReal.ofReal |hR 1 r - hf r| ∂ν) ≤
        (TG (1 : ℝ) + TF (1 : ℝ)) ^ (1 / 2 : ℝ) * BL ^ (1 / 2 : ℝ) := by
      simpa [hDsum_eq 1 le_rfl, BL] using hle
    exact lt_of_le_of_lt hle' hprod_lt
  have hR1_int_ν : Integrable (hR 1) ν := by
    simpa [ν, IntegrableOn] using hR_interval_int 1 le_rfl
  have hR1_meas_ν : AEStronglyMeasurable (hR 1) ν := hR1_int_ν.aestronglyMeasurable
  have hR1_hf_int : Integrable (fun r : ℝ => hR 1 r - hf r) ν := by
    refine ⟨hR1_meas_ν.sub hf_ae_meas, ?_⟩
    have hnorm : (fun r : ℝ => ‖hR 1 r - hf r‖ₑ) =
        fun r : ℝ => ENNReal.ofReal |hR 1 r - hf r| := by
      funext r
      rw [Real.enorm_eq_ofReal_abs]
    simpa [HasFiniteIntegral, hnorm] using hL1_bound_fin
  have hf_int_ν : Integrable hf ν := by
    have h := hR1_int_ν.sub hR1_hf_int
    change Integrable (fun r : ℝ => hR 1 r - (hR 1 r - hf r)) ν at h
    have hfun : (fun r : ℝ => hR 1 r - (hR 1 r - hf r)) = hf := by
      funext r
      simp
    simpa [hfun] using h
  have hf_intOn : IntegrableOn hf (Set.Icc (0 : ℝ) 1) volume := by
    simpa [IntegrableOn, ν] using hf_int_ν
  have hf_interval : IntervalIntegrable hf volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le
      (show (0 : ℝ) ≤ 1 by norm_num)).mpr hf_intOn
  have interval_eq_nu : ∀ f : ℝ → ℝ,
      (∫ r in (0 : ℝ)..1, f r) = ∫ r, f r ∂ν := by
    intro f
    rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
      rw [MeasureTheory.ae_iff]
      simpa using (show (volume : Measure ℝ) ({0} : Set ℝ) = 0 by simp)
    have hset : Set.Ioc (0 : ℝ) 1 =ᶠ[ae (volume : Measure ℝ)] Set.Icc (0 : ℝ) 1 := by
      filter_upwards [hae] with x hx
      apply propext
      constructor
      · intro h
        exact ⟨le_of_lt h.1, h.2⟩
      · intro h
        exact ⟨lt_of_le_of_ne h.1 (Ne.symm hx), h.2⟩
    rw [MeasureTheory.setIntegral_congr_set hset]
  have hL_real_bound : ∀ (R : ℝ), 1 ≤ R →
      (∫⁻ r, ENNReal.ofReal |hR R r - hf r| ∂ν).toReal ≤
        ((TG R + TF R).toReal) ^ (1 / 2 : ℝ) * (BL.toReal) ^ (1 / 2 : ℝ) := by
    intro R hRge
    have hle := outer_l1_bound R hRge
    have hle' : (∫⁻ r, ENNReal.ofReal |hR R r - hf r| ∂ν) ≤
        (TG R + TF R) ^ (1 / 2 : ℝ) * BL ^ (1 / 2 : ℝ) := by
      simpa [hDsum_eq R hRge, BL] using hle
    have hTfin : TG R + TF R < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨hTG_fin R hRge, hTF_fin R hRge⟩
    have hThalf_lt : (TG R + TF R) ^ (1 / 2 : ℝ) < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt hTfin)
    have hBLhalf_lt : BL ^ (1 / 2 : ℝ) < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt hBL_fin)
    have hprod_lt : (TG R + TF R) ^ (1 / 2 : ℝ) * BL ^ (1 / 2 : ℝ) < ⊤ :=
      ENNReal.mul_lt_top hThalf_lt hBLhalf_lt
    have hto := ENNReal.toReal_mono (ne_of_lt hprod_lt) hle'
    simpa [ENNReal.toReal_mul, ENNReal.toReal_rpow] using hto
  have hD_toReal_tend : Tendsto (fun R : ℝ => (TG R + TF R).toReal) atTop (𝓝 (0 : ℝ)) := by
    have h := (ENNReal.tendsto_toReal (by norm_num : (0 : ENNReal) ≠ ⊤)).comp hTG_TF_tend
    simpa using h
  have hD_sqrt_tend : Tendsto
      (fun R : ℝ => ((TG R + TF R).toReal) ^ (1 / 2 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    have h := (Real.continuous_rpow_const (q := (1 / 2 : ℝ)) (by norm_num)).tendsto 0 |>.comp
      hD_toReal_tend
    simpa [Function.comp_apply] using h
  have hupper_tend : Tendsto
      (fun R : ℝ => ((TG R + TF R).toReal) ^ (1 / 2 : ℝ) * (BL.toReal) ^ (1 / 2 : ℝ))
      atTop (𝓝 (0 : ℝ)) := by
    simpa using hD_sqrt_tend.mul_const ((BL.toReal) ^ (1 / 2 : ℝ))
  let LtoReal : ℝ → ℝ := fun R =>
    (∫⁻ r, ENNReal.ofReal |hR R r - hf r| ∂ν).toReal
  let upper2 : ℝ → ℝ := fun R =>
    if 1 ≤ R then ((TG R + TF R).toReal) ^ (1 / 2 : ℝ) * (BL.toReal) ^ (1 / 2 : ℝ)
    else LtoReal R
  have hupper2_tend : Tendsto upper2 atTop (𝓝 (0 : ℝ)) := by
    have heq : upper2 =ᶠ[atTop]
        (fun R : ℝ => ((TG R + TF R).toReal) ^ (1 / 2 : ℝ) * (BL.toReal) ^ (1 / 2 : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hRge
      simp [upper2, hRge]
    exact hupper_tend.congr' heq.symm
  have hLtoReal_tend : Tendsto LtoReal atTop (𝓝 (0 : ℝ)) := by
    refine squeeze_zero (fun R => ENNReal.toReal_nonneg) ?_ hupper2_tend
    intro R
    by_cases hRge : 1 ≤ R
    · have hle := hL_real_bound R hRge
      simpa [upper2, hRge, LtoReal] using hle
    · simp [upper2, hRge, LtoReal]
  have int_to_real : ∀ (R : ℝ), 1 ≤ R →
      (∫ r in (0 : ℝ)..1, |hR R r - hf r|) =
        (∫⁻ r, ENNReal.ofReal |hR R r - hf r| ∂ν).toReal := by
    intro R hRge
    rw [interval_eq_nu]
    have hRR_int : Integrable (hR R) ν := by
      simpa [ν, IntegrableOn] using hR_interval_int R hRge
    have hdiff_abs_int : Integrable (fun r : ℝ => |hR R r - hf r|) ν := by
      simpa [Real.norm_eq_abs] using (hRR_int.sub hf_int_ν).norm
    have hOfEq := ofReal_integral_eq_lintegral_ofReal hdiff_abs_int
      (Filter.Eventually.of_forall (fun r => abs_nonneg _))
    have hI_nonneg : 0 ≤ ∫ r, |hR R r - hf r| ∂ν :=
      integral_nonneg (fun r => abs_nonneg _)
    have hto := congrArg ENNReal.toReal hOfEq
    simpa [ENNReal.toReal_ofReal hI_nonneg] using hto
  have hFullAbsTend : Tendsto
      (fun R : ℝ => ∫ r in (0 : ℝ)..1, |hR R r - hf r|) atTop (𝓝 (0 : ℝ)) := by
    have heq_ev : LtoReal =ᶠ[atTop]
        (fun R : ℝ => ∫ r in (0 : ℝ)..1, |hR R r - hf r|) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hRge
      exact (int_to_real R hRge).symm
    exact hLtoReal_tend.congr' heq_ev
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hf_integrable_ae
  · exact hf_ae_meas
  · exact hf_intOn
  · exact hf_interval
  · exact hFullAbsTend
  · intro s t hs0 hst ht1
    have hR_st : ∀ (R : ℝ), 1 ≤ R →
        IntervalIntegrable (hR R) volume s t := by
      intro R hRge
      have hmono : Set.Icc s t ⊆ Set.Icc (0 : ℝ) 1 := by
        intro x hx
        exact ⟨le_trans hs0 hx.1, le_trans hx.2 ht1⟩
      have hOn : IntegrableOn (hR R) (Set.Icc s t) volume :=
        (hR_interval_int R hRge).mono_set hmono
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hOn
    have hf_st : IntervalIntegrable hf volume s t := by
      have hmono : Set.Icc s t ⊆ Set.Icc (0 : ℝ) 1 := by
        intro x hx
        exact ⟨le_trans hs0 hx.1, le_trans hx.2 ht1⟩
      have hOn : IntegrableOn hf (Set.Icc s t) volume := hf_intOn.mono_set hmono
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hOn
    have hdiff_bound : ∀ (R : ℝ), 1 ≤ R →
        |(∫ r in s..t, hR R r) - ∫ r in s..t, hf r| ≤
          ∫ r in (0 : ℝ)..1, |hR R r - hf r| := by
      intro R hRge
      have hR_st_R := hR_st R hRge
      have hdiff_int_st : IntervalIntegrable (fun r : ℝ => hR R r - hf r) volume s t :=
        hR_st_R.sub hf_st
      have hdiff_abs_st : IntervalIntegrable (fun r : ℝ => |hR R r - hf r|) volume s t :=
        hdiff_int_st.abs
      have hR_intν : Integrable (hR R) ν := by
        simpa [ν, IntegrableOn] using hR_interval_int R hRge
      have habs_intOn01 : IntegrableOn (fun r : ℝ => |hR R r - hf r|)
          (Set.Icc (0 : ℝ) 1) volume := by
        simpa [IntegrableOn, ν, Real.norm_eq_abs] using (hR_intν.sub hf_int_ν).norm
      have habs_interval01 : IntervalIntegrable (fun r : ℝ => |hR R r - hf r|)
          volume (0 : ℝ) 1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le
          (show (0 : ℝ) ≤ 1 by norm_num)).mpr habs_intOn01
      have hsub1 : |(∫ r in s..t, hR R r) - ∫ r in s..t, hf r| ≤
          ∫ r in s..t, |hR R r - hf r| := by
        rw [← intervalIntegral.integral_sub hR_st_R hf_st]
        exact intervalIntegral.abs_integral_le_integral_abs hst
      have hsub2 : (∫ r in s..t, |hR R r - hf r|) ≤
          ∫ r in (0 : ℝ)..1, |hR R r - hf r| :=
        intervalIntegral.integral_mono_interval hs0 hst ht1
          (Filter.Eventually.of_forall (fun r => abs_nonneg _)) habs_interval01
      exact hsub1.trans hsub2
    let F : ℝ → ℝ := fun R =>
      |(∫ r in s..t, hR R r) - ∫ r in s..t, hf r|
    let upper3 : ℝ → ℝ := fun R =>
      if 1 ≤ R then ∫ r in (0 : ℝ)..1, |hR R r - hf r| else F R
    have hupper3_tend : Tendsto upper3 atTop (𝓝 (0 : ℝ)) := by
      have heq3 : upper3 =ᶠ[atTop]
          (fun R : ℝ => ∫ r in (0 : ℝ)..1, |hR R r - hf r|) := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hRge
        simp [upper3, hRge]
      exact hFullAbsTend.congr' heq3.symm
    have hF_tend : Tendsto F atTop (𝓝 (0 : ℝ)) := by
      refine squeeze_zero (fun R => abs_nonneg _) ?_ hupper3_tend
      intro R
      by_cases hRge : 1 ≤ R
      · have hb := hdiff_bound R hRge
        simpa [upper3, hRge, F] using hb
      · simp [upper3, hRge, F]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [F, Real.norm_eq_abs] using hF_tend
  /- @proof-region region.target-node.session.fbb0d183df91086e end -/

end Statlib.Imported

