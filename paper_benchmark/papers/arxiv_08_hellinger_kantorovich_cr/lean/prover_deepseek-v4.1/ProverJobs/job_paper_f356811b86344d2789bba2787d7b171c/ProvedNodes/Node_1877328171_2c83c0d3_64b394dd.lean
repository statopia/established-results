import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ProvedNodes.Node_930719372_48853823_1583403f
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
theorem weighted_pairing_split_identities_2c83c0d3 : ∀ {m : ℕ}
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (μ : ℝ → Measure (DataSpace m))
    (ξ : ℝ → DataSpace m → ℝ)
    (v : ℝ → DataSpace m → DataSpace m)
    (hμ_prob : ∀ r ∈ Set.Icc (0 : ℝ) 1, IsProbabilityMeasure (μ r))
    (hμ_ac : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      μ r ≪ (volume : Measure (DataSpace m)))
    (hξv_meas : Measurable
      (fun p : ℝ × DataSpace m => (ξ p.1 p.2, v p.1 p.2)))
    (f : DataSpace m → ℝ)
    (hf_lip : LocallyLipschitz f)
    (fR : ℝ → DataSpace m → ℝ)
    (hfR_lip : ∀ R : ℝ, 1 ≤ R → LocallyLipschitz (fR R))
    (hv_meas : AEStronglyMeasurable
      (fun r : ℝ =>
        ∫⁻ x, ENNReal.ofReal ((1 - lam) ^ 2 * euclidNormSq (v r x)) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hv_fin : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal ((1 - lam) ^ 2 * euclidNormSq (v r x)) ∂(μ r) ∂volume < ⊤)
    (hξ_meas : AEStronglyMeasurable
      (fun r : ℝ => ∫⁻ x, ENNReal.ofReal ((lam * ξ r x) ^ 2) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hξ_fin : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal ((lam * ξ r x) ^ 2) ∂(μ r) ∂volume < ⊤)
    (hf_meas : AEStronglyMeasurable
      (fun r : ℝ => ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hf_fin : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂(μ r) ∂volume < ⊤)
    (hgradf_meas : AEStronglyMeasurable
      (fun r : ℝ => ∫⁻ x, ENNReal.ofReal (gradSq f x) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgradf_fin : ∫⁻ r in Set.Icc (0 : ℝ) 1,
      ∫⁻ x, ENNReal.ofReal (gradSq f x) ∂(μ r) ∂volume < ⊤)
    (hfdiff_meas : ∀ R : ℝ, 1 ≤ R → AEStronglyMeasurable
      (fun r : ℝ => ∫⁻ x, ENNReal.ofReal ((fR R x - f x) ^ 2) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hfdiff_fin : ∀ R : ℝ, 1 ≤ R →
      ∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x, ENNReal.ofReal ((fR R x - f x) ^ 2) ∂(μ r) ∂volume < ⊤)
    (hgraddiff_meas : ∀ R : ℝ, 1 ≤ R → AEStronglyMeasurable
      (fun r : ℝ => ∫⁻ x,
        ENNReal.ofReal (euclidNormSq (gradVec (fR R) x - gradVec f x)) ∂(μ r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hgraddiff_fin : ∀ R : ℝ, 1 ≤ R →
      ∫⁻ r in Set.Icc (0 : ℝ) 1,
        ∫⁻ x, ENNReal.ofReal (euclidNormSq (gradVec (fR R) x - gradVec f x)) ∂(μ r) ∂volume < ⊤),
    (∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ((0 < lam ∧ lam < 1) →
        Integrable (fun x => gradDotField f (v r) x) (μ r) ∧
        Integrable (fun x => f x * ξ r x) (μ r) ∧
        (∫ x, ((1 - lam) * gradDotField f (v r) x + lam * (f x * ξ r x)) ∂(μ r)
          = (1 - lam) * (∫ x, gradDotField f (v r) x ∂(μ r))
            + lam * (∫ x, f x * ξ r x ∂(μ r)))) ∧
      (lam = 1 →
        (∫ x, ((1 - lam) * gradDotField f (v r) x + lam * (f x * ξ r x)) ∂(μ r)
          = ∫ x, f x * ξ r x ∂(μ r))) ∧
      (lam = 0 →
        (∫ x, ((1 - lam) * gradDotField f (v r) x + lam * (f x * ξ r x)) ∂(μ r)
          = ∫ x, gradDotField f (v r) x ∂(μ r)))) ∧
    (∀ R : ℝ, 1 ≤ R → ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ((0 < lam ∧ lam < 1) →
        Integrable (fun x => gradDotField (fR R) (v r) x) (μ r) ∧
        Integrable (fun x => fR R x * ξ r x) (μ r) ∧
        (∫ x, ((1 - lam) * gradDotField (fR R) (v r) x
              + lam * (fR R x * ξ r x)) ∂(μ r)
          = (1 - lam) * (∫ x, gradDotField (fR R) (v r) x ∂(μ r))
            + lam * (∫ x, fR R x * ξ r x ∂(μ r)))) ∧
      (lam = 1 →
        (∫ x, ((1 - lam) * gradDotField (fR R) (v r) x
              + lam * (fR R x * ξ r x)) ∂(μ r)
          = ∫ x, fR R x * ξ r x ∂(μ r))) ∧
      (lam = 0 →
        (∫ x, ((1 - lam) * gradDotField (fR R) (v r) x
              + lam * (fR R x * ξ r x)) ∂(μ r)
          = ∫ x, gradDotField (fR R) (v r) x ∂(μ r)))) := by
  /- @proof-region region.target-node.session.400b1780fbb29f01 begin -/
  intro m lam hlam0 hlam1 μ ξ v hμ_prob hμ_ac hξv_meas f hf_lip fR hfR_lip
    hv_meas hv_fin hξ_meas hξ_fin hf_meas hf_fin hgradf_meas hgradf_fin
    hfdiff_meas hfdiff_fin hgraddiff_meas hgraddiff_fin
  have ae_lt_top_of_fin :
      ∀ {F : ℝ → ENNReal},
        AEStronglyMeasurable F (volume.restrict (Set.Icc (0 : ℝ) 1)) →
        ∫⁻ r in Set.Icc (0 : ℝ) 1, F r ∂volume < ⊤ →
        ∀ᵐ r ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), F r < ⊤ := by
    intro F hF hfin
    exact MeasureTheory.ae_lt_top' hF.aemeasurable (ne_of_lt hfin)
  have hV_ae := ae_lt_top_of_fin hv_meas hv_fin
  have hxi_ae := ae_lt_top_of_fin hξ_meas hξ_fin
  have hf_ae := ae_lt_top_of_fin hf_meas hf_fin
  have hgrad_ae := ae_lt_top_of_fin hgradf_meas hgradf_fin
  have hnorm_add : ∀ u w : DataSpace m,
      euclidNormSq (u + w) ≤ 2 * euclidNormSq u + 2 * euclidNormSq w := by
    intro u w
    unfold euclidNormSq
    calc
      ∑ a : Fin m, ((u + w) a) ^ 2
          ≤ ∑ a : Fin m, (2 * (u a) ^ 2 + 2 * (w a) ^ 2) := by
            apply Finset.sum_le_sum
            intro a _
            have hsq : (u a + w a) ^ 2 ≤ 2 * (u a) ^ 2 + 2 * (w a) ^ 2 := by
              nlinarith [sq_nonneg (u a - w a)]
            simpa [Pi.add_apply] using hsq
      _ = (∑ a : Fin m, 2 * (u a) ^ 2) + ∑ a : Fin m, 2 * (w a) ^ 2 := by
            rw [Finset.sum_add_distrib]
      _ = 2 * (∑ a : Fin m, (u a) ^ 2) + 2 * (∑ a : Fin m, (w a) ^ 2) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine ⟨?_, ?_⟩
  · filter_upwards [hV_ae, hxi_ae, hf_ae, hgrad_ae,
      MeasureTheory.ae_restrict_mem measurableSet_Icc] with r hV hxi hf0 hgrad hr
    have hpair : Measurable (fun x : DataSpace m => (ξ r x, v r x)) :=
      hξv_meas.comp (measurable_const.prodMk measurable_id)
    have hξr : Measurable (ξ r) := measurable_fst.comp hpair
    have hvr : Measurable (v r) := measurable_snd.comp hpair
    exact fixed_slice_weighted_pairing_identities_48853823 lam hlam0 hlam1
      (μ r) (hμ_prob r hr) (hμ_ac r hr) (ξ r) hξr (v r) hvr f hf_lip
      hV hxi hf0 hgrad
  · intro R hR
    have hdiff_ae := ae_lt_top_of_fin (hfdiff_meas R hR) (hfdiff_fin R hR)
    have hgraddiff_ae := ae_lt_top_of_fin (hgraddiff_meas R hR) (hgraddiff_fin R hR)
    filter_upwards [hV_ae, hxi_ae, hf_ae, hgrad_ae, hdiff_ae, hgraddiff_ae,
      MeasureTheory.ae_restrict_mem measurableSet_Icc] with r hV hxi hf0 hgrad hdiff hgraddiff hr
    haveI : IsProbabilityMeasure (μ r) := hμ_prob r hr
    have hpair : Measurable (fun x : DataSpace m => (ξ r x, v r x)) :=
      hξv_meas.comp (measurable_const.prodMk measurable_id)
    have hξr : Measurable (ξ r) := measurable_fst.comp hpair
    have hvr : Measurable (v r) := measurable_snd.comp hpair
    have hcont_f : Continuous f := hf_lip.continuous
    have hcont_fR : Continuous (fR R) := (hfR_lip R hR).continuous
    have lintegral_two_add_fin :
        ∀ {A B : DataSpace m → ENNReal},
          AEMeasurable A (μ r) →
          ∫⁻ x, A x ∂(μ r) < ⊤ →
          ∫⁻ x, B x ∂(μ r) < ⊤ →
          ∫⁻ x, (A x + (A x + (B x + B x))) ∂(μ r) < ⊤ := by
      intro A B hA hAfin hBfin
      rw [MeasureTheory.lintegral_add_left' hA]
      rw [MeasureTheory.lintegral_add_left' hA]
      have hBB : ∫⁻ x, (B x + B x) ∂(μ r) = (2 : ENNReal) * ∫⁻ x, B x ∂(μ r) := by
        have hfun : (fun x : DataSpace m => B x + B x)
            = fun x => (2 : ENNReal) * B x := by
          funext x
          rw [two_mul]
        rw [hfun, MeasureTheory.lintegral_const_mul' (2 : ENNReal) B (by norm_num)]
      rw [hBB]
      have h2Bfin : (2 : ENNReal) * ∫⁻ x, B x ∂(μ r) < ⊤ := by
        rw [two_mul]
        exact ENNReal.add_lt_top.mpr ⟨hBfin, hBfin⟩
      exact ENNReal.add_lt_top.mpr ⟨hAfin, ENNReal.add_lt_top.mpr ⟨hAfin, h2Bfin⟩⟩
    have ofReal_two_add_eq :
        ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b →
          ENNReal.ofReal (2 * a + 2 * b)
            = ENNReal.ofReal a
              + (ENNReal.ofReal a + (ENNReal.ofReal b + ENNReal.ofReal b)) := by
      intro a b ha hb
      rw [show 2 * a + 2 * b = a + (a + (b + b)) by ring]
      rw [ENNReal.ofReal_add ha (by positivity)]
      rw [ENNReal.ofReal_add ha (by positivity)]
      rw [ENNReal.ofReal_add hb hb]
    have hA_f_aemeas : AEMeasurable (fun x : DataSpace m => ENNReal.ofReal ((f x) ^ 2)) (μ r) :=
      (ENNReal.measurable_ofReal.comp ((hcont_f.pow 2).measurable)).aemeasurable
    have hfR_fin : ∫⁻ x, ENNReal.ofReal ((fR R x) ^ 2) ∂(μ r) < ⊤ := by
      have hpoint : (fun x : DataSpace m => ENNReal.ofReal ((fR R x) ^ 2))
          ≤ fun x => ENNReal.ofReal ((f x) ^ 2)
              + (ENNReal.ofReal ((f x) ^ 2)
                + (ENNReal.ofReal ((fR R x - f x) ^ 2)
                  + ENNReal.ofReal ((fR R x - f x) ^ 2))) := by
        intro x
        have hreal : (fR R x) ^ 2 ≤ 2 * (f x) ^ 2 + 2 * (fR R x - f x) ^ 2 := by
          nlinarith [sq_nonneg (fR R x - 2 * f x)]
        calc
          ENNReal.ofReal ((fR R x) ^ 2)
              ≤ ENNReal.ofReal (2 * (f x) ^ 2 + 2 * (fR R x - f x) ^ 2) :=
                ENNReal.ofReal_le_ofReal hreal
          _ = ENNReal.ofReal ((f x) ^ 2)
                + (ENNReal.ofReal ((f x) ^ 2)
                  + (ENNReal.ofReal ((fR R x - f x) ^ 2)
                    + ENNReal.ofReal ((fR R x - f x) ^ 2))) :=
                ofReal_two_add_eq ((f x) ^ 2) ((fR R x - f x) ^ 2)
                  (sq_nonneg _) (sq_nonneg _)
      exact lt_of_le_of_lt (MeasureTheory.lintegral_mono hpoint)
        (lintegral_two_add_fin hA_f_aemeas hf0 hdiff)
    have hfinite_const : ∀ c : ENNReal, c ≠ ⊤ →
        ∫⁻ _ : DataSpace m, c ∂(μ r) < ⊤ := by
      intro c hc
      rw [MeasureTheory.lintegral_const, measure_univ, mul_one]
      exact lt_top_iff_ne_top.mpr hc
    have hpderiv_aesm : ∀ a : Fin m,
        AEStronglyMeasurable (fun x : DataSpace m => pderiv f x a) (μ r) := by
      intro a
      let v0 : DataSpace m → DataSpace m := fun _ => Pi.single a (1 : ℝ)
      let ξ0 : DataSpace m → ℝ := fun _ => 0
      have hfin_v0 : ∫⁻ x,
          ENNReal.ofReal ((1 - (1 / 2 : ℝ)) ^ 2 * euclidNormSq (v0 x)) ∂(μ r) < ⊤ := by
        simpa [v0] using hfinite_const
          (ENNReal.ofReal ((1 - (1 / 2 : ℝ)) ^ 2 * euclidNormSq (Pi.single a (1 : ℝ))))
          ENNReal.ofReal_ne_top
      have hfin_xi0 : ∫⁻ x,
          ENNReal.ofReal (((1 / 2 : ℝ) * ξ0 x) ^ 2) ∂(μ r) < ⊤ := by
        simp [ξ0]
      have hchild := fixed_slice_weighted_pairing_identities_48853823
        (1 / 2 : ℝ) (by norm_num) (by norm_num) (μ r) (hμ_prob r hr) (hμ_ac r hr)
        ξ0 measurable_const v0 measurable_const f hf_lip hfin_v0 hfin_xi0 hf0 hgrad
      have hint_graddot := (hchild.1 ⟨by norm_num, by norm_num⟩).1
      have hfun : (fun x : DataSpace m => gradDotField f v0 x)
          = fun x => pderiv f x a := by
        funext x
        have hsum : (∑ b : Fin m, pderiv f x b * v0 x b) = pderiv f x a := by
          rw [Finset.sum_eq_single a]
          · simp [v0]
          · intro b _ hb
            simp [v0, Pi.single_apply, hb]
          · intro ha
            simp at ha
        simpa [gradDotField] using hsum
      rw [hfun] at hint_graddot
      exact hint_graddot.aestronglyMeasurable
    have hgradSq_aesm : AEStronglyMeasurable (fun x : DataSpace m => gradSq f x) (μ r) := by
      have hF : ∀ a ∈ (Finset.univ : Finset (Fin m)),
          AEStronglyMeasurable (fun x : DataSpace m => (pderiv f x a) ^ 2) (μ r) := by
        intro a _
        exact (hpderiv_aesm a).pow 2
      have hsum := Finset.aestronglyMeasurable_sum
        (s := (Finset.univ : Finset (Fin m))) (μ := μ r)
        (f := fun a (x : DataSpace m) => (pderiv f x a) ^ 2) hF
      have hfunEq : (∑ a : Fin m, fun x : DataSpace m => (pderiv f x a) ^ 2)
          = fun x : DataSpace m => ∑ a : Fin m, (pderiv f x a) ^ 2 := by
        funext x
        simp [Finset.sum_apply]
      rw [hfunEq] at hsum
      simpa [gradSq] using hsum
    have hA_grad_aemeas :
        AEMeasurable (fun x : DataSpace m => ENNReal.ofReal (gradSq f x)) (μ r) :=
      (Continuous.comp_aestronglyMeasurable ENNReal.continuous_ofReal hgradSq_aesm).aemeasurable
    have hgradR_fin :
        ∫⁻ x, ENNReal.ofReal (gradSq (fR R) x) ∂(μ r) < ⊤ := by
      have hpoint : (fun x : DataSpace m => ENNReal.ofReal (gradSq (fR R) x))
          ≤ fun x => ENNReal.ofReal (gradSq f x)
              + (ENNReal.ofReal (gradSq f x)
                + (ENNReal.ofReal (euclidNormSq (gradVec (fR R) x - gradVec f x))
                  + ENNReal.ofReal (euclidNormSq (gradVec (fR R) x - gradVec f x)))) := by
        intro x
        have hreal : gradSq (fR R) x ≤ 2 * gradSq f x
            + 2 * euclidNormSq (gradVec (fR R) x - gradVec f x) := by
          have h := hnorm_add (gradVec (fR R) x - gradVec f x) (gradVec f x)
          have hcanc : (gradVec (fR R) x - gradVec f x) + gradVec f x
              = gradVec (fR R) x := sub_add_cancel _ _
          rw [hcanc] at h
          have hfgs : gradSq f x = euclidNormSq (gradVec f x) := rfl
          have hRgs : gradSq (fR R) x = euclidNormSq (gradVec (fR R) x) := rfl
          rw [hfgs, hRgs, add_comm (2 * euclidNormSq (gradVec f x))]
          exact h
        calc
          ENNReal.ofReal (gradSq (fR R) x)
              ≤ ENNReal.ofReal (2 * gradSq f x
                  + 2 * euclidNormSq (gradVec (fR R) x - gradVec f x)) :=
                ENNReal.ofReal_le_ofReal hreal
          _ = ENNReal.ofReal (gradSq f x)
                + (ENNReal.ofReal (gradSq f x)
                  + (ENNReal.ofReal (euclidNormSq (gradVec (fR R) x - gradVec f x))
                    + ENNReal.ofReal (euclidNormSq (gradVec (fR R) x - gradVec f x)))) :=
                ofReal_two_add_eq (gradSq f x)
                  (euclidNormSq (gradVec (fR R) x - gradVec f x))
                  (by unfold gradSq; positivity) (by unfold euclidNormSq; positivity)
      exact lt_of_le_of_lt (MeasureTheory.lintegral_mono hpoint)
        (lintegral_two_add_fin hA_grad_aemeas hgrad hgraddiff)
    exact fixed_slice_weighted_pairing_identities_48853823 lam hlam0 hlam1
      (μ r) (hμ_prob r hr) (hμ_ac r hr) (ξ r) hξr (v r) hvr (fR R) (hfR_lip R hR)
      hV hxi hfR_fin hgradR_fin
  /- @proof-region region.target-node.session.400b1780fbb29f01 end -/

end Statlib.Imported

