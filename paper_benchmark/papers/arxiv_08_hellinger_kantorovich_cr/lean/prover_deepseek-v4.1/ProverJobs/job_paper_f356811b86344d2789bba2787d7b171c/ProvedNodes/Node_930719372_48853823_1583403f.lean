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
theorem fixed_slice_weighted_pairing_identities_48853823 : ∀ {m : ℕ}
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (mu : Measure (DataSpace m)) (hmu_prob : IsProbabilityMeasure mu)
    (hmu_ac : mu ≪ (volume : Measure (DataSpace m)))
    (xi : DataSpace m → ℝ) (hxi_meas : Measurable xi)
    (v : DataSpace m → DataSpace m) (hv_meas : Measurable v)
    (g : DataSpace m → ℝ) (hg_lip : LocallyLipschitz g)
    (hfin_v : ∫⁻ x : DataSpace m, ENNReal.ofReal ((1 - lam) ^ 2 * euclidNormSq (v x)) ∂mu < ⊤)
    (hfin_xi : ∫⁻ x : DataSpace m, ENNReal.ofReal ((lam * xi x) ^ 2) ∂mu < ⊤)
    (hfin_g : ∫⁻ x : DataSpace m, ENNReal.ofReal ((g x) ^ 2) ∂mu < ⊤)
    (hfin_grad : ∫⁻ x : DataSpace m, ENNReal.ofReal (gradSq g x) ∂mu < ⊤),
    ((0 < lam ∧ lam < 1) →
      Integrable (fun x : DataSpace m => gradDotField g v x) mu ∧
      Integrable (fun x : DataSpace m => g x * xi x) mu ∧
      ∫ x : DataSpace m, ((1 - lam) * gradDotField g v x + lam * (g x * xi x)) ∂mu
        = (1 - lam) * (∫ x : DataSpace m, gradDotField g v x ∂mu)
          + lam * (∫ x : DataSpace m, g x * xi x ∂mu)) ∧
    (lam = 1 →
      ∫ x : DataSpace m, ((1 - lam) * gradDotField g v x + lam * (g x * xi x)) ∂mu
        = ∫ x : DataSpace m, g x * xi x ∂mu) ∧
    (lam = 0 →
      ∫ x : DataSpace m, ((1 - lam) * gradDotField g v x + lam * (g x * xi x)) ∂mu
        = ∫ x : DataSpace m, gradDotField g v x ∂mu) := by
  /- @proof-region region.target-node.session.47a44b27543f68a9 begin -/
  intro m lam hlam0 hlam1 mu hmu_prob hmu_ac xi hxi_meas v hv_meas g hg_lip
    hfin_v hfin_xi hfin_g hfin_grad
  refine ⟨?_, ?_, ?_⟩
  · intro hlam_int
    have hg_meas : Measurable g := hg_lip.continuous.measurable
    have hG_meas : AEStronglyMeasurable (fun x : DataSpace m => g x * xi x) mu :=
      (hg_meas.mul hxi_meas).aestronglyMeasurable
    have hpderiv_meas : ∀ a : Fin m,
        AEStronglyMeasurable (fun x : DataSpace m => pderiv g x a) mu := by
      intro a
      have h_diff_ae : ∀ᵐ x : DataSpace m ∂mu, DifferentiableAt ℝ g x := by
        have hm : 1 ≤ m :=
          Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)
        let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] DataSpace m :=
          EuclideanSpace.equiv (Fin m) ℝ
        let π1 : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] (Fin 1 → ℝ) :=
          EuclideanSpace.equiv (Fin 1) ℝ
        let Tpi : ℝ →L[ℝ] (Fin 1 → ℝ) :=
          ContinuousLinearMap.pi (fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)
        let T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
          π1.symm.toContinuousLinearMap.comp Tpi
        let Lfun : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
        let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
          Lfun.comp π1.toContinuousLinearMap
        let F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 1) :=
          fun y => T (g (e y))
        have hF_lip : LocallyLipschitz F :=
          T.lipschitz.locallyLipschitz.comp
            (hg_lip.comp e.lipschitz.locallyLipschitz)
        obtain ⟨N, _hNsub, hNvol, hNdiff⟩ :=
          ExternalRevision_3288312300d98705f1e482d95de3c0da34efe52895a7cd409c68bedc829ceac3.citation
            m 1 hm (by decide) Set.univ isOpen_univ Set.univ_nonempty F
            hF_lip.locallyLipschitzOn
        have hN_ae : ∀ᵐ y : EuclideanSpace ℝ (Fin m)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), y ∉ N := by
          change {y | y ∉ N} ∈ ae (volume : Measure (EuclideanSpace ℝ (Fin m)))
          rw [MeasureTheory.mem_ae_iff]
          have hcompl : {y : EuclideanSpace ℝ (Fin m) | y ∉ N}ᶜ = N := by
            ext y
            simp
          rw [hcompl]
          exact hNvol
        have hEmb : MeasurableEmbedding
            (e : EuclideanSpace ℝ (Fin m) → DataSpace m) :=
          Homeomorph.measurableEmbedding e.toHomeomorph
        have hmap_ae : ∀ᵐ x : DataSpace m
            ∂(Measure.map (e : EuclideanSpace ℝ (Fin m) → DataSpace m) volume),
            e.symm x ∉ N := by
          rw [MeasurableEmbedding.ae_map_iff hEmb]
          simpa using hN_ae
        have hvol_ac : (volume : Measure (DataSpace m)) ≪
            Measure.map (e : EuclideanSpace ℝ (Fin m) → DataSpace m) volume :=
          MeasureTheory.Measure.absolutelyContinuous_isAddHaarMeasure
            (volume : Measure (DataSpace m))
            (Measure.map (e : EuclideanSpace ℝ (Fin m) → DataSpace m) volume)
        have hvol_ae : ae (volume : Measure (DataSpace m)) ≤
            ae (Measure.map (e : EuclideanSpace ℝ (Fin m) → DataSpace m) volume) :=
          MeasureTheory.Measure.ae_le_iff_absolutelyContinuous.mpr hvol_ac
        have hvol_event : ∀ᵐ x : DataSpace m
            ∂(volume : Measure (DataSpace m)), e.symm x ∉ N :=
          hvol_ae hmap_ae
        have hmu_ae : ae mu ≤ ae (volume : Measure (DataSpace m)) :=
          MeasureTheory.Measure.ae_le_iff_absolutelyContinuous.mpr hmu_ac
        have hfinal_ae : ∀ᵐ x : DataSpace m ∂mu, e.symm x ∉ N :=
          hmu_ae hvol_event
        filter_upwards [hfinal_ae] with x hxN
        let y : EuclideanSpace ℝ (Fin m) := e.symm x
        have hF_diff : DifferentiableAt ℝ F y :=
          hNdiff y ⟨Set.mem_univ y, hxN⟩
        have hLF_diff : DifferentiableAt ℝ (fun z => L (F z)) y :=
          (L.differentiableAt).comp y hF_diff
        have hge_diff : DifferentiableAt ℝ (fun z => g (e z)) y := by
          simpa [F, L, Lfun, T, Tpi, π1] using hLF_diff
        have he_symm_diff : DifferentiableAt ℝ (fun z : DataSpace m => e.symm z) x :=
          e.symm.differentiableAt
        have hcomp := DifferentiableAt.comp x hge_diff he_symm_diff
        simpa [Function.comp_def] using hcomp
      let e : DataSpace m := Pi.single a (1 : ℝ)
      let q : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
      let f : ℕ → DataSpace m → ℝ := fun n x =>
        (q n)⁻¹ * (g (x + q n • e) - g x)
      have hq_pos : ∀ n : ℕ, 0 < q n := by
        intro n
        dsimp [q]
        positivity
      have hq_tendsto : Tendsto q atTop (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall hq_pos⟩
        have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
          exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa [q] using (tendsto_inv_atTop_zero.comp hden)
      have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) mu := by
        intro n
        have hshift : Continuous (fun x : DataSpace m => x + q n • e) :=
          continuous_id.add continuous_const
        have hbase : Continuous (fun x : DataSpace m => g (x + q n • e) - g x) :=
          (hg_lip.continuous.comp hshift).sub hg_lip.continuous
        have hcont : Continuous (fun x : DataSpace m =>
            (q n)⁻¹ * (g (x + q n • e) - g x)) :=
          continuous_const.mul hbase
        exact hcont.measurable.aestronglyMeasurable
      have h_conv : ∀ᵐ x : DataSpace m ∂mu,
          Tendsto (fun n : ℕ => f n x) atTop (nhds (pderiv g x a)) := by
        filter_upwards [h_diff_ae] with x hx
        have hcurve : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
          simpa using (hasDerivAt_const_add_iff x).mpr
            ((hasDerivAt_id (0 : ℝ)).smul_const e)
        have hx' : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • e) := by
          simpa only [zero_smul, add_zero] using hx.hasFDerivAt
        have hcomp : HasDerivAt (g ∘ fun t : ℝ => x + t • e)
            ((fderiv ℝ g x) e) 0 :=
          hx'.comp_hasDerivAt 0 hcurve
        have hslope := hcomp.tendsto_slope_zero_right
        have hlim := hslope.comp hq_tendsto
        simpa [f, pderiv, e] using hlim
      have h_exists : ∀ᵐ x : DataSpace m ∂mu,
          ∃ l : ℝ, Tendsto (fun n : ℕ => f n x) atTop (nhds l) :=
        h_conv.mono (fun x hx => ⟨pderiv g x a, hx⟩)
      obtain ⟨F, hF_strong, hF_tendsto⟩ :=
        exists_stronglyMeasurable_limit_of_tendsto_ae hf_meas h_exists
      have hFeq : F =ᶠ[ae mu] fun x : DataSpace m => pderiv g x a := by
        filter_upwards [hF_tendsto, h_conv] with x h1 h2
        exact tendsto_nhds_unique h1 h2
      exact hF_strong.aestronglyMeasurable.congr hFeq
    have hgradSq_meas : AEStronglyMeasurable (fun x : DataSpace m => gradSq g x) mu := by
      have hsum : ∀ s : Finset (Fin m), AEStronglyMeasurable
          (fun x : DataSpace m => ∑ a ∈ s, (pderiv g x a) ^ 2) mu := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simpa using
            (measurable_const : Measurable (fun _ : DataSpace m => (0 : ℝ))).aestronglyMeasurable
        | insert a s ha ih =>
          have ha2 : AEStronglyMeasurable
              (fun x : DataSpace m => (pderiv g x a) ^ 2) mu := by
            simpa [pow_two] using (hpderiv_meas a).mul (hpderiv_meas a)
          simpa [Finset.sum_insert ha] using ha2.add ih
      simpa [gradSq] using hsum Finset.univ
    have hD_meas : AEStronglyMeasurable (fun x : DataSpace m => gradDotField g v x) mu := by
      have hvc : ∀ a : Fin m, AEStronglyMeasurable (fun x : DataSpace m => v x a) mu :=
        fun a => ((measurable_pi_apply a).comp hv_meas).aestronglyMeasurable
      have hsum : ∀ s : Finset (Fin m), AEStronglyMeasurable
          (fun x : DataSpace m => ∑ a ∈ s, pderiv g x a * v x a) mu := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simpa using
            (measurable_const : Measurable (fun _ : DataSpace m => (0 : ℝ))).aestronglyMeasurable
        | insert a s ha ih =>
          have ha2 : AEStronglyMeasurable
              (fun x : DataSpace m => pderiv g x a * v x a) mu :=
            (hpderiv_meas a).mul (hvc a)
          simpa [Finset.sum_insert ha] using ha2.add ih
      simpa [gradDotField] using hsum Finset.univ
    have hnormvSq_meas : AEStronglyMeasurable (fun x : DataSpace m => euclidNormSq (v x)) mu := by
      have hvc : ∀ a : Fin m, Measurable (fun x : DataSpace m => v x a) :=
        fun a => (measurable_pi_apply a).comp hv_meas
      exact (Finset.measurable_sum Finset.univ
        (fun a _ => (hvc a).pow_const 2)).aestronglyMeasurable
    have hg_sq_meas : AEStronglyMeasurable (fun x : DataSpace m => (g x) ^ 2) mu :=
      (hg_meas.pow_const 2).aestronglyMeasurable
    have hxi_sq_meas : AEStronglyMeasurable (fun x : DataSpace m => (xi x) ^ 2) mu :=
      (hxi_meas.pow_const 2).aestronglyMeasurable
    have hgrad_nonneg : ∀ x : DataSpace m, 0 ≤ gradSq g x := by
      intro x
      rw [gradSq]
      exact Finset.sum_nonneg (fun a _ => sq_nonneg _)
    have hnormv_nonneg : ∀ x : DataSpace m, 0 ≤ euclidNormSq (v x) := by
      intro x
      rw [euclidNormSq]
      exact Finset.sum_nonneg (fun a _ => sq_nonneg _)
    have hgradSq_int : Integrable (fun x : DataSpace m => gradSq g x) mu :=
      (lintegral_ofReal_ne_top_iff_integrable hgradSq_meas
        (Filter.Eventually.of_forall hgrad_nonneg)).mp (ne_of_lt hfin_grad)
    have hnormvSq_int : Integrable (fun x : DataSpace m => euclidNormSq (v x)) mu := by
      have hscaled : Integrable
          (fun x : DataSpace m => (1 - lam) ^ 2 * euclidNormSq (v x)) mu :=
        (lintegral_ofReal_ne_top_iff_integrable
          (hnormvSq_meas.const_mul ((1 - lam) ^ 2))
          (Filter.Eventually.of_forall
            (fun x => mul_nonneg (sq_nonneg _) (hnormv_nonneg x)))).mp
          (ne_of_lt hfin_v)
      have hc_ne : (1 - lam) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (ne_of_gt (sub_pos.mpr hlam_int.2))
      exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc_ne)
        (fun x : DataSpace m => euclidNormSq (v x))).mp hscaled
    have hg_sq_int : Integrable (fun x : DataSpace m => (g x) ^ 2) mu :=
      (lintegral_ofReal_ne_top_iff_integrable hg_sq_meas
        (Filter.Eventually.of_forall (fun x => sq_nonneg (g x)))).mp (ne_of_lt hfin_g)
    have hxi_sq_int : Integrable (fun x : DataSpace m => (xi x) ^ 2) mu := by
      have hlamxi_meas : Measurable (fun x : DataSpace m => lam * xi x) :=
        (measurable_const : Measurable (fun _ : DataSpace m => lam)).mul hxi_meas
      have hscaled : Integrable (fun x : DataSpace m => (lam * xi x) ^ 2) mu :=
        (lintegral_ofReal_ne_top_iff_integrable
          ((hlamxi_meas.pow_const 2).aestronglyMeasurable)
          (Filter.Eventually.of_forall (fun x => sq_nonneg (lam * xi x)))).mp
          (ne_of_lt hfin_xi)
      have hscaled' : Integrable (fun x : DataSpace m => lam ^ 2 * (xi x) ^ 2) mu := by
        simpa [mul_pow] using hscaled
      have hc_ne : lam ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hlam_int.1)
      exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc_ne)
        (fun x : DataSpace m => (xi x) ^ 2)).mp hscaled'
    have habs_mul_le : ∀ a b : ℝ, |a * b| ≤ a ^ 2 + b ^ 2 := by
      intro a b
      have h2 : 2 * |a| * |b| ≤ |a| ^ 2 + |b| ^ 2 := two_mul_le_add_sq |a| |b|
      have hnn : 0 ≤ |a| * |b| := mul_nonneg (abs_nonneg a) (abs_nonneg b)
      have h1 : |a| * |b| ≤ |a| ^ 2 + |b| ^ 2 := by nlinarith
      calc
        |a * b| = |a| * |b| := abs_mul a b
        _ ≤ |a| ^ 2 + |b| ^ 2 := h1
        _ = a ^ 2 + b ^ 2 := by simp [sq_abs]
    have hG_int : Integrable (fun x : DataSpace m => g x * xi x) mu := by
      have hdom : Integrable (fun x : DataSpace m => (g x) ^ 2 + (xi x) ^ 2) mu :=
        hg_sq_int.add hxi_sq_int
      refine Integrable.mono hdom hG_meas ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      have hnn : 0 ≤ (g x) ^ 2 + (xi x) ^ 2 :=
        add_nonneg (sq_nonneg _) (sq_nonneg _)
      simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using habs_mul_le (g x) (xi x)
    have hD_bound : ∀ x : DataSpace m,
        |gradDotField g v x| ≤ gradSq g x + euclidNormSq (v x) := by
      intro x
      rw [gradDotField]
      calc
        |∑ a : Fin m, pderiv g x a * v x a|
            ≤ ∑ a : Fin m, |pderiv g x a * v x a| :=
          Finset.abs_sum_le_sum_abs (fun a : Fin m => pderiv g x a * v x a) Finset.univ
        _ ≤ ∑ a : Fin m, ((pderiv g x a) ^ 2 + (v x a) ^ 2) :=
          Finset.sum_le_sum (fun a _ => habs_mul_le _ _)
        _ = (∑ a : Fin m, (pderiv g x a) ^ 2) + ∑ a : Fin m, (v x a) ^ 2 :=
          Finset.sum_add_distrib
        _ = gradSq g x + euclidNormSq (v x) := by rw [gradSq, euclidNormSq]
    have hD_int : Integrable (fun x : DataSpace m => gradDotField g v x) mu := by
      have hdom : Integrable (fun x : DataSpace m => gradSq g x + euclidNormSq (v x)) mu :=
        hgradSq_int.add hnormvSq_int
      refine Integrable.mono hdom hD_meas ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      have hnn : 0 ≤ gradSq g x + euclidNormSq (v x) :=
        add_nonneg (hgrad_nonneg x) (hnormv_nonneg x)
      simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hD_bound x
    refine ⟨hD_int, hG_int, ?_⟩
    have h1 : Integrable (fun x : DataSpace m => (1 - lam) * gradDotField g v x) mu :=
      hD_int.const_mul (1 - lam)
    have h2 : Integrable (fun x : DataSpace m => lam * (g x * xi x)) mu :=
      hG_int.const_mul lam
    calc
      ∫ x : DataSpace m, ((1 - lam) * gradDotField g v x + lam * (g x * xi x)) ∂mu
          = (∫ x : DataSpace m, (1 - lam) * gradDotField g v x ∂mu)
            + (∫ x : DataSpace m, lam * (g x * xi x) ∂mu) :=
        integral_add h1 h2
      _ = (1 - lam) * (∫ x : DataSpace m, gradDotField g v x ∂mu)
          + lam * (∫ x : DataSpace m, g x * xi x ∂mu) := by
        rw [integral_const_mul, integral_const_mul]
  · intro hlam_eq_one
    simp [hlam_eq_one]
  · intro hlam_eq_zero
    simp [hlam_eq_zero]
  /- @proof-region region.target-node.session.47a44b27543f68a9 end -/

end Statlib.Imported

