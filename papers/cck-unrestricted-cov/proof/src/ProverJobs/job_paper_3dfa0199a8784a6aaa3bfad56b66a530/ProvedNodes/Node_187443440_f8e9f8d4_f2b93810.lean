import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v

set_option autoImplicit false in
theorem integral_independent_mask_copy_f8e9f8d4 : ∀ {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    {n m : ℕ} (η : Fin n → S → Fin m → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hMeas : ∀ j : Fin n, Measurable (η j)) (hIndep : iIndepFun η μ)
    (hBound : ∀ j : Fin n, ∀ᵐ ω ∂μ, ‖η j ω‖ ≤ δ)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (B : ℝ) (hB : 0 < B)
    (hSupport : ν ((Set.Icc (0 : ℝ) B)ᶜ) = 0)
    (J : Finset (Fin n)) (i : Fin n) (hi : i ∉ J) (a : ℝ) (d : Fin m → ℝ)
    (g : ((Fin m → ℝ) × (Fin m → ℝ)) → ℝ) (hg : Continuous g),
    let x : S → ℝ → Fin m → ℝ :=
      fun ω z => a • (∑ j ∈ J, η j ω) - d - z • (fun _ : Fin m => (1 : ℝ))
    let original : S × ℝ → ℝ := fun q => g (x q.1 q.2, η i q.1)
    let copied : S × ℝ → ℝ := fun q => ∫ ω' : S, g (x q.1 q.2, η i ω') ∂μ
    (∫ q : S × ℝ, original q ∂(μ.prod ν)) = (∫ q : S × ℝ, copied q ∂(μ.prod ν)) ∧
      Integrable original (μ.prod ν) ∧ Integrable copied (μ.prod ν) := by
  /- @proof-region region.target-node.session.3dff86cf7f0de62c begin -/
  intro S _ μ _ n m η δ hδ hMeas hIndep hBound ν _ B hB hSupport J i hi a d g hg
  let E := Fin m → ℝ
  let U : S → E := ∑ j ∈ J, η j
  let H : E × ℝ → E → ℝ := fun p v =>
    g (a • p.1 - d - p.2 • (fun _ : Fin m => (1 : ℝ)), v)
  have hU_apply (ω : S) : U ω = ∑ j ∈ J, η j ω := Finset.sum_apply ω J η
  have hU : Measurable U := by
    change Measurable (∑ j ∈ J, η j)
    fun_prop
  have hUV : Measure.map (fun ω => (U ω, η i ω)) μ =
      (Measure.map U μ).prod (Measure.map (η i) μ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable (hMeas i).aemeasurable).mp
      (hIndep.indepFun_finset_sum_of_notMem hMeas hi)
  have hH : Continuous (fun p : (E × ℝ) × E => H p.1 p.2) := by
    dsimp [H, E]
    fun_prop
  simp only [← hU_apply]
  change (∫ q : S × ℝ, H (U q.1, q.2) (η i q.1) ∂(μ.prod ν)) =
      (∫ q : S × ℝ, (∫ ω' : S, H (U q.1, q.2) (η i ω') ∂μ) ∂(μ.prod ν)) ∧
    Integrable (fun q : S × ℝ => H (U q.1, q.2) (η i q.1)) (μ.prod ν) ∧
    Integrable (fun q : S × ℝ => ∫ ω' : S, H (U q.1, q.2) (η i ω') ∂μ) (μ.prod ν)
  have hUb : ∀ᵐ ω ∂μ, ‖U ω‖ ≤ (J.card : ℝ) * δ := by
    have hb : ∀ᵐ ω ∂μ, ∀ j : Fin n, ‖η j ω‖ ≤ δ := by
      simpa only [ae_all_iff] using hBound
    filter_upwards [hb] with ω hω
    rw [hU_apply]
    calc
      ‖∑ j ∈ J, η j ω‖ ≤ ∑ j ∈ J, ‖η j ω‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ J, δ := Finset.sum_le_sum fun j _ => hω j
      _ = (J.card : ℝ) * δ := by simp
  have hZb : ∀ᵐ z ∂ν, z ∈ Set.Icc (0 : ℝ) B := ae_iff.mpr hSupport
  let F : (S × ℝ) × S → ℝ := fun q => H (U q.1.1, q.1.2) (η i q.2)
  have hFmeas : Measurable F := hH.measurable.comp
    (((hU.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk ((hMeas i).comp measurable_snd))
  have hOrigMeas : Measurable (fun q : S × ℝ => H (U q.1, q.2) (η i q.1)) :=
    hH.measurable.comp (((hU.comp measurable_fst).prodMk measurable_snd).prodMk
      ((hMeas i).comp measurable_fst))
  let K := (Metric.closedBall (0 : E) ((J.card : ℝ) * δ) ×ˢ Set.Icc (0 : ℝ) B) ×ˢ
    Metric.closedBall (0 : E) δ
  have hK : IsCompact K :=
    ((ProperSpace.isCompact_closedBall _ _).prod CompactIccSpace.isCompact_Icc).prod
      (ProperSpace.isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hH.continuousOn
  have htest (u : E) (z : ℝ) (v : E) (hu : ‖u‖ ≤ (J.card : ℝ) * δ)
      (hz : z ∈ Set.Icc (0 : ℝ) B) (hv : ‖v‖ ≤ δ) : ‖H (u, z) v‖ ≤ C := by
    apply hC ((u, z), v)
    exact ⟨⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hu, hz⟩,
      by simpa only [Metric.mem_closedBall, dist_zero_right] using hv⟩
  have hUZ : ∀ᵐ q : S × ℝ ∂(μ.prod ν),
      ‖U q.1‖ ≤ (J.card : ℝ) * δ ∧ q.2 ∈ Set.Icc (0 : ℝ) B :=
    (Measure.quasiMeasurePreserving_fst.ae hUb).and (Measure.quasiMeasurePreserving_snd.ae hZb)
  have hOrigInt : Integrable (fun q : S × ℝ => H (U q.1, q.2) (η i q.1)) (μ.prod ν) := by
    apply Integrable.of_bound hOrigMeas.aestronglyMeasurable C
    filter_upwards [hUZ, (Measure.quasiMeasurePreserving_fst (ν := ν)).ae (hBound i)] with q hq hv
    exact htest _ _ _ hq.1 hq.2 hv
  have hFInt : Integrable F ((μ.prod ν).prod μ) := by
    apply Integrable.of_bound hFmeas.aestronglyMeasurable C
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := μ)).ae hUZ,
      (Measure.quasiMeasurePreserving_snd (μ := μ.prod ν)).ae (hBound i)] with q hq hv
    exact htest _ _ _ hq.1 hq.2 hv
  refine ⟨?_, hOrigInt, hFInt.integral_prod_left⟩
  let α : Measure E := Measure.map U μ
  let β : Measure E := Measure.map (η i) μ
  have hα : MeasurePreserving U μ α := ⟨hU, rfl⟩
  have hβ : MeasurePreserving (η i) μ β := ⟨hMeas i, rfl⟩
  have hPair : MeasurePreserving (fun ω => (U ω, η i ω)) μ (α.prod β) :=
    ⟨hU.prodMk (hMeas i), hUV⟩
  have hSwap : MeasurePreserving (Prod.swap : E × ℝ → ℝ × E) (β.prod ν) (ν.prod β) :=
    Measure.measurePreserving_swap
  have hReorder : MeasurePreserving (fun p : (E × E) × ℝ => ((p.1.1, p.2), p.1.2))
      ((α.prod β).prod ν) ((α.prod ν).prod β) :=
    ((measurePreserving_prodAssoc α ν β).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id α).prod hSwap).comp (measurePreserving_prodAssoc α β ν))
  have hP : MeasurePreserving (fun q : S × ℝ => ((U q.1, q.2), η i q.1))
      (μ.prod ν) ((α.prod ν).prod β) :=
    hReorder.comp (hPair.prod (MeasurePreserving.id ν))
  have hQ : MeasurePreserving (fun q : (S × ℝ) × S => ((U q.1.1, q.1.2), η i q.2))
      ((μ.prod ν).prod μ) ((α.prod ν).prod β) :=
    (hα.prod (MeasurePreserving.id ν)).prod hβ
  calc
    (∫ q : S × ℝ, H (U q.1, q.2) (η i q.1) ∂(μ.prod ν)) =
        (∫ p : (E × ℝ) × E, H p.1 p.2 ∂((α.prod ν).prod β)) := by
      rw [← hP.map_eq]
      exact (integral_map hP.measurable.aemeasurable hH.measurable.aestronglyMeasurable).symm
    _ = (∫ q : (S × ℝ) × S, F q ∂((μ.prod ν).prod μ)) := by
      rw [← hQ.map_eq]
      exact integral_map hQ.measurable.aemeasurable hH.measurable.aestronglyMeasurable
    _ = _ := integral_prod F hFInt
  /- @proof-region region.target-node.session.3dff86cf7f0de62c end -/

end Statlib.Imported

