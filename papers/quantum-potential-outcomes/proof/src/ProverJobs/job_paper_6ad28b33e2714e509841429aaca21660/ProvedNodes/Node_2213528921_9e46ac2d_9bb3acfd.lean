import Lean
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Vocabulary
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Base

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

namespace PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CLTTrial then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CLTTrial))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.CLTTrial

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

set_option autoImplicit false in
theorem statopia_math_node_2213528921_9e46ac2d : ∀ {Ω : ℕ → Type*} [∀ k : ℕ, MeasurableSpace (Ω k)]
    {Ωlim : Type*} [MeasurableSpace Ωlim]
    (P : (k : ℕ) → ProbabilityMeasure (Ω k)) (Plim : ProbabilityMeasure Ωlim)
    (Xn Yn : (k : ℕ) → Ω k → ℝ) (X : Ωlim → ℝ) (c : ℝ)
    (hXn : ∀ k : ℕ, AEMeasurable (Xn k) (P k).toMeasure)
    (hYn : ∀ k : ℕ, AEMeasurable (Yn k) (P k).toMeasure)
    (hX : AEMeasurable X Plim.toMeasure)
    (hXlim : Tendsto (fun k : ℕ => (P k).map (hXn k)) atTop (𝓝 (Plim.map hX)))
    (hYlim : Tendsto (fun k : ℕ => (P k).map (hYn k)) atTop
      (𝓝 (⟨Measure.dirac c, inferInstance⟩ : ProbabilityMeasure ℝ))),
    Tendsto (fun k : ℕ => (P k).map ((hYn k).mul (hXn k))) atTop
      (𝓝 (Plim.map ((aemeasurable_const : AEMeasurable (fun _ : Ωlim => c)
        Plim.toMeasure).mul hX))) ∧
    (c ≠ 0 →
      Tendsto (fun k : ℕ => (P k).toMeasure.real {w : Ω k | Yn k w = 0}) atTop
        (𝓝 (0 : ℝ)) ∧
      ∀ (Q : (k : ℕ) → Ω k → ℝ)
        (hQ : ∀ k : ℕ, AEMeasurable (Q k) (P k).toMeasure),
        (∀ k : ℕ, ∀ᵐ w ∂(P k).toMeasure, Yn k w ≠ 0 → Q k w = Xn k w / Yn k w) →
        Tendsto (fun k : ℕ => (P k).map (hQ k)) atTop
          (𝓝 (Plim.map (hX.div (aemeasurable_const :
            AEMeasurable (fun _ : Ωlim => c) Plim.toMeasure))))) := by
  /- @proof-region region.external.2e50ff7f0d6534db67f94e33484d2c8f begin -/
  intro Ω mΩ Ωlim mΩlim P Plim Xn Yn X c hXn hYn hX hXlim hYlim
  have hYtail (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun k => (P k).toMeasure.real {w | ε ≤ dist (Yn k w) c})
        atTop (𝓝 0) := by
    let F : Set ℝ := {y | ε ≤ dist y c}
    have hF : IsClosed F := isClosed_le continuous_const (continuous_id.dist continuous_const)
    have hcF : c ∉ F := by simpa [F] using hε
    have hbound := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hYlim hF
    have hd : Measure.dirac c F = 0 := by
      simp [Measure.dirac_apply, hcF]
    simp only [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply_of_aemeasurable (hYn _) hF.measurableSet]
      at hbound
    change limsup (fun k => (P k).toMeasure {w | ε ≤ dist (Yn k w) c}) atTop ≤
      Measure.dirac c F at hbound
    rw [hd] at hbound
    have hT : Tendsto (fun k => (P k).toMeasure {w | ε ≤ dist (Yn k w) c}) atTop
        (𝓝 (0 : ENNReal)) := by
      refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
      · exact Eventually.of_forall fun _ => ha.trans_le bot_le
      · exact eventually_lt_of_limsup_lt (hbound.trans_lt hb)
    simpa using (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp hT
  have hzero (hc : c ≠ 0) :
      Tendsto (fun k => (P k).toMeasure.real {w | Yn k w = 0}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hYtail (dist 0 c) (dist_pos.mpr (Ne.symm hc))) ?_ ?_
    · exact fun _ => ENNReal.toReal_nonneg
    · intro k
      change ((P k).toMeasure {w | Yn k w = 0}).toReal ≤
        ((P k).toMeasure {w | dist 0 c ≤ dist (Yn k w) c}).toReal
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (by
        intro w hw
        change Yn k w = 0 at hw
        change dist 0 c ≤ dist (Yn k w) c
        rw [hw]))
  let μs : Measure (∀ k, Ω k) := Measure.infinitePi (fun k => (P k).toMeasure)
  let μ : Measure ((∀ k, Ω k) × Ωlim) := μs.prod Plim.toMeasure
  letI : IsProbabilityMeasure μs := by dsimp [μs]; infer_instance
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let π (k : ℕ) (w : (∀ k, Ω k) × Ωlim) := w.1 k
  have hπ (k : ℕ) : MeasurePreserving (π k) μ (P k).toMeasure := by
    exact (measurePreserving_eval_infinitePi (fun j => (P j).toMeasure) k).comp
      measurePreserving_fst
  have hlim : MeasurePreserving (Prod.snd : ((∀ k, Ω k) × Ωlim) → Ωlim)
      μ Plim.toMeasure := measurePreserving_snd
  have hπmeas (k : ℕ) {f : Ω k → ℝ} (hf : AEMeasurable f (P k).toMeasure) :
      AEMeasurable (f ∘ π k) μ := by
    have h : AEMeasurable f (Measure.map (π k) μ) := by rw [(hπ k).map_eq]; exact hf
    exact h.comp_aemeasurable (hπ k).measurable.aemeasurable
  have hlimmeas {f : Ωlim → ℝ} (hf : AEMeasurable f Plim.toMeasure) :
      AEMeasurable (f ∘ Prod.snd) μ := by
    have h : AEMeasurable f (Measure.map Prod.snd μ) := by rw [hlim.map_eq]; exact hf
    exact h.comp_aemeasurable hlim.measurable.aemeasurable
  have hπlaw (k : ℕ) {f : Ω k → ℝ} (hf : AEMeasurable f (P k).toMeasure) :
      Measure.map (f ∘ π k) μ = Measure.map f (P k).toMeasure := by
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply_of_aemeasurable (hπmeas k hf) hs,
      Measure.map_apply_of_aemeasurable hf hs]
    exact (hπ k).measure_preimage (hf.nullMeasurableSet_preimage hs)
  have hlimlaw {f : Ωlim → ℝ} (hf : AEMeasurable f Plim.toMeasure) :
      Measure.map (f ∘ Prod.snd) μ = Measure.map f Plim.toMeasure := by
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply_of_aemeasurable (hlimmeas hf) hs,
      Measure.map_apply_of_aemeasurable hf hs]
    exact hlim.measure_preimage (hf.nullMeasurableSet_preimage hs)
  have hXd : TendstoInDistribution (fun k => Xn k ∘ π k) atTop (X ∘ Prod.snd) μ := by
    refine ⟨fun k => hπmeas k (hXn k), hlimmeas hX, ?_⟩
    convert hXlim using 2
    · rename_i k
      apply ProbabilityMeasure.toMeasure_injective
      exact hπlaw k (hXn k)
    · apply ProbabilityMeasure.toMeasure_injective
      exact hlimlaw hX
  have hYm : TendstoInMeasure μ (fun k => Yn k ∘ π k) atTop (fun _ => c) := by
    refine tendstoInMeasure_iff_measureReal_dist.mpr fun ε hε => ?_
    convert hYtail ε hε using 1
    funext k
    exact (hπ k).measureReal_preimage ((hYn k).nullMeasurableSet_preimage
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet)
  constructor
  · have hm := TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun xy : ℝ × ℝ => xy.2 * xy.1) (continuous_snd.mul continuous_fst)
      hXd hYm (fun k => hπmeas k (hYn k))
    convert hm.tendsto using 2
    · rename_i k
      apply ProbabilityMeasure.toMeasure_injective
      exact (hπlaw k ((hYn k).mul (hXn k))).symm
    · apply ProbabilityMeasure.toMeasure_injective
      exact (hlimlaw ((aemeasurable_const (b := c)).mul hX)).symm
  · intro hc
    refine ⟨hzero hc, ?_⟩
    · intro Q hQ hQeq
      let a : ℝ := |c| / 2
      have ha : 0 < a := by dsimp [a]; linarith [abs_pos.mpr hc]
      let g (xy : ℝ × ℝ) : ℝ := xy.1 * xy.2 / max (xy.2 * xy.2) (a * a)
      have hg : Continuous g := by
        refine (continuous_fst.mul continuous_snd).div
          ((continuous_snd.mul continuous_snd).max continuous_const) fun xy => ?_
        exact ne_of_gt ((mul_pos ha ha).trans_le (le_max_right _ _))
      have hgood (y : ℝ) (hy : dist y c < a) : y ≠ 0 ∧ ∀ x : ℝ, g (x, y) = x / y := by
        have htri : |c| ≤ |y| + dist y c := by
          simpa [Real.dist_eq] using dist_triangle (0 : ℝ) y c
        have hay : a ≤ |y| := by
          dsimp [a] at hy ⊢
          linarith
        have hy0 : y ≠ 0 := by
          intro he
          simp [he] at hay
          exact (not_lt_of_ge hay) ha
        refine ⟨hy0, fun x => ?_⟩
        have hsq : a * a ≤ y * y := by
          rw [← abs_mul_abs_self y]
          exact mul_le_mul hay hay ha.le (ha.le.trans hay)
        change x * y / max (y * y) (a * a) = x / y
        rw [max_eq_left hsq]
        field_simp [hy0]
      let R (k : ℕ) (w : (∀ j, Ω j) × Ωlim) := g (Xn k (π k w), Yn k (π k w))
      let L (w : (∀ j, Ω j) × Ωlim) := g (X w.2, c)
      have hRd : TendstoInDistribution R atTop L μ :=
        TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const
          (g := g) hg hXd hYm (fun k => hπmeas k (hYn k))
      let D (k : ℕ) (w : (∀ j, Ω j) × Ωlim) := Q k (π k w) - R k w
      have hDa (k : ℕ) : AEMeasurable (D k) μ :=
        (hπmeas k (hQ k)).sub (hRd.forall_aemeasurable k)
      have hDm : TendstoInMeasure μ D atTop (fun _ => 0) := by
        refine tendstoInMeasure_iff_measureReal_dist.mpr fun ε hε => ?_
        have ht := tendstoInMeasure_iff_measureReal_dist.mp hYm a ha
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
        · exact fun _ => ENNReal.toReal_nonneg
        · intro k
          change (μ {w | ε ≤ dist (D k w) 0}).toReal ≤
            (μ {w | a ≤ dist (Yn k (π k w)) c}).toReal
          apply ENNReal.toReal_mono (measure_ne_top _ _)
          apply measure_mono_ae
          filter_upwards [(hπ k).quasiMeasurePreserving.ae (hQeq k)] with w hw hD
          change ε ≤ dist (D k w) 0 at hD
          change a ≤ dist (Yn k (π k w)) c
          by_contra! hy
          have h := hgood (Yn k (π k w)) hy
          have he : D k w = 0 := by
            change Q k (π k w) - g (Xn k (π k w), Yn k (π k w)) = 0
            rw [hw h.1, h.2, sub_self]
          simp [he, not_le.mpr hε] at hD
      have hsum := hRd.add_of_tendstoInMeasure_const hDm hDa
      have hfun : (fun k w => R k w + D k w) = (fun k => Q k ∘ π k) := by
        funext k w
        change R k w + (Q k (π k w) - R k w) = Q k (π k w)
        ring
      have hL : (fun w => L w + (0 : ℝ)) = (fun w : (∀ j, Ω j) × Ωlim => X w.2 / c) := by
        funext w
        simp only [add_zero]
        exact (hgood c (by simpa using ha)).2 (X w.2)
      change TendstoInDistribution (fun k w => R k w + D k w) atTop
        (fun w => L w + (0 : ℝ)) μ at hsum
      rw [hfun, hL] at hsum
      convert hsum.tendsto using 2
      · rename_i k
        apply ProbabilityMeasure.toMeasure_injective
        exact (hπlaw k (hQ k)).symm
      · apply ProbabilityMeasure.toMeasure_injective
        exact (hlimlaw (hX.div (aemeasurable_const (b := c)))).symm
  /- @proof-region region.external.2e50ff7f0d6534db67f94e33484d2c8f end -/

end

end Statlib.Imported

