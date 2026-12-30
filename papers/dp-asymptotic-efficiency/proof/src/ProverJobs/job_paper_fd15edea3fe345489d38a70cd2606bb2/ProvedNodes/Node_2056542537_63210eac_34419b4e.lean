import Lean
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Vocabulary
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Base
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.ExternalNodes.Node_5ed0c398f45b4239b0ba
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.ExternalNodes.Node_7f68e9380c574d74be1e

namespace PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2


open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants
open EndpointConstants

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants

set_option autoImplicit false in
theorem compact_profile_limit_63210eac : ∀ {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace Z] [CompactSpace Z] [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z]
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (Kseq : ℕ → Kernel E Z)
    (hMarkov : ∀ n : ℕ, IsMarkovKernel (Kseq n))
    (hProfile : ∀ (n : ℕ) (x y : E) (A : Set Z), MeasurableSet A →
      Kseq n x A ≤ ENNReal.ofReal (Real.exp (kappa * ‖x - y‖)) * Kseq n y A +
        ENNReal.ofReal ((1 - kappa) * EndpointConstants.phi kappa ‖x - y‖)),
    ∃ (subseq : ℕ → ℕ) (K : Kernel E Z) (hK : IsMarkovKernel K),
      StrictMono subseq ∧
      (∀ (x y : E) (A : Set Z), MeasurableSet A →
        K x A ≤ ENNReal.ofReal (Real.exp (kappa * ‖x - y‖)) * K y A +
          ENNReal.ofReal ((1 - kappa) * EndpointConstants.phi kappa ‖x - y‖)) ∧
      (∀ x : E,
        Tendsto (fun j : ℕ =>
          (⟨Kseq (subseq j) x, (hMarkov (subseq j)).isProbabilityMeasure x⟩ :
            ProbabilityMeasure Z)) atTop
          (@nhds (ProbabilityMeasure Z) _ ⟨K x, hK.isProbabilityMeasure x⟩)) := by
  /- @proof-region region.target-node.session.4b3089a4e750b2f8 begin -/
  intro E Z _ _ _ _ _ _ _ _ _ _ _ kappa hkappa Kseq hMarkov hProfile
  let P (n : ℕ) (x : E) : ProbabilityMeasure Z :=
    ⟨Kseq n x, (hMarkov n).isProbabilityMeasure x⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  have hdiag : ∃ (L : ℕ → ProbabilityMeasure Z) (s : ℕ → ℕ),
      StrictMono s ∧ ∀ i, Tendsto (fun j => P (s j) (d i)) atTop (𝓝 (L i)) := by
    obtain ⟨L, s, hs, hLs⟩ := SeqCompactSpace.tendsto_subseq
      (fun n (i : ℕ) => P n (d i))
    exact ⟨L, s, hs, fun i => hLs.apply_nhds i⟩
  obtain ⟨L, s, hs, hLs⟩ := hdiag
  let c (r : ℝ) := Real.exp (kappa * r)
  let b (r : ℝ) := (1 - kappa) * EndpointConstants.phi kappa r
  have hc : Continuous c := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hb : Continuous b := by
    by_cases h : kappa = 0
    · simpa [b, EndpointConstants.phi, h] using (continuous_id : Continuous (id : ℝ → ℝ))
    · simpa [b, c, EndpointConstants.phi, h] using
        (continuous_const (y := (1 - kappa))).mul ((hc.sub continuous_const).div_const kappa :
          Continuous (fun r => (c r - 1) / kappa))
  have hc0 : c 0 = 1 := by simp [c]
  have hb0 : b 0 = 0 := by simp [b, EndpointConstants.phi]
  have hc1 (r : ℝ) (hr : 0 ≤ r) : 1 ≤ c r := Real.one_le_exp (mul_nonneg hkappa.1 hr)
  have hbpos (r : ℝ) (hr : 0 ≤ r) : 0 ≤ b r := by
    unfold b
    apply mul_nonneg (sub_nonneg.mpr hkappa.2)
    by_cases h : kappa = 0
    · simpa [EndpointConstants.phi, h] using hr
    · rw [EndpointConstants.phi, if_neg h]
      exact div_nonneg (sub_nonneg.mpr (hc1 r hr)) hkappa.1
  have ennreal_iff (p q : ProbabilityMeasure Z) (A : Set Z) (r : ℝ) (hr : 0 ≤ r) :
      (p : Measure Z) A ≤ ENNReal.ofReal (c r) * (q : Measure Z) A + ENNReal.ofReal (b r) ↔
      (p : Measure Z).real A ≤ c r * (q : Measure Z).real A + b r := by
    have hcr : 0 ≤ c r := le_trans zero_le_one (hc1 r hr)
    have hbr := hbpos r hr
    have hp := measure_ne_top (p : Measure Z) A
    have hq := measure_ne_top (q : Measure Z) A
    change _ ↔ ((p : Measure Z) A).toReal ≤ c r * ((q : Measure Z) A).toReal + b r
    constructor
    · intro h
      have hh := ENNReal.toReal_mono (b := ENNReal.ofReal (c r) * (q : Measure Z) A +
        ENNReal.ofReal (b r)) (by finiteness) h
      rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hcr, ENNReal.toReal_ofReal hbr] at hh
    · intro h
      have hh := ENNReal.ofReal_le_ofReal h
      rwa [ENNReal.ofReal_toReal hp, ENNReal.ofReal_add (by positivity) hbr,
        ENNReal.ofReal_mul hcr, ENNReal.ofReal_toReal hq] at hh
  have hlim (u : ℕ → ℕ) (x y : E) (p q : ProbabilityMeasure Z)
      (hp : Tendsto (fun j => P (u j) x) atTop (𝓝 p))
      (hq : Tendsto (fun j => P (u j) y) atTop (𝓝 q)) :
      ∀ (A : Set Z), MeasurableSet A →
        (p : Measure Z).real A ≤ c ‖x - y‖ * (q : Measure Z).real A + b ‖x - y‖ := by
    exact PaperProofTasks.job_paper_aa287005286d4281ab8cc578f24831df.Statlib.Imported.paper_aa287005286d4281ab8cc578f24831df
      _ _ p q (fun _ => c ‖x - y‖) (fun _ => b ‖x - y‖) _ _ hp hq
      (fun _ => hc1 _ (norm_nonneg _)) (fun _ => hbpos _ (norm_nonneg _))
      (hc1 _ (norm_nonneg _)) (hbpos _ (norm_nonneg _)) tendsto_const_nhds tendsto_const_nhds
      (fun j A hA => (ennreal_iff (P (u j) x) (P (u j) y) A _ (norm_nonneg _)).mp
        (hProfile (u j) x y A hA))
  have huniq (x : E) (p q : ProbabilityMeasure Z) (v w : ℕ → ℕ)
      (hv : StrictMono v) (hw : StrictMono w)
      (hp : Tendsto (fun j => P (s (v j)) x) atTop (𝓝 p))
      (hq : Tendsto (fun j => P (s (w j)) x) atTop (𝓝 q)) : p = q := by
    have hbound (p₁ p₂ : ProbabilityMeasure Z) (v₁ v₂ : ℕ → ℕ)
        (hv₁ : StrictMono v₁) (hv₂ : StrictMono v₂)
        (hp₁ : Tendsto (fun j => P (s (v₁ j)) x) atTop (𝓝 p₁))
        (hp₂ : Tendsto (fun j => P (s (v₂ j)) x) atTop (𝓝 p₂))
        (A : Set Z) (hA : MeasurableSet A) : (p₁ : Measure Z).real A ≤ (p₂ : Measure Z).real A := by
      let F (y : E) := c ‖x - y‖ *
        (c ‖y - x‖ * (p₂ : Measure Z).real A + b ‖y - x‖) + b ‖x - y‖
      have hxy : Continuous (fun y : E => ‖x - y‖) :=
        continuous_norm.comp (continuous_const.sub continuous_id)
      have hyx : Continuous (fun y : E => ‖y - x‖) :=
        continuous_norm.comp (continuous_id.sub continuous_const)
      have hF : Continuous F :=
        ((hc.comp hxy).mul (((hc.comp hyx).mul continuous_const).add (hb.comp hyx))).add (hb.comp hxy)
      have hle : (p₁ : Measure Z).real A ≤ F x := by
        refine hd.induction_on (p := fun y => (p₁ : Measure Z).real A ≤ F y) x
          (isClosed_le continuous_const hF) ?_
        intro i
        have h1 := hlim (s ∘ v₁) x (d i) p₁ (L i) hp₁ ((hLs i).comp hv₁.tendsto_atTop) A hA
        have h2 := hlim (s ∘ v₂) (d i) x (L i) p₂ ((hLs i).comp hv₂.tendsto_atTop) hp₂ A hA
        exact h1.trans (add_le_add
          (mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one (hc1 ‖x - d i‖ (norm_nonneg _)))) le_rfl)
      simpa [F, hc0, hb0] using hle
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext
    intro A hA
    have heq := le_antisymm (hbound p q v w hv hw hp hq A hA)
      (hbound q p w v hw hv hq hp A hA)
    simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top (p : Measure Z) A),
      ENNReal.ofReal_toReal (measure_ne_top (q : Measure Z) A)] using congrArg ENNReal.ofReal heq
  have hpoint (x : E) : ∃ p : ProbabilityMeasure Z,
      Tendsto (fun j => P (s j) x) atTop (𝓝 p) := by
    obtain ⟨p, v, hv, hp⟩ := SeqCompactSpace.tendsto_subseq (fun j => P (s j) x)
    refine ⟨p, Filter.tendsto_def.mpr ?_⟩
    intro U hU
    obtain ⟨O, hOU, hO, hpO⟩ := mem_nhds_iff.mp hU
    suffices h : ∀ᶠ j in atTop, P (s j) x ∈ O from h.mono (fun j hj => hOU hj)
    by_contra h
    have hf : ∃ᶠ j in atTop, P (s j) x ∉ O := by simpa [Filter.Frequently] using h
    obtain ⟨w, hw, hwO⟩ := Filter.extraction_of_frequently_atTop hf
    obtain ⟨q, a, ha, hq⟩ := SeqCompactSpace.tendsto_subseq (fun j => P (s (w j)) x)
    have heq : p = q := huniq x p q v (w ∘ a) hv (hw.comp ha) hp hq
    have hqO : q ∈ Oᶜ := hO.isClosed_compl.mem_of_tendsto hq
      (Filter.Eventually.of_forall fun j => hwO (a j))
    exact hqO (heq ▸ hpO)
  choose Q hQ using hpoint
  have hQprofile (x y : E) (A : Set Z) (hA : MeasurableSet A) :
      (Q x : Measure Z).real A ≤ c ‖x - y‖ * (Q y : Measure Z).real A + b ‖x - y‖ :=
    hlim s x y (Q x) (Q y) (hQ x) (hQ y) A hA
  have hQcontinuous (A : Set Z) (hA : MeasurableSet A) :
      Continuous (fun x => (Q x : Measure Z).real A) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let T (a : ℝ) (y : E) := c ‖y - x‖ * a + b ‖y - x‖
    have hT (a : ℝ) : Continuous (T a) := by
      have hn : Continuous (fun y : E => ‖y - x‖) :=
        continuous_norm.comp (continuous_id.sub continuous_const)
      exact ((hc.comp hn).mul continuous_const).add (hb.comp hn)
    have hTx (a : ℝ) : T a x = a := by simp [T, hc0, hb0]
    have hTlim (a : ℝ) : Tendsto (T a) (𝓝 x) (𝓝 a) := by
      have ht : Tendsto (T a) (𝓝 x) (𝓝 (T a x)) := (hT a).continuousAt
      rwa [hTx a] at ht
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have he := (tendsto_order.mp (hTlim a)).2 _ ha
      filter_upwards [he] with y hy
      by_contra! hya
      have hle : (Q x : Measure Z).real A ≤ T a y := by
        have h := hQprofile x y A hA
        rw [norm_sub_rev x y] at h
        exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hya
          (le_trans zero_le_one (hc1 _ (norm_nonneg _)))) le_rfl)
      exact (not_lt_of_ge hle) hy
    · intro a ha
      have he := (tendsto_order.mp (hTlim ((Q x : Measure Z).real A))).2 a ha
      filter_upwards [he] with y hy
      exact (hQprofile y x A hA).trans_lt hy
  have hQmeas : Measurable (fun x => (Q x : Measure Z)) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hm := ENNReal.measurable_ofReal.comp (hQcontinuous A hA).measurable
    have heq : (fun x => ENNReal.ofReal ((Q x : Measure Z).real A)) =
        (fun x => (Q x : Measure Z) A) := by
      funext x
      exact ENNReal.ofReal_toReal (measure_ne_top (Q x : Measure Z) A)
    exact heq ▸ hm
  let K : Kernel E Z := ⟨fun x => (Q x : Measure Z), hQmeas⟩
  have hK : IsMarkovKernel K := ⟨fun x =>
    ProbabilityMeasure.instIsProbabilityMeasureToMeasure (Q x)⟩
  refine ⟨s, K, hK, hs, ?_, ?_⟩
  · intro x y A hA
    exact (ennreal_iff (Q x) (Q y) A _ (norm_nonneg _)).mpr (hQprofile x y A hA)
  · intro x
    exact hQ x
  /- @proof-region region.target-node.session.4b3089a4e750b2f8 end -/

end Statlib.Imported

