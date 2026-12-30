import Lean
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Vocabulary
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Base

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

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
theorem statopia_math_node_214896958_279bc79e : ∀ {Ω : Type*} [ambient : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (G : ℕ → MeasurableSpace Ω) (hG : ∀ j : ℕ, G j ≤ ambient)
    (hmono : Monotone G),
    (∀ (Y : Ω → ℝ), Measurable Y → ∀ hY : MemLp Y 2 P,
      Tendsto
        (fun j : ℕ => (↑(condExpL2 ℝ ℝ (μ := P) (hG j) (hY.toLp Y)) : Lp ℝ 2 P))
        atTop
        (𝓝 (↑(condExpL2 ℝ ℝ (μ := P) (iSup_le hG) (hY.toLp Y)) : Lp ℝ 2 P))) ∧
    (∀ (d : ℕ) (Y : Ω → Vec d), Measurable Y → ∀ hY : MemLp Y 2 P,
      Tendsto
        (fun j : ℕ => (↑(condExpL2 (Vec d) ℝ (μ := P) (hG j) (hY.toLp Y)) : Lp (Vec d) 2 P))
        atTop
        (𝓝 (↑(condExpL2 (Vec d) ℝ (μ := P) (iSup_le hG) (hY.toLp Y)) : Lp (Vec d) 2 P))) := by
  /- @proof-region region.external.a42e21f3f90ac9f77ddeb157e1255d7b begin -/
  intro Ω ambient P hP G hG hmono
  classical
  have convergence (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [CompleteSpace E] (x : Lp E 2 P) :
      Tendsto (fun j : ℕ => (condExpL2 E ℝ (μ := P) (hG j) x : Lp E 2 P))
        atTop (𝓝 (condExpL2 E ℝ (μ := P) (iSup_le hG) x : Lp E 2 P)) := by
    let H : ℕ → Submodule ℝ (Lp E 2 P) := fun j => lpMeas E ℝ (G j) 2 P
    let K : Submodule ℝ (Lp E 2 P) := lpMeas E ℝ (⨆ j, G j) 2 P
    have hsub {a b : MeasurableSpace Ω} (hab : a ≤ b) :
        @lpMeas Ω E ℝ _ _ _ a ambient 2 P ≤ @lpMeas Ω E ℝ _ _ _ b ambient 2 P := by
      intro f hf
      rw [mem_lpMeas_iff_aestronglyMeasurable] at hf ⊢
      exact AEStronglyMeasurable.mono hab hf
    have hH : Monotone H := fun _ _ hij => hsub (hmono hij)
    have hHK : ∀ j, H j ≤ K := fun j => hsub (le_iSup G j)
    let M := (⨆ j, H j).topologicalClosure
    let S := ⨆ j, G j
    have hS : S ≤ ambient := iSup_le hG
    let A : Set (Set Ω) := ⋃ j, {s | @MeasurableSet Ω (G j) s}
    have hAmem (s : Set Ω) : s ∈ A ↔ ∃ j, @MeasurableSet Ω (G j) s := by
      simp [A]
    have hA : IsSetAlgebra A := by
      constructor
      · exact (hAmem _).mpr ⟨0, @MeasurableSet.empty Ω (G 0)⟩
      · intro s hs
        obtain ⟨j, hj⟩ := (hAmem s).mp hs
        exact (hAmem _).mpr ⟨j, hj.compl⟩
      · intro s t hs ht
        obtain ⟨j, hj⟩ := (hAmem s).mp hs
        obtain ⟨k, hk⟩ := (hAmem t).mp ht
        exact (hAmem _).mpr ⟨max j k,
          (hmono (le_max_left j k) s hj).union (hmono (le_max_right j k) t hk)⟩
    have hgen : S = MeasurableSpace.generateFrom A :=
      (MeasurableSpace.generateFrom_iUnion_measurableSet G).symm
    have hind (s : Set Ω) (hs : @MeasurableSet Ω S s) (c : E) :
        indicatorConstLp 2 (hS s hs) (measure_ne_top P s) c ∈ M := by
      letI : IsFiniteMeasure (P.trim hS) := isFiniteMeasure_trim hS
      have hA' := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (P.trim hS) hA hgen
      change indicatorConstLp 2 (hS s hs) (measure_ne_top P s) c ∈
        closure (↑(⨆ j, H j) : Set (Lp E 2 P))
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ≥0∞, a < ENNReal.ofReal δ →
          (‖c‖ₑ * a ^ (1 / (2 : ℝ≥0∞).toReal)).toReal < ε := by
        let q : ℝ := 1 / (2 : ℝ≥0∞).toReal
        have hq : 0 < q := by norm_num [q]
        let B : ℝ → ℝ≥0∞ := fun r => ‖c‖ₑ * ENNReal.ofReal r ^ q
        have hB : Continuous B :=
          (ENNReal.continuous_const_mul (a := ‖c‖ₑ) enorm_ne_top).comp
            (ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal)
        have hB0 : B 0 = 0 := by simp [B, ENNReal.zero_rpow_of_pos hq]
        have hcont : ContinuousAt (fun r => (B r).toReal) 0 :=
          (ENNReal.continuousAt_toReal (by rw [hB0]; simp)).comp hB.continuousAt
        obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hcont ε hε
        refine ⟨δ, hδ, fun a ha => ?_⟩
        have hatop : a ≠ ⊤ := ne_top_of_lt ha
        have halt : a.toReal < δ := by
          simpa only [ENNReal.toReal_ofReal hδ.le] using
            (ENNReal.toReal_lt_toReal hatop ENNReal.ofReal_ne_top).mpr ha
        have hd : dist a.toReal 0 < δ := by
          simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using halt
        simpa [B, q, hB0, Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hatop] using hb hd
      obtain ⟨δ, hδpos, hδbound⟩ := hδ
      obtain ⟨t, ht, hst⟩ := hA'.approx s hs (measure_ne_top (P.trim hS) s) δ hδpos
      obtain ⟨j, hj⟩ := (hAmem t).mp ht
      let v : Lp E 2 P := indicatorConstLp 2 (hG j t hj) (measure_ne_top P t) c
      refine ⟨v, le_iSup H j ?_, ?_⟩
      · change v ∈ H j
        dsimp only [H]
        rw [mem_lpMeas_iff_aestronglyMeasurable]
        have hc : @StronglyMeasurable Ω E _ (G j) (fun _ => c) := stronglyMeasurable_const
        exact (hc.indicator hj).aestronglyMeasurable.congr (indicatorConstLp_coeFn.symm)
      · rw [dist_eq_norm, Lp.norm_def]
        have htS : @MeasurableSet Ω S t := le_iSup G j t hj
        have hstS : @MeasurableSet Ω S (symmDiff s t) := hs.symmDiff htS
        rw [trim_measurableSet_eq hS hstS] at hst
        have he : eLpNorm (⇑(↑(indicatorConstLp 2 (hS s hs) (measure_ne_top P s) c - v) : Ω →₂[P] E)) 2 P =
            eLpNorm ((symmDiff s t).indicator (fun _ => c)) 2 P := by
          apply eLpNorm_congr_norm_ae
          have h₁ := Lp.coeFn_sub (indicatorConstLp 2 (hS s hs) (measure_ne_top P s) c) v
          have h₂ : (↑(indicatorConstLp 2 (hS s hs) (measure_ne_top P s) c) : Ω →₂[P] E) =ᵐ[P]
              s.indicator (fun _ => c) := indicatorConstLp_coeFn
          have h₃ : (↑v : Ω →₂[P] E) =ᵐ[P] t.indicator (fun _ => c) := indicatorConstLp_coeFn
          filter_upwards [h₁, h₂, h₃] with a ha₁ ha₂ ha₃
          rw [ha₁]
          change ‖(indicatorConstLp 2 (hS s hs) (measure_ne_top P s) c : Lp E 2 P) a - v a‖ = _
          rw [ha₂, ha₃]
          by_cases ha : a ∈ s <;> by_cases hb : a ∈ t <;>
            simp [Set.indicator, Set.mem_symmDiff, ha, hb]
        rw [he, eLpNorm_indicator_const (hS _ hstS) (by norm_num) (by norm_num)]
        exact hδbound _ hst
    have hdense : K ≤ M := by
      let e := (lpMeasToLpTrimLie E ℝ 2 P hS).symm
      have hall (f : Lp E 2 (P.trim hS)) : (e f : Lp E 2 P) ∈ M := by
        refine @Lp.induction Ω E S _ 2 (P.trim hS) _ (by norm_num) (fun f => (e f : Lp E 2 P) ∈ M) ?_ ?_ ?_ f
        · intro c s hs hμs
          change (e (indicatorConstLp 2 hs hμs.ne c) : Lp E 2 P) ∈ M
          dsimp only [e]
          rw [lpMeasToLpTrimLie_symm_indicator]
          exact hind s hs c
        · intro f g hf hg _ hfM hgM
          rw [map_add]
          exact M.add_mem hfM hgM
        · exact (Submodule.isClosed_topologicalClosure (⨆ j, H j)).preimage
            (continuous_subtype_val.comp e.continuous)
      intro f hf
      simpa only [e, LinearIsometryEquiv.symm_apply_apply] using
        hall (lpMeasToLpTrimLie E ℝ 2 P hS ⟨f, hf⟩)
    letI (j : ℕ) : (H j).HasOrthogonalProjection := by
      dsimp [H]
      letI : Fact (G j ≤ ambient) := ⟨hG j⟩
      infer_instance
    letI : K.HasOrthogonalProjection := by
      dsimp [K]
      letI : Fact ((⨆ j, G j) ≤ ambient) := ⟨iSup_le hG⟩
      infer_instance
    change Tendsto (fun j => (H j).starProjection x) atTop (𝓝 (K.starProjection x))
    let z := K.starProjection x
    have hz : z ∈ K := (K.orthogonalProjection x).property
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hz' : z ∈ closure (↑(⨆ j, H j) : Set (Lp E 2 P)) := hdense hz
    obtain ⟨v, hv, hd⟩ := Metric.mem_closure_iff.mp hz' (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := (Submodule.mem_iSup_of_directed H hH.directed_le).mp hv
    refine ⟨N, fun n hn => ?_⟩
    have hnv : (H n).starProjection v = v := Submodule.starProjection_eq_self_iff.mpr (hH hn hN)
    have hnx : (H n).starProjection z = (H n).starProjection x :=
      DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le (hHK n)) x
    have hc : dist ((H n).starProjection z) v ≤ dist z v := by
      calc
        dist ((H n).starProjection z) v = ‖(H n).starProjection (z - v)‖ := by
          rw [map_sub, hnv, dist_eq_norm]
        _ ≤ dist z v := by
          simpa only [one_mul, dist_eq_norm] using
            ((H n).starProjection.le_of_opNorm_le (H n).starProjection_norm_le (z - v))
    rw [← hnx]
    calc
      dist ((H n).starProjection z) z ≤ dist ((H n).starProjection z) v + dist v z :=
        dist_triangle _ _ _
      _ < ε := by rw [dist_comm v z]; linarith
  constructor
  · intro Y _ hY
    exact convergence ℝ (hY.toLp Y)
  · intro d Y _ hY
    exact convergence (Vec d) (hY.toLp Y)
  /- @proof-region region.external.a42e21f3f90ac9f77ddeb157e1255d7b end -/

end Statlib.Imported

