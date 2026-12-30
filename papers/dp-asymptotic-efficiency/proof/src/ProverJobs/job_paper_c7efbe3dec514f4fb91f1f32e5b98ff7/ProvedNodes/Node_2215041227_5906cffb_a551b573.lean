import Lean
import ProverJobs.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Vocabulary
import ProverJobs.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Base

namespace PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ModelDirectionLimits then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ModelDirectionLimits))
open _root_.PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Statlib.Imported.ModelDirectionLimits
open ModelDirectionLimits

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ModelDirectionLimits then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ModelDirectionLimits))
open _root_.PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Statlib.Imported.ModelDirectionLimits

set_option autoImplicit false in
theorem weak_profile_closure_5906cffb : ∀ {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (Lseq Rseq : ℕ → Measure Y) (L R : Measure Y)
    (hLseq : ∀ j : ℕ, IsProbabilityMeasure (Lseq j))
    (hRseq : ∀ j : ℕ, IsProbabilityMeasure (Rseq j))
    [IsProbabilityMeasure L] [IsProbabilityMeasure R]
    (hL : WeaklyConverges Lseq L) (hR : WeaklyConverges Rseq R)
    (cseq bseq : ℕ → ℝ) (c b : ℝ)
    (hcseq : ∀ j : ℕ, 1 ≤ cseq j) (hbseq : ∀ j : ℕ, 0 ≤ bseq j)
    (hc : Tendsto cseq atTop (𝓝 c)) (hb : Tendsto bseq atTop (𝓝 b))
    (hcomparison : ∀ᶠ j : ℕ in atTop, ∀ A : Set Y, MeasurableSet A →
      Lseq j A ≤ ENNReal.ofReal (cseq j) * Rseq j A + ENNReal.ofReal (bseq j)),
    ∀ A : Set Y, MeasurableSet A →
      L A ≤ ENNReal.ofReal c * R A + ENNReal.ofReal b := by
  /- @proof-region region.target-node.session.e41bccd359887817 begin -/
  intro Y _ _ _ _ _ Lseq Rseq L R hLseq hRseq _ _ hL hR cseq bseq c b
    hcseq hbseq hc hb hcomparison
  let LP : ℕ → ProbabilityMeasure Y := fun j => ⟨Lseq j, hLseq j⟩
  let RP : ℕ → ProbabilityMeasure Y := fun j => ⟨Rseq j, hRseq j⟩
  let L₀ : ProbabilityMeasure Y := ⟨L, inferInstance⟩
  let R₀ : ProbabilityMeasure Y := ⟨R, inferInstance⟩
  have hLP : Tendsto LP atTop (𝓝 L₀) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hL
  have hRP : Tendsto RP atTop (𝓝 R₀) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hR
  have hOpen (G : Set Y) (hG : IsOpen G) :
      L G ≤ liminf (fun j => Lseq j G) atTop :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hLP hG
  have hClosed (F : Set Y) (hF : IsClosed F) :
      limsup (fun j => Rseq j F) atTop ≤ R F :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hRP hF
  have hBridge (G : Set Y) (hG : IsOpen G) (F : Set Y) (hF : IsClosed F)
      (hGF : G ⊆ F) (r : ℝ≥0∞) (hr : R F < r) (hrt : r ≠ ⊤) :
      L G ≤ ENNReal.ofReal c * r + ENNReal.ofReal b := by
    have hRr : ∀ᶠ j in atTop, Rseq j F < r :=
      eventually_lt_of_limsup_lt ((hClosed F hF).trans_lt hr)
        (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    have htC : Tendsto (fun j => ENNReal.ofReal (cseq j)) atTop (𝓝 (ENNReal.ofReal c)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc
    have htB : Tendsto (fun j => ENNReal.ofReal (bseq j)) atTop (𝓝 (ENNReal.ofReal b)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hb
    have ht : Tendsto (fun j => ENNReal.ofReal (cseq j) * r + ENNReal.ofReal (bseq j))
        atTop (𝓝 (ENNReal.ofReal c * r + ENNReal.ofReal b)) :=
      (ENNReal.Tendsto.mul htC (Or.inr hrt) tendsto_const_nhds
        (Or.inr ENNReal.ofReal_ne_top)).add htB
    by_contra! hn
    obtain ⟨z, hz₁, hz₂⟩ := exists_between hn
    have hlarge : ∀ᶠ j in atTop,
        ENNReal.ofReal (cseq j) * r + ENNReal.ofReal (bseq j) < Lseq j G := by
      have hzL : ∀ᶠ j in atTop, z < Lseq j G :=
        eventually_lt_of_lt_liminf (hz₂.trans_le (hOpen G hG))
          (isBoundedUnder_of ⟨0, fun _ => zero_le _⟩)
      have hzR : ∀ᶠ j in atTop,
          ENNReal.ofReal (cseq j) * r + ENNReal.ofReal (bseq j) < z :=
        ht.eventually_lt tendsto_const_nhds hz₁
      filter_upwards [hzL, hzR] with j hjL hjR using hjR.trans hjL
    have hsmall : ∀ᶠ j in atTop,
        Lseq j G ≤ ENNReal.ofReal (cseq j) * r + ENNReal.ofReal (bseq j) := by
      filter_upwards [hcomparison, hRr] with j hj hjr
      exact (hj G hG.measurableSet).trans
        (add_le_add (mul_le_mul_right ((measure_mono hGF).trans hjr.le) _) le_rfl)
    obtain ⟨j, hjbig, hjsmall⟩ := (hlarge.and hsmall).exists
    exact (not_lt_of_ge hjsmall) hjbig
  have hClosedComparison (F : Set Y) (hF : IsClosed F) :
      L F ≤ ENNReal.ofReal c * R F + ENNReal.ofReal b := by
    let x := (R F).toReal
    have hx : ENNReal.ofReal x = R F := ENNReal.ofReal_toReal (measure_lt_top R F).ne
    letI : NeBot (𝓝[Set.Ioi x] x) := nhdsWithin_Ioi_neBot le_rfl
    have htR : Tendsto ENNReal.ofReal (𝓝[Set.Ioi x] x) (𝓝 (R F)) := by
      rw [← hx]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht : Tendsto (fun t : ℝ => ENNReal.ofReal c * ENNReal.ofReal t + ENNReal.ofReal b)
        (𝓝[Set.Ioi x] x) (𝓝 (ENNReal.ofReal c * R F + ENNReal.ofReal b)) :=
      (ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr (measure_lt_top R F).ne) htR
        (Or.inr ENNReal.ofReal_ne_top)).add tendsto_const_nhds
    apply ge_of_tendsto ht
    have hev : ∀ᶠ t in 𝓝[Set.Ioi x] x, t ∈ Set.Ioi x := self_mem_nhdsWithin
    filter_upwards [hev] with t hxt
    have hxnonneg : 0 ≤ x := ENNReal.toReal_nonneg
    have hr : R F < ENNReal.ofReal t := by
      rw [← hx, ENNReal.ofReal_lt_ofReal_iff (hxnonneg.trans_lt hxt)]
      exact hxt
    obtain ⟨U, hFU, hU, hRU⟩ :=
      Measure.OuterRegular.outerRegular (μ := R) hF.measurableSet _ hr
    obtain ⟨G, hG, hFG, hGU⟩ := normal_exists_closure_subset hF hU hFU
    exact (measure_mono hFG).trans
      (hBridge G hG (closure G) isClosed_closure subset_closure _
        ((measure_mono hGU).trans_lt hRU) ENNReal.ofReal_ne_top)
  intro A hA
  by_contra! hn
  obtain ⟨K, hKA, hK, hLK⟩ := Measure.InnerRegular.innerRegular (μ := L) hA _ hn
  exact (not_lt_of_ge ((hClosedComparison K hK.isClosed).trans
    (add_le_add (mul_le_mul_right (measure_mono hKA) _) le_rfl))) hLK
  /- @proof-region region.target-node.session.e41bccd359887817 end -/

end
end Statlib.Imported

