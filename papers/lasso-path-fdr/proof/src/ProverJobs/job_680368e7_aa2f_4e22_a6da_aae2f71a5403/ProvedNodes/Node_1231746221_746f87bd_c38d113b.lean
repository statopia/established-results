import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem iid_real_prefix_weak_and_second_moment_ae_746f87bd : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hSq : Integrable (fun x : ℝ => x ^ 2) ν),
    ∀ᵐ ω : ℕ → ℝ ∂(Measure.infinitePi (fun _ : ℕ => ν)),
      (∀ f : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun d : ℕ => (∑ j ∈ Finset.range d, f (ω j)) / (d : ℝ))
          atTop (𝓝 (∫ x, f x ∂ν))) ∧
      Tendsto (fun d : ℕ => (∑ j ∈ Finset.range d, (ω j) ^ 2) / (d : ℝ))
        atTop (𝓝 (∫ x, x ^ 2 ∂ν)) := by
  /- @proof-region region.target-node.session.a78331ffe0e63912 begin -/
  intro ν _ hSq
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  change ∀ᵐ ω : ℕ → ℝ ∂P, _
  have hLaw (i : ℕ) : IdentDistrib (fun ω : ℕ → ℝ => ω i) (id : ℝ → ℝ) P ν :=
    ⟨(measurable_pi_apply i).aemeasurable, (by fun_prop),
      (Measure.infinitePi_map_eval (fun _ : ℕ => ν) i).trans Measure.map_id.symm⟩
  have hSLL (g : ℝ → ℝ) (hg : Measurable g) (hi : Integrable g ν) :
      ∀ᵐ ω : ℕ → ℝ ∂P,
        Tendsto (fun d : ℕ => (∑ j ∈ Finset.range d, g (ω j)) / (d : ℝ))
          atTop (𝓝 (∫ x, g x ∂ν)) := by
    have hG (i : ℕ) : IdentDistrib (fun ω : ℕ → ℝ => g (ω i)) g P ν :=
      (hLaw i).comp hg
    have hInd : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => g (ω i)) P :=
      iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ : ℕ => g) (fun _ => hg)
    have h := strong_law_ae (μ := P) (fun (i : ℕ) (ω : ℕ → ℝ) => g (ω i))
      ((hG 0).symm.integrable_snd hi) (fun _ _ hij => hInd.indepFun hij)
      (fun i => (hG i).trans (hG 0).symm)
    rw [(hG 0).integral_eq] at h
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using h
  have hSqAE := hSLL (fun x => x ^ 2) (by fun_prop) hSq
  suffices hWeak : ∀ᵐ ω : ℕ → ℝ ∂P,
      ∀ f : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun d : ℕ => (∑ j ∈ Finset.range d, f (ω j)) / (d : ℝ))
          atTop (𝓝 (∫ x, f x ∂ν)) from hWeak.and hSqAE
  have hBasisAE : ∀ᵐ ω : ℕ → ℝ ∂P, ∀ q : ℚ × ℚ,
      Tendsto (fun d : ℕ => (∑ j ∈ Finset.range d,
        (Set.Ioo (q.1 : ℝ) (q.2 : ℝ)).indicator (fun _ => (1 : ℝ)) (ω j)) / (d : ℝ))
        atTop (𝓝 (∫ x, (Set.Ioo (q.1 : ℝ) (q.2 : ℝ)).indicator (fun _ => (1 : ℝ)) x ∂ν)) := by
    rw [MeasureTheory.ae_all_iff]
    intro q
    apply hSLL
    · exact measurable_const.indicator measurableSet_Ioo
    · exact (integrable_const (1 : ℝ)).indicator measurableSet_Ioo
  filter_upwards [hBasisAE] with ω hω
  let S : Set (Set ℝ) := Set.range (fun q : ℚ × ℚ => Set.Ioo (q.1 : ℝ) (q.2 : ℝ))
  have hPi : IsPiSystem S := by
    rintro _ ⟨⟨a,b⟩, rfl⟩ _ ⟨⟨c,d⟩, rfl⟩ _
    refine ⟨(max a c, min b d), ?_⟩
    rw [Set.Ioo_inter_Ioo]
    congr 1 <;> push_cast <;> rfl
  have hMeas : ∀ s ∈ S, MeasurableSet s := by
    rintro _ ⟨q, rfl⟩
    exact measurableSet_Ioo
  have hBasis (u : Set ℝ) (hu : IsOpen u) (x : ℝ) (hx : x ∈ u) :
      ∃ s ∈ S, s ∈ 𝓝 x ∧ s ⊆ u := by
    obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds hx)
    obtain ⟨a, hla, hax⟩ := exists_rat_btwn hlr.1
    obtain ⟨b, hxb, hbr⟩ := exists_rat_btwn hlr.2
    exact ⟨_, ⟨(a,b), rfl⟩, Ioo_mem_nhds hax hxb,
      (Set.Ioo_subset_Ioo hla.le hbr.le).trans hsub⟩
  let νp : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  let emp (d : ℕ) : ProbabilityMeasure ℝ := if hd : d = 0 then νp else
    ⟨(d : ENNReal)⁻¹ • ∑ j ∈ Finset.range d, Measure.dirac (ω j), ⟨by
      rw [Measure.smul_apply, Measure.finset_sum_apply]
      simp only [smul_eq_mul]
      have hsum : (∑ j ∈ Finset.range d, Measure.dirac (ω j) Set.univ) = (d : ENNReal) := by
        simp
      rw [hsum]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast hd) (by simp)⟩⟩
  have hInt (g : ℝ → ℝ) (d : ℕ) (hd : d ≠ 0) :
      (∫ x, g x ∂(emp d : Measure ℝ)) = (∑ j ∈ Finset.range d, g (ω j)) / (d : ℝ) := by
    have he : (emp d : Measure ℝ) =
        (d : ENNReal)⁻¹ • ∑ j ∈ Finset.range d, Measure.dirac (ω j) := by
      simp [emp, hd]
    rw [he, integral_smul_measure, integral_finset_sum_measure]
    · simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
      rw [div_eq_mul_inv, mul_comm]
    · intro j _
      apply integrable_dirac
      finiteness
  have hNonzero := eventually_ne_atTop (0 : ℕ)
  have hEmp : Tendsto emp atTop (𝓝 νp) := by
    apply hPi.tendsto_probabilityMeasure_of_tendsto_of_mem hMeas hBasis
    rintro _ ⟨q, rfl⟩
    let s := Set.Ioo (q.1 : ℝ) (q.2 : ℝ)
    change Tendsto (fun d => emp d s) atTop (𝓝 (νp s))
    have hTest := hω q
    change Tendsto (fun d : ℕ => (∑ j ∈ Finset.range d,
      s.indicator (1 : ℝ → ℝ) (ω j)) / (d : ℝ)) atTop
      (𝓝 (∫ x, s.indicator (1 : ℝ → ℝ) x ∂ν)) at hTest
    have hTest' := hTest.congr' (f₂ := fun d => ∫ x, s.indicator (1 : ℝ → ℝ) x ∂(emp d : Measure ℝ)) (by
      filter_upwards [hNonzero] with d hd
      exact (hInt _ d hd).symm)
    rw [integral_indicator_one measurableSet_Ioo] at hTest'
    have hReal : Tendsto (fun d => (emp d : Measure ℝ).real s) atTop (𝓝 (ν.real s)) :=
      hTest'.congr (fun _ => integral_indicator_one measurableSet_Ioo)
    have hCast := (continuous_real_toNNReal.tendsto (ν.real s)).comp hReal
    have hToNN (m : ProbabilityMeasure ℝ) : ((m : Measure ℝ).real s).toNNReal = m s := by
      rw [ProbabilityMeasure.coeFn_def, measureReal_def, ← ENNReal.coe_toNNReal_eq_toReal,
        Real.toNNReal_coe]
    change Tendsto (fun d => ((emp d : Measure ℝ).real s).toNNReal) atTop
      (𝓝 (((νp : Measure ℝ).real s).toNNReal)) at hCast
    rw [hToNN νp] at hCast
    exact hCast.congr (fun d => hToNN (emp d))
  intro f
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hEmp f
  exact h.congr' (by
    filter_upwards [hNonzero] with d hd
    exact hInt _ d hd)
  /- @proof-region region.target-node.session.a78331ffe0e63912 end -/

end

end Statlib.Imported

