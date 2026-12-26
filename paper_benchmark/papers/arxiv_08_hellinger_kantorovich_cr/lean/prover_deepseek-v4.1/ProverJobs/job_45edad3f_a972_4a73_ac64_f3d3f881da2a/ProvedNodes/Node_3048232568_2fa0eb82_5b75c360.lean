import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_4089140922_f53757b9_1cec0c95

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported
open scoped Interval

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem absolutely_continuous_integral_deriv_eq_sub_2fa0eb82 : ∀ (f : ℝ → ℝ)
    (hf : AbsolutelyContinuousOnInterval f 0 1),
    (∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      HasDerivAt f (deriv f x) x) ∧
    Integrable (deriv f) (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      f t - f 0 = ∫ s in (0 : ℝ)..t, deriv f s) := by
  /- @proof-region region.target-node.session.8c277ab548f6e40e begin -/
  intro f hf
  refine ⟨?_, ?_, ?_⟩
  · have hmem : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), x ∈ Set.Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [ae_restrict_of_ae hf.ae_differentiableAt, hmem] with x hx hxmem
    have hdiff : DifferentiableAt ℝ f x :=
      hx (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hxmem)
    exact hdiff.hasDerivAt
  · change IntegrableOn (deriv f) (Set.Icc (0 : ℝ) 1) volume
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
      hf.intervalIntegrable_deriv
  · intro t ht
    let G : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, deriv f s
    have hG : AbsolutelyContinuousOnInterval G 0 1 := by
      simpa [G] using
        (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
          (f := deriv f) (a := (0 : ℝ)) (b := 1) (c := 0)
          hf.intervalIntegrable_deriv
          (by simp [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]))
    let H : ℝ → ℝ := fun x => f x - G x
    have hH : AbsolutelyContinuousOnInterval H 0 1 := by
      simpa [H] using hf.sub hG
    have hmem : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), x ∈ Set.Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    have hf' : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), HasDerivAt f (deriv f x) x := by
      filter_upwards [ae_restrict_of_ae hf.ae_differentiableAt, hmem] with x hx hxmem
      have hdiff : DifferentiableAt ℝ f x :=
        hx (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hxmem)
      exact hdiff.hasDerivAt
    have hG' : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt G (deriv f x) x := by
      filter_upwards [ae_restrict_of_ae hf.intervalIntegrable_deriv.ae_hasDerivAt_integral,
        hmem] with x hx hxmem
      have hxmem' : x ∈ Set.uIcc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hxmem
      have h0 : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by
        simp [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      simpa [G] using hx hxmem' 0 h0
    have hH' : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), HasDerivAt H 0 x := by
      filter_upwards [hf', hG'] with x hfx hgx
      simpa [H] using hfx.sub hgx
    have hconst : ∀ t ∈ Set.Icc (0 : ℝ) 1, H t = H 0 := by
      have hAC : ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
          ∀ (n : ℕ) (a b : Fin n → ℝ),
            (∀ i : Fin n, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) →
            (∀ i j : Fin n, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
            (∑ i : Fin n, (b i - a i) < delta) →
            (∑ i : Fin n, |H (b i) - H (a i)| < eps) := by
        intro eps heps
        obtain ⟨δ, hδ, hE⟩ := (absolutelyContinuousOnInterval_iff H 0 1).mp hH eps heps
        refine ⟨δ, hδ, ?_⟩
        intro n a b hab hdisj hlen
        let E : ℕ × (ℕ → ℝ × ℝ) :=
          (n, fun i => if hi : i < n then (a ⟨i, hi⟩, b ⟨i, hi⟩) else (0, 0))
        have hEmem : E ∈ AbsolutelyContinuousOnInterval.disjWithin (0 : ℝ) 1 := by
          unfold AbsolutelyContinuousOnInterval.disjWithin
          constructor
          · intro i hi
            have hi' : i < n := by simpa [E] using Finset.mem_range.mp hi
            have hEi : E.2 i = (a ⟨i, hi'⟩, b ⟨i, hi'⟩) := by simp [E, hi']
            rw [hEi]
            have h := hab ⟨i, hi'⟩
            simp only [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1), Set.mem_Icc]
            exact ⟨⟨h.1, le_trans h.2.1 h.2.2⟩, ⟨le_trans h.1 h.2.1, h.2.2⟩⟩
          · intro i hi j hj hij
            have hi' : i < n := by simpa [E] using Finset.mem_range.mp hi
            have hj' : j < n := by simpa [E] using Finset.mem_range.mp hj
            have hEi : E.2 i = (a ⟨i, hi'⟩, b ⟨i, hi'⟩) := by simp [E, hi']
            have hEj : E.2 j = (a ⟨j, hj'⟩, b ⟨j, hj'⟩) := by simp [E, hj']
            change Disjoint (Set.uIoc (E.2 i).1 (E.2 i).2)
              (Set.uIoc (E.2 j).1 (E.2 j).2)
            rw [hEi, hEj]
            have hij' : (⟨i, hi'⟩ : Fin n) ≠ ⟨j, hj'⟩ := by
              intro hEq
              exact hij (congrArg Fin.val hEq)
            have hpair := hdisj ⟨i, hi'⟩ ⟨j, hj'⟩ hij'
            apply Set.disjoint_left.mpr
            intro x hx1 hx2
            simp only [Set.uIoc_of_le (hab ⟨i, hi'⟩).2.1, Set.mem_Ioc] at hx1
            simp only [Set.uIoc_of_le (hab ⟨j, hj'⟩).2.1, Set.mem_Ioc] at hx2
            rcases hpair with hle | hle
            · linarith [hx1.2, hle, hx2.1]
            · linarith [hx1.1, hle, hx2.2]
        have hlen' : ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 < δ := by
          have hEq : ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 =
              ∑ i : Fin n, (b i - a i) := by
            calc
              ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2
                  = ∑ i ∈ Finset.range n,
                      (if hi : i < n then dist (a ⟨i, hi⟩) (b ⟨i, hi⟩) else 0) := by
                    refine Finset.sum_congr (by simp [E]) ?_
                    intro i hi
                    have hi' : i < n := by simpa [E] using Finset.mem_range.mp hi
                    simp [E, hi']
              _ = ∑ i : Fin n, dist (a i) (b i) := by
                    simpa using (Fin.sum_univ_eq_sum_range
                      (fun i => if hi : i < n then dist (a ⟨i, hi⟩) (b ⟨i, hi⟩) else 0) n).symm
              _ = ∑ i : Fin n, (b i - a i) := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hab i).2.1)]
                    ring
          rwa [hEq]
        have hsum_eq : ∑ i ∈ Finset.range E.1, dist (H (E.2 i).1) (H (E.2 i).2) =
            ∑ i : Fin n, |H (b i) - H (a i)| := by
          calc
            ∑ i ∈ Finset.range E.1, dist (H (E.2 i).1) (H (E.2 i).2)
                = ∑ i ∈ Finset.range n,
                    (if hi : i < n then dist (H (a ⟨i, hi⟩)) (H (b ⟨i, hi⟩)) else 0) := by
                  refine Finset.sum_congr (by simp [E]) ?_
                  intro i hi
                  have hi' : i < n := by simpa [E] using Finset.mem_range.mp hi
                  simp [E, hi']
            _ = ∑ i : Fin n, dist (H (a i)) (H (b i)) := by
                  simpa using (Fin.sum_univ_eq_sum_range
                    (fun i => if hi : i < n then dist (H (a ⟨i, hi⟩)) (H (b ⟨i, hi⟩)) else 0) n).symm
            _ = ∑ i : Fin n, |H (b i) - H (a i)| := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  rw [Real.dist_eq, abs_sub_comm]
        rw [← hsum_eq]
        exact hE E hEmem hlen'
      exact ac_const_of_ae_has_deriv_at_zero_f53757b9 H hAC hH'
    have hHt : f t - G t = f 0 := by
      have := hconst t ht
      simpa [H, G] using this
    have hGt : f t - f 0 = G t := by linarith
    simpa [G] using hGt
  /- @proof-region region.target-node.session.8c277ab548f6e40e end -/

end Statlib.Imported

