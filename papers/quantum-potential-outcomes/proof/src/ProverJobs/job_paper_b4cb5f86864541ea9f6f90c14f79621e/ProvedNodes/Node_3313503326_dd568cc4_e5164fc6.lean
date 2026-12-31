import Lean
import ProverJobs.job_paper_b4cb5f86864541ea9f6f90c14f79621e.Vocabulary
import ProverJobs.job_paper_b4cb5f86864541ea9f6f90c14f79621e.Base

namespace PaperProofTasks.job_paper_b4cb5f86864541ea9f6f90c14f79621e

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
open _root_.PaperProofTasks.job_paper_b4cb5f86864541ea9f6f90c14f79621e.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported

set_option autoImplicit false in
theorem finite_partition_total_variance_dd568cc4 : ∀ {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (C : A → Set Ω)
    (hCMeas : ∀ a : A, MeasurableSet (C a))
    (hCDisj : Pairwise (fun (a b : A) => Disjoint (C a) (C b)))
    (hCCover : (⋃ a : A, C a) = Set.univ)
    (H : Ω → ℝ)
    (hHMeas : Measurable H)
    (hHInt : Integrable H P)
    (hHSqInt : Integrable (fun x : Ω => H x ^ (2 : ℕ)) P)
    (D V : A → ℝ)
    (hD : ∀ a : A, 0 < P.real (C a) →
      (∫ x in C a, H x ∂P) = P.real (C a) * D a)
    (hV : ∀ a : A, 0 < P.real (C a) →
      (∫ x in C a, (H x - D a) ^ (2 : ℕ) ∂P) = P.real (C a) * V a),
    let w : A → ℝ := fun a : A => P.real (C a)
    let m : ℝ := ∑ a : A, w a * D a
    ProbabilityTheory.variance H P =
      (∑ a : A, w a * (D a - m) ^ (2 : ℕ)) + (∑ a : A, w a * V a) := by
  /- @proof-region region.target-node.session.8e8cb9bccec17380 begin -/
  classical
  intro Ω A _ _ P _ C hCMeas hCDisj hCCover H hHMeas hHInt hHSqInt D V hD hV
  dsimp only
  let w : A → ℝ := fun a => P.real (C a)
  let m : ℝ := ∑ a : A, w a * D a
  change variance H P = (∑ a : A, w a * (D a - m) ^ 2) + (∑ a : A, w a * V a)
  have hsplit (f : Ω → ℝ) (hf : Integrable f P) :
      (∫ x, f x ∂P) = ∑ a : A, ∫ x in C a, f x ∂P := by
    have hu := integral_iUnion_fintype (f := f) hCMeas hCDisj
      (fun a => hf.integrableOn (s := C a))
    rwa [hCCover, setIntegral_univ] at hu
  have hnull (a : A) (ha : ¬ 0 < w a) : P.restrict (C a) = 0 := by
    have hw : P.real (C a) = 0 := le_antisymm (le_of_not_gt ha) measureReal_nonneg
    exact Measure.restrict_eq_zero.mpr
      ((measureReal_eq_zero_iff (measure_lt_top P (C a)).ne).mp hw)
  have hD' (a : A) : (∫ x in C a, H x ∂P) = w a * D a := by
    by_cases ha : 0 < w a
    · exact hD a ha
    · have hw : w a = 0 := le_antisymm (le_of_not_gt ha) measureReal_nonneg
      rw [hnull a ha, integral_zero_measure, hw, zero_mul]
  have hV' (a : A) : (∫ x in C a, (H x - D a) ^ 2 ∂P) = w a * V a := by
    by_cases ha : 0 < w a
    · exact hV a ha
    · have hw : w a = 0 := le_antisymm (le_of_not_gt ha) measureReal_nonneg
      rw [hnull a ha, integral_zero_measure, hw, zero_mul]
  have hm : (∫ x, H x ∂P) = m := by
    rw [hsplit H hHInt]
    simp only [hD', m]
  have hshift (c : ℝ) : Integrable (fun x => (H x - c) ^ 2) P := by
    have hi : Integrable (fun x => H x ^ 2 + ((-2 * c) * H x + c ^ 2)) P :=
      hHSqInt.add ((hHInt.const_mul (-2 * c)).add (integrable_const (c ^ 2)))
    convert hi using 1
    funext x
    ring
  have hcell (a : A) : (∫ x in C a, (H x - m) ^ 2 ∂P) =
      w a * (D a - m) ^ 2 + w a * V a := by
    have hconst (c : ℝ) : (∫ _ in C a, c ∂P) = w a * c := by
      exact (setIntegral_const c).trans (smul_eq_mul _ _)
    have hcenter : (∫ x in C a, H x - D a ∂P) = 0 := by
      rw [integral_sub hHInt.integrableOn (integrable_const (D a)).integrableOn,
        hD', hconst, sub_self]
    have hi : Integrable (fun x => H x - D a) P := hHInt.sub (integrable_const (D a))
    have hj := hi.const_mul (2 * (D a - m))
    have hk : Integrable (fun _ : Ω => (D a - m) ^ 2) P := integrable_const _
    have heq : (fun x => (H x - m) ^ 2) =
        fun x => (H x - D a) ^ 2 + (2 * (D a - m) * (H x - D a) + (D a - m) ^ 2) := by
      funext x
      ring
    change (∫ x, (fun y => (H y - m) ^ 2) x ∂P.restrict (C a)) = _
    have hadd : (∫ x in C a,
        (H x - D a) ^ 2 + (2 * (D a - m) * (H x - D a) + (D a - m) ^ 2) ∂P) =
        (∫ x in C a, (H x - D a) ^ 2 ∂P) +
          (∫ x in C a, 2 * (D a - m) * (H x - D a) + (D a - m) ^ 2 ∂P) :=
      integral_add (hshift (D a)).integrableOn (hj.add hk).integrableOn
    rw [heq, hadd, integral_add hj.integrableOn hk.integrableOn,
      integral_const_mul, hcenter, mul_zero, zero_add, hV', hconst]
    ring
  rw [variance_eq_integral hHMeas.aemeasurable, hm, hsplit _ (hshift m)]
  simp only [hcell, Finset.sum_add_distrib]
  /- @proof-region region.target-node.session.8e8cb9bccec17380 end -/

end Statlib.Imported

