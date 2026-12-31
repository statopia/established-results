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
theorem finite_record_pairwise_conditional_marginals_571ae36e : ∀ {Ω I R : Type*} [MeasurableSpace Ω] [Fintype I] [Finite R]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (C : Set Ω) (hC : MeasurableSet C) (hMass : 0 < P.real C)
    (F : Ω → I → R)
    (hFiber : ∀ (k : I) (u : R), MeasurableSet {ω : Ω | F ω k = u})
    (hFactor : ∀ t : I → R,
      P.real (C ∩ {ω : Ω | ∀ k : I, F ω k = t k}) / P.real C =
        ∏ k : I, (P.real (C ∩ {ω : Ω | F ω k = t k}) / P.real C)),
    ∀ (i j : I), i ≠ j → ∀ (r s : R),
      P.real ((C ∩ {ω : Ω | F ω i = r}) ∩ (C ∩ {ω : Ω | F ω j = s})) / P.real C =
        (P.real (C ∩ {ω : Ω | F ω i = r}) / P.real C) *
          (P.real (C ∩ {ω : Ω | F ω j = s}) / P.real C) := by
  /- @proof-region region.target-node.session.1834bed69a2c2340 begin -/
  classical
  intro Ω I R _ _ _ P _ C hC hMass F hFiber hFactor i j hij r s
  letI : Fintype R := Fintype.ofFinite R
  let E (k : I) (u : R) : Set Ω := C ∩ {ω | F ω k = u}
  let q (k : I) (u : R) : ℝ := P.real (E k u) / P.real C
  let B : Set Ω := E i r ∩ E j s
  change P.real B / P.real C = q i r * q j s
  have hq (k : I) : ∑ u : R, q k u = 1 := by
    have hu : (⋃ u : R, E k u) = C := by
      ext ω
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨u, hu⟩
        exact hu.1
      · intro hω
        exact ⟨F ω k, hω, rfl⟩
    have hd : Pairwise (Function.onFun Disjoint (E k)) := by
      intro u v huv
      apply Set.disjoint_left.mpr
      intro ω hu hv
      exact huv (hu.2.symm.trans hv.2)
    have ha := measureReal_iUnion_fintype (μ := P) hd
      (fun u => hC.inter (hFiber k u)) (fun u => measure_ne_top P (E k u))
    rw [hu] at ha
    change (∑ u : R, P.real (E k u) / P.real C) = 1
    rw [← Finset.sum_div, ← ha, div_self hMass.ne']
  let A (t : I → R) : Set Ω := C ∩ {ω | ∀ k : I, F ω k = t k}
  have hm (t : I → R) : MeasurableSet (A t) := by
    have he : {ω : Ω | ∀ k : I, F ω k = t k} = ⋂ k : I, {ω : Ω | F ω k = t k} := by
      ext ω
      rw [Set.mem_iInter]
      rfl
    change MeasurableSet (C ∩ {ω : Ω | ∀ k : I, F ω k = t k})
    rw [he]
    exact hC.inter (MeasurableSet.iInter fun k => hFiber k (t k))
  let D (t : I → R) : Set Ω := if t i = r ∧ t j = s then A t else ∅
  have hdA (t : I → R) : D t ⊆ A t := by
    by_cases ht : t i = r ∧ t j = s <;> simp [D, ht]
  have hD : (⋃ t : I → R, D t) = B := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      by_cases ht' : t i = r ∧ t j = s
      · have hA := hdA t ht
        exact ⟨⟨hA.1, (hA.2 i).trans ht'.1⟩, ⟨hA.1, (hA.2 j).trans ht'.2⟩⟩
      · simp [D, ht'] at ht
    · intro hω
      refine ⟨F ω, ?_⟩
      have ht : F ω i = r ∧ F ω j = s := ⟨hω.1.2, hω.2.2⟩
      simpa only [D, if_pos ht] using (show ω ∈ A (F ω) from ⟨hω.1.1, fun _ => rfl⟩)
  have hd : Pairwise (Function.onFun Disjoint D) := by
    intro t v htv
    apply Set.disjoint_left.mpr
    intro ω ht hv
    have ht' := hdA t ht
    have hv' := hdA v hv
    exact htv (funext fun k => (ht'.2 k).symm.trans (hv'.2 k))
  have hmD (t : I → R) : MeasurableSet (D t) := by
    by_cases ht : t i = r ∧ t j = s <;> simp [D, ht, hm]
  have hadd := measureReal_iUnion_fintype (μ := P) hd hmD (fun t => measure_ne_top P (D t))
  rw [hD] at hadd
  let f (k : I) (u : R) : ℝ := if (k = i → u = r) ∧ (k = j → u = s) then q k u else 0
  have hterm (t : I → R) : P.real (D t) / P.real C = ∏ k : I, f k (t k) := by
    by_cases ht : t i = r ∧ t j = s
    · simp only [D, if_pos ht]
      calc
        P.real (A t) / P.real C = ∏ k : I, q k (t k) := hFactor t
        _ = ∏ k : I, f k (t k) := by
          apply Finset.prod_congr rfl
          intro k _
          have hk : (k = i → t k = r) ∧ (k = j → t k = s) := by
            constructor
            · rintro rfl
              exact ht.1
            · rintro rfl
              exact ht.2
          simp only [f, if_pos hk]
    · simp only [D, if_neg ht, measureReal_empty, zero_div]
      symm
      by_cases hi : t i = r
      · have hj : t j ≠ s := fun hj => ht ⟨hi, hj⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [f, hj])
      · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hi])
  have hsum (k : I) : (∑ u : R, f k u) =
      (if k = i then q i r else 1) * (if k = j then q j s else 1) := by
    by_cases hi : k = i
    · subst k
      simp [f, hij, Finset.sum_ite_eq']
    · by_cases hj : k = j
      · subst k
        simp [f, hi, Finset.sum_ite_eq']
      · simp [f, hi, hj, hq]
  calc
    P.real B / P.real C = ∑ t : I → R, P.real (D t) / P.real C := by
      rw [hadd, Finset.sum_div]
    _ = ∑ t : I → R, ∏ k : I, f k (t k) := by
      exact Finset.sum_congr rfl (fun t _ => hterm t)
    _ = ∏ k : I, ∑ u : R, f k u := (Fintype.prod_sum f).symm
    _ = ∏ k : I, (if k = i then q i r else 1) * (if k = j then q j s else 1) := by
      exact Finset.prod_congr rfl (fun k _ => hsum k)
    _ = q i r * q j s := by
      rw [Finset.prod_mul_distrib]
      simp [Finset.prod_ite_eq']
  /- @proof-region region.target-node.session.1834bed69a2c2340 end -/

end Statlib.Imported

