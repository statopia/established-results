import Lean
import ProverJobs.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Vocabulary
import ProverJobs.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Base

namespace PaperProofTasks.job_paper_06ea64073b234d37b7abe16b8f7eb0a7

open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Statlib.Imported

open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem product_hybrid_expectation_aeeae4d1 : ∀ {X : Type*} [MeasurableSpace X] {n : ℕ} (hn : 0 < n)
    (P Q : ProbabilityMeasure X)
    (f : (Fin n → X) → ℝ) (hf : Measurable f)
    (hf_bounds : ∀ x : Fin n → X, f x ∈ Set.Icc (0 : ℝ) 1)
    (c e : ℝ) (hc : 0 ≤ c)
    (hsection : ∀ (i : Fin n) (x : Fin n → X),
      (∫ u, f (Function.update x i u) ∂(P : Measure X)) ≤
        c * (∫ u, f (Function.update x i u) ∂(Q : Measure X)) + e),
    (∫ x, f x ∂(Measure.pi (fun _ : Fin n => (P : Measure X)))) ≤
      c ^ n * (∫ x, f x ∂(Measure.pi (fun _ : Fin n => (Q : Measure X)))) +
        e * Finset.sum (Finset.range n) (fun j : ℕ => c ^ j) := by
  /- @proof-region region.target-node.session.498f8132bc6eab3e begin -/
  classical
  intro X _ n hn P Q f hf hf_bounds c e hc hsection
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hX : Nonempty X := by
    by_contra h
    haveI : IsEmpty X := ⟨fun x => h ⟨x⟩⟩
    have hs : (Set.univ : Set X) = ∅ := by
      ext x
      exact isEmptyElim x
    have hh : (P : Measure X) Set.univ = 1 := by simp
    rw [hs] at hh
    simp at hh
  let x₀ : X := Classical.choice hX
  let M (k : ℕ) (j : Fin (m + 1)) : Measure X :=
    if j.val < k then (P : Measure X) else (Q : Measure X)
  letI (k : ℕ) (j : Fin (m + 1)) : IsProbabilityMeasure (M k j) := by
    dsimp [M]
    split <;> infer_instance
  let I (k : ℕ) : ℝ := ∫ x, f x ∂(Measure.pi (M k))
  have hstep (k : ℕ) (hk : k < m + 1) : I (k + 1) ≤ c * I k + e := by
    let i : Fin (m + 1) := ⟨k, hk⟩
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) i
    let g (z : X × (Fin m → X)) : ℝ := f (E.symm z)
    let U : Measure (Fin m → X) := Measure.pi (fun j => M k (i.succAbove j))
    haveI : IsProbabilityMeasure U := by
      dsimp [U]
      infer_instance
    have hQi : M k i = (Q : Measure X) := by
      exact if_neg (Nat.lt_irrefl k)
    have hPi : M (k + 1) i = (P : Measure X) := by
      exact if_pos (Nat.lt_succ_self k)
    have hrest : (fun j => M (k + 1) (i.succAbove j)) =
        (fun j => M k (i.succAbove j)) := by
      funext j
      have hne : (i.succAbove j).val ≠ k := by
        intro h
        exact i.succAbove_ne j (Fin.ext h)
      have ht : (i.succAbove j).val < k + 1 ↔ (i.succAbove j).val < k := by omega
      simp only [M, ht]
    have hg (R : Measure X) [IsProbabilityMeasure R] : Integrable g (R.prod U) := by
      apply Integrable.of_bound (hf.comp E.symm.measurable).aestronglyMeasurable 1
      exact Filter.Eventually.of_forall (fun z => by
        change ‖f (E.symm z)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_bounds (E.symm z)).1]
        exact (hf_bounds (E.symm z)).2)
    have hsplit (l : ℕ) (R : Measure X) [IsProbabilityMeasure R]
        (hi : M l i = R) (hr : (fun j => M l (i.succAbove j)) =
          (fun j => M k (i.succAbove j))) :
        I l = ∫ y, (∫ u, g (u, y) ∂(R)) ∂U := by
      haveI (j : Fin (m + 1)) : SigmaFinite (M l j) := inferInstance
      have hp := measurePreserving_piFinSuccAbove (M l) i
      rw [hi, hr] at hp
      have hp' : MeasurePreserving (⇑E) (Measure.pi (M l)) (R.prod U) := hp
      calc
        I l = ∫ z, g z ∂(R.prod U) :=
          ((hp'.symm E).integral_comp E.symm.measurableEmbedding f).symm
        _ = ∫ y, (∫ u, g (u, y) ∂(R)) ∂U := integral_prod_symm g (hg R)
    rw [hsplit (k + 1) (P : Measure X) hPi hrest, hsplit k (Q : Measure X) hQi rfl]
    have hsec (y : Fin m → X) :
        (∫ u, g (u, y) ∂(P : Measure X)) ≤ c * (∫ u, g (u, y) ∂(Q : Measure X)) + e := by
      have hu (u : X) : E.symm (u, y) = Function.update (E.symm (x₀, y)) i u := by
        funext j
        change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) i).symm (u, y) j =
          Function.update
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) i).symm (x₀, y)) i u j
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply]
        by_cases hj : j = i
        · subst j
          rw [Function.update_self]
          exact Fin.insertNth_apply_same (α := fun _ => X) i u y
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj
          rw [Function.update_of_ne (i.succAbove_ne a)]
          exact (Fin.insertNth_apply_succAbove (α := fun _ => X) i u y a).trans
            (Fin.insertNth_apply_succAbove (α := fun _ => X) i x₀ y a).symm
      have hfun : (fun u => g (u, y)) = (fun u => f (Function.update (E.symm (x₀, y)) i u)) :=
        funext (fun u => congrArg f (hu u))
      rw [hfun]
      exact hsection i (E.symm (x₀, y))
    have hP := (hg (P : Measure X)).integral_prod_right
    have hQ := (hg (Q : Measure X)).integral_prod_right
    have hconst : Integrable (fun _ : Fin m → X => e) U := integrable_const e
    calc
      (∫ y, (∫ u, g (u, y) ∂(P : Measure X)) ∂U) ≤
          ∫ y, (c * (∫ u, g (u, y) ∂(Q : Measure X)) + e) ∂U :=
        integral_mono hP ((hQ.const_mul c).add hconst) hsec
      _ = c * (∫ y, (∫ u, g (u, y) ∂(Q : Measure X)) ∂U) + e := by
        rw [integral_add (hQ.const_mul c) hconst, integral_const_mul]
        simp
  have hgeo (k : ℕ) : (∑ j ∈ Finset.range (k + 1), c ^ j) =
      c * (∑ j ∈ Finset.range k, c ^ j) + 1 := by
    rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
    simp only [pow_succ, mul_comm c]
  have hiter (k : ℕ) (hk : k ≤ m + 1) :
      I k ≤ c ^ k * I 0 + e * (∑ j ∈ Finset.range k, c ^ j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < m + 1 := by omega
      calc
        I (k + 1) ≤ c * I k + e := hstep k hk'
        _ ≤ c * (c ^ k * I 0 + e * (∑ j ∈ Finset.range k, c ^ j)) + e :=
          by simpa only [add_comm e] using
            add_le_add_right (mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hk')) hc) e
        _ = c ^ (k + 1) * I 0 + e * (∑ j ∈ Finset.range (k + 1), c ^ j) := by
          rw [hgeo, pow_succ]
          ring
  have hM0 : M 0 = fun _ => (Q : Measure X) := by
    funext j
    simp [M]
  have hMn : M (m + 1) = fun _ => (P : Measure X) := by
    funext j
    exact if_pos j.isLt
  simpa only [I, hM0, hMn] using hiter (m + 1) (Nat.le_refl _)
  /- @proof-region region.target-node.session.498f8132bc6eab3e end -/

end

end Statlib.Imported

