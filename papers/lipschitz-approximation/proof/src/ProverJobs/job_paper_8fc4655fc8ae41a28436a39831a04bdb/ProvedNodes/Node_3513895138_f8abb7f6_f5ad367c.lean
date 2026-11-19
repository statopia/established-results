import Lean
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Vocabulary
import ProverJobs.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Base

namespace PaperProofTasks.job_paper_8fc4655fc8ae41a28436a39831a04bdb

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Statlib.Imported
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_3513895138_f8abb7f6 : ∀ (d k : ℕ) (hd : 0 < d) (hk : 2 ≤ k)
    (α : Fin d → ℕ) (halpha : ∑ j : Fin d, α j ≤ k),
    ∃ (A : Matrix (Fin k) (Fin d) ℝ) (b : Fin k → ℝ),
      (∀ x : Fin d → ℝ,
        ∏ p : Fin k, (A.mulVec x + b) p = monomial α x) ∧
      (∀ x : Fin d → ℝ, (∀ j : Fin d, 0 ≤ x j ∧ x j ≤ 1) →
        ∀ p : Fin k, 0 ≤ (A.mulVec x + b) p ∧ (A.mulVec x + b) p ≤ 1) ∧
      (∀ p : Fin k, ∀ j : Fin d, A p j = 0 ∨ A p j = 1) ∧
      (∀ p : Fin k, ∀ j1 j2 : Fin d, A p j1 = 1 → A p j2 = 1 → j1 = j2) := by
  /- @proof-region region.target-node.session.ea7889f29ad83876 begin -/
  intro d k hd hk α halpha
  classical
  let K : ℕ := ∑ j : Fin d, α j
  have hKk : K ≤ k := halpha
  have hcard : Fintype.card (Σ j : Fin d, Fin (α j)) = K := by
    show Fintype.card (Σ j : Fin d, Fin (α j)) = ∑ j : Fin d, α j
    rw [Fintype.card_sigma]
    simp
  let e : (Σ j : Fin d, Fin (α j)) ≃ Fin K := Fintype.equivFinOfCardEq hcard
  let σ : Fin k → Fin d := fun p => if h : p.val < K then (e.symm ⟨p.val, h⟩).1 else ⟨0, hd⟩
  let A : Matrix (Fin k) (Fin d) ℝ := fun p j => if p.val < K ∧ σ p = j then (1 : ℝ) else 0
  let b : Fin k → ℝ := fun p => if p.val < K then (0 : ℝ) else 1
  have hσ : ∀ (p : Fin k) (hp : p.val < K), σ p = (e.symm ⟨p.val, hp⟩).1 := by
    intro p hp
    simp only [σ]
    exact dif_pos hp
  have hA : ∀ (p : Fin k) (j : Fin d),
      A p j = (if p.val < K ∧ σ p = j then (1 : ℝ) else 0) := fun p j => rfl
  have hb : ∀ (p : Fin k), b p = (if p.val < K then (0 : ℝ) else 1) := fun p => rfl
  have hmul : ∀ (x : Fin d → ℝ) (p : Fin k),
      (A.mulVec x) p = ∑ j : Fin d, A p j * x j := fun x p => rfl
  have hsum_lt : ∀ (x : Fin d → ℝ) (p : Fin k), p.val < K →
      (∑ j : Fin d, A p j * x j) = x (σ p) := by
    intro x p hp
    have hAj : ∀ j : Fin d, A p j = (if σ p = j then (1 : ℝ) else 0) := by
      intro j
      rw [hA p j]
      by_cases h : σ p = j
      · rw [if_pos (show p.val < K ∧ σ p = j from ⟨hp, h⟩), if_pos h]
      · rw [if_neg (show ¬(p.val < K ∧ σ p = j) from fun hc => h hc.2), if_neg h]
    have h0 : ∀ j : Fin d, j ≠ σ p → A p j * x j = 0 := by
      intro j hj
      rw [hAj j, if_neg (fun h : σ p = j => hj h.symm), zero_mul]
    rw [Finset.sum_eq_single (σ p) (fun j _ hj => h0 j hj)
      (fun hmem => absurd (Finset.mem_univ (σ p)) hmem)]
    rw [hAj (σ p), if_pos rfl, one_mul]
  have hsum_pad : ∀ (x : Fin d → ℝ) (p : Fin k), ¬ p.val < K →
      (∑ j : Fin d, A p j * x j) = 0 := by
    intro x p hp
    apply Finset.sum_eq_zero
    intro j _
    have hAj : A p j = 0 := by
      rw [hA p j]
      exact if_neg (fun hc => hp hc.1)
    rw [hAj, zero_mul]
  have hL_lt : ∀ (x : Fin d → ℝ) (p : Fin k), p.val < K →
      (A.mulVec x + b) p = x (σ p) := by
    intro x p hp
    have h1 : (A.mulVec x + b) p = (A.mulVec x) p + b p := rfl
    have h2 : b p = 0 := by
      rw [hb p]
      exact if_pos hp
    rw [h1, hmul x p, h2, hsum_lt x p hp, add_zero]
  have hL_pad : ∀ (x : Fin d → ℝ) (p : Fin k), ¬ p.val < K →
      (A.mulVec x + b) p = 1 := by
    intro x p hp
    have h1 : (A.mulVec x + b) p = (A.mulVec x) p + b p := rfl
    have h2 : b p = 1 := by
      rw [hb p]
      exact if_neg hp
    rw [h1, hmul x p, h2, hsum_pad x p hp, zero_add]
  refine ⟨A, b, ?_, ?_, ?_, ?_⟩
  · intro x
    have hσ_cast : ∀ r : Fin K, σ (Fin.castLE hKk r) = (e.symm r).1 := by
      intro r
      rw [hσ (Fin.castLE hKk r) (show (Fin.castLE hKk r).val < K from r.isLt)]
      exact congrArg (fun q : Fin K => (e.symm q).1) (Fin.ext rfl)
    have hfilter : Finset.univ.filter (fun p : Fin k => p.val < K)
        = (Finset.univ : Finset (Fin K)).image (Fin.castLE hKk) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hp
        exact ⟨⟨p.val, hp⟩, Fin.ext rfl⟩
      · rintro ⟨r, hr⟩
        rw [← hr]
        exact r.isLt
    have himg : (∏ p ∈ (Finset.univ : Finset (Fin K)).image (Fin.castLE hKk),
          (A.mulVec x + b) p)
        = ∏ r : Fin K, (A.mulVec x + b) (Fin.castLE hKk r) :=
      Finset.prod_image (f := fun p : Fin k => (A.mulVec x + b) p) (s := Finset.univ)
        (g := Fin.castLE hKk) (fun a _ c _ hac => Fin.castLE_injective hKk hac)
    have hprod1 : (∏ p : Fin k, (A.mulVec x + b) p)
        = ∏ p ∈ Finset.univ.filter (fun p : Fin k => p.val < K), (A.mulVec x + b) p := by
      refine (Finset.prod_subset ?_ ?_).symm
      · exact Finset.filter_subset _ _
      · intro p _ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact hL_pad x p hp
    have hprod2 : (∏ p ∈ Finset.univ.filter (fun p : Fin k => p.val < K),
          (A.mulVec x + b) p) = ∏ r : Fin K, x ((e.symm r).1) := by
      rw [hfilter, himg]
      exact Finset.prod_congr rfl (fun r _ => by
        rw [hL_lt x (Fin.castLE hKk r) (show (Fin.castLE hKk r).val < K from r.isLt),
          hσ_cast r])
    have hprod3 : (∏ r : Fin K, x ((e.symm r).1))
        = ∏ q : (Σ j : Fin d, Fin (α j)), x q.1 :=
      Equiv.prod_comp e.symm (fun q : (Σ j : Fin d, Fin (α j)) => x q.1)
    have hprod4 : (∏ q : (Σ j : Fin d, Fin (α j)), x q.1) = monomial α x := by
      have h1 : (∏ q : (Σ j : Fin d, Fin (α j)), x q.1)
          = ∏ j : Fin d, ∏ r : Fin (α j), x j :=
        Fintype.prod_sigma (f := fun q : (Σ j : Fin d, Fin (α j)) => x q.1)
      rw [h1]
      show (∏ j : Fin d, ∏ r : Fin (α j), x j) = ∏ j : Fin d, x j ^ (α j)
      exact Finset.prod_congr rfl (fun j _ => by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    rw [hprod1, hprod2, hprod3, hprod4]
  · intro x hx p
    by_cases hp : p.val < K
    · rw [hL_lt x p hp]
      exact hx (σ p)
    · rw [hL_pad x p hp]
      exact ⟨zero_le_one, le_refl 1⟩
  · intro p j
    by_cases h : p.val < K ∧ σ p = j
    · right
      rw [hA p j]
      exact if_pos h
    · left
      rw [hA p j]
      exact if_neg h
  · intro p j1 j2 h1 h2
    have hAone : ∀ j : Fin d, A p j = 1 ↔ (p.val < K ∧ σ p = j) := by
      intro j
      rw [hA p j]
      by_cases h : p.val < K ∧ σ p = j
      · rw [if_pos h]
        exact ⟨fun _ => h, fun _ => rfl⟩
      · rw [if_neg h]
        exact ⟨fun hh => absurd hh zero_ne_one, fun hh => absurd hh h⟩
    rw [hAone j1] at h1
    rw [hAone j2] at h2
    rw [← h1.2, h2.2]
  /- @proof-region region.target-node.session.ea7889f29ad83876 end -/

end Statlib.Imported

