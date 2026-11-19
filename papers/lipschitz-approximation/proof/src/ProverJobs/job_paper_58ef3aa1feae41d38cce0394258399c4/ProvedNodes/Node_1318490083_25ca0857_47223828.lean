import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1318490083_25ca0857 : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ),
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), levK ℓ k'.1
    let dec : ℕ → (k : TI) → Fin (levK ℓ k.1) := fun i k =>
      ⟨(i / pre k) % levK ℓ k.1, Nat.mod_lt _ (by simp only [levK]; positivity)⟩
    let Nblk : ℕ := ∏ k : TI, levK ℓ k.1
    (∀ i i' : ℕ, i < Nblk → i' < Nblk → i < i' →
      ∃ r : TI, (dec i r : ℕ) < (dec i' r : ℕ)) := by
  /- @proof-region region.target-node.session.d48b263a6f3de019 begin -/
  intro d hd ℓ
  let i0 : Fin d := ⟨0, by omega⟩
  let K : Fin d → ℕ := levK ℓ
  let TI := {k : Fin d // k ≠ i0}
  let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), K k'.1
  let dec : ℕ → (k : TI) → Fin (K k.1) := fun i k =>
    ⟨(i / pre k) % K k.1, Nat.mod_lt _ (by simp only [K, levK]; positivity)⟩
  let Nblk : ℕ := ∏ k : TI, K k.1
  show ∀ i i' : ℕ, i < Nblk → i' < Nblk → i < i' → ∃ r : TI, (dec i r : ℕ) < (dec i' r : ℕ)
  intro i i' hi hi' hlt
  let κ : ℕ → ℕ := fun t => if h : t + 1 < d then levK ℓ ⟨t + 1, h⟩ else 1
  have hκpos : ∀ t, 0 < κ t := by
    intro t
    dsimp only [κ]
    split_ifs with h
    · simp only [levK]; positivity
    · norm_num
  have hκeq : ∀ (t : ℕ) (h : t + 1 < d), κ t = levK ℓ ⟨t + 1, h⟩ := by
    intro t h
    dsimp only [κ]
    rw [dif_pos h]
  have key : ∀ (n : ℕ) (κ : ℕ → ℕ), (∀ t, 0 < κ t) → ∀ i i' : ℕ,
      i < ∏ t ∈ Finset.range n, κ t →
      i' < ∏ t ∈ Finset.range n, κ t →
      i < i' →
      ∃ j : Fin n,
        (i / ∏ t ∈ Finset.range j.1, κ t) % κ j.1 <
        (i' / ∏ t ∈ Finset.range j.1, κ t) % κ j.1 := by
    intro n
    induction n with
    | zero =>
        intro κ hκ i i' hi hi' hlt
        exfalso
        have h1 : (∏ t ∈ Finset.range 0, κ t) = 1 := by simp
        rw [h1] at hi hi'
        omega
    | succ n ih =>
        intro κ hκ i i' hi hi' hlt
        set P : ℕ := ∏ t ∈ Finset.range n, κ t with hP
        have hPpos : 0 < P := by
          rw [hP]; exact Finset.prod_pos (fun t _ => hκ t)
        have hN : (∏ t ∈ Finset.range (n + 1), κ t) = P * κ n := by
          rw [Finset.prod_range_succ, hP]
        have hi2 : i < P * κ n := by rw [← hN]; exact hi
        have hi2' : i' < P * κ n := by rw [← hN]; exact hi'
        have hqn : i / P < κ n := Nat.div_lt_of_lt_mul hi2
        have hqn' : i' / P < κ n := Nat.div_lt_of_lt_mul hi2'
        have hdig : ∀ (m : ℕ), m < n → ∀ x : ℕ,
            (x / ∏ t ∈ Finset.range m, κ t) % κ m =
              ((x % P) / ∏ t ∈ Finset.range m, κ t) % κ m := by
          intro m hmn x
          set Q : ℕ := ∏ t ∈ Finset.range m, κ t with hQ
          have hQpos : 0 < Q := by
            rw [hQ]; exact Finset.prod_pos (fun t _ => hκ t)
          have hdvd : Q * κ m ∣ P := by
            have h1 : P = ∏ t ∈ Finset.range ((m + 1) + (n - (m + 1))), κ t := by
              rw [hP, show (m + 1) + (n - (m + 1)) = n from by omega]
            rw [h1, Finset.prod_range_add (f := κ) (n := m + 1) (m := n - (m + 1)),
              Finset.prod_range_succ, hQ]
            exact dvd_mul_right _ _
          obtain ⟨M, hM⟩ := hdvd
          have hx1 : x = Q * (κ m * (M * (x / P))) + x % P := by
            have e1 : x = P * (x / P) + x % P := by
              have h := Nat.mod_add_div x P
              omega
            have e2 : P * (x / P) = Q * (κ m * (M * (x / P))) := by
              rw [hM]; ring
            conv_lhs => rw [e1, e2]
          have hdiv : x / Q = κ m * (M * (x / P)) + (x % P) / Q := by
            conv_lhs => rw [hx1]
            exact Nat.mul_add_div hQpos _ _
          have hmod : (x / Q) % κ m = ((x % P) / Q) % κ m := by
            rw [hdiv, Nat.mul_add_mod]
          exact hmod
        by_cases hcase : i / P < i' / P
        · refine ⟨⟨n, Nat.lt_succ_self n⟩, ?_⟩
          show (i / ∏ t ∈ Finset.range n, κ t) % κ n <
            (i' / ∏ t ∈ Finset.range n, κ t) % κ n
          rw [← hP, Nat.mod_eq_of_lt hqn, Nat.mod_eq_of_lt hqn']
          exact hcase
        · have hge : i' / P ≤ i / P := by omega
          have hr : i % P < i' % P := by
            have e1 : i = P * (i / P) + i % P := by
              have h := Nat.mod_add_div i P
              omega
            have e2 : i' = P * (i' / P) + i' % P := by
              have h := Nat.mod_add_div i' P
              omega
            have e3 : P * (i' / P) ≤ P * (i / P) := by
              have h := Nat.mul_le_mul_left P hge
              simpa only [mul_comm] using h
            omega
          have hb1 : i % P < ∏ t ∈ Finset.range n, κ t := by
            rw [hP]; exact Nat.mod_lt i hPpos
          have hb2 : i' % P < ∏ t ∈ Finset.range n, κ t := by
            rw [hP]; exact Nat.mod_lt i' hPpos
          obtain ⟨j, hj⟩ := ih κ hκ (i % P) (i' % P) hb1 hb2 hr
          refine ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, ?_⟩
          show (i / ∏ t ∈ Finset.range j.1, κ t) % κ j.1 <
            (i' / ∏ t ∈ Finset.range j.1, κ t) % κ j.1
          rw [hdig j.1 j.2 i, hdig j.1 j.2 i']
          exact hj
  have hpos : ∀ k : TI, 1 ≤ (k.1 : ℕ) := by
    intro k
    have h0 : (k.1 : ℕ) ≠ 0 := by
      intro h
      exact k.2 (Fin.ext h)
    omega
  have hprod : ∀ (B : ℕ), B ≤ d →
      (∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < B), K k'.1) =
        ∏ t ∈ Finset.range (B - 1), κ t := by
    intro B hB
    refine Finset.prod_bij (fun (k' : TI) (_ : k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < B)) => k'.1 - 1) ?_ ?_ ?_ ?_
    · intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hk' ⊢
      have h1 := hpos k'
      omega
    · intro k1 hk1 k2 hk2 heq
      have h1 := hpos k1
      have h2 := hpos k2
      have h3 : (k1.1 : ℕ) = (k2.1 : ℕ) := by
        have heq' : (k1.1 : ℕ) - 1 = (k2.1 : ℕ) - 1 := heq
        omega
      exact Subtype.ext (Fin.ext h3)
    · intro t ht
      simp only [Finset.mem_range] at ht
      refine ⟨⟨⟨t + 1, by omega⟩, ?_⟩, ?_, ?_⟩
      · intro hh
        have h2 : (⟨t + 1, by omega⟩ : Fin d).1 = i0.1 := by rw [hh]
        simp only [i0] at h2
        omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · show t + 1 - 1 = t
        omega
    · intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
      have h1 := hpos k'
      rw [hκeq (k'.1 - 1) (by omega : k'.1 - 1 + 1 < d)]
      show levK ℓ k'.1 = levK ℓ ⟨k'.1 - 1 + 1, _⟩
      have hfin : (⟨(k'.1 : ℕ) - 1 + 1, (by omega : (k'.1 : ℕ) - 1 + 1 < d)⟩ : Fin d) = k'.1 := by
        apply Fin.ext
        show ((k'.1 : ℕ) - 1 + 1) = (k'.1 : ℕ)
        omega
      rw [hfin]
  have hprek : ∀ k : TI, pre k = ∏ t ∈ Finset.range (k.1 - 1), κ t := by
    intro k
    exact hprod (k.1 : ℕ) k.1.2.le
  have hNblk : Nblk = ∏ t ∈ Finset.range (d - 1), κ t := by
    have hf : (Finset.univ.filter (fun k' : TI => k'.1 < d)) = (Finset.univ : Finset TI) := by
      ext k'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact k'.1.2
    show (∏ k : TI, K k.1) = ∏ t ∈ Finset.range (d - 1), κ t
    rw [← hf]
    exact hprod d le_rfl
  have hbi : i < ∏ t ∈ Finset.range (d - 1), κ t := by rw [← hNblk]; exact hi
  have hbi' : i' < ∏ t ∈ Finset.range (d - 1), κ t := by rw [← hNblk]; exact hi'
  obtain ⟨j, hj⟩ := key (d - 1) κ hκpos i i' hbi hbi' hlt
  have hjlt : j.1 + 1 < d := by omega
  have hne : (⟨j.1 + 1, hjlt⟩ : Fin d) ≠ i0 := by
    intro hh
    have h2 : (⟨j.1 + 1, hjlt⟩ : Fin d).1 = i0.1 := by rw [hh]
    simp only [i0] at h2
    omega
  let r : TI := ⟨⟨j.1 + 1, hjlt⟩, hne⟩
  have hr1 : r.1 = (⟨j.1 + 1, hjlt⟩ : Fin d) := rfl
  have hpre_r : pre r = ∏ t ∈ Finset.range j.1, κ t := by
    rw [hprek r, hr1]
    show (∏ t ∈ Finset.range ((j.1 + 1) - 1), κ t) = ∏ t ∈ Finset.range j.1, κ t
    rw [show (j.1 + 1) - 1 = j.1 from by omega]
  have hK_r : K r.1 = κ j.1 := by
    rw [hr1]
    exact (hκeq j.1 hjlt).symm
  refine ⟨r, ?_⟩
  show (i / pre r) % K r.1 < (i' / pre r) % K r.1
  rw [hpre_r, hK_r]
  exact hj
  /- @proof-region region.target-node.session.d48b263a6f3de019 end -/

end
end Statlib.Imported

