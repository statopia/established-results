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
theorem statopia_math_node_1270382841_961a5620 : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ),
    let i0 : Fin d := ⟨0, by omega⟩
    let TI := {k : Fin d // k ≠ i0}
    let K : TI → ℕ := fun k => levK ℓ k.1
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), K k'
    let Nblk : ℕ := ∏ k : TI, K k
    let TB := (k : TI) → Fin (K k)
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % K k,
        Nat.mod_lt _ (by show (0 : ℕ) < levK ℓ k.1; dsimp only [levK]; positivity)⟩
    let chi : TB → (k : TI) → Fin 2 := fun ab k =>
      ⟨(ab k : ℕ) % 2, Nat.mod_lt _ (by norm_num : (0 : ℕ) < 2)⟩
    let first : Fin Nblk → Prop := fun i => ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2
    (∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k)) →
      ∀ i : Fin Nblk, first i ↔ ∀ (j : ℕ), j < (i : ℕ) → chi (dec j) ≠ chi (dec (i : ℕ)) := by
  /- @proof-region region.target-node.session.855d5793d5974d88 begin -/
  intro d hd ℓ i0 TI K pre Nblk TB dec chi first hdec i
  have hdec' : ∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k) := hdec
  have hinj : Function.Injective (fun i : Fin Nblk => dec (i : ℕ)) := by
    intro a b hab
    apply Fin.ext
    have hab' : dec (a : ℕ) = dec (b : ℕ) := hab
    rw [hdec' a, hdec' b, hab']
  constructor
  · intro hf j hj heq
    have key : ∀ k : TI, (dec (i : ℕ) k : ℕ) ≤ (dec j k : ℕ) := by
      intro k
      have hv : ((chi (dec j)) k).val = ((chi (dec (i : ℕ))) k).val := by rw [heq]
      have h1 : (dec j k : ℕ) % 2 = (dec (i : ℕ) k : ℕ) % 2 := hv
      have h2 : (dec (i : ℕ) k : ℕ) % 2 = (dec (i : ℕ) k : ℕ) := Nat.mod_eq_of_lt (hf k)
      have h3 : (dec (i : ℕ) k : ℕ) = (dec j k : ℕ) % 2 := by rw [h2] at h1; exact h1.symm
      have h4 : (dec j k : ℕ) % 2 ≤ (dec j k : ℕ) := Nat.mod_le _ _
      omega
    have hsum_le : ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k) ≤ ∑ k : TI, ((dec j k : ℕ) * pre k) := by
      apply Finset.sum_le_sum
      intro k _
      gcongr
      exact key k
    have hjlt : j < Nblk := by
      have hi : (i : ℕ) < Nblk := i.isLt
      omega
    have h1 : j = ∑ k : TI, ((dec j k : ℕ) * pre k) := hdec' ⟨j, hjlt⟩
    have h2 : (i : ℕ) = ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k) := hdec' i
    omega
  · intro hall
    by_contra hnf
    have hk0exists : ∃ k : TI, 2 ≤ (dec (i : ℕ) k : ℕ) := by
      by_contra hcon
      push_neg at hcon
      exact hnf hcon
    obtain ⟨k₀, hk₀⟩ := hk0exists
    let d0 : ℕ := (dec (i : ℕ) k₀ : ℕ)
    have hd0lt : d0 < K k₀ := (dec (i : ℕ) k₀).isLt
    have hd0mod : d0 % 2 < K k₀ := by
      have h1 : d0 % 2 ≤ d0 := Nat.mod_le _ _
      omega
    let d' : TB := fun k =>
      ⟨if k = k₀ then d0 % 2 else (dec (i : ℕ) k : ℕ), by
        by_cases hk : k = k₀
        · rw [hk, if_pos rfl]
          exact hd0mod
        · rw [if_neg hk]
          exact (dec (i : ℕ) k).isLt⟩
    have hd'_same : (d' k₀ : ℕ) = d0 % 2 := by
      show (if k₀ = k₀ then d0 % 2 else (dec (i : ℕ) k₀ : ℕ)) = d0 % 2
      rw [if_pos rfl]
    have hd'_ne : ∀ k : TI, k ≠ k₀ → (d' k : ℕ) = (dec (i : ℕ) k : ℕ) := by
      intro k hk
      show (if k = k₀ then d0 % 2 else (dec (i : ℕ) k : ℕ)) = (dec (i : ℕ) k : ℕ)
      rw [if_neg hk]
    have hKpos : ∀ k : TI, 0 < K k := by
      intro k
      show 0 < levK ℓ k.1
      dsimp only [levK]
      positivity
    have hpre_pos : 0 < pre k₀ := by
      show 0 < ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k₀.1), K k'
      exact Finset.prod_pos (fun k' _ => hKpos k')
    have hcardTB : Fintype.card TB = Nblk := by
      show Fintype.card ((k : TI) → Fin (K k)) = ∏ k : TI, K k
      rw [Fintype.card_pi]
      simp
    have hcard : Fintype.card (Fin Nblk) = Fintype.card TB := by
      rw [Fintype.card_fin, hcardTB]
    have hsurj : Function.Surjective (fun i : Fin Nblk => dec (i : ℕ)) := by
      let e : Fin Nblk ≃ TB := Fintype.equivOfCardEq hcard
      have hg : Function.Injective (fun i : Fin Nblk => e.symm (dec (i : ℕ))) := by
        intro a b hab
        exact hinj (e.symm.injective hab)
      have hgs : Function.Surjective (fun i : Fin Nblk => e.symm (dec (i : ℕ))) :=
        (Finite.injective_iff_surjective (f := fun i : Fin Nblk => e.symm (dec (i : ℕ)))).mp hg
      intro y
      obtain ⟨a₀, ha₀⟩ := hgs (e.symm y)
      exact ⟨a₀, e.symm.injective ha₀⟩
    have hsum_lt : ∑ k : TI, ((d' k : ℕ) * pre k) < ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k) := by
      apply Finset.sum_lt_sum
      · intro k _
        by_cases hk : k = k₀
        · rw [hk, hd'_same]
          gcongr
          exact Nat.mod_le d0 2
        · rw [hd'_ne k hk]
      · refine ⟨k₀, Finset.mem_univ k₀, ?_⟩
        rw [hd'_same]
        have h1 : d0 % 2 < d0 := by
          have h2 : d0 % 2 < 2 := Nat.mod_lt _ (by norm_num)
          omega
        exact Nat.mul_lt_mul_of_pos_right h1 hpre_pos
    obtain ⟨j₀, hj₀⟩ := hsurj d'
    let j : ℕ := (j₀ : ℕ)
    have hjsum : j = ∑ k : TI, ((d' k : ℕ) * pre k) := by
      have h := hdec' j₀
      have hj₀' : dec (j₀ : ℕ) = d' := hj₀
      rw [hj₀'] at h
      exact h
    have hilt : (i : ℕ) = ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k) := hdec' i
    have hj_lt : j < (i : ℕ) := by omega
    have hdj : dec j = d' := hj₀
    have hchi : chi (dec j) = chi (dec (i : ℕ)) := by
      rw [hdj]
      funext k
      apply Fin.ext
      show (d' k : ℕ) % 2 = (dec (i : ℕ) k : ℕ) % 2
      by_cases hk : k = k₀
      · rw [hk, hd'_same]
        exact Nat.mod_eq_of_lt (Nat.mod_lt d0 (by norm_num : (0 : ℕ) < 2))
      · rw [hd'_ne k hk]
    exact hall j hj_lt hchi
  /- @proof-region region.target-node.session.855d5793d5974d88 end -/

end
end Statlib.Imported

