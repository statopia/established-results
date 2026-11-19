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
theorem statopia_math_node_1710804949_c6f16f91 : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ),
    let i0 : Fin d := ⟨0, by omega⟩
    let TI : Type := {k : Fin d // k ≠ i0}
    let K : TI → ℕ := fun k => levK ℓ k.1
    let pre : TI → ℕ := fun k => ∏ k' ∈ Finset.univ.filter (fun k' : TI => k'.1 < k.1), K k'
    let Nblk : ℕ := ∏ k : TI, K k
    let TB : Type := (k : TI) → Fin (K k)
    let dec : ℕ → TB := fun i k =>
      ⟨(i / pre k) % K k, by
        have hK : 0 < K k := by
          show 0 < levK ℓ k.1
          unfold levK
          positivity
        exact Nat.mod_lt _ hK⟩
    let first : Fin Nblk → Prop := fun i => ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2
    (∀ i : Fin Nblk, (i : ℕ) = ∑ k : TI, ((dec (i : ℕ) k : ℕ) * pre k)) →
      (Fintype.card {i : Fin Nblk // first i} = ∏ k : TI, min 2 (K k)) ∧
        (Fintype.card {i : Fin Nblk // ¬ first i} = Nblk - (∏ k : TI, min 2 (K k))) ∧
          Nonempty ({i : Fin Nblk // ¬ first i} ≃ Fin (Nblk - (∏ k : TI, min 2 (K k)))) := by
  /- @proof-region region.target-node.session.2ff2ef0260be479f begin -/
  intro d hd ℓ i0 TI K pre Nblk TB dec first hdec
  have hcard2 : ∀ n : ℕ, Fintype.card {x : Fin n // (x : ℕ) < 2} = min 2 n := by
    intro n
    rw [← Fintype.card_fin (min 2 n)]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun x => ⟨(x.1 : ℕ), lt_min x.2 x.1.isLt⟩
        invFun := fun y => ⟨⟨(y.1 : ℕ), lt_of_lt_of_le y.2 (min_le_right 2 n)⟩,
          lt_of_lt_of_le y.2 (min_le_left 2 n)⟩
        left_inv := ?_
        right_inv := ?_ }
    · intro x; apply Subtype.ext; apply Fin.ext; rfl
    · intro y; apply Fin.ext; rfl
  have hinj : Function.Injective (fun i : Fin Nblk => dec (i : ℕ)) := by
    intro a b hab
    apply Fin.ext
    have hab' : dec (a : ℕ) = dec (b : ℕ) := hab
    rw [hdec a, hdec b, hab']
  have hcardTB : Fintype.card TB = Nblk := by
    show Fintype.card (∀ k : TI, Fin (K k)) = ∏ k : TI, K k
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro k _
    rw [Fintype.card_fin]
  have hcard : Fintype.card (Fin Nblk) = Fintype.card TB := by
    rw [Fintype.card_fin]
    exact hcardTB.symm
  have hsurj : Function.Surjective (fun i : Fin Nblk => dec (i : ℕ)) :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).mp hinj
  have hC5 : Fintype.card {i : Fin Nblk // first i} = ∏ k : TI, min 2 (K k) := by
    have hsub : Fintype.card {i : Fin Nblk // first i}
        = Fintype.card {ab : TB // ∀ k : TI, (ab k : ℕ) < 2} := by
      apply Fintype.card_congr
      refine
        { toFun := fun x => ⟨dec (x.1 : ℕ), fun k => x.2 k⟩
          invFun := fun y =>
            ⟨Classical.choose (hsurj y.1), fun k => by
              have hspec : dec ((Classical.choose (hsurj y.1)).val) = y.1 :=
                Classical.choose_spec (hsurj y.1)
              rw [hspec]; exact y.2 k⟩
          left_inv := ?_
          right_inv := ?_ }
      · intro x
        apply Subtype.ext
        exact hinj (Classical.choose_spec (hsurj (dec (x.1 : ℕ))))
      · intro y
        apply Subtype.ext
        exact Classical.choose_spec (hsurj y.1)
    rw [hsub]
    have hpi : Fintype.card {ab : TB // ∀ k : TI, (ab k : ℕ) < 2}
        = Fintype.card ((k : TI) → {x : Fin (K k) // (x : ℕ) < 2}) := by
      apply Fintype.card_congr
      refine
        { toFun := fun x => fun k => ⟨x.1 k, x.2 k⟩
          invFun := fun f => ⟨fun k => (f k).1, fun k => (f k).2⟩
          left_inv := ?_
          right_inv := ?_ }
      · intro x
        apply Subtype.ext
        funext k
        rfl
      · intro f
        funext k
        apply Subtype.ext
        rfl
    rw [hpi, Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro k _
    exact hcard2 (K k)
  have hC6 : Fintype.card {i : Fin Nblk // ¬ first i} = Nblk - ∏ k : TI, min 2 (K k) := by
    rw [Fintype.card_subtype_compl first, Fintype.card_fin, hC5]
  have hC7 : Nonempty ({i : Fin Nblk // ¬ first i} ≃ Fin (Nblk - ∏ k : TI, min 2 (K k))) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_fin]
    exact hC6
  exact ⟨hC5, hC6, hC7⟩
  /- @proof-region region.target-node.session.2ff2ef0260be479f end -/

end
end Statlib.Imported

