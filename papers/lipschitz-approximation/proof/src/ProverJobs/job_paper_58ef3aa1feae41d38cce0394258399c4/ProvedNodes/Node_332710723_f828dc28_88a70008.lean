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
theorem statopia_math_node_332710723_f828dc28 : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (i0 : Fin d) (hi0 : (i0 : ℕ) = 0),
    (let TI := {k : Fin d // k ≠ i0}
     let pre : TI → ℕ :=
       fun k => ∏ k' ∈ (Finset.univ : Finset TI).filter (fun k' => k'.1 < k.1), levK ℓ k'.1
     let dec : (i : ℕ) → (k : TI) → Fin (levK ℓ k.1) :=
       fun i k => ⟨(i / pre k) % levK ℓ k.1,
         Nat.mod_lt _ (by simp only [levK]; exact Nat.two_pow_pos _)⟩
     let Nblk : ℕ := ∏ k : TI, levK ℓ k.1
     (Finset.univ.filter (fun i : Fin Nblk => ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2)).card
       = ∏ k : TI, min 2 (levK ℓ k.1)) := by
  /- @proof-region region.target-node.session.ad5cd0007e6d8f40 begin -/
  intro d hd ℓ i0 hi0
  classical
  have key : ∀ (n : ℕ) (α : Type) [LinearOrder α] [Fintype α] (K : α → ℕ) (hK : ∀ a, 0 < K a),
      Fintype.card α = n →
      Function.Injective (fun (i : Fin (∏ a, K a)) (a : α) =>
        (⟨((i : ℕ) / (∏ b ∈ (Finset.univ : Finset α).filter (fun b => b < a), K b)) % K a,
          Nat.mod_lt _ (hK a)⟩ : Fin (K a))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro α _ _ K hK hcard i j hdij
      rcases isEmpty_or_nonempty α with hemp | hne
      · haveI := hemp
        have hN1 : (∏ a, K a) = 1 := Finset.prod_eq_one (fun a _ => isEmptyElim a)
        apply Fin.ext
        have hi := i.isLt
        have hj := j.isLt
        omega
      · haveI : Nonempty α := hne
        let a0 : α := Classical.arbitrary α
        let H0 : (Finset.univ : Finset α).Nonempty := ⟨a0, Finset.mem_univ a0⟩
        let m0 : α := (Finset.univ : Finset α).min' H0
        have hm0le : ∀ a : α, m0 ≤ a := fun a => Finset.min'_le _ a (Finset.mem_univ a)
        have hm0lt : ∀ a : α, a ≠ m0 → m0 < a := fun a ha => lt_of_le_of_ne (hm0le a) (Ne.symm ha)
        let β := {a : α // a ≠ m0}
        let Kβ : β → ℕ := fun a => K a.val
        have hKβ : ∀ a : β, 0 < Kβ a := fun a => hK a.val
        have hcardβ : Fintype.card β = (Finset.univ.erase m0).card :=
          Fintype.card_of_subtype (Finset.univ.erase m0) (fun x => by simp [Finset.mem_erase])
        have hβlt : Fintype.card β < n := by
          rw [hcardβ, Finset.card_erase_of_mem (Finset.mem_univ m0), Finset.card_univ, ← hcard]
          have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr hne
          omega
        have ihβ := ih (Fintype.card β) hβlt β Kβ hKβ rfl
        have hN : (∏ a : α, K a) = K m0 * (∏ a : β, Kβ a) := by
          rw [← Finset.insert_erase (Finset.mem_univ m0), Finset.prod_insert (by simp)]
          congr 1
          exact Finset.prod_subtype (s := Finset.univ.erase m0) (p := fun a : α => a ≠ m0) (fun x => by simp [Finset.mem_erase]) K
        have hpre : ∀ a : β, (∏ b ∈ (Finset.univ : Finset α).filter (fun b => b < a.val), K b)
            = K m0 * (∏ b ∈ (Finset.univ : Finset β).filter (fun b => b < a), Kβ b) := by
          intro a
          have hS : (Finset.univ : Finset α).filter (fun b => b < a.val)
              = insert m0 (((Finset.univ : Finset β).filter (fun b => b < a)).image Subtype.val) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
            constructor
            · intro hx
              by_cases hxm : x = m0
              · exact Or.inl hxm
              · exact Or.inr ⟨⟨x, hxm⟩, by simpa using hx, rfl⟩
            · rintro (rfl | ⟨b, hb, rfl⟩)
              · exact hm0lt a a.2
              · exact hb
          have hm0ni : m0 ∉ ((Finset.univ : Finset β).filter (fun b => b < a)).image Subtype.val := by
            intro h
            simp only [Finset.mem_image] at h
            obtain ⟨b, -, hb⟩ := h
            exact b.2 hb
          rw [hS, Finset.prod_insert hm0ni, Finset.prod_image (fun x _ y _ h => Subtype.val_injective h)]
        have hval : ∀ a : α, ((i : ℕ) / (∏ b ∈ (Finset.univ : Finset α).filter (fun b => b < a), K b)) % K a
            = ((j : ℕ) / (∏ b ∈ (Finset.univ : Finset α).filter (fun b => b < a), K b)) % K a :=
          fun a => congrArg Fin.val (congrFun hdij a)
        have hP0 : (∏ b ∈ (Finset.univ : Finset α).filter (fun b => b < m0), K b) = 1 := by
          rw [Finset.filter_eq_empty_iff.mpr (fun b _ hb => absurd hb (not_lt.mpr (hm0le b))), Finset.prod_empty]
        have hs : (i : ℕ) % K m0 = (j : ℕ) % K m0 := by
          have h := hval m0
          simpa [hP0] using h
        have hiN : (i : ℕ) < K m0 * (∏ a : β, Kβ a) := by
          rw [← hN]; exact i.isLt
        have hjN : (j : ℕ) < K m0 * (∏ a : β, Kβ a) := by
          rw [← hN]; exact j.isLt
        have hqi : (i : ℕ) / K m0 < ∏ a : β, Kβ a := by
          rw [Nat.div_lt_iff_lt_mul (hK m0), Nat.mul_comm]; exact hiN
        have hqj : (j : ℕ) / K m0 < ∏ a : β, Kβ a := by
          rw [Nat.div_lt_iff_lt_mul (hK m0), Nat.mul_comm]; exact hjN
        have hq : (i : ℕ) / K m0 = (j : ℕ) / K m0 := by
          have hβdig : ∀ a : β, (((i : ℕ) / K m0) / (∏ b ∈ (Finset.univ : Finset β).filter (fun b => b < a), Kβ b)) % Kβ a
              = (((j : ℕ) / K m0) / (∏ b ∈ (Finset.univ : Finset β).filter (fun b => b < a), Kβ b)) % Kβ a := by
            intro a
            have h := hval a.val
            have hp := hpre a
            show (((i : ℕ) / K m0) / (∏ b ∈ (Finset.univ : Finset β).filter (fun b => b < a), Kβ b)) % K a.val
              = (((j : ℕ) / K m0) / (∏ b ∈ (Finset.univ : Finset β).filter (fun b => b < a), Kβ b)) % K a.val
            rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← hp]
            exact h
          have hfin : (fun (q : Fin (∏ a : β, Kβ a)) (a : β) => (⟨((q : ℕ) / (∏ b ∈ (Finset.univ : Finset β).filter (fun b => b < a), Kβ b)) % Kβ a, Nat.mod_lt _ (hKβ a)⟩ : Fin (Kβ a))) ⟨(i : ℕ) / K m0, hqi⟩
              = (fun (q : Fin (∏ a : β, Kβ a)) (a : β) => (⟨((q : ℕ) / (∏ b ∈ (Finset.univ : Finset β).filter (fun b => b < a), Kβ b)) % Kβ a, Nat.mod_lt _ (hKβ a)⟩ : Fin (Kβ a))) ⟨(j : ℕ) / K m0, hqj⟩ := by
            funext a
            exact Fin.ext (hβdig a)
          exact congrArg Fin.val (ihβ hfin)
        apply Fin.ext
        calc (i : ℕ) = K m0 * ((i : ℕ) / K m0) + (i : ℕ) % K m0 := (Nat.div_add_mod (i : ℕ) (K m0)).symm
          _ = K m0 * ((j : ℕ) / K m0) + (j : ℕ) % K m0 := by rw [hq, hs]
          _ = (j : ℕ) := Nat.div_add_mod (j : ℕ) (K m0)
  dsimp only
  let Sub := {k : Fin d // k ≠ i0}
  let K : Sub → ℕ := fun k => levK ℓ k.1
  have hKpos : ∀ k : Sub, 0 < K k := fun k => by simp only [K, levK]; exact Nat.two_pow_pos _
  change (Finset.univ.filter (fun i : Fin (∏ k : Sub, K k) => ∀ k : Sub, ((i : ℕ) / (∏ k' ∈ (Finset.univ : Finset Sub).filter (fun k' => k' < k), K k')) % K k < 2)).card = ∏ k : Sub, min 2 (K k)
  have hsub : (Finset.univ.filter (fun i : Fin (∏ k : Sub, K k) => ∀ k : Sub, ((i : ℕ) / (∏ k' ∈ (Finset.univ : Finset Sub).filter (fun k' => k' < k), K k')) % K k < 2)).card = ∏ k : Sub, min 2 (K k) := by
    rw [← Fintype.card_subtype (fun i : Fin (∏ k : Sub, K k) => ∀ k : Sub, ((i : ℕ) / (∏ k' ∈ (Finset.univ : Finset Sub).filter (fun k' => k' < k), K k')) % K k < 2)]
    let d : Fin (∏ k : Sub, K k) → (k : Sub) → Fin (K k) := fun i k => ⟨((i : ℕ) / (∏ k' ∈ (Finset.univ : Finset Sub).filter (fun k' => k' < k), K k')) % K k, Nat.mod_lt _ (hKpos k)⟩
    have hkey : Function.Injective d := key (Fintype.card Sub) Sub K hKpos rfl
    change Fintype.card {i : Fin (∏ k : Sub, K k) // ∀ k : Sub, (d i k : ℕ) < 2} = ∏ k : Sub, min 2 (K k)
    have hcardeq : Fintype.card (Fin (∏ k : Sub, K k)) = Fintype.card ((k : Sub) → Fin (K k)) := by
      rw [Fintype.card_fin, Fintype.card_pi]
      simp
    have hbij : Function.Bijective d := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hkey, hcardeq⟩
    rw [Fintype.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective d hbij) (fun i => Iff.rfl) : {i : Fin (∏ k : Sub, K k) // ∀ k : Sub, (d i k : ℕ) < 2} ≃ {f : (k : Sub) → Fin (K k) // ∀ k, (f k : ℕ) < 2})]
    rw [Fintype.card_subtype (fun f : (k : Sub) → Fin (K k) => ∀ k, (f k : ℕ) < 2)]
    have hpi : (Finset.univ.filter (fun f : (k : Sub) → Fin (K k) => ∀ k, (f k : ℕ) < 2)) = Fintype.piFinset (fun k => (Finset.univ : Finset (Fin (K k))).filter (fun x : Fin (K k) => (x : ℕ) < 2)) := by
      ext f
      simp [Fintype.mem_piFinset, Finset.mem_filter]
    rw [hpi, Fintype.card_piFinset]
    apply Finset.prod_congr rfl
    intro k _
    have hfil : (Finset.univ.filter (fun x : Fin (K k) => (x : ℕ) < 2)) = (Finset.univ.filter (fun x : Fin (K k) => (x : ℕ) < min 2 (K k))) := by
      apply Finset.filter_congr
      intro x _
      rw [Nat.lt_min]
      exact ⟨fun h => ⟨h, x.isLt⟩, fun h => h.1⟩
    rw [hfil, ← Fintype.card_subtype (fun x : Fin (K k) => (x : ℕ) < min 2 (K k))]
    exact Fintype.card_fin_lt_of_le (min_le_right 2 (K k))
  exact hsub
  /- @proof-region region.target-node.session.ad5cd0007e6d8f40 end -/

end
end Statlib.Imported

