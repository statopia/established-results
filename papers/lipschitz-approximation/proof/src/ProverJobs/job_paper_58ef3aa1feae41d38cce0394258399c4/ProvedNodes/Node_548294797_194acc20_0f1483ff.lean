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
theorem statopia_math_node_548294797_194acc20 : ∀ (m D : ℕ) (hm : 1 ≤ m)
    (f : Fin m → ℕ → ℝ)
    (hf : ∀ (j : Fin m) (l : ℕ), l ≤ D → 0 ≤ f j l),
    ∃ s : Fin m → ℕ → ℝ,
      (∀ (j : Fin m) (l : ℕ), l ≤ D → 0 ≤ s j l) ∧
        (∀ (j : Fin m) (l : ℕ), D < l → s j l = 1) ∧
          (∀ j : Fin m, ∏ l ∈ Finset.range (D + 1), s j l = 1) ∧
            (⨆ j : Fin m, s j 0 * f j 0) *
                (∏ l ∈ Finset.range D, ⨆ j : Fin m, s j (l + 1) * f j (l + 1))
              ≤ (⨆ j : Fin m, ∏ l ∈ Finset.range (D + 1), f j l) + 1 := by
  /- @proof-region region.target-node.session.356a9fe49f375459 begin -/
  intro m D hm f hf
  let j₀ : Fin m := ⟨0, by omega⟩
  haveI : Nonempty (Fin m) := ⟨j₀⟩
  let P : ℝ := ⨆ j : Fin m, ∏ l ∈ Finset.range (D + 1), f j l
  let T : ℝ := P + 1
  have hbddP : BddAbove (Set.range fun j : Fin m => ∏ l ∈ Finset.range (D + 1), f j l) := by
    apply Set.Finite.bddAbove
    exact Set.finite_range _
  have hρ_le_P : ∀ j : Fin m, (∏ l ∈ Finset.range (D + 1), f j l) ≤ P := by
    intro j
    exact le_ciSup hbddP j
  have hP_nonneg : 0 ≤ P := by
    have h0 : 0 ≤ ∏ l ∈ Finset.range (D + 1), f j₀ l := by
      apply Finset.prod_nonneg
      intro l hl
      rw [Finset.mem_range] at hl
      exact hf j₀ l (by omega)
    exact le_trans h0 (hρ_le_P j₀)
  have hT_pos : 0 < T := by
    simp only [T]
    linarith
  have key : ∀ j : Fin m, ∃ v : ℕ → ℝ,
      (∀ l, l ≤ D → 0 < v l) ∧ (∀ l, l ≤ D → f j l ≤ v l) ∧
        (∏ l ∈ Finset.range (D + 1), v l = T) := by
    intro j
    have mk : ∀ (e : ℕ) (v0 : ℕ → ℝ),
        e ∈ Finset.range (D + 1) →
        (∀ l, l ≤ D → 0 < v0 l) →
        (∀ l, l ≤ D → f j l ≤ v0 l) →
        (0 < ∏ k ∈ (Finset.range (D + 1)).erase e, v0 k) →
        (f j e * (∏ k ∈ (Finset.range (D + 1)).erase e, v0 k) ≤ T) →
        ∃ v : ℕ → ℝ, (∀ l, l ≤ D → 0 < v l) ∧ (∀ l, l ≤ D → f j l ≤ v l) ∧
          (∏ l ∈ Finset.range (D + 1), v l = T) := by
      intro e v0 he hpos hge hWpos hbound
      let W : ℝ := ∏ k ∈ (Finset.range (D + 1)).erase e, v0 k
      let v : ℕ → ℝ := fun l => if l = e then T / W else v0 l
      refine ⟨v, ?_, ?_, ?_⟩
      · intro l hl
        show 0 < (if l = e then T / W else v0 l)
        by_cases hle : l = e
        · rw [if_pos hle]
          exact div_pos hT_pos hWpos
        · rw [if_neg hle]
          exact hpos l hl
      · intro l hl
        show f j l ≤ (if l = e then T / W else v0 l)
        by_cases hle : l = e
        · rw [if_pos hle, hle]
          exact (le_div_iff₀ hWpos).mpr hbound
        · rw [if_neg hle]
          exact hge l hl
      · have hsplit : Finset.range (D + 1) = insert e ((Finset.range (D + 1)).erase e) :=
          (Finset.insert_erase he).symm
        rw [hsplit, Finset.prod_insert (by simp : e ∉ (Finset.range (D + 1)).erase e)]
        have hve : v e = T / W := by
          show (if e = e then T / W else v0 e) = T / W
          exact if_pos rfl
        have hrest : (∏ x ∈ (Finset.range (D + 1)).erase e, v x) = W := by
          have hc : (∏ x ∈ (Finset.range (D + 1)).erase e, v x)
              = ∏ x ∈ (Finset.range (D + 1)).erase e, v0 x := by
            apply Finset.prod_congr rfl
            intro x hx
            rw [Finset.mem_erase] at hx
            show (if x = e then T / W else v0 x) = v0 x
            exact if_neg hx.1
          rw [hc]
        rw [hve, hrest]
        exact div_mul_cancel₀ T (ne_of_gt hWpos)
    by_cases hzero : ∃ l ∈ Finset.range (D + 1), f j l = 0
    · obtain ⟨e, he_mem, he_zero⟩ := hzero
      let v0 : ℕ → ℝ := fun l => if f j l = 0 then 1 else f j l
      have hv0pos : ∀ l, l ≤ D → 0 < v0 l := by
        intro l hl
        show 0 < (if f j l = 0 then 1 else f j l)
        by_cases h : f j l = 0
        · rw [if_pos h]; norm_num
        · rw [if_neg h]
          exact lt_of_le_of_ne (hf j l hl) (Ne.symm h)
      have hv0ge : ∀ l, l ≤ D → f j l ≤ v0 l := by
        intro l hl
        show f j l ≤ (if f j l = 0 then 1 else f j l)
        by_cases h : f j l = 0
        · rw [if_pos h, h]; norm_num
        · rw [if_neg h]
      have hWpos : 0 < ∏ k ∈ (Finset.range (D + 1)).erase e, v0 k := by
        apply Finset.prod_pos
        intro k hk
        rw [Finset.mem_erase] at hk
        obtain ⟨-, hk⟩ := hk
        rw [Finset.mem_range] at hk
        exact hv0pos k (by omega)
      have hbound : f j e * (∏ k ∈ (Finset.range (D + 1)).erase e, v0 k) ≤ T := by
        rw [he_zero, zero_mul]
        exact le_of_lt hT_pos
      exact mk e v0 he_mem hv0pos hv0ge hWpos hbound
    · push_neg at hzero
      let v0 : ℕ → ℝ := fun l => if f j l = 0 then 1 else f j l
      have he_mem : 0 ∈ Finset.range (D + 1) := by rw [Finset.mem_range]; omega
      have hv0eq : ∀ l, l ≤ D → v0 l = f j l := by
        intro l hl
        show (if f j l = 0 then 1 else f j l) = f j l
        exact if_neg (hzero l (by rw [Finset.mem_range]; omega))
      have hv0pos : ∀ l, l ≤ D → 0 < v0 l := by
        intro l hl
        rw [hv0eq l hl]
        exact lt_of_le_of_ne (hf j l hl) (Ne.symm (hzero l (by rw [Finset.mem_range]; omega)))
      have hv0ge : ∀ l, l ≤ D → f j l ≤ v0 l := by
        intro l hl
        rw [hv0eq l hl]
      have hWpos : 0 < ∏ k ∈ (Finset.range (D + 1)).erase 0, v0 k := by
        apply Finset.prod_pos
        intro k hk
        rw [Finset.mem_erase] at hk
        obtain ⟨-, hk⟩ := hk
        rw [Finset.mem_range] at hk
        exact hv0pos k (by omega)
      have hprod_v0 : (∏ k ∈ Finset.range (D + 1), v0 k)
          = f j 0 * ∏ k ∈ (Finset.range (D + 1)).erase 0, v0 k := by
        have hinsert : insert 0 ((Finset.range (D + 1)).erase 0) = Finset.range (D + 1) :=
          Finset.insert_erase he_mem
        calc (∏ k ∈ Finset.range (D + 1), v0 k)
            = ∏ k ∈ insert 0 ((Finset.range (D + 1)).erase 0), v0 k := by rw [hinsert]
          _ = v0 0 * ∏ k ∈ (Finset.range (D + 1)).erase 0, v0 k :=
              Finset.prod_insert (by simp)
          _ = f j 0 * ∏ k ∈ (Finset.range (D + 1)).erase 0, v0 k := by rw [hv0eq 0 (Nat.zero_le D)]
      have hbound : f j 0 * (∏ k ∈ (Finset.range (D + 1)).erase 0, v0 k) ≤ T := by
        rw [← hprod_v0]
        have hfe : (∏ k ∈ Finset.range (D + 1), v0 k) = ∏ k ∈ Finset.range (D + 1), f j k := by
          apply Finset.prod_congr rfl
          intro k hk
          rw [Finset.mem_range] at hk
          exact hv0eq k (by omega)
        rw [hfe]
        change (∏ k ∈ Finset.range (D + 1), f j k) ≤ P + 1
        linarith [hρ_le_P j]
      exact mk 0 v0 he_mem hv0pos hv0ge hWpos hbound
  choose v hv using key
  let τ : ℕ → ℝ := fun l => if D = l then T else 1
  have hτ_pos : ∀ l, l ≤ D → 0 < τ l := by
    intro l hl
    simp only [τ]
    split_ifs with h
    · exact hT_pos
    · norm_num
  have hτ_prod : (∏ l ∈ Finset.range (D + 1), τ l) = T := by
    simp only [τ]
    rw [Finset.prod_ite_eq]
    simp
  let s : Fin m → ℕ → ℝ := fun j l => if l ≤ D then τ l / v j l else 1
  have hs_val : ∀ (j : Fin m) (l : ℕ), l ≤ D → s j l = τ l / v j l := by
    intro j l hl
    show (if l ≤ D then τ l / v j l else 1) = τ l / v j l
    simp only [if_pos hl]
  have hs_one : ∀ (j : Fin m) (l : ℕ), D < l → s j l = 1 := by
    intro j l hl
    show (if l ≤ D then τ l / v j l else 1) = 1
    simp only [if_neg (by omega : ¬ l ≤ D)]
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro j l hl
    rw [hs_val j l hl]
    exact div_nonneg (le_of_lt (hτ_pos l hl)) (le_of_lt ((hv j).1 l hl))
  · intro j l hl
    exact hs_one j l hl
  · intro j
    have h1 : (∏ l ∈ Finset.range (D + 1), s j l) = ∏ l ∈ Finset.range (D + 1), (τ l / v j l) := by
      apply Finset.prod_congr rfl
      intro l hl
      rw [Finset.mem_range] at hl
      exact hs_val j l (by omega)
    rw [h1, Finset.prod_div_distrib, hτ_prod, (hv j).2.2, div_self (ne_of_gt hT_pos)]
  · have hterm : ∀ (j : Fin m) (l : ℕ), l ≤ D → s j l * f j l ≤ τ l := by
      intro j l hl
      rw [hs_val j l hl]
      have hvpos : 0 < v j l := (hv j).1 l hl
      have hfv : f j l ≤ v j l := (hv j).2.1 l hl
      have hτnn : 0 ≤ τ l := le_of_lt (hτ_pos l hl)
      rw [div_mul_eq_mul_div, div_le_iff₀ hvpos]
      exact mul_le_mul_of_nonneg_left hfv hτnn
    have hsup_le : ∀ l, l ≤ D → (⨆ j : Fin m, s j l * f j l) ≤ τ l := by
      intro l hl
      exact ciSup_le (fun j => hterm j l hl)
    have hFnn : ∀ l, l ≤ D → 0 ≤ (⨆ j : Fin m, s j l * f j l) := by
      intro l hl
      have hbd : BddAbove (Set.range fun j : Fin m => s j l * f j l) :=
        ⟨τ l, by rintro x ⟨j, rfl⟩; exact hterm j l hl⟩
      have hterm_nn : 0 ≤ s j₀ l * f j₀ l := by
        apply mul_nonneg
        · rw [hs_val j₀ l hl]
          exact div_nonneg (le_of_lt (hτ_pos l hl)) (le_of_lt ((hv j₀).1 l hl))
        · exact hf j₀ l hl
      exact le_trans hterm_nn (le_ciSup hbd j₀)
    have hprod_le : (∏ l ∈ Finset.range D, (⨆ j : Fin m, s j (l + 1) * f j (l + 1)))
        ≤ ∏ l ∈ Finset.range D, τ (l + 1) := by
      apply Finset.prod_le_prod
      · intro l hl
        rw [Finset.mem_range] at hl
        exact hFnn (l + 1) (by omega)
      · intro l hl
        rw [Finset.mem_range] at hl
        exact hsup_le (l + 1) (by omega)
    have hprod_nn : 0 ≤ ∏ l ∈ Finset.range D, (⨆ j : Fin m, s j (l + 1) * f j (l + 1)) := by
      apply Finset.prod_nonneg
      intro l hl
      rw [Finset.mem_range] at hl
      exact hFnn (l + 1) (by omega)
    calc (⨆ j : Fin m, s j 0 * f j 0) * ∏ l ∈ Finset.range D, (⨆ j : Fin m, s j (l + 1) * f j (l + 1))
        ≤ τ 0 * ∏ l ∈ Finset.range D, τ (l + 1) := by
          apply mul_le_mul (hsup_le 0 (Nat.zero_le D)) hprod_le hprod_nn
            (le_of_lt (hτ_pos 0 (Nat.zero_le D)))
      _ = ∏ l ∈ Finset.range (D + 1), τ l := by
          rw [Finset.prod_range_succ']
          ring
      _ = T := hτ_prod
      _ = (⨆ j : Fin m, ∏ l ∈ Finset.range (D + 1), f j l) + 1 := by
          simp only [T, P]
  /- @proof-region region.target-node.session.356a9fe49f375459 end -/

end
end Statlib.Imported

