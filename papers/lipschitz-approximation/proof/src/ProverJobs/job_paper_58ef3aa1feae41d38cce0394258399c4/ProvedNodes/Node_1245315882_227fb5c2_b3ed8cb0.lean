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
theorem statopia_math_node_1245315882_227fb5c2 : ∀ (m D : ℕ) (hm : 1 ≤ m) (hD : 1 ≤ D)
    (f : Fin m → ℕ → ℝ)
    (hf_nonneg : ∀ (j : Fin m) (l : ℕ), l ≤ D → 0 ≤ f j l)
    (hP : 0 < ⨆ j : Fin m, ∏ l ∈ Finset.range (D + 1), f j l),
    ∃ s : Fin m → ℕ → ℝ,
      (∀ (j : Fin m) (l : ℕ), l ≤ D → 0 ≤ s j l) ∧
      (∀ (j : Fin m) (l : ℕ), D < l → s j l = 1) ∧
      (∀ j : Fin m, ∏ l ∈ Finset.range (D + 1), s j l = 1) ∧
      (∀ l : ℕ, l ≤ D →
        (⨆ j : Fin m, s j l * f j l) ≤ (⨆ j : Fin m, f j l)) ∧
      ((⨆ j : Fin m, s j 0 * f j 0) *
          (∏ l ∈ Finset.range D, ⨆ j : Fin m, s j (l + 1) * f j (l + 1))
        ≤ (⨆ j : Fin m, ∏ l ∈ Finset.range (D + 1), f j l)) := by
  /- @proof-region region.target-node.session.459e51e139f535ee begin -/
  intro m D hm hD f hf_nonneg hP
  classical
  haveI hmne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  set T : Finset ℕ := Finset.range (D + 1) with hT
  set C : ℕ → ℝ := fun l => ⨆ j : Fin m, f j l with hC
  set P : ℝ := ⨆ j : Fin m, ∏ l ∈ T, f j l with hPdef
  have hPpos : 0 < P := hP
  set ρ : Fin m → ℝ := fun j => ∏ l ∈ T, f j l with hρ
  set t : ℕ → ℝ := fun l => if l < D then C l else if l = D then P / (∏ k ∈ Finset.range D, C k) else 1 with ht
  set pos : Fin m → Finset ℕ := fun j => T.filter (fun l => f j l ≠ 0) with hpos
  set A : Fin m → ℝ := fun j => ∏ l ∈ pos j, f j l with hA
  set Bt : Fin m → ℝ := fun j => ∏ l ∈ pos j, t l with hBt
  set l₀ : Fin m → ℕ := fun j => if h : ∃ l, l ∈ T ∧ f j l = 0 then h.choose else 0 with hl₀
  set s : Fin m → ℕ → ℝ := fun j l => if l ≤ D then (if f j l = 0 then 1 else t l / f j l) * (if l = l₀ j then A j / Bt j else 1) else 1 with hs
  have hf_le_C : ∀ (j : Fin m) (l : ℕ), f j l ≤ C l := by
    intro j l
    exact Finite.le_ciSup (fun j => f j l) j
  have hC_nn : ∀ l, l ≤ D → 0 ≤ C l := by
    intro l hl
    exact Real.iSup_nonneg (fun j => hf_nonneg j l hl)
  have hC_pos : ∀ l, l ≤ D → 0 < C l := by
    intro l hl
    by_contra hcon
    push_neg at hcon
    have h0 : C l = 0 := le_antisymm hcon (hC_nn l hl)
    have hlT : l ∈ T := by rw [hT]; exact Finset.mem_range.mpr (by omega)
    have hPle : P ≤ 0 := by
      refine ciSup_le (fun j => ?_)
      have hz : f j l = 0 := by
        have h1 : f j l ≤ 0 := by simpa [h0] using hf_le_C j l
        exact le_antisymm h1 (hf_nonneg j l hl)
      have hrho : ρ j = 0 := by
        show ∏ k ∈ T, f j k = 0
        exact Finset.prod_eq_zero hlT hz
      exact le_of_eq hrho
    exact absurd hPle (not_le.mpr hPpos)
  have hrho_le_P : ∀ j : Fin m, ρ j ≤ P := by
    intro j
    exact Finite.le_ciSup (fun j => ∏ l ∈ T, f j l) j
  have hprodC_pos : 0 < ∏ k ∈ Finset.range D, C k := by
    refine Finset.prod_pos (fun k hk => ?_)
    exact hC_pos k (by have hk' := Finset.mem_range.mp hk; omega)
  have hP_le : P ≤ (∏ k ∈ Finset.range D, C k) * C D := by
    refine ciSup_le (fun j => ?_)
    have h1 : ∏ k ∈ Finset.range D, f j k ≤ ∏ k ∈ Finset.range D, C k := by
      refine Finset.prod_le_prod (fun k hk => ?_) (fun k hk => hf_le_C j k)
      exact hf_nonneg j k (by have hk' := Finset.mem_range.mp hk; omega)
    have h3 : ∏ l ∈ T, f j l = (∏ k ∈ Finset.range D, f j k) * f j D := by
      rw [hT, Finset.prod_range_succ]
    calc ∏ l ∈ T, f j l = (∏ k ∈ Finset.range D, f j k) * f j D := h3
      _ ≤ (∏ k ∈ Finset.range D, C k) * C D :=
        mul_le_mul h1 (hf_le_C j D) (hf_nonneg j D (le_refl D)) (le_of_lt hprodC_pos)
  have ht_eq_lt : ∀ l, l < D → t l = C l := by
    intro l hl
    simp [ht, hl]
  have ht_eq_D : t D = P / (∏ k ∈ Finset.range D, C k) := by
    simp [ht]
  have ht_nn : ∀ l, l ≤ D → 0 ≤ t l := by
    intro l hl
    rcases lt_or_eq_of_le hl with h | h
    · rw [ht_eq_lt l h]; exact hC_nn l hl
    · rw [h, ht_eq_D]; exact le_of_lt (div_pos hPpos hprodC_pos)
  have ht_pos : ∀ l, l ≤ D → 0 < t l := by
    intro l hl
    rcases lt_or_eq_of_le hl with h | h
    · rw [ht_eq_lt l h]; exact hC_pos l hl
    · rw [h, ht_eq_D]; exact div_pos hPpos hprodC_pos
  have ht_le_C : ∀ l, l ≤ D → t l ≤ C l := by
    intro l hl
    rcases lt_or_eq_of_le hl with h | h
    · exact le_of_eq (ht_eq_lt l h)
    · rw [h, ht_eq_D, div_le_iff₀ hprodC_pos]
      calc P ≤ (∏ k ∈ Finset.range D, C k) * C D := hP_le
        _ = C D * (∏ k ∈ Finset.range D, C k) := mul_comm _ _
  have hprod_t : ∏ l ∈ T, t l = P := by
    have hCD : ∏ l ∈ Finset.range D, t l = ∏ k ∈ Finset.range D, C k := by
      refine Finset.prod_congr rfl (fun k hk => ?_)
      exact ht_eq_lt k (by have hk' := Finset.mem_range.mp hk; omega)
    have hQ : (∏ k ∈ Finset.range D, C k) ≠ 0 := ne_of_gt hprodC_pos
    rw [hT, Finset.prod_range_succ, hCD, ht_eq_D, div_eq_mul_inv, ← mul_assoc,
      mul_comm (∏ k ∈ Finset.range D, C k) P, mul_assoc, mul_inv_cancel₀ hQ, mul_one]
  have ht0_prod : t 0 * (∏ l ∈ Finset.range D, t (l + 1)) = P := by
    have h2 : ∏ l ∈ T, t l = (∏ l ∈ Finset.range D, t (l + 1)) * t 0 := by
      rw [hT, Finset.prod_range_succ']
    rw [← hprod_t, h2, mul_comm]
  have hm_lt : ∀ l, l ∈ T → l ≤ D := by
    intro l hl
    rw [hT] at hl
    have h := Finset.mem_range.mp hl
    omega
  have hApos : ∀ j : Fin m, 0 < A j := by
    intro j
    show 0 < ∏ l ∈ pos j, f j l
    refine Finset.prod_pos (fun l hl => ?_)
    have hl' : l ∈ T ∧ f j l ≠ 0 := by simpa [hpos] using hl
    exact lt_of_le_of_ne (hf_nonneg j l (hm_lt l hl'.1)) (Ne.symm hl'.2)
  have hBtpos : ∀ j : Fin m, 0 < Bt j := by
    intro j
    show 0 < ∏ l ∈ pos j, t l
    refine Finset.prod_pos (fun l hl => ?_)
    have hl' : l ∈ T ∧ f j l ≠ 0 := by simpa [hpos] using hl
    exact ht_pos l (hm_lt l hl'.1)
  have hl₀_spec : ∀ j : Fin m, (∃ l, l ∈ T ∧ f j l = 0) → (l₀ j ∈ T ∧ f j (l₀ j) = 0) := by
    intro j h
    have hchoose : l₀ j = h.choose := by
      show (if h' : ∃ l, l ∈ T ∧ f j l = 0 then h'.choose else 0) = h.choose
      rw [dif_pos h]
    simpa [hchoose] using h.choose_spec
  have hl₀_def0 : ∀ j : Fin m, ¬ (∃ l, l ∈ T ∧ f j l = 0) → l₀ j = 0 := by
    intro j h
    show (if h' : ∃ l, l ∈ T ∧ f j l = 0 then h'.choose else 0) = 0
    rw [dif_neg h]
  have hmpos : ∀ (j : Fin m) (l : ℕ), l ∈ pos j ↔ (l ∈ T ∧ f j l ≠ 0) := by
    intro j l
    simp [hpos]
  have hs_eq : ∀ (j : Fin m) (l : ℕ), l ∈ T → s j l = (if f j l = 0 then (1:ℝ) else t l / f j l) * (if l = l₀ j then A j / Bt j else 1) := by
    intro j l hl
    have hlD : l ≤ D := hm_lt l hl
    simp [hs, hlD]
  have hbase_prod : ∀ j : Fin m, ∏ l ∈ T, (if f j l = 0 then (1:ℝ) else t l / f j l) = Bt j / A j := by
    intro j
    have hkey1 : (∏ l ∈ pos j, t l / f j l) = ∏ l ∈ T, if f j l ≠ 0 then t l / f j l else 1 :=
      Finset.prod_filter (s := T) (fun l => f j l ≠ 0) (fun l => t l / f j l)
    have hkey2 : (∏ l ∈ T, if f j l ≠ 0 then t l / f j l else 1)
        = ∏ l ∈ T, (if f j l = 0 then (1:ℝ) else t l / f j l) := by
      refine Finset.prod_congr rfl (fun l _ => ?_)
      by_cases h : f j l = 0 <;> simp [h]
    rw [← hkey2, ← hkey1, Finset.prod_div_distrib]
  have hprod_ite : ∀ j : Fin m, ∏ l ∈ T, (if l = l₀ j then A j / Bt j else 1) = A j / Bt j := by
    intro j
    have hmem : l₀ j ∈ T := by
      by_cases h : ∃ l, l ∈ T ∧ f j l = 0
      · exact (hl₀_spec j h).1
      · rw [hl₀_def0 j h, hT]
        exact Finset.mem_range.mpr (by omega)
    rw [Finset.prod_ite_eq' T (l₀ j) (fun _ => A j / Bt j), if_pos hmem]
  have hprod_s : ∀ j : Fin m, ∏ l ∈ T, s j l = 1 := by
    intro j
    have hAne : A j ≠ 0 := ne_of_gt (hApos j)
    have hBne : Bt j ≠ 0 := ne_of_gt (hBtpos j)
    have key : Bt j / A j * (A j / Bt j) = 1 := by
      field_simp
    rw [Finset.prod_congr rfl (fun l hl => hs_eq j l hl), Finset.prod_mul_distrib,
      hbase_prod j, hprod_ite j]
    exact key
  have hs_nn : ∀ (j : Fin m) (l : ℕ), l ≤ D → 0 ≤ s j l := by
    intro j l hl
    have hmem : l ∈ T := by rw [hT]; exact Finset.mem_range.mpr (by omega)
    rw [hs_eq j l hmem]
    refine mul_nonneg ?_ ?_
    · by_cases h : f j l = 0
      · rw [if_pos h]
        exact zero_le_one
      · rw [if_neg h]
        exact div_nonneg (ht_nn l hl) (hf_nonneg j l hl)
    · by_cases h : l = l₀ j
      · rw [if_pos h]
        exact le_of_lt (div_pos (hApos j) (hBtpos j))
      · rw [if_neg h]
        exact zero_le_one
  have hs_one : ∀ (j : Fin m) (l : ℕ), D < l → s j l = 1 := by
    intro j l hl
    have hnl : ¬ l ≤ D := by omega
    simp [hs, hnl]
  have hs_bound : ∀ (j : Fin m) (l : ℕ), l ≤ D → s j l * f j l ≤ t l := by
    intro j l hl
    have hmem : l ∈ T := by rw [hT]; exact Finset.mem_range.mpr (by omega)
    rw [hs_eq j l hmem]
    by_cases hfz : f j l = 0
    · rw [if_pos hfz, hfz, mul_zero]
      exact ht_nn l hl
    · rw [if_neg hfz]
      have hcancel : t l / f j l * f j l = t l := by
        rw [div_eq_mul_inv, mul_assoc, mul_comm (f j l)⁻¹ (f j l), mul_inv_cancel₀ hfz, mul_one]
      rw [mul_assoc, mul_comm (if l = l₀ j then A j / Bt j else 1) (f j l), ← mul_assoc, hcancel]
      by_cases hll : l = l₀ j
      · rw [if_pos hll]
        have hnozero : ¬ (∃ l', l' ∈ T ∧ f j l' = 0) := by
          rintro ⟨l', hl'T, hl'z⟩
          have hz := (hl₀_spec j ⟨l', hl'T, hl'z⟩).2
          rw [← hll] at hz
          exact hfz hz
        have hposT : pos j = T := by
          ext l'
          rw [hmpos j l']
          exact ⟨fun h => h.1, fun h => ⟨h, fun hh => hnozero ⟨l', h, hh⟩⟩⟩
        have hAρ : A j = ρ j := by
          show ∏ l' ∈ pos j, f j l' = ∏ l' ∈ T, f j l'
          rw [hposT]
        have hBtP : Bt j = P := by
          show ∏ l' ∈ pos j, t l' = P
          rw [hposT, hprod_t]
        have hratio : A j / Bt j ≤ 1 := by
          rw [hAρ, hBtP, div_le_iff₀ hPpos]
          simpa using hrho_le_P j
        calc t l * (A j / Bt j) ≤ t l * 1 := mul_le_mul_of_nonneg_left hratio (ht_nn l hl)
          _ = t l := mul_one (t l)
      · simp [hll]
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · intro j l hl; exact hs_nn j l hl
  · intro j l hl; exact hs_one j l hl
  · intro j; exact hprod_s j
  · intro l hl
    calc (⨆ j : Fin m, s j l * f j l) ≤ t l := ciSup_le (fun j => hs_bound j l hl)
      _ ≤ C l := ht_le_C l hl
  · have hsup0 : (⨆ j : Fin m, s j 0 * f j 0) ≤ t 0 := ciSup_le (fun j => hs_bound j 0 (by omega))
    have hleft_nn : 0 ≤ ∏ l ∈ Finset.range D, ⨆ j : Fin m, s j (l + 1) * f j (l + 1) :=
      Finset.prod_nonneg (fun l hl => Real.iSup_nonneg (fun j => mul_nonneg
        (hs_nn j (l + 1) (by have h := Finset.mem_range.mp hl; omega))
        (hf_nonneg j (l + 1) (by have h := Finset.mem_range.mp hl; omega))))
    have hprod_le : (∏ l ∈ Finset.range D, ⨆ j : Fin m, s j (l + 1) * f j (l + 1))
        ≤ ∏ l ∈ Finset.range D, t (l + 1) := by
      refine Finset.prod_le_prod (fun l hl => ?_) (fun l hl => ?_)
      · exact Real.iSup_nonneg (fun j => mul_nonneg
          (hs_nn j (l + 1) (by have h := Finset.mem_range.mp hl; omega))
          (hf_nonneg j (l + 1) (by have h := Finset.mem_range.mp hl; omega)))
      · exact ciSup_le (fun j => hs_bound j (l + 1) (by have h := Finset.mem_range.mp hl; omega))
    calc (⨆ j : Fin m, s j 0 * f j 0) *
          (∏ l ∈ Finset.range D, ⨆ j : Fin m, s j (l + 1) * f j (l + 1))
        ≤ t 0 * (∏ l ∈ Finset.range D, t (l + 1)) :=
          mul_le_mul hsup0 hprod_le hleft_nn (ht_nn 0 (by omega))
      _ = P := ht0_prod
  /- @proof-region region.target-node.session.459e51e139f535ee end -/

end
end Statlib.Imported

