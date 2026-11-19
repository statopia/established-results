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
theorem statopia_math_node_2581044022_973e09cb : ∀ (d : ℕ) (hd : 2 ≤ d) (A : ℝ) (hA : 0 < A) (B : Fin d → ℝ) (hB : ∀ k, 0 < B k)
    (e : Fin (2 ^ d + 3 * d - 2) ≃
      ((({k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) → Fin 2) × Fin 2) ⊕
        (({k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) × Fin 2) ⊕ Fin d)
    (idx : Fin (2 ^ d) ≃
      ((({k : Fin d // k ≠ (⟨0, by omega⟩ : Fin d)}) → Fin 2) × Fin 2)),
    let col : Fin (2 ^ d * d) → Fin (2 ^ d + 3 * d - 2) := fun r =>
      let p : Fin (2 ^ d) × Fin d := (finProdFinEquiv (m := 2 ^ d) (n := d)).symm r
      let cop : Fin (2 ^ d) := p.1
      let slot : Fin d := p.2
      if h0 : (slot : ℕ) = 0 then e.symm (Sum.inl (idx cop))
      else
        e.symm
          (Sum.inr
            (Sum.inl
              (⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩,
                (idx cop).1 ⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩)))
    let val : Fin (2 ^ d * d) → ℝ := fun r =>
      let p : Fin (2 ^ d) × Fin d := (finProdFinEquiv (m := 2 ^ d) (n := d)).symm r
      let slot : Fin d := p.2
      if h0 : (slot : ℕ) = 0 then A⁻¹ else (B slot)⁻¹
    let M : ℝ :=
      max A⁻¹
        (Real.rpow (2 : ℝ) (((d : ℝ) - 1) / 2) *
          (⨆ k : {k : Fin d // k ∈ coordTail d}, (B k.1)⁻¹))
    ∀ c : Fin (2 ^ d + 3 * d - 2),
      ∑ r ∈ Finset.univ.filter (fun r => col r = c), (val r) ^ 2 ≤ M ^ 2 := by
  /- @proof-region region.target-node.session.54d7a8e58cb830f0 begin -/
  intro d hd A hA B hB e idx
  classical
  set col : Fin (2 ^ d * d) → Fin (2 ^ d + 3 * d - 2) := fun r =>
    let p : Fin (2 ^ d) × Fin d := (finProdFinEquiv (m := 2 ^ d) (n := d)).symm r
    let cop : Fin (2 ^ d) := p.1
    let slot : Fin d := p.2
    if h0 : (slot : ℕ) = 0 then e.symm (Sum.inl (idx cop))
    else
      e.symm
        (Sum.inr
          (Sum.inl
            (⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩,
              (idx cop).1 ⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩)))
    with hcol
  set val : Fin (2 ^ d * d) → ℝ := fun r =>
    let p : Fin (2 ^ d) × Fin d := (finProdFinEquiv (m := 2 ^ d) (n := d)).symm r
    let slot : Fin d := p.2
    if h0 : (slot : ℕ) = 0 then A⁻¹ else (B slot)⁻¹
    with hval
  set S : ℝ := (⨆ k : {k : Fin d // k ∈ coordTail d}, (B k.1)⁻¹) with hS
  set M : ℝ := max A⁻¹ (Real.rpow (2 : ℝ) (((d : ℝ) - 1) / 2) * S) with hM
  have hk1 : (⟨1, by omega⟩ : Fin d) ∈ coordTail d := by simp [coordTail]
  haveI hne : Nonempty {k : Fin d // k ∈ coordTail d} := ⟨⟨⟨1, by omega⟩, hk1⟩⟩
  have hBdd : BddAbove (Set.range (fun k : {k : Fin d // k ∈ coordTail d} => (B k.1)⁻¹)) :=
    (Set.finite_range _).bddAbove
  have hS_le : ∀ k : {k : Fin d // k ∈ coordTail d}, (B k.1)⁻¹ ≤ S := by
    intro k
    rw [hS]
    exact le_ciSup hBdd k
  have hS_nonneg : 0 ≤ S :=
    le_trans (le_of_lt (inv_pos.mpr (hB ⟨1, by omega⟩))) (hS_le ⟨⟨1, by omega⟩, hk1⟩)
  intro _ _ _ c
  show (∑ r ∈ Finset.univ.filter (fun r => col r = c), (val r) ^ 2) ≤ M ^ 2
  have hApos : 0 < A⁻¹ := inv_pos.mpr hA
  have hA_le_M : A⁻¹ ≤ M := by rw [hM]; exact le_max_left _ _
  have hT_le_M : Real.rpow (2 : ℝ) (((d : ℝ) - 1) / 2) * S ≤ M := by
    rw [hM]; exact le_max_right _ _
  have hMpos : 0 ≤ M := le_trans (le_of_lt hApos) hA_le_M
  have hrpow_nonneg : 0 ≤ Real.rpow (2 : ℝ) (((d : ℝ) - 1) / 2) :=
    Real.rpow_nonneg (x := 2) (by norm_num) _
  have hA_sq : (A⁻¹) ^ 2 ≤ M ^ 2 := by nlinarith [hA_le_M, hApos]
  have hd1 : ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_pred (by omega : 0 < d)]
  have hT2 : ((2 : ℝ) ^ (((d : ℝ) - 1) / 2)) ^ 2 = (2 : ℝ) ^ (d - 1) := by
    rw [← Real.rpow_mul_natCast (x := 2) (by norm_num : (0 : ℝ) ≤ 2) (((d : ℝ) - 1) / 2) 2]
    have hkey : ((d : ℝ) - 1) / 2 * ((2 : ℕ) : ℝ) = ((d - 1 : ℕ) : ℝ) := by
      have hc : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hc, hd1]; ring
    rw [hkey, Real.rpow_natCast]
  have hM_sq : (2 : ℝ) ^ (d - 1) * S ^ 2 ≤ M ^ 2 := by
    have h1 : ((2 : ℝ) ^ (((d : ℝ) - 1) / 2) * S) ^ 2 = (2 : ℝ) ^ (d - 1) * S ^ 2 := by
      rw [mul_pow, hT2]
    have hT_le_M' : (2 : ℝ) ^ (((d : ℝ) - 1) / 2) * S ≤ M := hT_le_M
    have hrp' : 0 ≤ (2 : ℝ) ^ (((d : ℝ) - 1) / 2) := hrpow_nonneg
    rw [← h1]
    nlinarith [hT_le_M', mul_nonneg hrp' hS_nonneg]
  have hcol_apply : ∀ (cop : Fin (2 ^ d)) (slot : Fin d),
      col ((finProdFinEquiv (m := 2 ^ d) (n := d)) (cop, slot)) =
        (if h0 : (slot : ℕ) = 0 then e.symm (Sum.inl (idx cop))
         else e.symm (Sum.inr (Sum.inl (⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩,
              (idx cop).1 ⟨slot, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩)))) := by
    intro cop slot
    simp only [hcol, Equiv.symm_apply_apply]
  have hval_apply : ∀ (cop : Fin (2 ^ d)) (slot : Fin d),
      val ((finProdFinEquiv (m := 2 ^ d) (n := d)) (cop, slot)) =
        (if h0 : (slot : ℕ) = 0 then A⁻¹ else (B slot)⁻¹) := by
    intro cop slot
    simp only [hval, Equiv.symm_apply_apply]
  have hrep : ∀ r : Fin (2 ^ d * d),
      r = (finProdFinEquiv (m := 2 ^ d) (n := d))
            (((finProdFinEquiv (m := 2 ^ d) (n := d)).symm r).1,
             ((finProdFinEquiv (m := 2 ^ d) (n := d)).symm r).2) := by
    intro r
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  obtain ⟨q, rfl⟩ : ∃ q, c = e.symm q := ⟨e c, (e.symm_apply_apply c).symm⟩
  rcases q with q1 | (q2 | j)
  · have hsingle : Finset.univ.filter (fun r => col r = e.symm (Sum.inl q1))
        = {(finProdFinEquiv (m := 2 ^ d) (n := d)) (idx.symm q1, (⟨0, by omega⟩ : Fin d))} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hr
        obtain ⟨cop, slot, hrfl⟩ : ∃ (cop : Fin (2 ^ d)) (slot : Fin d),
            r = (finProdFinEquiv (m := 2 ^ d) (n := d)) (cop, slot) := ⟨_, _, hrep r⟩
        rw [hrfl, hcol_apply] at hr
        by_cases h0 : (slot : ℕ) = 0
        · simp only [dif_pos h0, if_pos h0] at hr
          have h1 := e.symm.injective hr
          rw [Sum.inl.injEq] at h1
          have hpair : (cop, slot) = (idx.symm q1, (⟨0, by omega⟩ : Fin d)) := by
            refine Prod.ext ?_ ?_
            · rw [← h1, Equiv.symm_apply_apply]
            · exact Fin.ext (by simpa using h0)
          rw [hrfl, hpair]
        · simp only [dif_neg h0, if_neg h0] at hr
          have h1 := e.symm.injective hr
          simp at h1
      · intro hr
        rw [hr, hcol_apply]
        simp
    have hval0 : val ((finProdFinEquiv (m := 2 ^ d) (n := d)) (idx.symm q1, (⟨0, by omega⟩ : Fin d)))
        = A⁻¹ := by
      rw [hval_apply]
      split_ifs with h0
      · rfl
      · exact absurd rfl h0
    rw [hsingle, Finset.sum_singleton, hval0]
    exact hA_sq
  · obtain ⟨k, γ⟩ := q2
    have hk0 : ((k.1 : Fin d) : ℕ) ≠ 0 := by
      intro h
      exact k.2 (Fin.ext (by simpa using h))
    have hval_k : ∀ cop : Fin (2 ^ d),
        val ((finProdFinEquiv (m := 2 ^ d) (n := d)) (cop, k.1)) = (B k.1)⁻¹ := by
      intro cop
      rw [hval_apply]
      by_cases h0 : ((k.1 : Fin d) : ℕ) = 0
      · exact absurd h0 hk0
      · simp only [dif_neg h0, if_neg h0]
    have hfib : Finset.univ.filter (fun r => col r = e.symm (Sum.inr (Sum.inl (k, γ))))
        = (Finset.univ.filter (fun cop : Fin (2 ^ d) => (idx cop).1 k = γ)).image
            (fun cop => (finProdFinEquiv (m := 2 ^ d) (n := d)) (cop, k.1)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hr
        obtain ⟨cop, slot, hrfl⟩ : ∃ (cop : Fin (2 ^ d)) (slot : Fin d),
            r = (finProdFinEquiv (m := 2 ^ d) (n := d)) (cop, slot) := ⟨_, _, hrep r⟩
        rw [hrfl, hcol_apply] at hr
        by_cases h0 : (slot : ℕ) = 0
        · simp only [dif_pos h0, if_pos h0] at hr
          have h1 := e.symm.injective hr
          simp at h1
        · simp only [dif_neg h0, if_neg h0] at hr
          have h1 := e.symm.injective hr
          simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h1
          obtain ⟨hsl, hidx⟩ := h1
          have hkval : slot = k.1 := congrArg Subtype.val hsl
          refine ⟨cop, ?_, ?_⟩
          · rw [← hsl]
            exact hidx
          · rw [hrfl, hkval]
      · rintro ⟨cop, hcop, rfl⟩
        rw [hcol_apply]
        by_cases h0 : ((k.1 : Fin d) : ℕ) = 0
        · exact absurd h0 hk0
        · simp only [dif_neg h0, if_neg h0]
          have hsub : (⟨k.1, fun hh => h0 (by simpa using congrArg Fin.val hh)⟩ :
              {j : Fin d // j ≠ (⟨0, by omega⟩ : Fin d)}) = k := Subtype.ext rfl
          rw [hsub, hcop]
    rw [hfib]
    set T : Finset (Fin (2 ^ d)) := Finset.univ.filter (fun cop : Fin (2 ^ d) => (idx cop).1 k = γ)
      with hT
    have hinj : Set.InjOn (fun cop => (finProdFinEquiv (m := 2 ^ d) (n := d)) (cop, k.1)) ↑T := by
      intro a _ b _ hab
      have h := (finProdFinEquiv (m := 2 ^ d) (n := d)).injective hab
      simpa using h
    rw [Finset.sum_image hinj]
    simp only [hval_k]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : T.card ≤ 2 ^ (d - 1) := by
      have hTIcard : Fintype.card {j : Fin d // j ≠ (⟨0, by omega⟩ : Fin d)} = d - 1 := by
        have e1 : {j : Fin d // j ≠ (⟨0, by omega⟩ : Fin d)} ≃ Fin (d - 1) :=
          { toFun := fun k => ⟨(k.1 : ℕ) - 1, by
              have h1 : (k.1 : ℕ) < d := k.1.isLt
              have h2 : (k.1 : ℕ) ≠ 0 := by
                intro h
                exact k.2 (Fin.ext (by simpa using h))
              omega⟩
            invFun := fun i => ⟨⟨(i.1 : ℕ) + 1, by
                have h1 : (i.1 : ℕ) < d - 1 := i.isLt
                omega⟩, by
                intro h
                rw [Fin.mk_eq_mk] at h
                omega⟩
            left_inv := fun k => by
              have h2 : (k.1 : ℕ) ≠ 0 := by
                intro h
                exact k.2 (Fin.ext (by simpa using h))
              refine Subtype.ext (Fin.ext ?_)
              show ((k.1 : ℕ) - 1) + 1 = (k.1 : ℕ)
              omega
            right_inv := fun i => by
              refine Fin.ext ?_
              show ((i.1 : ℕ) + 1) - 1 = (i.1 : ℕ)
              omega }
        rw [Fintype.card_congr e1, Fintype.card_fin]
      have hEta : Fintype.card (({j : Fin d // j ≠ (⟨0, by omega⟩ : Fin d)}) → Fin 2)
          = 2 ^ (d - 1) := by
        rw [Fintype.card_fun, Fintype.card_fin]
        exact congrArg (fun n => 2 ^ n) hTIcard
      have hinjEta : Set.InjOn
          (fun cop : Fin (2 ^ d) =>
            fun i : {j : Fin d // j ≠ (⟨0, by omega⟩ : Fin d)} =>
              if i = k then (idx cop).2 else (idx cop).1 i) ↑T := by
        intro a ha b hb hab
        have haT : (idx a).1 k = γ := by simpa [hT] using ha
        have hbT : (idx b).1 k = γ := by simpa [hT] using hb
        have h2 : (idx a).2 = (idx b).2 := by
          have hh := congrArg (fun f => f k) hab
          simpa using hh
        have h1 : (idx a).1 = (idx b).1 := by
          funext i
          by_cases hi : i = k
          · rw [hi, haT, hbT]
          · have hh := congrArg (fun f => f i) hab
            simpa only [if_neg hi] using hh
        have hidxp : idx a = idx b := Prod.ext h1 h2
        exact idx.injective hidxp
      have himg : T.card
          = (T.image (fun cop : Fin (2 ^ d) =>
              fun i : {j : Fin d // j ≠ (⟨0, by omega⟩ : Fin d)} =>
                if i = k then (idx cop).2 else (idx cop).1 i)).card :=
        (Finset.card_image_of_injOn hinjEta).symm
      rw [himg]
      refine le_trans (Finset.card_le_card (Finset.subset_univ _)) ?_
      rw [Finset.card_univ]
      exact hEta.le
    have hbound : (((T.card : ℕ)) : ℝ) * ((B k.1)⁻¹) ^ 2 ≤ (2 : ℝ) ^ (d - 1) * S ^ 2 := by
      have h1 : (((T.card : ℕ)) : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
        calc (((T.card : ℕ)) : ℝ) ≤ ((2 ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hcard_le
          _ = (2 : ℝ) ^ (d - 1) := by simp
      have h2 : ((B k.1)⁻¹) ^ 2 ≤ S ^ 2 := by
        have hmem : k.1 ∈ coordTail d := by
          simp only [coordTail, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have h3 : (B k.1)⁻¹ ≤ S := hS_le ⟨k.1, hmem⟩
        have h4 : 0 < (B k.1)⁻¹ := inv_pos.mpr (hB k.1)
        nlinarith [h3, h4]
      exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    linarith [hbound, hM_sq]
  · have hno : ∀ r : Fin (2 ^ d * d), col r ≠ e.symm (Sum.inr (Sum.inr j)) := by
      intro r hr
      obtain ⟨cop, slot, hrfl⟩ : ∃ (cop : Fin (2 ^ d)) (slot : Fin d),
          r = (finProdFinEquiv (m := 2 ^ d) (n := d)) (cop, slot) := ⟨_, _, hrep r⟩
      rw [hrfl, hcol_apply] at hr
      split_ifs at hr
      · have h1 := e.symm.injective hr
        simp at h1
      · have h1 := e.symm.injective hr
        simp at h1
    have hempty : Finset.univ.filter (fun r => col r = e.symm (Sum.inr (Sum.inr j))) = ∅ := by
      ext r
      simp [Finset.mem_filter, hno r]
    rw [hempty, Finset.sum_empty]
    positivity
  /- @proof-region region.target-node.session.54d7a8e58cb830f0 end -/

end
end Statlib.Imported

