import ZeroLiftUniform
import ZeroLiftEval
import HighOrderNet
import Bridge
import ParallelAct

set_option maxHeartbeats 8000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators
open scoped BigOperators

namespace LipschitzNN

/-! ## Assembly of the zeroth-order serial network -/

/-- A nonempty option pattern together with an endpoint parity on its inactive coordinates. -/
abbrev ZeroPinnedIndex (d J : ℕ) :=
  Σ σ : {σ : Fin d → Option (Fin J) // σ ≠ (fun _ => none)},
    ({i : Fin d // i ∈ inactiveList σ.1} → Bool)

lemma sum_fin_pow_two (J : ℕ) :
    (∑ l : Fin J, (2 : ℕ) ^ l.val) = 2 ^ J - 1 := by
  induction J with
  | zero => simp
  | succ J ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      have hpos : 0 < 2 ^ J := pow_pos (by norm_num) J
      omega

lemma two_pow_inactive_eq_prod {d J : ℕ} (σ : Fin d → Option (Fin J)) :
    (2 : ℕ) ^ (inactiveList σ).length =
      ∏ i : Fin d, (if σ i = none then (2 : ℕ) else 1) := by
  classical
  let p : Fin d → Bool := fun i => !Option.isSome (σ i)
  have hcard : (inactiveList σ).length =
      (Finset.univ.filter (fun i : Fin d => p i = true)).card := by
    have hnodup : (List.filter p (List.finRange d)).Nodup :=
      (List.nodup_finRange d).filter p
    have hcard' := List.toFinset_card_of_nodup hnodup
    have hlist : inactiveList σ = List.filter p (List.finRange d) := rfl
    rw [hlist, ← hcard']
    congr 1
    ext i
    simp [List.mem_toFinset, List.mem_filter]
  have hprod : (∏ i : Fin d, (if σ i = none then (2 : ℕ) else 1)) =
      (2 : ℕ) ^ (Finset.univ.filter (fun i : Fin d => p i = true)).card := by
    calc
      (∏ i : Fin d, (if σ i = none then (2 : ℕ) else 1))
          = ∏ i : Fin d, (if p i then (2 : ℕ) else 1) := by
              refine Finset.prod_congr rfl ?_
              intro i _
              cases h : σ i <;> simp [p, h]
      _ = (∏ i ∈ Finset.univ.filter (fun i : Fin d => p i = true), (2 : ℕ)) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin d => ¬ p i = true), (1 : ℕ)) := by
              rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
                (p := fun i : Fin d => p i = true)
                (f := fun i : Fin d => if p i then (2 : ℕ) else 1)]
              have hleft : (∏ x ∈ Finset.univ.filter (fun i : Fin d => p i = true),
                  (if p x then (2 : ℕ) else 1)) =
                  ∏ x ∈ Finset.univ.filter (fun i : Fin d => p i = true), (2 : ℕ) := by
                refine Finset.prod_congr rfl ?_
                intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                simp [hx]
              have hright : (∏ x ∈ Finset.univ.filter (fun i : Fin d => ¬ p i = true),
                  (if p x then (2 : ℕ) else 1)) =
                  ∏ x ∈ Finset.univ.filter (fun i : Fin d => ¬ p i = true), (1 : ℕ) := by
                refine Finset.prod_congr rfl ?_
                intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                simp [hx]
              rw [hleft, hright]
      _ = (2 : ℕ) ^ (Finset.univ.filter (fun i : Fin d => p i = true)).card := by
              simp
  rw [hcard, hprod]

lemma sum_two_pow_inactive_eq (d J : ℕ) :
    (∑ σ : Fin d → Option (Fin J), (2 : ℕ) ^ (inactiveList σ).length) =
      (J + 2) ^ d := by
  classical
  calc
    (∑ σ : Fin d → Option (Fin J), (2 : ℕ) ^ (inactiveList σ).length)
        = ∑ σ : Fin d → Option (Fin J),
            ∏ i : Fin d, (if σ i = none then (2 : ℕ) else 1) := by
          refine Finset.sum_congr rfl ?_
          intro σ _
          exact two_pow_inactive_eq_prod σ
    _ = ∏ i : Fin d, ∑ o : Option (Fin J), (if o = none then (2 : ℕ) else 1) := by
          exact (Fintype.prod_sum (fun (_ : Fin d) (o : Option (Fin J)) =>
            if o = none then (2 : ℕ) else 1)).symm
    _ = (J + 2) ^ d := by
          have hsum : (∑ o : Option (Fin J), (if o = none then (2 : ℕ) else 1)) = J + 2 := by
            rw [Fintype.sum_option]
            simp [Nat.add_comm]
          simp [hsum]

lemma sum_nonzero_inactive_eq (d J : ℕ) :
    (∑ σ : Fin d → Option (Fin J),
      if σ = (fun _ => none) then 0 else (2 : ℕ) ^ (inactiveList σ).length) =
      (J + 2) ^ d - 2 ^ d := by
  classical
  let f : (Fin d → Option (Fin J)) → ℕ := fun σ => (2 : ℕ) ^ (inactiveList σ).length
  let σ0 : Fin d → Option (Fin J) := fun _ => none
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun σ : Fin d → Option (Fin J) => σ = σ0) f
  have hnone : (∑ σ ∈ Finset.univ.filter (fun σ : Fin d → Option (Fin J) => σ = σ0), f σ) =
      (2 : ℕ) ^ d := by
    rw [Finset.sum_eq_single σ0]
    · simp [f, σ0, inactiveList]
    · intro σ hσ hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact False.elim (hne hσ)
    · intro hnot
      simp at hnot
  have htotal : (∑ σ : Fin d → Option (Fin J), f σ) = (J + 2) ^ d :=
    sum_two_pow_inactive_eq d J
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, zero_add]
  have hcomp := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun σ : Fin d → Option (Fin J) => σ = σ0) f
  rw [hnone, htotal] at hcomp
  have hcomp' : (2 : ℕ) ^ d +
        (∑ σ ∈ Finset.univ.filter (fun σ : Fin d → Option (Fin J) => σ ≠ σ0), f σ) =
      (J + 2) ^ d := by
    simpa [ne_eq, add_comm] using hcomp
  have hsumn : (∑ σ ∈ Finset.univ.filter (fun σ : Fin d → Option (Fin J) => σ ≠ σ0), f σ) =
      (J + 2) ^ d - 2 ^ d := by
    apply (Nat.sub_eq_of_eq_add ?_).symm
    have h := hcomp'.symm
    rw [show (2 : ℕ) ^ d +
        (∑ σ ∈ Finset.univ.filter (fun σ : Fin d → Option (Fin J) => σ ≠ σ0), f σ) =
        (∑ σ ∈ Finset.univ.filter (fun σ : Fin d → Option (Fin J) => σ ≠ σ0), f σ) + 2 ^ d
      from add_comm _ _] at h
    exact h
  simpa [f, σ0, ne_eq] using hsumn

lemma sum_coord_weight_prod {d J : ℕ} (w : Option (Fin J) → ℕ) :
    (∑ σ : Fin d → Option (Fin J), ∏ i : Fin d, w (σ i)) =
      (∑ o : Option (Fin J), w o) ^ d := by
  calc
    (∑ σ : Fin d → Option (Fin J), ∏ i : Fin d, w (σ i))
        = ∏ i : Fin d, ∑ o : Option (Fin J), w o :=
          (Fintype.prod_sum (fun (_ : Fin d) (o : Option (Fin J)) => w o)).symm
    _ = (∑ o : Option (Fin J), w o) ^ d := by simp

noncomputable def zeroScanCoordWeight (J : ℕ) : Option (Fin J) → ℕ
  | none => 2
  | some l => 2 ^ l.val

lemma sum_scan_coord_weight (J : ℕ) :
    (∑ o : Option (Fin J), zeroScanCoordWeight J o) = 2 ^ J + 1 := by
  rw [Fintype.sum_option]
  simp [zeroScanCoordWeight, sum_fin_pow_two]
  have hpos : 0 < 2 ^ J := pow_pos (by norm_num) J
  omega

lemma prod_active_pow_eq_scan_weight {d J : ℕ} (σ : Fin d → Option (Fin J))
    (hr : 1 ≤ (activeList σ).length) :
    2 ^ (inactiveList σ).length *
        (∏ i : Fin ((activeList σ).length - 1 + 1), 2 ^ zeroLev σ hr i) =
      ∏ j : Fin d, zeroScanCoordWeight J (σ j) := by
  classical
  let r := (activeList σ).length
  let e := zeroCoordEquiv σ hr
  have hsplit : (∏ j : Fin d, zeroScanCoordWeight J (σ j)) =
      (∏ a : Fin (inactiveList σ).length, zeroScanCoordWeight J (σ (e.symm (Sum.inl a)))) *
        ∏ a : Fin (r - 1 + 1), zeroScanCoordWeight J (σ (e.symm (Sum.inr a))) := by
    calc
      (∏ j : Fin d, zeroScanCoordWeight J (σ j))
          = ∏ s : Fin (inactiveList σ).length ⊕ Fin (r - 1 + 1),
              zeroScanCoordWeight J (σ (e.symm s)) :=
            (Equiv.prod_comp e.symm (fun j : Fin d => zeroScanCoordWeight J (σ j))).symm
      _ = _ := Fintype.prod_sum_type
          (fun s : Fin (inactiveList σ).length ⊕ Fin (r - 1 + 1) =>
            zeroScanCoordWeight J (σ (e.symm s)))
  have hinact : (∏ a : Fin (inactiveList σ).length,
      zeroScanCoordWeight J (σ (e.symm (Sum.inl a)))) = 2 ^ (inactiveList σ).length := by
    have hval : ∀ a : Fin (inactiveList σ).length,
        σ (e.symm (Sum.inl a)) = none := by
      intro a
      rw [zeroCoordEquiv_symm_inl_apply]
      exact inactiveList_property σ
        (nodupFinListEquiv (inactiveList σ) (inactiveList_nodup σ) a).2
    simp [zeroScanCoordWeight, hval]
  have hact : (∏ a : Fin (r - 1 + 1),
      zeroScanCoordWeight J (σ (e.symm (Sum.inr a)))) =
      ∏ i : Fin ((activeList σ).length - 1 + 1), 2 ^ zeroLev σ hr i := by
    refine Finset.prod_congr rfl ?_
    intro a _
    cases hσ : σ (e.symm (Sum.inr a)) with
    | none =>
        exfalso
        have hsome := zeroLev_coord_isSome σ hr a
        rw [hσ] at hsome
        simp at hsome
    | some l =>
        have hlev := zeroLev_apply σ hr a
        rw [hσ] at hlev
        simp only [zeroScanCoordWeight]
        rw [hlev]
  rw [hsplit, hinact, hact, mul_comm]

end LipschitzNN
