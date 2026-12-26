import TensorDecompose
import ZeroTensor

set_option maxHeartbeats 4000000
open BigOperators
open scoped BigOperators

namespace LipschitzNN

/-! ## Multiscale expansion of the zeroth-order interpolation operator -/

/-- One coordinate in the multiscale expansion: `none` keeps the level-zero interpolation,
while `some l` takes the detail at level `l`. -/
noncomputable def optionCoordOp {d : ℕ} (J : ℕ) (i : Fin d) :
    Option (Fin J) → (E d → ℝ) → (E d → ℝ)
  | none => opI i 1
  | some l => opDelta i l.val

/-- Apply a choice of an interpolation/detail operation in the order of a list. -/
noncomputable def choiceOpList {d J : ℕ} :
    (l : List (Fin d)) → l.Nodup → ({i // i ∈ l} → Option (Fin J)) →
      (E d → ℝ) → (E d → ℝ)
  | [], _, _, f => f
  | i :: is, h, σ, f =>
      optionCoordOp J i (σ ⟨i, by simp⟩)
        (choiceOpList is (List.nodup_cons.mp h).2
          (fun j => σ ⟨j.1, by simp [j.2]⟩) f)

lemma opI_pow_two_eq_initial_add {d : ℕ} (i : Fin d) (J : ℕ) (f : E d → ℝ) :
    opI i (2 ^ J) f = opI i 1 f + ∑ l : Fin J, opDelta i l.val f := by
  induction J with
  | zero =>
      simp
  | succ J ih =>
      have hstep : opI i (2 ^ (J + 1)) f = opI i (2 ^ J) f + opDelta i J f := by
        have hdelta : opDelta i J f = opI i (2 ^ (J + 1)) f - opI i (2 ^ J) f := by
          funext x
          simp only [opDelta_apply, opILevel_apply, Pi.sub_apply]
        rw [hdelta]
        abel
      rw [hstep, ih, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      abel

/-- Equivalence between the subtype of elements of `i :: is` and `Option {j // j ∈ is}`. -/
noncomputable def listConsSubtypeEquiv {d : ℕ} (i : Fin d) (is : List (Fin d))
    (hi : i ∉ is) : {j : Fin d // j ∈ i :: is} ≃ Option {j : Fin d // j ∈ is} where
  toFun j := by
    classical
    exact if hji : j.1 = i then none else
      some ⟨j.1, by
        rcases List.mem_cons.mp j.2 with h | h
        · exact False.elim (hji h)
        · exact h⟩
  invFun o := by
    classical
    exact match o with
    | none => ⟨i, by simp⟩
    | some j => ⟨j.1, by simp [j.2]⟩
  left_inv j := by
    classical
    by_cases hji : j.1 = i
    · simp only [hji, dif_pos]
      exact Subtype.ext hji.symm
    · simp only [hji, dif_neg]
      rfl
  right_inv o := by
    classical
    cases o with
    | none =>
        simp [hi]
    | some j =>
        have hji : j.1 ≠ i := fun h => hi (h ▸ j.2)
        simp [hji]

noncomputable def listConsChoiceEquiv {d J : ℕ} (i : Fin d) (is : List (Fin d))
    (hi : i ∉ is) :
    ({j // j ∈ i :: is} → Option (Fin J)) ≃
      (Option (Fin J) × ({j // j ∈ is} → Option (Fin J))) := by
  classical
  let e : {j : Fin d // j ∈ i :: is} ≃ Option {j : Fin d // j ∈ is} :=
    listConsSubtypeEquiv i is hi
  exact (Equiv.piCongrLeft (fun _ : Option {j : Fin d // j ∈ is} => Option (Fin J)) e).trans
    (Equiv.piOptionEquivProd (α := {j : Fin d // j ∈ is})
      (β := fun _ => Option (Fin J)))

lemma opIList_expand {d J : ℕ} :
    ∀ (l : List (Fin d)) (hnd : l.Nodup) (f : E d → ℝ),
      opIList l (2 ^ J) f =
        ∑ σ : ({i // i ∈ l} → Option (Fin J)), choiceOpList l hnd σ f
  | [], _, f => by
      classical
      let σ0 : {i : Fin d // i ∈ ([] : List (Fin d))} → Option (Fin J) :=
        fun i => False.elim (List.not_mem_nil i.2)
      rw [opIList, Finset.sum_eq_single σ0]
      · rfl
      · intro b _ hb
        exact False.elim (hb (funext fun i => False.elim (List.not_mem_nil i.2)))
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
  | i :: is, hnd, f => by
      classical
      rcases List.nodup_cons.mp hnd with ⟨hi, hndTail⟩
      let g : E d → ℝ := opIList is (2 ^ J) f
      have hg : opIList is (2 ^ J) f =
          ∑ τ : ({j // j ∈ is} → Option (Fin J)),
            choiceOpList is hndTail τ f :=
        opIList_expand (J := J) is hndTail f
      change opI i (2 ^ J) g = _
      have hIL : opI i 1 g = ∑ τ : ({j // j ∈ is} → Option (Fin J)),
          opI i 1 (choiceOpList is hndTail τ f) := by
        dsimp only [g]
        rw [hg]
        change (opILin i 1) (∑ τ : ({j // j ∈ is} → Option (Fin J)),
          choiceOpList is hndTail τ f) = _
        exact map_sum (opILin i 1) _ Finset.univ
      have hDL : ∀ l : Fin J, opDelta i l.val g =
          ∑ τ : ({j // j ∈ is} → Option (Fin J)),
            opDelta i l.val (choiceOpList is hndTail τ f) := by
        intro l
        dsimp only [g]
        rw [hg]
        change (opDeltaLin i l.val) (∑ τ : ({j // j ∈ is} → Option (Fin J)),
          choiceOpList is hndTail τ f) = _
        exact map_sum (opDeltaLin i l.val) _ Finset.univ
      let e := listConsChoiceEquiv (d := d) (J := J) i is hi
      calc
        opI i (2 ^ J) g
            = opI i 1 g + ∑ l : Fin J, opDelta i l.val g :=
              opI_pow_two_eq_initial_add i J g
        _ = (∑ τ : ({j // j ∈ is} → Option (Fin J)),
                opI i 1 (choiceOpList is hndTail τ f)) +
              ∑ l : Fin J, ∑ τ : ({j // j ∈ is} → Option (Fin J)),
                opDelta i l.val (choiceOpList is hndTail τ f) := by
              rw [hIL]
              congr 1
              exact Finset.sum_congr rfl (fun l _ => hDL l)
        _ = ∑ τ : ({j // j ∈ is} → Option (Fin J)),
              (opI i 1 (choiceOpList is hndTail τ f) +
                ∑ l : Fin J, opDelta i l.val (choiceOpList is hndTail τ f)) := by
              rw [Finset.sum_comm]
              rw [← Finset.sum_add_distrib]
        _ = ∑ τ : ({j // j ∈ is} → Option (Fin J)),
              ∑ o : Option (Fin J),
                match o with
                | none => opI i 1 (choiceOpList is hndTail τ f)
                | some l => opDelta i l.val (choiceOpList is hndTail τ f) := by
              refine Finset.sum_congr rfl ?_
              intro τ _
              rw [Fintype.sum_option]
        _ = ∑ o : Option (Fin J), ∑ τ : ({j // j ∈ is} → Option (Fin J)),
                match o with
                | none => opI i 1 (choiceOpList is hndTail τ f)
                | some l => opDelta i l.val (choiceOpList is hndTail τ f) := by
              rw [Finset.sum_comm]
        _ = ∑ p : Option (Fin J) × ({j // j ∈ is} → Option (Fin J)),
                match p.1 with
                | none => opI i 1 (choiceOpList is hndTail p.2 f)
                | some l => opDelta i l.val (choiceOpList is hndTail p.2 f) := by
              exact (Fintype.sum_prod_type
                (fun p : Option (Fin J) × ({j // j ∈ is} → Option (Fin J)) =>
                  match p.1 with
                  | none => opI i 1 (choiceOpList is hndTail p.2 f)
                  | some l => opDelta i l.val (choiceOpList is hndTail p.2 f))).symm
        _ = ∑ p : Option (Fin J) × ({j // j ∈ is} → Option (Fin J)),
                choiceOpList (i :: is) hnd (e.symm p) f := by
              refine Finset.sum_congr rfl ?_
              intro p _
              rcases p with ⟨o, τ⟩
              have htail : ∀ o : Option (Fin J),
                  (fun j : {j // j ∈ is} =>
                    (e.symm (o, τ)) ⟨j.1, by simp [j.2]⟩) = τ := by
                intro o
                funext j
                have hne : j.1 ≠ i := fun h => hi (h ▸ j.2)
                simp [e, listConsChoiceEquiv, listConsSubtypeEquiv,
                  Equiv.piCongrLeft, Equiv.piOptionEquivProd, hne]
              cases o with
              | none =>
                  change opI i 1 (choiceOpList is hndTail τ f) =
                    optionCoordOp J i ((e.symm (none, τ)) ⟨i, by simp⟩)
                      (choiceOpList is hndTail
                        (fun j : {j // j ∈ is} =>
                          (e.symm (none, τ)) ⟨j.1, by simp [j.2]⟩) f)
                  rw [htail none]
                  simp [optionCoordOp, e, listConsChoiceEquiv,
                    listConsSubtypeEquiv, Equiv.piCongrLeft, Equiv.piOptionEquivProd]
              | some l =>
                  change opDelta i l.val (choiceOpList is hndTail τ f) =
                    optionCoordOp J i ((e.symm (some l, τ)) ⟨i, by simp⟩)
                      (choiceOpList is hndTail
                        (fun j : {j // j ∈ is} =>
                          (e.symm (some l, τ)) ⟨j.1, by simp [j.2]⟩) f)
                  rw [htail (some l)]
                  simp [optionCoordOp, e, listConsChoiceEquiv,
                    listConsSubtypeEquiv, Equiv.piCongrLeft, Equiv.piOptionEquivProd]
        _ = ∑ σ : ({j // j ∈ i :: is} → Option (Fin J)),
                choiceOpList (i :: is) hnd σ f := by
              exact Equiv.sum_comp e.symm
                (fun σ : ({j // j ∈ i :: is} → Option (Fin J)) =>
                  choiceOpList (i :: is) hnd σ f)

end LipschitzNN
