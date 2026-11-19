import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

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
theorem statopia_math_node_3394726366_e1e52e14 : ∀ (d : ℕ) (A : Finset (Fin d)) (lev : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (h_in : ∀ (k : Fin d), k ∈ A → ∀ (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ), y k = x k →
      deltaCoord d k (lev k) g y =
        ∑ a : Fin (2 ^ lev k), ∑ ν : Fin 3,
          (weightStep ν * max (1 - |(2 : ℝ) ^ (lev k + 1) * x k -
            ((2 : ℝ) * ((a : ℕ) : ℝ) + 1)|) 0) *
            g (Function.update y k
              (dyadicMid (lev k) (a : ℕ) + shiftStep ν * (hScale (lev k) / 2))))
    (h_out : ∀ (k : Fin d), k ∉ A → ∀ (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ), y k = x k →
      interpCoord d 0 k g y =
        ∑ e : Fin 2, rhoEndpoint e (x k) * g (Function.update y k (((e : ℕ) : ℝ)))),
        ULambda d A lev f x =
          ∑ I ∈ Fintype.piFinset
              (α := Fin d)
              (δ := fun k : Fin d =>
                (if k ∈ A then Fin (2 ^ lev k) × Fin 3 else Fin 2))
              (fun k : Fin d =>
                if h : k ∈ A then
                  Eq.mp (congrArg Finset (if_pos h).symm)
                    (Finset.univ : Finset (Fin (2 ^ lev k) × Fin 3))
                else
                  Eq.mp (congrArg Finset (if_neg h).symm) (Finset.univ : Finset (Fin 2))),
            (∏ k : Fin d,
              if hk : k ∈ A then
                weightStep (Eq.mp (if_pos hk) (I k)).2 *
                  max (1 - |(2 : ℝ) ^ (lev k + 1) * x k -
                    ((2 : ℝ) * (((Eq.mp (if_pos hk) (I k)).1).val) + 1)|) 0
              else rhoEndpoint (Eq.mp (if_neg hk) (I k)) (x k)) *
            f (fun k : Fin d =>
              if hk : k ∈ A then
                dyadicMid (lev k) (((Eq.mp (if_pos hk) (I k)).1).val) +
                  shiftStep (Eq.mp (if_pos hk) (I k)).2 * (hScale (lev k) / 2)
              else (((Eq.mp (if_neg hk) (I k)) : Fin 2) : ℝ)) := by
  /- @proof-region region.target-node.session.deac800239b6f297 begin -/
  intro d A lev f x h_in h_out
  haveI hι : ∀ k : Fin d, Fintype (if k ∈ A then Fin (2 ^ lev k) × Fin 3 else Fin 2) :=
    fun k => by
      by_cases h : k ∈ A
      · exact Eq.mp (congrArg Fintype (if_pos h).symm)
          (inferInstance : Fintype (Fin (2 ^ lev k) × Fin 3))
      · exact Eq.mp (congrArg Fintype (if_neg h).symm) (inferInstance : Fintype (Fin 2))
  let C : (k : Fin d) → (if k ∈ A then Fin (2 ^ lev k) × Fin 3 else Fin 2) → ℝ := fun k i =>
    if h : k ∈ A then
      weightStep (Eq.mp (if_pos h) i).2 *
        max (1 - |(2 : ℝ) ^ (lev k + 1) * x k -
          ((2 : ℝ) * (((Eq.mp (if_pos h) i).1).val) + 1)|) 0
    else rhoEndpoint (Eq.mp (if_neg h) i) (x k)
  let P : (k : Fin d) → (if k ∈ A then Fin (2 ^ lev k) × Fin 3 else Fin 2) → ℝ := fun k i =>
    if h : k ∈ A then
      dyadicMid (lev k) (((Eq.mp (if_pos h) i).1).val) +
        shiftStep (Eq.mp (if_pos h) i).2 * (hScale (lev k) / 2)
    else (((Eq.mp (if_neg h) i) : Fin 2) : ℝ)
  have prod_delta : ∀ (a : Fin d) (F : Fin d → ℝ),
      (∏ k : Fin d, if k = a then F k else 1) = F a := by
    intro a F
    have h1 : (Finset.univ : Finset (Fin d)) = insert a (Finset.univ.erase a) :=
      (Finset.insert_erase (Finset.mem_univ a)).symm
    have h2 : a ∉ Finset.univ.erase a := by simp
    rw [h1, Finset.prod_insert h2]
    simp
  have hcast : ∀ {α β : Type} (h : α = β) (p : β), Eq.mp h (Eq.mp h.symm p) = p := by
    intro α β h p
    cases h
    rfl
  have hself : ∀ {α : Type} (e : α = α) (x : α), Eq.mp e x = x := by
    intro α e x
    cases e
    rfl
  have hmem : ∀ {α β : Type} (h : α = β) (s : Finset α) (x : β),
      (x ∈ Eq.mp (congrArg Finset h) s ↔ Eq.mp h.symm x ∈ s) := by
    intro α β h s x
    cases h
    simp
  have opExpand : ∀ (k : Fin d) (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ), y k = x k →
      (if k ∈ A then deltaCoord d k (lev k) g else interpCoord d 0 k g) y
        = ∑ i : (if k ∈ A then Fin (2 ^ lev k) × Fin 3 else Fin 2),
            C k i * g (Function.update y k (P k i)) := by
    intro k g y hy
    by_cases hk : k ∈ A
    · rw [if_pos hk, h_in k hk g y hy]
      have hprod : (∑ p : Fin (2 ^ lev k) × Fin 3,
          (weightStep p.2 * max (1 - |(2 : ℝ) ^ (lev k + 1) * x k -
            ((2 : ℝ) * ((p.1 : ℕ) : ℝ) + 1)|) 0) *
            g (Function.update y k
              (dyadicMid (lev k) (p.1 : ℕ) + shiftStep p.2 * (hScale (lev k) / 2)))) =
          ∑ a : Fin (2 ^ lev k), ∑ ν : Fin 3,
            (weightStep ν * max (1 - |(2 : ℝ) ^ (lev k + 1) * x k -
              ((2 : ℝ) * ((a : ℕ) : ℝ) + 1)|) 0) *
              g (Function.update y k
                (dyadicMid (lev k) (a : ℕ) + shiftStep ν * (hScale (lev k) / 2))) := by
        rw [Fintype.sum_prod_type]
      rw [← hprod]
      have Cmk : ∀ p : Fin (2 ^ lev k) × Fin 3,
          C k (Eq.mp (if_pos hk).symm p) =
            weightStep p.2 * max (1 - |(2 : ℝ) ^ (lev k + 1) * x k -
              ((2 : ℝ) * ((p.1 : ℕ) : ℝ) + 1)|) 0 := by
        intro p
        dsimp only [C]
        rw [dif_pos hk, hcast (if_pos hk) p]
      have Pmk : ∀ p : Fin (2 ^ lev k) × Fin 3,
          P k (Eq.mp (if_pos hk).symm p) =
            dyadicMid (lev k) (p.1 : ℕ) + shiftStep p.2 * (hScale (lev k) / 2) := by
        intro p
        dsimp only [P]
        rw [dif_pos hk, hcast (if_pos hk) p]
      refine Fintype.sum_equiv
        { toFun := fun p => Eq.mp (if_pos hk).symm p
          invFun := fun i => Eq.mp (if_pos hk) i
          left_inv := fun p => hcast (if_pos hk) p
          right_inv := fun i => hcast (if_pos hk).symm i }
        (fun p : Fin (2 ^ lev k) × Fin 3 =>
          (weightStep p.2 * max (1 - |(2 : ℝ) ^ (lev k + 1) * x k -
            ((2 : ℝ) * ((p.1 : ℕ) : ℝ) + 1)|) 0) *
            g (Function.update y k
              (dyadicMid (lev k) (p.1 : ℕ) + shiftStep p.2 * (hScale (lev k) / 2))))
        (fun i => C k i * g (Function.update y k (P k i)))
        (fun p => by
          show (weightStep p.2 * max (1 - |(2 : ℝ) ^ (lev k + 1) * x k -
              ((2 : ℝ) * ((p.1 : ℕ) : ℝ) + 1)|) 0) *
              g (Function.update y k
                (dyadicMid (lev k) (p.1 : ℕ) + shiftStep p.2 * (hScale (lev k) / 2))) =
            C k (Eq.mp (if_pos hk).symm p) *
              g (Function.update y k (P k (Eq.mp (if_pos hk).symm p)))
          rw [Cmk p, Pmk p])
    · rw [if_neg hk, h_out k hk g y hy]
      have Cmk : ∀ p : Fin 2, C k (Eq.mp (if_neg hk).symm p) = rhoEndpoint p (x k) := by
        intro p
        dsimp only [C]
        rw [dif_neg hk, hcast (if_neg hk) p]
      have Pmk : ∀ p : Fin 2, P k (Eq.mp (if_neg hk).symm p) = ((p : ℕ) : ℝ) := by
        intro p
        dsimp only [P]
        rw [dif_neg hk, hcast (if_neg hk) p]
      refine Fintype.sum_equiv
        { toFun := fun p => Eq.mp (if_neg hk).symm p
          invFun := fun i => Eq.mp (if_neg hk) i
          left_inv := fun p => hcast (if_neg hk) p
          right_inv := fun i => hcast (if_neg hk).symm i }
        (fun p : Fin 2 => rhoEndpoint p (x k) * g (Function.update y k ((p : ℕ) : ℝ)))
        (fun i => C k i * g (Function.update y k (P k i)))
        (fun p => by
          show rhoEndpoint p (x k) * g (Function.update y k ((p : ℕ) : ℝ)) =
            C k (Eq.mp (if_neg hk).symm p) *
              g (Function.update y k (P k (Eq.mp (if_neg hk).symm p)))
          rw [Cmk p, Pmk p])
  have key : ∀ (L : List (Fin d)), L.Nodup → ∀ (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ),
      (∀ k ∈ L, y k = x k) →
      (L.foldl (fun (g : (Fin d → ℝ) → ℝ) (k : Fin d) =>
        if k ∈ A then deltaCoord d k (lev k) g else interpCoord d 0 k g) g) y
        = ∑ (J : (k : {k : Fin d // k ∈ L}) →
              (if k.1 ∈ A then Fin (2 ^ lev k.1) × Fin 3 else Fin 2)),
            (∏ k : Fin d, if h : k ∈ L then C k (J ⟨k, h⟩) else 1) *
              g (fun k : Fin d => if h : k ∈ L then P k (J ⟨k, h⟩) else y k) := by
    intro L
    induction L with
    | nil =>
      intro _ g y hy
      let J₀ : (k : {k : Fin d // k ∈ ([] : List (Fin d))}) →
          (if k.1 ∈ A then Fin (2 ^ lev k.1) × Fin 3 else Fin 2) :=
        fun k => absurd k.2 (by simp)
      have hJ : ∀ J : (k : {k : Fin d // k ∈ ([] : List (Fin d))}) →
          (if k.1 ∈ A then Fin (2 ^ lev k.1) × Fin 3 else Fin 2), J = J₀ := by
        intro J
        funext k
        exact absurd k.2 (by simp)
      have huniv : (Finset.univ : Finset ((k : {k : Fin d // k ∈ ([] : List (Fin d))}) →
          (if k.1 ∈ A then Fin (2 ^ lev k.1) × Fin 3 else Fin 2))) = {J₀} := by
        ext J
        exact ⟨fun _ => Finset.mem_singleton.mpr (hJ J), fun _ => Finset.mem_univ J⟩
      rw [huniv, Finset.sum_singleton]
      have hp : (∏ k : Fin d,
          if h : k ∈ ([] : List (Fin d)) then C k (J₀ ⟨k, h⟩) else 1) = 1 := by
        simp
      have hf : (fun k : Fin d =>
          if h : k ∈ ([] : List (Fin d)) then P k (J₀ ⟨k, h⟩) else y k) = y := by
        funext k
        simp
      rw [hp, hf, one_mul]
      rfl
    | cons a L' ih =>
      intro hnd g y hy
      obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
      trans (∑ (K : (k : {k : Fin d // k ∈ L'}) →
            (if k.1 ∈ A then Fin (2 ^ lev k.1) × Fin 3 else Fin 2)),
          (∏ k : Fin d, if h : k ∈ L' then C k (K ⟨k, h⟩) else 1) *
            ((if a ∈ A then deltaCoord d a (lev a) g else interpCoord d 0 a g)
              (fun k : Fin d => if h : k ∈ L' then P k (K ⟨k, h⟩) else y k)))
      · exact ih hnd' _ _ (fun k hk => hy k (by simp [hk]))
      trans (∑ (p : ((k : {k : Fin d // k ∈ L'}) →
              (if k.1 ∈ A then Fin (2 ^ lev k.1) × Fin 3 else Fin 2)) ×
              (if a ∈ A then Fin (2 ^ lev a) × Fin 3 else Fin 2)),
            (∏ k : Fin d, if h : k ∈ L' then C k (p.1 ⟨k, h⟩) else 1) *
              (C a p.2 *
                g (Function.update
                  (fun k : Fin d => if h : k ∈ L' then P k (p.1 ⟨k, h⟩) else y k) a (P a p.2))))
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun K _ => ?_)
        rw [opExpand a g (fun k : Fin d => if h : k ∈ L' then P k (K ⟨k, h⟩) else y k)
          (by
            show (if h : a ∈ L' then P a (K ⟨a, h⟩) else y a) = x a
            rw [dif_neg ha]
            exact hy a (by simp)), Finset.mul_sum]
      · have hupd_self : ∀ (F : Fin d → ℝ) (k : Fin d) (v : ℝ), Function.update F k v k = v := by
          intro F k v
          dsimp only [Function.update]
          rw [dif_pos rfl]
        have hupd_ne : ∀ (F : Fin d → ℝ) (k : Fin d) (v : ℝ) (k' : Fin d), k' ≠ k →
            Function.update F k v k' = F k' := by
          intro F k v k' hk
          dsimp only [Function.update]
          rw [dif_neg hk]
        let E :
            (((k : {k : Fin d // k ∈ L'}) →
                (if k.1 ∈ A then Fin (2 ^ lev k.1) × Fin 3 else Fin 2)) ×
              (if a ∈ A then Fin (2 ^ lev a) × Fin 3 else Fin 2)) ≃
            ((k : {k : Fin d // k ∈ a :: L'}) →
                (if k.1 ∈ A then Fin (2 ^ lev k.1) × Fin 3 else Fin 2)) :=
          { toFun := fun p => fun k =>
              if h : k = ⟨a, by simp⟩ then h.symm ▸ p.2
              else p.1 ⟨k.1, by
                rcases List.mem_cons.mp k.2 with h' | h'
                · exact absurd (Subtype.ext h' : k = ⟨a, by simp⟩) h
                · exact h'⟩
            invFun := fun J => (fun k => J ⟨k.1, by simp [k.2]⟩, J ⟨a, by simp⟩)
            left_inv := by
              rintro ⟨K, i⟩
              refine Prod.ext ?_ ?_
              · funext k
                dsimp only []
                rw [dif_neg (by
                  intro hcon
                  have hva : k.1 = a := by
                    simpa using congrArg (fun z : {k : Fin d // k ∈ a :: L'} => (z : Fin d)) hcon
                  exact ha (hva ▸ k.2))]
              · dsimp only []
                rw [dif_pos rfl]
            right_inv := by
              intro J
              funext k
              by_cases h : k = ⟨a, by simp⟩
              · dsimp only []
                rw [dif_pos h]
                cases h
                rfl
              · dsimp only []
                rw [dif_neg h] }
        refine Fintype.sum_equiv E
          (fun p : ((k : {k : Fin d // k ∈ L'}) →
                (if k.1 ∈ A then Fin (2 ^ lev k.1) × Fin 3 else Fin 2)) ×
                (if a ∈ A then Fin (2 ^ lev a) × Fin 3 else Fin 2) =>
            (∏ k : Fin d, if h : k ∈ L' then C k (p.1 ⟨k, h⟩) else 1) *
              (C a p.2 * g (Function.update
                (fun k : Fin d => if h : k ∈ L' then P k (p.1 ⟨k, h⟩) else y k) a (P a p.2))))
          (fun J => (∏ k : Fin d,
              if h : k ∈ a :: L' then C k (J ⟨k, h⟩) else 1) *
            g (fun k : Fin d => if h : k ∈ a :: L' then P k (J ⟨k, h⟩) else y k))
          (fun p => by
            obtain ⟨K, i⟩ := p
            let Jfun : (k : {k : Fin d // k ∈ a :: L'}) →
                (if k.1 ∈ A then Fin (2 ^ lev k.1) × Fin 3 else Fin 2) :=
              fun k => if h : k = ⟨a, by simp⟩ then h.symm ▸ i
                else K ⟨k.1, by
                  rcases List.mem_cons.mp k.2 with h' | h'
                  · exact absurd (Subtype.ext h' : k = ⟨a, by simp⟩) h
                  · exact h'⟩
            have hJ : E (K, i) = Jfun := rfl
            rw [hJ]
            show (∏ k : Fin d, if h : k ∈ L' then C k (K ⟨k, h⟩) else 1) *
                (C a i * g (Function.update
                  (fun k : Fin d => if h : k ∈ L' then P k (K ⟨k, h⟩) else y k) a (P a i)))
              = (∏ k : Fin d, if h : k ∈ a :: L' then C k (Jfun ⟨k, h⟩) else 1) *
                g (fun k : Fin d => if h : k ∈ a :: L' then P k (Jfun ⟨k, h⟩) else y k)
            have hJa : ∀ (hm : a ∈ a :: L'), Jfun ⟨a, hm⟩ = i := by
              intro hm
              dsimp only [Jfun]
              rw [dif_pos rfl]
            have hJk : ∀ (k : {k : Fin d // k ∈ a :: L'}) (hm : k.1 ∈ L'),
                Jfun k = K ⟨k.1, hm⟩ := by
              intro k hm
              have hne : k ≠ ⟨a, by simp⟩ := by
                intro hcon
                have hva : k.1 = a := by
                  simpa using congrArg (fun z : {k : Fin d // k ∈ a :: L'} => (z : Fin d)) hcon
                exact ha (hva ▸ hm)
              dsimp only [Jfun]
              rw [dif_neg hne]
              try rfl
            have hprod : (∏ k : Fin d, if h : k ∈ a :: L' then C k (Jfun ⟨k, h⟩) else 1)
                = (∏ k : Fin d, if h : k ∈ L' then C k (K ⟨k, h⟩) else 1) * C a i := by
              have hfac : ∀ k : Fin d,
                  (if h : k ∈ a :: L' then C k (Jfun ⟨k, h⟩) else 1)
                    = (if h : k ∈ L' then C k (K ⟨k, h⟩) else 1) *
                      (if k = a then C a i else 1) := by
                intro k
                by_cases hka : k = a
                · subst hka
                  have hmem : k ∈ k :: L' := by simp
                  rw [dif_pos hmem, dif_neg ha, if_pos rfl, hJa hmem, one_mul]
                · by_cases hkL : k ∈ L'
                  · have hmem : k ∈ a :: L' := by simp [hkL]
                    rw [dif_pos hmem, dif_pos hkL, hJk ⟨k, hmem⟩ hkL, if_neg hka, mul_one]
                  · have hmem : ¬ (k ∈ a :: L') := by simp [hkL, hka]
                    rw [dif_neg hmem, dif_neg hkL, if_neg hka, one_mul]
              rw [Finset.prod_congr rfl (fun k _ => hfac k), Finset.prod_mul_distrib,
                prod_delta a (fun _ => C a i)]
              try rfl
            have hpt : Function.update
                  (fun k : Fin d => if h : k ∈ L' then P k (K ⟨k, h⟩) else y k) a (P a i)
                = fun k : Fin d => if h : k ∈ a :: L' then P k (Jfun ⟨k, h⟩) else y k := by
              funext k
              by_cases hka : k = a
              · subst hka
                have hmem : k ∈ k :: L' := by simp
                rw [hupd_self, dif_pos hmem, hJa hmem]
              · rw [hupd_ne _ _ _ _ hka]
                by_cases hkL : k ∈ L'
                · have hmem : k ∈ a :: L' := by simp [hkL]
                  rw [dif_pos hkL, dif_pos hmem, hJk ⟨k, hmem⟩ hkL]
                · have hmem : ¬ (k ∈ a :: L') := by simp [hkL, hka]
                  rw [dif_neg hkL, dif_neg hmem]
            rw [hprod, hpt, mul_assoc])
  have bridge : ULambda d A lev f x
      = ∑ I ∈ Fintype.piFinset
          (α := Fin d)
          (δ := fun k : Fin d => (if k ∈ A then Fin (2 ^ lev k) × Fin 3 else Fin 2))
          (fun k : Fin d =>
            if h : k ∈ A then
              Eq.mp (congrArg Finset (if_pos h).symm)
                (Finset.univ : Finset (Fin (2 ^ lev k) × Fin 3))
            else Eq.mp (congrArg Finset (if_neg h).symm) (Finset.univ : Finset (Fin 2))),
          (∏ k : Fin d, C k (I k)) * f (fun k : Fin d => P k (I k)) := by
    have hmemk : ∀ k : Fin d, k ∈ List.finRange d := fun k => by simp
    have hfib_in : ∀ (k : Fin d) (h : k ∈ A),
        Eq.mp (congrArg Finset (if_pos h).symm)
            (Finset.univ : Finset (Fin (2 ^ lev k) × Fin 3)) =
          (Finset.univ : Finset (if k ∈ A then Fin (2 ^ lev k) × Fin 3 else Fin 2)) := by
      intro k h
      ext x
      rw [hmem (if_pos h).symm]
      simp
    have hfib_out : ∀ (k : Fin d) (h : ¬ k ∈ A),
        Eq.mp (congrArg Finset (if_neg h).symm) (Finset.univ : Finset (Fin 2)) =
          (Finset.univ : Finset (if k ∈ A then Fin (2 ^ lev k) × Fin 3 else Fin 2)) := by
      intro k h
      ext x
      rw [hmem (if_neg h).symm]
      simp
    have hSfun : (fun k : Fin d =>
            if h : k ∈ A then
              Eq.mp (congrArg Finset (if_pos h).symm)
                (Finset.univ : Finset (Fin (2 ^ lev k) × Fin 3))
            else Eq.mp (congrArg Finset (if_neg h).symm) (Finset.univ : Finset (Fin 2)))
        = fun k : Fin d =>
            (Finset.univ : Finset (if k ∈ A then Fin (2 ^ lev k) × Fin 3 else Fin 2)) := by
      funext k
      by_cases h : k ∈ A
      · rw [dif_pos h]
        exact hfib_in k h
      · rw [dif_neg h]
        exact hfib_out k h
    have hnd : (List.finRange d).Nodup := @List.nodup_finRange d
    have hkey := key (List.finRange d) hnd f x (fun k _ => rfl)
    rw [show ULambda d A lev f x = ((List.finRange d).foldl
      (fun (g : (Fin d → ℝ) → ℝ) (k : Fin d) =>
        if k ∈ A then deltaCoord d k (lev k) g else interpCoord d 0 k g) f) x from rfl]
    rw [hkey, hSfun, Fintype.piFinset_univ]
    refine Fintype.sum_equiv
      { toFun := fun J : ((k : {k : Fin d // k ∈ List.finRange d}) →
            (if k.1 ∈ A then Fin (2 ^ lev k.1) × Fin 3 else Fin 2)) =>
          fun k : Fin d => J ⟨k, hmemk k⟩
        invFun := fun I : ((k : Fin d) → (if k ∈ A then Fin (2 ^ lev k) × Fin 3 else Fin 2)) =>
          fun k : {k : Fin d // k ∈ List.finRange d} => I k.1
        left_inv := by
          intro J
          funext k
          rfl
        right_inv := by
          intro I
          funext k
          rfl }
      (fun J => (∏ k : Fin d, if h : k ∈ List.finRange d then C k (J ⟨k, h⟩) else 1) *
        f (fun k : Fin d => if h : k ∈ List.finRange d then P k (J ⟨k, h⟩) else x k))
      (fun I => (∏ k : Fin d, C k (I k)) * f (fun k : Fin d => P k (I k)))
      (fun J => by
        have h1 : (∏ k : Fin d, if h : k ∈ List.finRange d then C k (J ⟨k, h⟩) else 1)
            = ∏ k : Fin d, C k (J ⟨k, hmemk k⟩) := by
          refine Finset.prod_congr rfl (fun k _ => ?_)
          simp only [dif_pos (hmemk k)]
        have h2 : (fun k : Fin d =>
              if h : k ∈ List.finRange d then P k (J ⟨k, h⟩) else x k)
            = fun k : Fin d => P k (J ⟨k, hmemk k⟩) := by
          funext k
          simp only [dif_pos (hmemk k)]
        simp only [h1, h2]
        rfl)
  exact bridge
  /- @proof-region region.target-node.session.deac800239b6f297 end -/

end

end Statlib.Imported

