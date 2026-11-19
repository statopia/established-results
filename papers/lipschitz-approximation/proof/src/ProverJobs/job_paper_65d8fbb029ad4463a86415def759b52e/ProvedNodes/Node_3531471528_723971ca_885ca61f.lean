import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e

open scoped BigOperators
open Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3531471528_723971ca : ∀ (d W D0 L : ℕ) (N : ReLUNet W D0) (c : ℝ)
    (hW : 1 ≤ W) (hD0 : 1 ≤ D0) (hlt : D0 < L),
    (let Wt : Fin (L + 1) → Matrix (Fin W) (Fin W) ℝ := fun ℓ =>
        if h : (ℓ : ℕ) < D0 then N.weight ⟨(ℓ : ℕ), Nat.lt_succ_of_lt h⟩
        else if _h2 : (ℓ : ℕ) = D0 then
          (fun i j => if (i : ℕ) = 0 then N.weight ⟨D0, Nat.lt_succ_self D0⟩ i j else 0)
        else 1;
     let Bs : Fin (L + 1) → (Fin W → ℝ) := fun ℓ =>
        if h : (ℓ : ℕ) < D0 then N.bias ⟨(ℓ : ℕ), Nat.lt_succ_of_lt h⟩
        else if _h2 : (ℓ : ℕ) = D0 then
          (fun i => if (i : ℕ) = 0 then N.bias ⟨D0, Nat.lt_succ_self D0⟩ i + c else c)
        else if _h3 : (ℓ : ℕ) = L then (fun i => if (i : ℕ) = 0 then -c else 0)
        else 0;
     (⟨Wt, Bs⟩ : ReLUNet W L).rho d ≤ N.rho d) := by
  /- @proof-region region.target-node.session.cf21ef64502171ae begin -/
  intro d W D0 L N c hW hD0 hlt
  have hofFn_cast : ∀ {α : Type} {n m : ℕ} (h : n = m) (g : Fin m → α),
      List.ofFn g = List.ofFn (fun i : Fin n => g (Fin.cast h i)) := by
    intro α n m h g
    subst h
    rfl
  have hofFn_congr : ∀ {α : Type} {n : ℕ} {f g : Fin n → α}, (∀ i, f i = g i) →
      List.ofFn f = List.ofFn g := by
    intro α n
    induction n with
    | zero =>
      intro f g _
      rfl
    | succ n ih =>
      intro f g h
      have hf : List.ofFn f = (List.ofFn fun i => f i.castSucc).concat (f (Fin.last n)) :=
        List.ofFn_succ' f
      have hg : List.ofFn g = (List.ofFn fun i => g i.castSucc).concat (g (Fin.last n)) :=
        List.ofFn_succ' g
      rw [hf, hg, ih (f := fun i => f i.castSucc) (g := fun i => g i.castSucc)
        (fun i => h i.castSucc), h (Fin.last n)]
  have hconcat : ∀ {β : Type} (l : List β) (a : β), l.concat a = l ++ [a] := by
    intro β l a
    induction l with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons x) ih
  have hofFn_add : ∀ {α : Type} (n m : ℕ) (f : Fin (n + m) → α),
      List.ofFn f = List.ofFn (fun i : Fin n => f (Fin.castAdd m i)) ++
        List.ofFn (fun j : Fin m => f (Fin.natAdd n j)) := by
    intro α n m
    induction m with
    | zero =>
      intro f
      simp
    | succ m ih =>
      intro f
      let A : List α := List.ofFn (fun i : Fin (n + m) => f i.castSucc)
      let A1 : List α := List.ofFn (fun i : Fin n => f ((Fin.castAdd m i).castSucc))
      let A2 : List α := List.ofFn (fun j : Fin m => f ((Fin.natAdd n j).castSucc))
      let C : List α := List.ofFn (fun i : Fin n => f (Fin.castAdd (m + 1) i))
      have h1 : List.ofFn f = A.concat (f (Fin.last (n + m))) := List.ofFn_succ' f
      have h2 : A = A1 ++ A2 := ih (fun i : Fin (n + m) => f i.castSucc)
      have hCA : C = A1 :=
        hofFn_congr (fun i => congrArg f (Fin.castSucc_castAdd (n := n) (m := m) i).symm)
      have hQ : List.ofFn (fun j : Fin (Nat.succ m) => f (Fin.natAdd n j)) =
          A2 ++ [f (Fin.last (n + m))] := by
        have hq1 : List.ofFn (fun j : Fin (Nat.succ m) => f (Fin.natAdd n j)) =
            (List.ofFn (fun j : Fin m => f (Fin.natAdd n j.castSucc))).concat
              (f (Fin.natAdd n (Fin.last m))) :=
          List.ofFn_succ' (f := fun j : Fin (Nat.succ m) => f (Fin.natAdd n j))
        have hq2 : List.ofFn (fun j : Fin m => f (Fin.natAdd n j.castSucc)) = A2 :=
          hofFn_congr (fun j => rfl)
        calc List.ofFn (fun j : Fin (Nat.succ m) => f (Fin.natAdd n j))
            = (List.ofFn (fun j : Fin m => f (Fin.natAdd n j.castSucc))).concat
                (f (Fin.natAdd n (Fin.last m))) := hq1
          _ = A2.concat (f (Fin.natAdd n (Fin.last m))) :=
                congrArg (fun l => l.concat (f (Fin.natAdd n (Fin.last m)))) hq2
          _ = A2 ++ [f (Fin.last (n + m))] := hconcat A2 (f (Fin.last (n + m)))
      calc List.ofFn f = A.concat (f (Fin.last (n + m))) := h1
        _ = (A1 ++ A2).concat (f (Fin.last (n + m))) :=
              congrArg (fun l => l.concat (f (Fin.last (n + m)))) h2
        _ = (A1 ++ A2) ++ [f (Fin.last (n + m))] :=
              hconcat (A1 ++ A2) (f (Fin.last (n + m)))
        _ = A1 ++ (A2 ++ [f (Fin.last (n + m))]) :=
              List.append_assoc A1 A2 [f (Fin.last (n + m))]
        _ = C ++ List.ofFn (fun j : Fin (Nat.succ m) => f (Fin.natAdd n j)) :=
              (congrArg (fun l => l ++ (A2 ++ [f (Fin.last (n + m))])) hCA.symm).trans
                (congrArg (fun l => C ++ l) hQ.symm)
  have l2n_nonneg : ∀ {n : Type} [Fintype n] (v : n → ℝ), 0 ≤ l2norm v := by
    intro n _ v
    exact Real.sqrt_nonneg _
  have div_le_of_bound : ∀ {a b C : ℝ}, a ≤ C * b → 0 < b → a / b ≤ C := by
    intro a b C hab hb
    have h1 : a / b * b ≤ C * b := by
      rw [div_mul_cancel₀ a (ne_of_gt hb)]
      exact hab
    exact le_of_mul_le_mul_right h1 hb
  have l2n_pos : ∀ {n : Type} [Fintype n] {v : n → ℝ}, v ≠ 0 → 0 < l2norm v := by
    intro n _ v hv
    have hsum : 0 < ∑ i, v i ^ 2 := by
      have hex : ∃ i, v i ≠ 0 := by
        by_contra h
        push_neg at h
        exact hv (funext h)
      obtain ⟨i, hi⟩ := hex
      have h1 : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
        Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => by positivity)
          (Finset.mem_univ i)
      have h2 : 0 < v i ^ 2 := by positivity
      linarith
    exact Real.sqrt_pos.2 hsum
  have opNorm_nonneg : ∀ {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℝ),
      0 ≤ opNorm M := by
    intro m n _ _ M
    refine Real.sSup_nonneg (fun r hr => ?_)
    obtain ⟨v, -, he⟩ := hr
    rw [he]
    exact div_nonneg (l2n_nonneg (M.mulVec v)) (l2n_nonneg v)
  have splitNorm_nonneg : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (I J : Finset (Fin m)),
      0 ≤ splitNorm M I J := by
    intro m M I J
    exact opNorm_nonneg _
  have layerNorm_nonneg : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
      (X Y : Set (Finset (Fin m))), 0 ≤ layerNorm M X Y := by
    intro m M X Y
    refine Real.sSup_nonneg (fun r hr => ?_)
    obtain ⟨I, -, J, -, he⟩ := hr
    rw [he]
    exact splitNorm_nonneg M I J
  have bddAbove_of_bound : ∀ {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℝ) (C : ℝ),
      (∀ v : n → ℝ, v ≠ 0 → l2norm (M.mulVec v) ≤ C * l2norm v) →
      BddAbove {r : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ r = l2norm (M.mulVec v) / l2norm v} := by
    intro m n _ _ M C h
    refine ⟨C, fun r hr => ?_⟩
    obtain ⟨v, hvne, he⟩ := hr
    rw [he]
    exact div_le_of_bound (h v hvne) (l2n_pos hvne)
  have le_opNorm_ratio : ∀ {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℝ),
      BddAbove {r : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ r = l2norm (M.mulVec v) / l2norm v} →
      ∀ (v : n → ℝ), v ≠ 0 → l2norm (M.mulVec v) / l2norm v ≤ opNorm M := by
    intro m n _ _ M hb v hv
    exact le_csSup hb ⟨v, hv, rfl⟩
  have opNorm_le_of_norm_le : ∀ {m₁ m₂ n : Type} [Fintype m₁] [Fintype m₂] [Fintype n]
      (M₂ : Matrix m₂ n ℝ) (M₁ : Matrix m₁ n ℝ),
      BddAbove {r : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ r = l2norm (M₁.mulVec v) / l2norm v} →
      (∀ v : n → ℝ, l2norm (M₂.mulVec v) ≤ l2norm (M₁.mulVec v)) → opNorm M₂ ≤ opNorm M₁ := by
    intro m₁ m₂ n _ _ _ M₂ M₁ hb h
    refine Real.sSup_le (fun r hr => ?_) (opNorm_nonneg M₁)
    obtain ⟨v, hvne, he⟩ := hr
    rw [he]
    have hb' : 0 < l2norm v := l2n_pos hvne
    have h3 : l2norm (M₂.mulVec v) / l2norm v ≤ l2norm (M₁.mulVec v) / l2norm v := by
      have hm : l2norm (M₂.mulVec v) / l2norm v * l2norm v ≤
          l2norm (M₁.mulVec v) / l2norm v * l2norm v := by
        rw [div_mul_cancel₀ _ (ne_of_gt hb'), div_mul_cancel₀ _ (ne_of_gt hb')]
        exact h v
      exact le_of_mul_le_mul_right hm hb'
    have h4 : l2norm (M₁.mulVec v) / l2norm v ≤ opNorm M₁ := le_opNorm_ratio M₁ hb v hvne
    linarith
  have opNorm_le_of_bound : ∀ {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℝ) (C : ℝ),
      0 ≤ C → (∀ v : n → ℝ, l2norm (M.mulVec v) ≤ C * l2norm v) → opNorm M ≤ C := by
    intro m n _ _ M C hC h
    refine Real.sSup_le (fun r hr => ?_) hC
    obtain ⟨v, hvne, he⟩ := hr
    rw [he]
    exact div_le_of_bound (h v) (l2n_pos hvne)
  have sum_le_one : ∀ {ι : Type} [Fintype ι] (f : ι → ℝ), (∀ x, f x = 0 ∨ f x = 1) →
      (∀ x y, f x = 1 → f y = 1 → x = y) → ∑ x, f x ≤ 1 := by
    intro ι _ f h01 hat
    by_cases h : ∃ x, f x = 1
    · obtain ⟨x₀, hx₀⟩ := h
      rw [Finset.sum_eq_single (s := Finset.univ) x₀]
      · rw [hx₀]
      · intro b _ hb
        rcases h01 b with h0 | h1
        · exact h0
        · exact absurd (hat b x₀ h1 hx₀) hb
      · intro hx
        exact absurd (Finset.mem_univ x₀) hx
    · push_neg at h
      have hz : ∑ x, f x = 0 := Finset.sum_eq_zero (fun x _ => by
        rcases h01 x with h0 | h1
        · exact h0
        · exact absurd h1 (h x))
      rw [hz]
      norm_num
  have rhoList_nonneg : ∀ {m : ℕ}
      (l : List (Matrix (Fin m) (Fin m) ℝ × (Fin m → ℝ))) (S : Set (Finset (Fin m))),
      0 ≤ rhoList S l := by
    intro m l
    induction l with
    | nil => intro S; exact zero_le_one
    | cons p l ih =>
      intro S
      cases l with
      | nil => exact layerNorm_nonneg _ _ _
      | cons q r => exact mul_nonneg (layerNorm_nonneg _ _ _) (ih _)
  have key_row : ∀ {m : ℕ} (J : Finset (Fin m)) (v : ↥J → ℝ) (k : Fin m),
      (∑ j : ↥J, (if k = (j : Fin m) then (1:ℝ) else 0) * v j) ^ 2 =
        ∑ j : ↥J, (if k = (j : Fin m) then (v j) ^ 2 else 0) := by
    intro m J v k
    by_cases h : ∃ j : ↥J, k = (j : Fin m)
    · obtain ⟨j₀, hj₀⟩ := h
      have hsingle : ∀ j : ↥J, k = (j : Fin m) → j = j₀ := by
        intro j hj
        exact Subtype.ext (hj.symm.trans hj₀)
      have hl : ∑ j : ↥J, (if k = (j : Fin m) then (1:ℝ) else 0) * v j = v j₀ := by
        have hs := Finset.sum_eq_single (s := Finset.univ)
          (f := fun j : ↥J => (if k = (j : Fin m) then (1:ℝ) else 0) * v j) j₀
          (fun j _ hj => by
            have hne : ¬ (k = (j : Fin m)) := fun hh => hj (hsingle j hh)
            simp [hne])
          (fun hj => absurd (Finset.mem_univ j₀) hj)
        rw [hs]
        simp [hj₀]
      have hr : ∑ j : ↥J, (if k = (j : Fin m) then (v j) ^ 2 else 0) = (v j₀) ^ 2 := by
        have hs := Finset.sum_eq_single (s := Finset.univ)
          (f := fun j : ↥J => (if k = (j : Fin m) then (v j) ^ 2 else 0)) j₀
          (fun j _ hj => by
            have hne : ¬ (k = (j : Fin m)) := fun hh => hj (hsingle j hh)
            simp [hne])
          (fun hj => absurd (Finset.mem_univ j₀) hj)
        rw [hs]
        simp [hj₀]
      rw [hl, hr]
    · push_neg at h
      have hl : ∑ j : ↥J, (if k = (j : Fin m) then (1:ℝ) else 0) * v j = 0 :=
        Finset.sum_eq_zero (fun j _ => by simp [h j])
      have hr : ∑ j : ↥J, (if k = (j : Fin m) then (v j) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero (fun j _ => by simp [h j])
      rw [hl, hr]
      norm_num
  have key_sum : ∀ {m : ℕ} (I J : Finset (Fin m)) (v : ↥J → ℝ),
      ∑ i : ↥I, (((1 : Matrix (Fin m) (Fin m) ℝ).submatrix
          (fun i : ↥I => (i : Fin m)) (fun j : ↥J => (j : Fin m))).mulVec v i) ^ 2
        ≤ ∑ j : ↥J, (v j) ^ 2 := by
    intro m I J v
    set M : Matrix (↥I) (↥J) ℝ := (1 : Matrix (Fin m) (Fin m) ℝ).submatrix
      (fun i : ↥I => (i : Fin m)) (fun j : ↥J => (j : Fin m)) with hM
    have hrowval : ∀ i : ↥I, (M.mulVec v) i =
        ∑ j : ↥J, (if (i : Fin m) = (j : Fin m) then (1:ℝ) else 0) * v j := by
      intro i
      show (∑ j : ↥J, M i j * v j) =
        ∑ j : ↥J, (if (i : Fin m) = (j : Fin m) then (1:ℝ) else 0) * v j
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hM, Matrix.submatrix_apply, Matrix.one_apply]
    calc ∑ i : ↥I, ((M.mulVec v) i) ^ 2
        = ∑ i : ↥I, ∑ j : ↥J, (if (i : Fin m) = (j : Fin m) then (v j) ^ 2 else 0) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hrowval i]
          exact key_row J v (i : Fin m)
      _ = ∑ j : ↥J, ∑ i : ↥I, (if (i : Fin m) = (j : Fin m) then (v j) ^ 2 else 0) :=
          Finset.sum_comm
      _ ≤ ∑ j : ↥J, (v j) ^ 2 := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have h2 : ∑ i : ↥I, (if (i : Fin m) = (j : Fin m) then (v j) ^ 2 else 0)
              ≤ (v j) ^ 2 := by
            by_cases h : ∃ i : ↥I, (i : Fin m) = (j : Fin m)
            · obtain ⟨i₀, hi₀⟩ := h
              have huniq : ∀ i : ↥I, (i : Fin m) = (j : Fin m) → i = i₀ := by
                intro i hi
                exact Subtype.ext (hi.trans hi₀.symm)
              have hsum : ∑ i : ↥I, (if (i : Fin m) = (j : Fin m) then (v j) ^ 2 else 0)
                  = (v j) ^ 2 := by
                have hs := Finset.sum_eq_single (s := Finset.univ)
                  (f := fun i : ↥I => (if (i : Fin m) = (j : Fin m) then (v j) ^ 2 else 0)) i₀
                  (fun i _ hi => by
                    have hne : ¬ ((i : Fin m) = (j : Fin m)) := fun hh => hi (huniq i hh)
                    simp [hne])
                  (fun hi => absurd (Finset.mem_univ i₀) hi)
                rw [hs]
                simp [hi₀]
              rw [hsum]
            · push_neg at h
              have hz : ∑ i : ↥I, (if (i : Fin m) = (j : Fin m) then (v j) ^ 2 else 0) = 0 :=
                Finset.sum_eq_zero (fun i _ => by simp [h i])
              rw [hz]
              exact sq_nonneg (v j)
          exact h2
  have splitNorm_one_le : ∀ {m : ℕ} (I J : Finset (Fin m)),
      splitNorm (1 : Matrix (Fin m) (Fin m) ℝ) I J ≤ 1 := by
    intro m I J
    refine opNorm_le_of_bound _ 1 zero_le_one (fun v => ?_)
    have hsq := key_sum I J v
    calc l2norm (((1 : Matrix (Fin m) (Fin m) ℝ).submatrix
          (fun i : ↥I => (i : Fin m)) (fun j : ↥J => (j : Fin m))).mulVec v)
        = Real.sqrt (∑ i : ↥I, (((1 : Matrix (Fin m) (Fin m) ℝ).submatrix
            (fun i : ↥I => (i : Fin m)) (fun j : ↥J => (j : Fin m))).mulVec v i) ^ 2) := rfl
      _ ≤ Real.sqrt (∑ j : ↥J, (v j) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = l2norm v := rfl
      _ = 1 * l2norm v := (one_mul _).symm
  have layerNorm_one_le : ∀ {m : ℕ} (X Y : Set (Finset (Fin m))),
      layerNorm (1 : Matrix (Fin m) (Fin m) ℝ) X Y ≤ 1 := by
    intro m X Y
    refine Real.sSup_le (fun r hr => ?_) zero_le_one
    obtain ⟨I, -, J, -, he⟩ := hr
    rw [he]
    exact splitNorm_one_le I J
  have rhoList_cons_h : ∀ {m : ℕ} (S : Set (Finset (Fin m)))
      (p : Matrix (Fin m) (Fin m) ℝ × (Fin m → ℝ))
      (l : List (Matrix (Fin m) (Fin m) ℝ × (Fin m → ℝ))), l ≠ [] →
      rhoList S (p :: l) = layerNorm p.1 S (admissibleSets p.1 p.2) *
        rhoList (admissibleSets p.1 p.2) l := by
    intro m S p l hl
    cases l with
    | nil => exact absurd rfl hl
    | cons q r => rfl
  have rhoList_all_ones : ∀ {m : ℕ}
      (l : List (Matrix (Fin m) (Fin m) ℝ × (Fin m → ℝ))),
      (∀ p ∈ l, p.1 = 1) → ∀ S, rhoList S l ≤ 1 := by
    intro m l
    induction l with
    | nil => intro _ S; exact le_refl 1
    | cons p l ih =>
      intro h S
      have hp : p.1 = 1 := h p List.mem_cons_self
      cases l with
      | nil =>
        show layerNorm p.1 S (outSet m) ≤ 1
        rw [hp]
        exact layerNorm_one_le S (outSet m)
      | cons q r =>
        have hq : ∀ x ∈ q :: r, x.1 = 1 := fun x hx => h x (List.mem_cons_of_mem p hx)
        have h2 : rhoList (admissibleSets p.1 p.2) (q :: r) ≤ 1 := ih hq _
        have h1 : layerNorm p.1 S (admissibleSets p.1 p.2) ≤ 1 := by
          rw [hp]
          exact layerNorm_one_le S (admissibleSets (1 : Matrix (Fin m) (Fin m) ℝ) p.2)
        have h3 : 0 ≤ layerNorm p.1 S (admissibleSets p.1 p.2) := layerNorm_nonneg _ _ _
        have h4 : 0 ≤ rhoList (admissibleSets p.1 p.2) (q :: r) := rhoList_nonneg _ _
        calc rhoList S (p :: q :: r) = layerNorm p.1 S (admissibleSets p.1 p.2) *
              rhoList (admissibleSets p.1 p.2) (q :: r) := rfl
          _ ≤ 1 * 1 := mul_le_mul h1 h2 h4 zero_le_one
          _ = 1 := by norm_num
  let Wt : Fin (L + 1) → Matrix (Fin W) (Fin W) ℝ := fun ℓ =>
    if h : (ℓ : ℕ) < D0 then N.weight ⟨(ℓ : ℕ), Nat.lt_succ_of_lt h⟩
    else if _h2 : (ℓ : ℕ) = D0 then
      (fun i j => if (i : ℕ) = 0 then N.weight ⟨D0, Nat.lt_succ_self D0⟩ i j else 0)
    else 1
  let Bs : Fin (L + 1) → (Fin W → ℝ) := fun ℓ =>
    if h : (ℓ : ℕ) < D0 then N.bias ⟨(ℓ : ℕ), Nat.lt_succ_of_lt h⟩
    else if _h2 : (ℓ : ℕ) = D0 then
      (fun i => if (i : ℕ) = 0 then N.bias ⟨D0, Nat.lt_succ_self D0⟩ i + c else c)
    else if _h3 : (ℓ : ℕ) = L then (fun i => if (i : ℕ) = 0 then -c else 0)
    else 0
  change (⟨Wt, Bs⟩ : ReLUNet W L).rho d ≤ N.rho d
  let o : Fin W := ⟨0, by omega⟩
  let A : Matrix (Fin W) (Fin W) ℝ := N.weight ⟨D0, Nat.lt_succ_self D0⟩
  let b : Fin W → ℝ := N.bias ⟨D0, Nat.lt_succ_self D0⟩
  let A' : Matrix (Fin W) (Fin W) ℝ := fun i j => if (i : ℕ) = 0 then A i j else 0
  let b' : Fin W → ℝ := fun i => if (i : ℕ) = 0 then b i + c else c
  let lb : Fin W → ℝ := fun i => if (i : ℕ) = 0 then -c else 0
  let idL : Matrix (Fin W) (Fin W) ℝ × (Fin W → ℝ) :=
    ((1 : Matrix (Fin W) (Fin W) ℝ), (0 : Fin W → ℝ))
  let Iout : Finset (Fin W) := Finset.univ.filter (fun i : Fin W => (i : ℕ) = 0)
  have ho0 : (o : ℕ) = 0 := rfl
  have hIout : Iout = {o} := by
    ext i
    simp only [Iout, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
  have abs_le_l2n : ∀ {n : Type} [Fintype n] (v : n → ℝ) (i : n), |v i| ≤ l2norm v := by
    intro n _ v i
    have h1 : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
      Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
    calc |v i| = Real.sqrt (v i ^ 2) := (Real.sqrt_sq_eq_abs (v i)).symm
      _ ≤ Real.sqrt (∑ j, v j ^ 2) := Real.sqrt_le_sqrt h1
  have hcard : ∀ {n : Type} [Fintype n] (c : ℝ), ∑ _i : n, c = (Fintype.card n : ℝ) * c := by
    intro n _ c
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hrowbnd : ∀ (J : Finset (Fin W)) (v : ↥J → ℝ),
      l2norm ((A.submatrix (fun i : ↥({o} : Finset (Fin W)) => (i : Fin W))
          (fun j : ↥J => (j : Fin W))).mulVec v)
        ≤ ((W : ℝ) * (∑ k : Fin W, |A o k|)) * l2norm v := by
    intro J v
    set M : Matrix (↥({o} : Finset (Fin W))) (↥J) ℝ := A.submatrix
      (fun i : ↥({o} : Finset (Fin W)) => (i : Fin W)) (fun j : ↥J => (j : Fin W)) with hM
    have hval : (M.mulVec v) ⟨o, Finset.mem_singleton_self o⟩ =
        ∑ j : ↥J, A o (j : Fin W) * v j := by
      show (∑ j : ↥J, M ⟨o, Finset.mem_singleton_self o⟩ j * v j) = _
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hM, Matrix.submatrix_apply]
    have hsingle : l2norm (M.mulVec v) = |(M.mulVec v) ⟨o, Finset.mem_singleton_self o⟩| := by
      show Real.sqrt (∑ i : ↥({o} : Finset (Fin W)), ((M.mulVec v) i) ^ 2) = _
      have hs := Finset.sum_eq_single (s := Finset.univ)
        (f := fun i : ↥({o} : Finset (Fin W)) => ((M.mulVec v) i) ^ 2)
        ⟨o, Finset.mem_singleton_self o⟩
        (fun b _ hb => absurd (Subtype.ext (Finset.mem_singleton.mp b.2)) hb)
        (fun h => absurd (Finset.mem_univ _) h)
      rw [hs, Real.sqrt_sq_eq_abs]
    rw [hsingle, hval]
    have hB : ∀ k : Fin W, |A o k| ≤ ∑ k' : Fin W, |A o k'| := fun k =>
      Finset.single_le_sum (f := fun k' : Fin W => |A o k'|) (fun k' _ => abs_nonneg _)
        (Finset.mem_univ k)
    have h1 : |∑ j : ↥J, A o (j : Fin W) * v j| ≤ ∑ j : ↥J, |A o (j : Fin W)| * |v j| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
      exact Finset.sum_congr rfl (fun j _ => by rw [abs_mul])
    have h2 : ∑ j : ↥J, |A o (j : Fin W)| * |v j| ≤
        ∑ _j : ↥J, (∑ k : Fin W, |A o k|) * l2norm v := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      refine mul_le_mul (hB (j : Fin W)) (abs_le_l2n v j) (abs_nonneg _) ?_
      exact le_trans (abs_nonneg _) (hB (j : Fin W))
    have h3 : ∑ _j : ↥J, (∑ k : Fin W, |A o k|) * l2norm v
        = (Fintype.card ↥J : ℝ) * ((∑ k : Fin W, |A o k|) * l2norm v) := hcard _
    have h4 : (Fintype.card ↥J : ℝ) ≤ (W : ℝ) := by
      have hJW : J.card ≤ W := by
        have h1 := Finset.card_le_card (Finset.subset_univ J : J ⊆ (Finset.univ : Finset (Fin W)))
        rwa [Finset.card_univ, Fintype.card_fin] at h1
      have h2 : Fintype.card ↥J = J.card := Fintype.card_coe J
      rw [h2]
      exact_mod_cast hJW
    have h5 : 0 ≤ (∑ k : Fin W, |A o k|) * l2norm v :=
      mul_nonneg (Finset.sum_nonneg (fun k _ => abs_nonneg _)) (l2n_nonneg v)
    calc |∑ j : ↥J, A o (j : Fin W) * v j| ≤ ∑ j : ↥J, |A o (j : Fin W)| * |v j| := h1
      _ ≤ ∑ _j : ↥J, (∑ k : Fin W, |A o k|) * l2norm v := h2
      _ = (Fintype.card ↥J : ℝ) * ((∑ k : Fin W, |A o k|) * l2norm v) := h3
      _ ≤ (W : ℝ) * ((∑ k : Fin W, |A o k|) * l2norm v) :=
          mul_le_mul_of_nonneg_right h4 h5
      _ = ((W : ℝ) * (∑ k : Fin W, |A o k|)) * l2norm v := by ring
  have hbdd : ∀ (J : Finset (Fin W)),
      BddAbove {r : ℝ | ∃ v : ↥J → ℝ, v ≠ 0 ∧ r = l2norm ((A.submatrix
        (fun i : ↥({o} : Finset (Fin W)) => (i : Fin W)) (fun j : ↥J => (j : Fin W))).mulVec v)
        / l2norm v} := by
    intro J
    exact bddAbove_of_bound _ ((W : ℝ) * (∑ k : Fin W, |A o k|)) (fun v _ => hrowbnd J v)
  have hsingle_sum : ∀ (g : ↥({o} : Finset (Fin W)) → ℝ),
      ∑ i : ↥({o} : Finset (Fin W)), g i = g ⟨o, Finset.mem_singleton_self o⟩ := by
    intro g
    exact Finset.sum_eq_single (s := Finset.univ) (f := g) ⟨o, Finset.mem_singleton_self o⟩
      (fun b _ hb => absurd (Subtype.ext (Finset.mem_singleton.mp b.2)) hb)
      (fun h => absurd (Finset.mem_univ _) h)
  have hA'val : ∀ (i j : Fin W), A' i j = if (i : ℕ) = 0 then A i j else 0 := fun i j => rfl
  have hnorm_cmp : ∀ (I J : Finset (Fin W)) (v : ↥J → ℝ),
      l2norm ((A'.submatrix (fun i : ↥I => (i : Fin W)) (fun j : ↥J => (j : Fin W))).mulVec v)
        ≤ l2norm ((A.submatrix (fun i : ↥({o} : Finset (Fin W)) => (i : Fin W))
            (fun j : ↥J => (j : Fin W))).mulVec v) := by
    intro I J v
    set M' : Matrix (↥I) (↥J) ℝ := A'.submatrix (fun i : ↥I => (i : Fin W))
      (fun j : ↥J => (j : Fin W)) with hM'
    set M₁ : Matrix (↥({o} : Finset (Fin W))) (↥J) ℝ := A.submatrix
      (fun i : ↥({o} : Finset (Fin W)) => (i : Fin W)) (fun j : ↥J => (j : Fin W)) with hM₁
    have hRval : (M₁.mulVec v) ⟨o, Finset.mem_singleton_self o⟩ =
        ∑ j : ↥J, A o (j : Fin W) * v j := by
      show (∑ j : ↥J, M₁ ⟨o, Finset.mem_singleton_self o⟩ j * v j) = _
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hM₁, Matrix.submatrix_apply]
    have hR : l2norm (M₁.mulVec v) = |∑ j : ↥J, A o (j : Fin W) * v j| := by
      show Real.sqrt (∑ i : ↥({o} : Finset (Fin W)), ((M₁.mulVec v) i) ^ 2) = _
      rw [hsingle_sum (fun i => ((M₁.mulVec v) i) ^ 2), Real.sqrt_sq_eq_abs, hRval]
    have hLsq : ∑ i : ↥I, ((M'.mulVec v) i) ^ 2
        ≤ (∑ j : ↥J, A o (j : Fin W) * v j) ^ 2 := by
      by_cases h : ∃ i : ↥I, ((i : Fin W) : ℕ) = 0
      · obtain ⟨i₀, hi₀⟩ := h
        have hi₀o : (i₀ : Fin W) = o := Fin.ext (hi₀.trans ho0.symm)
        have huniq : ∀ i : ↥I, ((i : Fin W) : ℕ) = 0 → i = i₀ := by
          intro i hi
          exact Subtype.ext (Fin.ext (hi.trans hi₀.symm))
        have hzero : ∀ i : ↥I, i ≠ i₀ → ((M'.mulVec v) i) ^ 2 = 0 := by
          intro i hi
          have hne : ((i : Fin W) : ℕ) ≠ 0 := fun hh => hi (huniq i hh)
          have hzi : (M'.mulVec v) i = 0 := by
            show (∑ j : ↥J, M' i j * v j) = 0
            refine Finset.sum_eq_zero (fun j _ => ?_)
            rw [hM', Matrix.submatrix_apply, hA'val, if_neg hne]
            ring
          show (M'.mulVec v) i ^ 2 = 0
          rw [hzi]
          norm_num
        have hsum : ∑ i : ↥I, ((M'.mulVec v) i) ^ 2 = ((M'.mulVec v) i₀) ^ 2 :=
          Finset.sum_eq_single (s := Finset.univ)
            (f := fun i : ↥I => ((M'.mulVec v) i) ^ 2) i₀
            (fun b _ hb => hzero b hb)
            (fun hi => absurd (Finset.mem_univ i₀) hi)
        rw [hsum]
        have hval : (M'.mulVec v) i₀ = ∑ j : ↥J, A o (j : Fin W) * v j := by
          show (∑ j : ↥J, M' i₀ j * v j) = _
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hM', Matrix.submatrix_apply, hA'val, if_pos hi₀, hi₀o]
        rw [hval]
      · push_neg at h
        have hzero : ∀ i : ↥I, ((M'.mulVec v) i) ^ 2 = 0 := by
          intro i
          have hzi : (M'.mulVec v) i = 0 := by
            show (∑ j : ↥J, M' i j * v j) = 0
            refine Finset.sum_eq_zero (fun j _ => ?_)
            rw [hM', Matrix.submatrix_apply, hA'val, if_neg (h i)]
            ring
          show (M'.mulVec v) i ^ 2 = 0
          rw [hzi]
          norm_num
        have hsum0 : ∑ i : ↥I, ((M'.mulVec v) i) ^ 2 = 0 :=
          Finset.sum_eq_zero (fun i _ => hzero i)
        rw [hsum0]
        exact sq_nonneg _
    calc l2norm (M'.mulVec v) = Real.sqrt (∑ i : ↥I, ((M'.mulVec v) i) ^ 2) := rfl
      _ ≤ Real.sqrt ((∑ j : ↥J, A o (j : Fin W) * v j) ^ 2) := Real.sqrt_le_sqrt hLsq
      _ = l2norm (M₁.mulVec v) := by rw [Real.sqrt_sq_eq_abs, hR]
  have hsplit_cmp : ∀ (I J : Finset (Fin W)),
      splitNorm A' I J ≤ splitNorm A ({o} : Finset (Fin W)) J := by
    intro I J
    have h' := opNorm_le_of_norm_le
      (A'.submatrix (fun i : ↥I => (i : Fin W)) (fun j : ↥J => (j : Fin W)))
      (A.submatrix (fun i : ↥({o} : Finset (Fin W)) => (i : Fin W)) (fun j : ↥J => (j : Fin W)))
      (hbdd J) (fun v => hnorm_cmp I J v)
    exact h'
  have hC_nonneg : 0 ≤ (W : ℝ) * (∑ k : Fin W, |A o k|) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun k _ => abs_nonneg _))
  have hsplit_le_C : ∀ (J' : Finset (Fin W)),
      splitNorm A ({o} : Finset (Fin W)) J' ≤ (W : ℝ) * (∑ k : Fin W, |A o k|) := by
    intro J'
    exact opNorm_le_of_bound _ _ hC_nonneg (fun v => hrowbnd J' v)
  have hbdd_ln : ∀ (S : Set (Finset (Fin W))),
      BddAbove {r : ℝ | ∃ I' ∈ outSet W, ∃ J' ∈ S, r = splitNorm A I' J'} := by
    intro S
    refine ⟨(W : ℝ) * (∑ k : Fin W, |A o k|), ?_⟩
    rintro r ⟨I', hI', J', -, rfl⟩
    simp only [outSet, Set.mem_singleton_iff] at hI'
    have hI'' : I' = ({o} : Finset (Fin W)) := hI'.trans hIout
    rw [hI'']
    exact hsplit_le_C J'
  have hLN : ∀ (S : Set (Finset (Fin W))),
      layerNorm A' S (admissibleSets A' b') ≤ layerNorm A S (outSet W) := by
    intro S
    refine Real.sSup_le (fun r hr => ?_) (layerNorm_nonneg A S (outSet W))
    obtain ⟨I, -, J, hJ, he⟩ := hr
    rw [he]
    have h1 : splitNorm A' I J ≤ splitNorm A ({o} : Finset (Fin W)) J := hsplit_cmp I J
    have hmem : splitNorm A ({o} : Finset (Fin W)) J
        ∈ {r : ℝ | ∃ I' ∈ outSet W, ∃ J' ∈ S, r = splitNorm A I' J'} := by
      refine ⟨{o}, ?_, J, hJ, rfl⟩
      simp only [outSet, Set.mem_singleton_iff]
      exact hIout.symm
    have h2 : splitNorm A ({o} : Finset (Fin W)) J ≤ layerNorm A S (outSet W) :=
      le_csSup (hbdd_ln S) hmem
    linarith
  have hsplit : D0 + (L + 1 - D0) = L + 1 := by omega
  have hinner : (L - D0) + 1 = L + 1 - D0 := by omega
  let P : List (Matrix (Fin W) (Fin W) ℝ × (Fin W → ℝ)) :=
    List.ofFn (fun i : Fin D0 => (N.weight i.castSucc, N.bias i.castSucc))
  let tail : List (Matrix (Fin W) (Fin W) ℝ × (Fin W → ℝ)) :=
    List.ofFn (fun i : Fin (L - D0) =>
      (Wt (Fin.cast hsplit (Fin.natAdd D0 (Fin.cast hinner (Fin.succ i)))),
       Bs (Fin.cast hsplit (Fin.natAdd D0 (Fin.cast hinner (Fin.succ i))))))
  let tM : List (Matrix (Fin W) (Fin W) ℝ × (Fin W → ℝ)) := (A', b') :: tail
  have hWt_one : ∀ (ℓ : Fin (L + 1)), D0 < (ℓ : ℕ) → Wt ℓ = 1 := by
    intro ℓ h
    exact (dif_neg (by omega : ¬ ((ℓ : ℕ) < D0))).trans
      (dif_neg (by omega : ¬ ((ℓ : ℕ) = D0)))
  have hofFn_ne_nil : ∀ {β : Type} {k : ℕ}, 0 < k → ∀ (g : Fin k → β), List.ofFn g ≠ [] := by
    intro β k hk g h
    have h1 : (List.ofFn g).length = k := by
      rw [List.ofFn_eq_map, List.length_map, List.length_finRange]
    rw [h] at h1
    simp at h1
    omega
  have hrest_ones : ∀ p ∈ tail, p.1 = 1 := by
    intro p hp
    have hp' : p ∈ List.ofFn (fun i : Fin (L - D0) =>
        (Wt (Fin.cast hsplit (Fin.natAdd D0 (Fin.cast hinner (Fin.succ i)))),
         Bs (Fin.cast hsplit (Fin.natAdd D0 (Fin.cast hinner (Fin.succ i)))))) := hp
    rw [List.ofFn_eq_map] at hp'
    obtain ⟨i, -, hi⟩ := List.mem_map.mp hp'
    rw [← hi]
    show Wt (Fin.cast hsplit (Fin.natAdd D0 (Fin.cast hinner (Fin.succ i)))) = 1
    refine hWt_one _ ?_
    show D0 < D0 + ((i : ℕ) + 1)
    omega
  have htail_ne : tail ≠ [] := hofFn_ne_nil (by omega) _
  have hN : N.layers = P ++ [(A, b)] := by
    have h1 : N.layers =
        (List.ofFn (fun i : Fin D0 => (N.weight i.castSucc, N.bias i.castSucc))).concat
          (N.weight (Fin.last D0), N.bias (Fin.last D0)) :=
      List.ofFn_succ' (fun ℓ : Fin (D0 + 1) => (N.weight ℓ, N.bias ℓ))
    rw [h1, hconcat]
    rfl
  have hofFn_succ0 : ∀ {β : Type} {k : ℕ} (g : Fin (k + 1) → β),
      List.ofFn g = g ⟨0, Nat.succ_pos k⟩ :: List.ofFn (fun i : Fin k => g i.succ) := by
    intro β k g
    have hone : ∀ {γ : Type} (a : γ), List.ofFn (fun _ : Fin 1 => a) = [a] := by
      intro γ a
      have h : List.ofFn (fun _ : Fin 1 => a) = (List.ofFn (fun _ : Fin 0 => a)).concat a :=
        List.ofFn_succ' (fun _ : Fin 1 => a)
      exact h.trans rfl
    have h1 : 1 + k = k + 1 := by omega
    have hA : ∀ (i : Fin 1), g (Fin.cast h1 (Fin.castAdd k i)) = g ⟨0, Nat.succ_pos k⟩ := by
      intro i
      have hfin : Fin.cast h1 (Fin.castAdd k i) = (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) := by
        apply Fin.ext
        show (i : ℕ) = 0
        have hi : (i : ℕ) < 1 := i.isLt
        omega
      exact congrArg g hfin
    have hB : ∀ (j : Fin k), g (Fin.cast h1 (Fin.natAdd 1 j)) = g (Fin.succ j) := by
      intro j
      have hfin : Fin.cast h1 (Fin.natAdd 1 j) = Fin.succ j := by
        apply Fin.ext
        show (1 : ℕ) + (j : ℕ) = (j : ℕ) + 1
        omega
      exact congrArg g hfin
    calc List.ofFn g
        = List.ofFn (fun i : Fin (1 + k) => g (Fin.cast h1 i)) := hofFn_cast h1 g
      _ = List.ofFn (fun i : Fin 1 => g (Fin.cast h1 (Fin.castAdd k i)))
            ++ List.ofFn (fun j : Fin k => g (Fin.cast h1 (Fin.natAdd 1 j))) :=
          hofFn_add 1 k (fun i => g (Fin.cast h1 i))
      _ = [g ⟨0, Nat.succ_pos k⟩] ++ List.ofFn (fun i : Fin k => g i.succ) := by
          rw [hofFn_congr hA, hofFn_congr hB, hone (g ⟨0, Nat.succ_pos k⟩)]
      _ = g ⟨0, Nat.succ_pos k⟩ :: List.ofFn (fun i : Fin k => g i.succ) := rfl
  have hM : (⟨Wt, Bs⟩ : ReLUNet W L).layers = P ++ tM := by
    have hval_lt : ∀ (ℓ : Fin (L + 1)) (h : (ℓ : ℕ) < D0),
        (Wt ℓ, Bs ℓ) = (N.weight ⟨(ℓ : ℕ), Nat.lt_succ_of_lt h⟩,
          N.bias ⟨(ℓ : ℕ), Nat.lt_succ_of_lt h⟩) :=
      fun ℓ h => Prod.ext (dif_pos h) (dif_pos h)
    have hval_eq : ∀ (ℓ : Fin (L + 1)) (h : (ℓ : ℕ) = D0), (Wt ℓ, Bs ℓ) = (A', b') := by
      intro ℓ h
      have h1 : ¬ ((ℓ : ℕ) < D0) := by omega
      exact Prod.ext ((dif_neg h1).trans (dif_pos h)) ((dif_neg h1).trans (dif_pos h))
    let G : Fin ((L - D0) + 1) → (Matrix (Fin W) (Fin W) ℝ × (Fin W → ℝ)) :=
      fun j => (Wt (Fin.cast hsplit (Fin.natAdd D0 (Fin.cast hinner j))),
        Bs (Fin.cast hsplit (Fin.natAdd D0 (Fin.cast hinner j))))
    have hpre : List.ofFn (fun i : Fin D0 =>
        (Wt (Fin.cast hsplit (Fin.castAdd (L + 1 - D0) i)),
         Bs (Fin.cast hsplit (Fin.castAdd (L + 1 - D0) i))))
        = List.ofFn (fun i : Fin D0 => (N.weight i.castSucc, N.bias i.castSucc)) := by
      refine hofFn_congr (fun i => ?_)
      have hlt : ((Fin.cast hsplit (Fin.castAdd (L + 1 - D0) i) : Fin (L + 1)) : ℕ) < D0 := i.isLt
      show (Wt (Fin.cast hsplit (Fin.castAdd (L + 1 - D0) i)),
            Bs (Fin.cast hsplit (Fin.castAdd (L + 1 - D0) i)))
          = (N.weight i.castSucc, N.bias i.castSucc)
      rw [hval_lt _ hlt]
      rfl
    have hsuf : List.ofFn (fun j : Fin (L + 1 - D0) =>
        (Wt (Fin.cast hsplit (Fin.natAdd D0 j)), Bs (Fin.cast hsplit (Fin.natAdd D0 j))))
        = (A', b') :: List.ofFn (fun i : Fin (L - D0) => G i.succ) := by
      have hc : List.ofFn (fun j : Fin (L + 1 - D0) =>
          (Wt (Fin.cast hsplit (Fin.natAdd D0 j)), Bs (Fin.cast hsplit (Fin.natAdd D0 j))))
          = List.ofFn G :=
        hofFn_cast hinner (fun j : Fin (L + 1 - D0) =>
          (Wt (Fin.cast hsplit (Fin.natAdd D0 j)), Bs (Fin.cast hsplit (Fin.natAdd D0 j))))
      rw [hc, hofFn_succ0 G]
      have hhead : G ⟨0, Nat.succ_pos (L - D0)⟩ = (A', b') := by
        show (Wt (Fin.cast hsplit (Fin.natAdd D0 (Fin.cast hinner ⟨0, Nat.succ_pos (L - D0)⟩))),
              Bs (Fin.cast hsplit (Fin.natAdd D0 (Fin.cast hinner ⟨0, Nat.succ_pos (L - D0)⟩))))
          = (A', b')
        exact hval_eq _ rfl
      rw [hhead]
    calc List.ofFn (fun ℓ : Fin (L + 1) => (Wt ℓ, Bs ℓ))
        = List.ofFn (fun i : Fin (D0 + (L + 1 - D0)) =>
            (Wt (Fin.cast hsplit i), Bs (Fin.cast hsplit i))) := hofFn_cast hsplit _
      _ = List.ofFn (fun i : Fin D0 =>
              (Wt (Fin.cast hsplit (Fin.castAdd (L + 1 - D0) i)),
               Bs (Fin.cast hsplit (Fin.castAdd (L + 1 - D0) i))))
            ++ List.ofFn (fun j : Fin (L + 1 - D0) =>
              (Wt (Fin.cast hsplit (Fin.natAdd D0 j)), Bs (Fin.cast hsplit (Fin.natAdd D0 j)))) :=
          hofFn_add D0 (L + 1 - D0) (fun i => (Wt (Fin.cast hsplit i), Bs (Fin.cast hsplit i)))
      _ = List.ofFn (fun i : Fin D0 => (N.weight i.castSucc, N.bias i.castSucc))
            ++ List.ofFn (fun j : Fin (L + 1 - D0) =>
              (Wt (Fin.cast hsplit (Fin.natAdd D0 j)), Bs (Fin.cast hsplit (Fin.natAdd D0 j)))) := by
          rw [hpre]
      _ = List.ofFn (fun i : Fin D0 => (N.weight i.castSucc, N.bias i.castSucc))
            ++ ((A', b') :: List.ofFn (fun i : Fin (L - D0) => G i.succ)) := by
          rw [hsuf]
      _ = P ++ tM := rfl
  have hprefix : ∀ (Q : List (Matrix (Fin W) (Fin W) ℝ × (Fin W → ℝ)))
      (S : Set (Finset (Fin W)))
      (t1 t2 : List (Matrix (Fin W) (Fin W) ℝ × (Fin W → ℝ))), t1 ≠ [] → t2 ≠ [] →
      (∀ S' : Set (Finset (Fin W)), rhoList S' t1 ≤ rhoList S' t2) →
      rhoList S (Q ++ t1) ≤ rhoList S (Q ++ t2) := by
    intro Q
    induction Q with
    | nil =>
      intro S t1 t2 h1 h2 h
      exact h S
    | cons q Q ih =>
      intro S t1 t2 h1 h2 h
      have hne1 : Q ++ t1 ≠ [] := by simp [h1]
      have hne2 : Q ++ t2 ≠ [] := by simp [h2]
      show rhoList S (q :: (Q ++ t1)) ≤ rhoList S (q :: (Q ++ t2))
      rw [rhoList_cons_h S q (Q ++ t1) hne1, rhoList_cons_h S q (Q ++ t2) hne2]
      exact mul_le_mul_of_nonneg_left
        (ih (admissibleSets q.1 q.2) t1 t2 h1 h2 h) (layerNorm_nonneg _ _ _)
  have htail : ∀ (S' : Set (Finset (Fin W))), rhoList S' tM ≤ rhoList S' [(A, b)] := by
    intro S'
    have h2 : rhoList (admissibleSets A' b') tail ≤ 1 := rhoList_all_ones tail hrest_ones _
    show rhoList S' ((A', b') :: tail) ≤ layerNorm A S' (outSet W)
    rw [rhoList_cons_h S' (A', b') tail htail_ne]
    calc layerNorm A' S' (admissibleSets A' b') * rhoList (admissibleSets A' b') tail
        ≤ layerNorm A' S' (admissibleSets A' b') * 1 :=
          mul_le_mul_of_nonneg_left h2 (layerNorm_nonneg _ _ _)
      _ = layerNorm A' S' (admissibleSets A' b') := mul_one _
      _ ≤ layerNorm A S' (outSet W) := hLN S'
  show rhoList ({Finset.univ.filter (fun i : Fin W => (i : ℕ) < d)} : Set (Finset (Fin W)))
      (⟨Wt, Bs⟩ : ReLUNet W L).layers
    ≤ rhoList ({Finset.univ.filter (fun i : Fin W => (i : ℕ) < d)} : Set (Finset (Fin W)))
      N.layers
  rw [hM, hN]
  have hlast : tM ≠ [] := by simp
  exact hprefix P _ tM [(A, b)] hlast (by simp) htail
  /- @proof-region region.target-node.session.cf21ef64502171ae end -/

end Statlib.Imported
end

