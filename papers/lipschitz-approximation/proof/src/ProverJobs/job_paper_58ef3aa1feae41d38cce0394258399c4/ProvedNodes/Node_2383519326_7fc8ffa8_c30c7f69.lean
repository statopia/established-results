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
theorem statopia_math_node_2383519326_7fc8ffa8 : ∀ (d : ℕ) (hd : 1 ≤ d),
    (∀ (u : Fin d → ℕ) (M : List (Fin d)), M <:+ dirList u →
      ∃ (v : Fin d → ℕ),
        dirList v = M ∧ (∀ (i : Fin d), v i ≤ u i) ∧ M.length = ∑ i : Fin d, v i) ∧
    (∀ (u : Fin d → ℕ), (dirList u).length = ∑ i : Fin d, u i) ∧
    (∀ (ρ σ : Fin d → ℕ),
      (∀ (i j : Fin d), ρ i ≠ 0 → σ j ≠ 0 → i.val ≤ j.val) →
        dirList (ρ + σ) = dirList ρ ++ dirList σ) := by
  /- @proof-region region.target-node.session.bdc0a2543e014de5 begin -/
  intro d hd
  have hsuf : ∀ {α : Type 0} {l₁ l₂ : List α}, (l₁ <:+ l₂) ↔ ∃ P : List α, P ++ l₁ = l₂ := by
    intro α l₁ l₂
    exact Iff.rfl
  have L1 : ∀ (α β γ : Type 0) (l : List α) (g : α → List β) (h : β → γ),
      (l.map (fun a => (g a).map h)).flatten = ((l.map g).flatten).map h := by
    intro α β γ l
    induction l with
    | nil => intro g h; rfl
    | cons a t ih =>
        intro g h
        simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
  have map_rep : ∀ (α β : Type 0) (m : ℕ) (a : α) (f : α → β),
      (List.replicate m a).map f = List.replicate m (f a) := by
    intro α β m
    induction m with
    | zero => intro a f; rfl
    | succ m ih =>
        intro a f
        show f a :: (List.replicate m a).map f = f a :: List.replicate m (f a)
        rw [ih a f]
  have rep_add : ∀ (α : Type 0) (m n : ℕ) (a : α),
      List.replicate (m + n) a = List.replicate m a ++ List.replicate n a := by
    intro α m
    induction m with
    | zero => intro n a; rw [Nat.zero_add]; rfl
    | succ m ih =>
        intro n a
        rw [Nat.succ_add]
        show a :: List.replicate (m + n) a = (a :: List.replicate m a) ++ List.replicate n a
        rw [List.cons_append, ih]
  have fin0_nil : ∀ (l : List (Fin 0)), l = [] := by
    intro l
    cases l with
    | nil => rfl
    | cons a t => exact absurd a.isLt (Nat.not_lt_zero a.val)
  have ofFn_zero : ∀ (α : Type 0) (g : Fin 0 → α), List.ofFn g = [] := by
    intro α g
    rw [List.ofFn_eq_map, fin0_nil (List.finRange 0)]
    simp
  have ofFn_cons : ∀ (α : Type 0) (n : ℕ) (f : Fin (n + 1) → α),
      List.ofFn f = f 0 :: List.ofFn (fun i : Fin n => f i.succ) := by
    intro α n
    induction n with
    | zero =>
        intro f
        rw [List.ofFn_succ', ofFn_zero, ofFn_zero]
        rfl
    | succ n ih =>
        intro f
        rw [List.ofFn_succ' (f := fun i : Fin (n + 1) => f i.succ)]
        rw [List.ofFn_succ']
        rw [ih (fun i : Fin (n + 1) => f i.castSucc)]
        rfl
  have hof : ∀ (m : ℕ), List.ofFn (fun i : Fin m => i) = List.finRange m := by
    intro m
    rw [List.ofFn_eq_map]
    simp
  have L2 : ∀ (n : ℕ) (u : Fin (n + 1) → ℕ),
      dirList u = List.replicate (u 0) 0 ++ (dirList (fun i : Fin n => u i.succ)).map Fin.succ := by
    intro n u
    have hfin : List.finRange (n + 1) = (0 : Fin (n + 1)) :: (List.finRange n).map Fin.succ := by
      rw [show (List.finRange n).map Fin.succ = List.ofFn (fun i : Fin n => Fin.succ i) from by
        rw [List.ofFn_eq_map]]
      rw [← hof (n + 1), ofFn_cons]
    have step : (((List.finRange n).map Fin.succ).map
          (fun k : Fin (n + 1) => List.replicate (u k) k)).flatten
        = (dirList (fun i : Fin n => u i.succ)).map Fin.succ := by
      have hcomp : (fun k : Fin (n + 1) => List.replicate (u k) k) ∘ Fin.succ
          = (fun i : Fin n => List.replicate (u i.succ) (Fin.succ i)) := rfl
      have inner : (fun i : Fin n => List.replicate (u i.succ) (Fin.succ i))
          = (fun i : Fin n => (List.replicate (u i.succ) i).map Fin.succ) := by
        funext i
        exact (map_rep (Fin n) (Fin (n + 1)) (u i.succ) i Fin.succ).symm
      rw [List.map_map, hcomp, inner]
      exact L1 (Fin n) (Fin n) (Fin (n + 1)) (List.finRange n)
        (fun i => List.replicate (u i.succ) i) Fin.succ
    show ((List.finRange (n + 1)).map (fun k => List.replicate (u k) k)).flatten
        = List.replicate (u 0) 0 ++ (dirList (fun i : Fin n => u i.succ)).map Fin.succ
    rw [hfin]
    simp only [List.map_cons, List.flatten_cons, step]
  have hii : ∀ (n : ℕ) (u : Fin n → ℕ), (dirList u).length = ∑ i : Fin n, u i := by
    intro n
    induction n with
    | zero => intro u; simp [dirList]
    | succ n ih =>
        intro u
        rw [L2 n u, List.length_append, List.length_replicate, List.length_map, ih (fun i => u i.succ)]
        rw [Fin.sum_univ_succ]
  have append_nil_eq : ∀ {α : Type 0} (A B : List α), A ++ B = [] → B = [] := by
    intro α A B h
    cases A with
    | nil => simpa using h
    | cons a A' => simp at h
  have suffix_cons : ∀ {α : Type 0} (x : α) (L M : List α),
      M <:+ x :: L → M = x :: L ∨ M <:+ L := by
    intro α x L M h
    obtain ⟨P, hP⟩ := h
    cases P with
    | nil => exact Or.inl (by simpa using hP)
    | cons p P' =>
        refine Or.inr ⟨P', ?_⟩
        injection hP with _ h2
  have L6 : ∀ {α : Type 0} (P A M B : List α), P ++ M = A ++ B →
      (∃ A', A = P ++ A' ∧ M = A' ++ B) ∨ (∃ P', P = A ++ P' ∧ B = P' ++ M) := by
    intro α P A M B h
    revert P h
    induction A with
    | nil =>
        intro P h
        by_cases hP : P = []
        · exact Or.inl ⟨[], by simp [hP], by simpa [hP] using h⟩
        · exact Or.inr ⟨P, by simp, by simpa using h.symm⟩
    | cons a A' ih =>
        intro P h
        cases P with
        | nil =>
            simp only [List.nil_append] at h
            exact Or.inl ⟨a :: A', by simp, h⟩
        | cons p P' =>
            simp only [List.cons_append] at h
            injection h with hpa h2
            rcases ih P' h2 with ⟨A'', hA'', hM⟩ | ⟨P'', hP'', hB⟩
            · exact Or.inl ⟨A'', by rw [hpa, hA'', List.cons_append], hM⟩
            · exact Or.inr ⟨P'', by rw [hpa, hP'', List.cons_append], hB⟩
  have L4 : ∀ {α : Type 0} (k : ℕ) (a : α) (D : List α),
      D <:+ List.replicate k a → ∃ t ≤ k, D = List.replicate t a := by
    intro α k
    induction k with
    | zero =>
        intro a D hD
        obtain ⟨P, hP⟩ := hD
        exact ⟨0, Nat.zero_le 0, append_nil_eq P D (show P ++ D = [] from hP)⟩
    | succ k ih =>
        intro a D hD
        rcases suffix_cons a (List.replicate k a) D hD with hD | hD
        · exact ⟨k + 1, Nat.le_refl _, hD⟩
        · obtain ⟨t, ht, hDt⟩ := ih a D hD
          exact ⟨t, by omega, hDt⟩
  have L3 : ∀ (n : ℕ) (l : List (Fin n)) (M : List (Fin (n + 1))),
      M <:+ l.map Fin.succ →
        ∃ M' : List (Fin n), M = M'.map Fin.succ ∧ M' <:+ l := by
    intro n l
    induction l with
    | nil =>
        intro M hM
        obtain ⟨P, hP⟩ := hM
        exact ⟨[], append_nil_eq P M (show P ++ M = [] from hP), ⟨[], rfl⟩⟩
    | cons a t ih =>
        intro M hM
        have hM' : M <:+ Fin.succ a :: t.map Fin.succ := by
          simpa only [List.map_cons] using hM
        rcases suffix_cons (Fin.succ a) (t.map Fin.succ) M hM' with hD | hD
        · refine ⟨a :: t, ?_, ⟨[], rfl⟩⟩
          rw [hD, List.map_cons]
        · obtain ⟨M', hM1, ⟨Q, hQ⟩⟩ := ih M hD
          refine ⟨M', hM1, ?_⟩
          exact ⟨a :: Q, by rw [List.cons_append, hQ]⟩

  have hi : ∀ (n : ℕ) (u : Fin n → ℕ) (M : List (Fin n)), M <:+ dirList u →
      ∃ (v : Fin n → ℕ),
        dirList v = M ∧ (∀ (i : Fin n), v i ≤ u i) ∧ M.length = ∑ i : Fin n, v i := by
    intro n
    induction n with
    | zero =>
        intro u M hM
        refine ⟨u, ?_, ?_, ?_⟩
        · rw [fin0_nil (dirList u), fin0_nil M]
        · intro i
          exact absurd i.isLt (Nat.not_lt_zero i.val)
        · rw [fin0_nil M]
          simp
    | succ n ih =>
        intro u M hM
        obtain ⟨P, hP⟩ := hM
        rw [L2 n u] at hP
        rcases L6 P (List.replicate (u 0) (0 : Fin (n + 1))) M
            ((dirList (fun i : Fin n => u i.succ)).map Fin.succ) hP with
          ⟨A', hA', hM'⟩ | ⟨P', hP', hB'⟩
        · obtain ⟨t, ht, hA't⟩ := L4 (u 0) (0 : Fin (n + 1)) A' ⟨P, hA'.symm⟩
          let v : Fin (n + 1) → ℕ :=
            Fin.cons (α := fun _ : Fin (n + 1) => ℕ) t (fun i : Fin n => u i.succ)
          have hv0 : v 0 = t :=
            Fin.cons_zero (α := fun _ : Fin (n + 1) => ℕ) t (fun i : Fin n => u i.succ)
          have hvs : (fun i : Fin n => v i.succ) = (fun i : Fin n => u i.succ) := by
            funext i
            exact Fin.cons_succ (α := fun _ : Fin (n + 1) => ℕ) t (fun i : Fin n => u i.succ) i
          have hdir : dirList v = M := by
            rw [L2 n v, hv0, hvs, ← hA't]
            exact hM'.symm
          refine ⟨v, hdir, ?_, ?_⟩
          · intro i
            obtain ⟨k, hk⟩ := i
            cases k with
            | zero => exact ht
            | succ j => exact Nat.le_refl _
          · rw [← hdir]
            exact hii (n + 1) v
        · obtain ⟨M', hM1, hsub⟩ := L3 n (dirList (fun i : Fin n => u i.succ)) M ⟨P', hB'.symm⟩
          obtain ⟨v', hv'1, hv'2, hv'3⟩ := ih (fun i : Fin n => u i.succ) M' hsub
          let v : Fin (n + 1) → ℕ := Fin.cons (α := fun _ : Fin (n + 1) => ℕ) 0 v'
          have hv0 : v 0 = 0 := Fin.cons_zero (α := fun _ : Fin (n + 1) => ℕ) 0 v'
          have hvs : (fun i : Fin n => v i.succ) = v' := by
            funext i
            exact Fin.cons_succ (α := fun _ : Fin (n + 1) => ℕ) 0 v' i
          have hdir : dirList v = M := by
            rw [L2 n v, hv0, hvs, hv'1, hM1]
            simp
          refine ⟨v, hdir, ?_, ?_⟩
          · intro i
            obtain ⟨k, hk⟩ := i
            cases k with
            | zero => exact Nat.zero_le _
            | succ j => exact hv'2 ⟨j, by omega⟩
          · rw [← hdir]
            exact hii (n + 1) v
  have hiii : ∀ (n : ℕ) (ρ σ : Fin n → ℕ),
      (∀ (i j : Fin n), ρ i ≠ 0 → σ j ≠ 0 → i.val ≤ j.val) →
        dirList (ρ + σ) = dirList ρ ++ dirList σ := by
    have flat_nil : ∀ (m : ℕ) (l : List (Fin m)),
        (l.map (fun _ => ([] : List (Fin m)))).flatten = [] := by
      intro m l
      induction l with
      | nil => rfl
      | cons a t ih =>
          rw [List.map_cons, List.flatten_cons, ih]
          rfl
    have hz0 : ∀ (m : ℕ), dirList (fun _ : Fin m => (0 : ℕ)) = [] := by
      intro m
      show ((List.finRange m).map (fun _ => ([] : List (Fin m)))).flatten = []
      exact flat_nil m (List.finRange m)
    have hdir0 : ∀ (w : Fin 0 → ℕ), dirList w = [] := by
      intro w
      show ((List.finRange (0 : ℕ)).map (fun k => List.replicate (w k) k)).flatten = []
      rw [fin0_nil (List.finRange 0)]
      rfl
    intro n
    induction n with
    | zero =>
        intro ρ σ h
        rw [hdir0 (ρ + σ), hdir0 ρ, hdir0 σ]
        rfl
    | succ n ih =>
        intro ρ σ h
        have hz : (ρ + σ) 0 = ρ 0 + σ 0 := rfl
        have heq : (fun i : Fin n => (ρ + σ) i.succ)
            = (fun i : Fin n => ρ i.succ) + (fun i : Fin n => σ i.succ) := by
          funext i
          rfl
        have hside : ∀ (i j : Fin n), ρ i.succ ≠ 0 → σ j.succ ≠ 0 → i.val ≤ j.val := by
          intro i j hi hj
          exact Nat.succ_le_succ_iff.mp (h (Fin.succ i) (Fin.succ j) hi hj)
        rw [L2 n (ρ + σ), L2 n ρ, L2 n σ, hz, heq]
        by_cases hσ : σ 0 = 0
        · rw [ih (fun i => ρ i.succ) (fun i => σ i.succ) hside, List.map_append, rep_add, hσ]
          simp
        · have hρzero : ∀ i : Fin n, ρ i.succ = 0 := by
            intro i
            by_contra hne
            have h0 : (0 : Fin (n + 1)).val = 0 := rfl
            have hv : (Fin.succ i).val = i.val + 1 := rfl
            have hle := h (Fin.succ i) 0 hne hσ
            omega
          have hsum : (fun i : Fin n => ρ i.succ) + (fun i : Fin n => σ i.succ)
              = (fun i : Fin n => σ i.succ) := by
            funext i
            show ρ i.succ + σ i.succ = σ i.succ
            rw [hρzero i, Nat.zero_add]
          have hρfun : (fun i : Fin n => ρ i.succ) = (fun _ => 0) := by
            funext i
            exact hρzero i
          rw [hsum, hρfun, hz0 n]
          simp only [List.map_nil, List.append_nil, List.nil_append]
          rw [← List.append_assoc,
            ← show List.replicate (ρ 0 + σ 0) (0 : Fin (n + 1))
                = List.replicate (ρ 0) (0 : Fin (n + 1)) ++ List.replicate (σ 0) (0 : Fin (n + 1))
                from rep_add (Fin (n + 1)) (ρ 0) (σ 0) 0]
  exact ⟨hi d, hii d, hiii d⟩
  /- @proof-region region.target-node.session.bdc0a2543e014de5 end -/

end
end Statlib.Imported

