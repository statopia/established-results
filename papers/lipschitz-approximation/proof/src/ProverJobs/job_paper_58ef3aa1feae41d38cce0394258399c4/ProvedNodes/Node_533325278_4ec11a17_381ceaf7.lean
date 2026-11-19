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
theorem statopia_math_node_533325278_4ec11a17 : ∀ (d : ℕ),
    dirList (fun _ : Fin d => (0 : ℕ)) = [] ∧
      (∀ (w : Fin d → ℕ) (a : Fin d), (∀ j : Fin d, j < a → w j = 0) →
        dirList (w + (fun j : Fin d => if j = a then 1 else 0)) =
          a :: dirList w) ∧
      (∀ (w : Fin d → ℕ), (∑ j : Fin d, w j) ≠ 0 →
        ∃ a : Fin d, w a ≠ 0 ∧ (∀ j : Fin d, j < a → w j = 0) ∧
          dirList w = a :: dirList (w - (fun j : Fin d => if j = a then 1 else 0))) := by
  /- @proof-region region.target-node.session.a5aab6354718a12f begin -/
  intro d
  have hpair : (List.finRange d).Pairwise (fun a b : Fin d => a ≤ b) := by
    have step : ∀ (L : List (Fin d)) (c : Fin d),
        L.Pairwise (fun x y : Fin d => x ≤ y) → (∀ b ∈ L, b ≤ c) →
        (L.concat c).Pairwise (fun x y : Fin d => x ≤ y) := by
      intro L
      induction L with
      | nil => intro c _ _; simp [List.concat]
      | cons x t ih =>
        intro c hL hmem
        obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hL
        have hx : ∀ b ∈ t.concat c, x ≤ b := by
          intro b hb
          rcases (by simpa [List.concat] using hb : b ∈ t ∨ b = c) with hb | hb
          · exact h1 b hb
          · rw [hb]; exact hmem x (by simp)
        exact List.Pairwise.cons hx (ih c h2 (fun b hb => hmem b (by simp [hb])))
    have key : ∀ (n : ℕ) (f : Fin n → Fin d), (∀ i j : Fin n, i ≤ j → f i ≤ f j) →
        (List.ofFn f).Pairwise (fun x y : Fin d => x ≤ y) := by
      intro n
      induction n with
      | zero => intro f _; exact List.Pairwise.nil
      | succ k ih =>
        intro f hf
        rw [List.ofFn_succ']
        refine step (List.ofFn fun i : Fin k => f i.castSucc) (f (Fin.last k)) ?_ ?_
        · exact ih (fun i : Fin k => f i.castSucc) (fun i j hij => hf i.castSucc j.castSucc hij)
        · intro b hb
          rw [List.ofFn_eq_map, List.mem_map] at hb
          obtain ⟨i, -, hi⟩ := hb
          rw [← hi]
          exact hf i.castSucc (Fin.last k)
            (by show (Fin.castSucc i).val ≤ (Fin.last k).val; exact le_of_lt i.isLt)
    show (List.ofFn (fun i : Fin d => i)).Pairwise (fun a b : Fin d => a ≤ b)
    exact key d (fun i => i) (fun i j hij => hij)
  have hmem : ∀ a : Fin d, a ∈ List.finRange d := by
    intro a
    simpa [List.mem_finRange] using a.isLt
  have hmap_congr : ∀ (l : List (Fin d)) (f g : Fin d → List (Fin d)),
      (∀ j ∈ l, f j = g j) → l.map f = l.map g := by
    intro l
    induction l with
    | nil => intro f g _; rfl
    | cons x t ih =>
      intro f g h
      rw [List.map_cons, List.map_cons, h x (by simp), ih f g (fun j hj => h j (by simp [hj]))]
  have hmain : ∀ (l : List (Fin d)) (a : Fin d) (f g : Fin d → List (Fin d)),
      l.Nodup → l.Pairwise (fun a b : Fin d => a ≤ b) → a ∈ l →
      (∀ j ∈ l, j < a → f j = []) → (∀ j ∈ l, j < a → g j = []) →
      (∀ j ∈ l, j ≠ a → f j = g j) →
      ∃ W : List (Fin d), (l.map f).flatten = f a ++ W ∧ (l.map g).flatten = g a ++ W := by
    intro l
    induction l with
    | nil =>
      intro a f g hnd hs ha hf hg hag
      exact absurd ha (by simp)
    | cons x t ih =>
      intro a f g hnd hs ha hf hg hag
      rw [List.nodup_cons] at hnd
      obtain ⟨hxt, hnd_t⟩ := hnd
      rw [List.pairwise_cons] at hs
      obtain ⟨hsx, hs_t⟩ := hs
      rw [List.map_cons, List.map_cons, List.flatten_cons, List.flatten_cons]
      by_cases hxa : x = a
      · have hat : a ∉ t := by rw [← hxa]; exact hxt
        have ht_eq : t.map f = t.map g :=
          hmap_congr t f g
            (fun j hj => hag j (by simp [hj]) (fun h => hat (h ▸ hj)))
        refine ⟨(t.map f).flatten, ?_, ?_⟩
        · rw [hxa]
        · rw [hxa, ht_eq]
      · have ha_t : a ∈ t := by
          rcases List.mem_cons.mp ha with h | h
          · exact absurd h.symm hxa
          · exact h
        have hx_le : x ≤ a := hsx a ha_t
        have hx_lt : x < a := lt_of_le_of_ne hx_le hxa
        obtain ⟨W, hWf, hWg⟩ := ih a f g hnd_t hs_t ha_t
          (fun j hj hlt => hf j (by simp [hj]) hlt)
          (fun j hj hlt => hg j (by simp [hj]) hlt)
          (fun j hj hne => hag j (by simp [hj]) hne)
        refine ⟨W, ?_, ?_⟩
        · simp [hf x (by simp) hx_lt, hWf]
        · simp [hg x (by simp) hx_lt, hWg]
  refine ⟨?_, ?_, ?_⟩
  · simp [dirList]
  · intro w a hw
    obtain ⟨W, hW1, hW2⟩ := hmain (List.finRange d) a
      (fun k : Fin d => List.replicate (w k + (if k = a then 1 else 0)) k)
      (fun k : Fin d => List.replicate (w k) k) (List.nodup_finRange d) hpair (hmem a)
      (by
        intro j hj hlt
        have h2 : j ≠ a := fun h => absurd (h ▸ hlt) (lt_irrefl a)
        show List.replicate (w j + (if j = a then 1 else 0)) j = []
        rw [hw j hlt, if_neg h2, Nat.add_zero]
        rfl)
      (by
        intro j hj hlt
        show List.replicate (w j) j = []
        rw [hw j hlt]
        rfl)
      (by
        intro j hj hne
        show List.replicate (w j + (if j = a then 1 else 0)) j = List.replicate (w j) j
        rw [if_neg hne, Nat.add_zero])
    have hW1' : dirList (w + (fun j : Fin d => if j = a then 1 else 0))
        = List.replicate (w a + (if a = a then 1 else 0)) a ++ W := hW1
    have hW2' : dirList w = List.replicate (w a) a ++ W := hW2
    calc dirList (w + (fun j : Fin d => if j = a then 1 else 0))
        = List.replicate (w a + (if a = a then 1 else 0)) a ++ W := hW1'
      _ = List.replicate (w a + 1) a ++ W := by rw [if_pos rfl]
      _ = (a :: List.replicate (w a) a) ++ W := by rw [List.replicate_succ]
      _ = a :: (List.replicate (w a) a ++ W) := by rw [List.cons_append]
      _ = a :: dirList w := by rw [hW2']
  · intro w hw
    have hex : ∃ j : Fin d, w j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hw (by simp [h])
    let s : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => w j ≠ 0)
    have hs : s.Nonempty := by
      obtain ⟨j, hj⟩ := hex
      exact ⟨j, by simpa [s] using hj⟩
    let a : Fin d := s.min' hs
    have ha_ne : w a ≠ 0 := by
      have h1 : a ∈ s := s.min'_mem hs
      simpa [s] using h1
    have ha_below : ∀ j : Fin d, j < a → w j = 0 := by
      intro j hj
      by_contra hne
      have h1 : a ≤ j := Finset.min'_le s j (by simpa [s] using hne)
      exact (not_le.mpr hj) h1
    refine ⟨a, ha_ne, ha_below, ?_⟩
    obtain ⟨W, hW1, hW2⟩ := hmain (List.finRange d) a
      (fun k : Fin d => List.replicate (w k) k)
      (fun k : Fin d => List.replicate (w k - (if k = a then 1 else 0)) k)
      (List.nodup_finRange d) hpair (hmem a)
      (by
        intro j hj hlt
        show List.replicate (w j) j = []
        rw [ha_below j hlt]
        rfl)
      (by
        intro j hj hlt
        have h2 : j ≠ a := fun h => absurd (h ▸ hlt) (lt_irrefl a)
        show List.replicate (w j - (if j = a then 1 else 0)) j = []
        rw [ha_below j hlt, if_neg h2]
        rfl)
      (by
        intro j hj hne
        show List.replicate (w j) j = List.replicate (w j - (if j = a then 1 else 0)) j
        rw [if_neg hne, Nat.sub_zero])
    have hW1' : dirList w = List.replicate (w a) a ++ W := hW1
    have hW2' : dirList (w - (fun j : Fin d => if j = a then 1 else 0))
        = List.replicate (w a - (if a = a then 1 else 0)) a ++ W := hW2
    have hwa : w a - (if a = a then 1 else 0) = w a - 1 := by rw [if_pos rfl]
    have hwa1 : w a - 1 + 1 = w a := by
      have h1 : 0 < w a := Nat.pos_of_ne_zero ha_ne
      omega
    calc dirList w = List.replicate (w a) a ++ W := hW1'
      _ = List.replicate (w a - 1 + 1) a ++ W := by rw [hwa1]
      _ = (a :: List.replicate (w a - 1) a) ++ W := by rw [List.replicate_succ]
      _ = a :: (List.replicate (w a - 1) a ++ W) := by rw [List.cons_append]
      _ = a :: dirList (w - (fun j : Fin d => if j = a then 1 else 0)) := by
            rw [hW2', hwa]
  /- @proof-region region.target-node.session.a5aab6354718a12f end -/

end
end Statlib.Imported

