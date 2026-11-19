import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_332710723_f828dc28_88a70008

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
theorem statopia_math_node_1693199562_36753cf3 : ∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : Fin d → ℕ)
    (i0 : Fin d) (hi0 : (i0 : ℕ) = 0)
    (Kp : ℕ) (hKp : Kp = levK ℓ i0)
    (blkR : (i : Fin (∏ k : {k : Fin d // k ≠ i0}, levK ℓ k.1)) → Fin 2 → SSNN)
    (blkI : (i : Fin (∏ k : {k : Fin d // k ≠ i0}, levK ℓ k.1)) → Fin Kp → SSNN),
    (let TI := {k : Fin d // k ≠ i0}
     let pre : TI → ℕ :=
       fun k => ∏ k' ∈ (Finset.univ : Finset TI).filter (fun k' => k'.1 < k.1), levK ℓ k'.1
     let dec : (i : ℕ) → (k : TI) → Fin (levK ℓ k.1) :=
       fun i k => ⟨(i / pre k) % levK ℓ k.1,
         Nat.mod_lt _ (by simp only [levK]; exact Nat.two_pow_pos _)⟩
     let Nblk : ℕ := ∏ k : TI, levK ℓ k.1
     let L : List SSNN := (List.finRange Nblk).flatMap (fun i : Fin Nblk =>
       (if h : ¬ ∀ k : TI, (dec (i : ℕ) k : ℕ) < 2 then [blkR i 0, blkR i 1] else [])
         ++ (List.finRange Kp).map (fun b : Fin Kp => blkI i b))
     2 * L.length = 2 * (∏ k : Fin d, levK ℓ k)
       + 4 * ((∏ k : TI, levK ℓ k.1) - (∏ k : TI, min 2 (levK ℓ k.1)))) := by
  /- @proof-region region.target-node.session.217a3c0e3898d07b begin -/
  intro d hd ℓ i0 hi0 Kp hKp blkR blkI
  dsimp only
  let P : ℕ := ∏ k : {k : Fin d // k ≠ i0}, levK ℓ k.1
  let Q : ℕ := ∏ k : {k : Fin d // k ≠ i0}, min 2 (levK ℓ k.1)
  let g : Fin P → List SSNN := fun i =>
    (if h : ¬ ∀ k : {k : Fin d // k ≠ i0},
        (i : ℕ) / (∏ k' ∈ (Finset.univ : Finset {k : Fin d // k ≠ i0}).filter (fun k' => k'.1 < k.1), levK ℓ k'.1)
          % levK ℓ k.1 < 2 then [blkR i 0, blkR i 1] else [])
      ++ (List.finRange Kp).map (fun b : Fin Kp => blkI i b)
  show 2 * ((List.finRange P).flatMap g).length
      = 2 * (∏ k : Fin d, levK ℓ k) + 4 * (P - Q)
  have hsumCons : ∀ {α : Type} (a : α) (t : List α) (f : α → ℕ),
      (List.map f (a :: t)).sum = f a + (List.map f t).sum := fun a t f => rfl
  have hflatCons : ∀ {α : Type} (a : α) (t : List α) (f : α → List SSNN),
      List.flatMap f (a :: t) = f a ++ List.flatMap f t := fun a t f => rfl
  have hflat : ∀ {α : Type} (l : List α) (f : α → List SSNN),
      (l.flatMap f).length = (l.map (fun a => (f a).length)).sum := by
    intro α l f
    induction l with
    | nil => rfl
    | cons a t ih => rw [hflatCons, List.length_append, ih, hsumCons]
  let F : Fin P → ℕ := fun i => (if (∀ k : {k : Fin d // k ≠ i0},
      (i : ℕ) / (∏ k' ∈ (Finset.univ : Finset {k : Fin d // k ≠ i0}).filter (fun k' => k'.1 < k.1), levK ℓ k'.1)
        % levK ℓ k.1 < 2) then 0 else 2) + Kp
  have hlen : ∀ i : Fin P, (g i).length = F i := by
    intro i
    show (g i).length = (if (∀ k : {k : Fin d // k ≠ i0},
        (i : ℕ) / (∏ k' ∈ (Finset.univ : Finset {k : Fin d // k ≠ i0}).filter (fun k' => k'.1 < k.1), levK ℓ k'.1)
          % levK ℓ k.1 < 2) then 0 else 2) + Kp
    have hgi : g i = (if h : ¬ ∀ k : {k : Fin d // k ≠ i0},
        (i : ℕ) / (∏ k' ∈ (Finset.univ : Finset {k : Fin d // k ≠ i0}).filter (fun k' => k'.1 < k.1), levK ℓ k'.1)
          % levK ℓ k.1 < 2 then [blkR i 0, blkR i 1] else [])
        ++ (List.finRange Kp).map (fun b : Fin Kp => blkI i b) := rfl
    rw [hgi, List.length_append, List.length_map, List.length_finRange]
    by_cases h : ∀ k : {k : Fin d // k ≠ i0},
        (i : ℕ) / (∏ k' ∈ (Finset.univ : Finset {k : Fin d // k ≠ i0}).filter (fun k' => k'.1 < k.1), levK ℓ k'.1)
          % levK ℓ k.1 < 2
    · rw [dif_neg (fun hc => hc h), if_pos h]
      first | rfl | simp
    · rw [dif_pos h, if_neg h]
      first | rfl | simp
  have hmapEq : ∀ {α : Type} (l : List α) (f g' : α → ℕ), (∀ a, f a = g' a) →
      List.map f l = List.map g' l := by
    intro α l f g' h
    induction l with
    | nil => rfl
    | cons a t ih =>
      show f a :: List.map f t = g' a :: List.map g' t
      rw [h a, ih]
  have hFmap : (List.map (fun i => (g i).length) (List.finRange P)).sum
      = (List.map F (List.finRange P)).sum := by
    rw [hmapEq (List.finRange P) (fun i => (g i).length) F (fun i => hlen i)]
  have hofFn : ∀ {n : ℕ} (F' : Fin n → ℕ), (List.map F' (List.finRange n)).sum = ∑ i, F' i := by
    intro n F'
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  have hFsum : (∑ i : Fin P, F i)
      = 2 * (Finset.univ.filter (fun i : Fin P => ¬ (∀ k : {k : Fin d // k ≠ i0},
          (i : ℕ) / (∏ k' ∈ (Finset.univ : Finset {k : Fin d // k ≠ i0}).filter (fun k' => k'.1 < k.1), levK ℓ k'.1)
            % levK ℓ k.1 < 2))).card + Kp * P := by
    show (∑ i : Fin P, ((if (∀ k : {k : Fin d // k ≠ i0},
        (i : ℕ) / (∏ k' ∈ (Finset.univ : Finset {k : Fin d // k ≠ i0}).filter (fun k' => k'.1 < k.1), levK ℓ k'.1)
          % levK ℓ k.1 < 2) then 0 else 2) + Kp))
      = 2 * (Finset.univ.filter (fun i : Fin P => ¬ (∀ k : {k : Fin d // k ≠ i0},
          (i : ℕ) / (∏ k' ∈ (Finset.univ : Finset {k : Fin d // k ≠ i0}).filter (fun k' => k'.1 < k.1), levK ℓ k'.1)
            % levK ℓ k.1 < 2))).card + Kp * P
    rw [Finset.sum_add_distrib]
    have hstep : (∑ i : Fin P, (if (∀ k : {k : Fin d // k ≠ i0},
        (i : ℕ) / (∏ k' ∈ (Finset.univ : Finset {k : Fin d // k ≠ i0}).filter (fun k' => k'.1 < k.1), levK ℓ k'.1)
          % levK ℓ k.1 < 2) then 0 else 2))
        = ∑ i : Fin P, (if ¬ (∀ k : {k : Fin d // k ≠ i0},
        (i : ℕ) / (∏ k' ∈ (Finset.univ : Finset {k : Fin d // k ≠ i0}).filter (fun k' => k'.1 < k.1), levK ℓ k'.1)
          % levK ℓ k.1 < 2) then 2 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : ∀ k : {k : Fin d // k ≠ i0},
          (i : ℕ) / (∏ k' ∈ (Finset.univ : Finset {k : Fin d // k ≠ i0}).filter (fun k' => k'.1 < k.1), levK ℓ k'.1)
            % levK ℓ k.1 < 2
      · rw [if_pos h, if_neg (fun hc => hc h)]
      · rw [if_neg h, if_pos h]
    have hIsum : (∑ i : Fin P, (if (∀ k : {k : Fin d // k ≠ i0},
        (i : ℕ) / (∏ k' ∈ (Finset.univ : Finset {k : Fin d // k ≠ i0}).filter (fun k' => k'.1 < k.1), levK ℓ k'.1)
          % levK ℓ k.1 < 2) then 0 else 2))
        = 2 * (Finset.univ.filter (fun i : Fin P => ¬ (∀ k : {k : Fin d // k ≠ i0},
          (i : ℕ) / (∏ k' ∈ (Finset.univ : Finset {k : Fin d // k ≠ i0}).filter (fun k' => k'.1 < k.1), levK ℓ k'.1)
            % levK ℓ k.1 < 2))).card := by
      rw [hstep, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      exact Nat.mul_comm _ 2
    have hKsum : (∑ i : Fin P, Kp) = Kp * P := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_univ, Fintype.card_fin,
        Nat.mul_comm P Kp]
    rw [hIsum, hKsum]
  have hgood : (Finset.univ.filter (fun i : Fin P => ∀ k : {k : Fin d // k ≠ i0},
      (i : ℕ) / (∏ k' ∈ (Finset.univ : Finset {k : Fin d // k ≠ i0}).filter (fun k' => k'.1 < k.1), levK ℓ k'.1)
        % levK ℓ k.1 < 2)).card = Q :=
    statopia_math_node_332710723_f828dc28 d hd ℓ i0 hi0
  have hcard : (Finset.univ.filter (fun i : Fin P => ¬ (∀ k : {k : Fin d // k ≠ i0},
      (i : ℕ) / (∏ k' ∈ (Finset.univ : Finset {k : Fin d // k ≠ i0}).filter (fun k' => k'.1 < k.1), levK ℓ k'.1)
        % levK ℓ k.1 < 2))).card = P - Q := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin P)))
      (p := fun i : Fin P => ∀ k : {k : Fin d // k ≠ i0},
        (i : ℕ) / (∏ k' ∈ (Finset.univ : Finset {k : Fin d // k ≠ i0}).filter (fun k' => k'.1 < k.1), levK ℓ k'.1)
          % levK ℓ k.1 < 2)
    have hP : (Finset.univ : Finset (Fin P)).card = P := by
      rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hPQ : (∏ k : Fin d, levK ℓ k) = levK ℓ i0 * P := by
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin d)) (fun k => levK ℓ k) (Finset.mem_univ i0)]
    have hmem : ∀ x : Fin d, x ∈ (Finset.univ : Finset (Fin d)).erase i0 ↔ x ≠ i0 := by
      intro x
      rw [Finset.mem_erase]
      simp
    rw [Finset.prod_subtype (s := (Finset.univ : Finset (Fin d)).erase i0) hmem]
  have hL : ((List.finRange P).flatMap g).length = 2 * (P - Q) + Kp * P := by
    rw [hflat, hFmap, hofFn, hFsum, hcard]
  rw [hL, hKp, ← hPQ]
  omega
  /- @proof-region region.target-node.session.217a3c0e3898d07b end -/

end
end Statlib.Imported

