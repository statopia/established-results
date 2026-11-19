import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3768407780_8c0af945_79df2614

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
theorem statopia_math_node_3319254273_82b2305c : ∀ (d J : ℕ) (hd : 1 ≤ d) (hJ : 1 ≤ J)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (hx : x ∈ LNN.cube d),
    interp0 d (2 ^ J) f x =
      interp0 d 1 f x +
        ∑ j ∈ Finset.range J,
          ∑ A ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun A => A ≠ ∅),
            ∑ lev : ((k : A) → Fin (j + 1)),
              if (∃ k : A, ((lev k : Fin (j + 1)) : ℕ) = j) then
                ULambda d A
                  (fun k => if h : k ∈ A then ((lev ⟨k, h⟩ : Fin (j + 1)) : ℕ) else 0) f x
              else 0 := by
  /- @proof-region region.target-node.session.1ab0df2c4c5a03c0 begin -/
  intro d J hd hJ f x hx
  haveI hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let A : Fin d → ℕ → ((Fin d → ℝ) → ℝ) →+ ((Fin d → ℝ) → ℝ) := fun k n =>
    { toFun := fun h y =>
        ∑ τ : Fin ((2 : ℕ) ^ n + 1),
          h (Function.update y k ((τ : ℝ) / (((2 : ℕ) ^ n : ℕ) : ℝ))) *
            max (1 - |(((2 : ℕ) ^ n : ℕ) : ℝ) * y k - (τ : ℝ)|) 0
      map_zero' := by
        funext y
        simp
      map_add' := by
        intro h₁ h₂
        funext y
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib] }
  let Op : Fin d → Option (Fin J) → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ) := fun k o h =>
    o.elim ((A k 0) h) (fun v => (A k (v.val + 1)) h - (A k v.val) h)
  let Fold : (Fin d → Option (Fin J)) → ((Fin d → ℝ) → ℝ) := fun c =>
    (List.finRange d).foldl (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) => Op k (c k) h) f
  let FoldS : (j : ℕ) → (Fin d → Option (Fin (j + 1))) → ((Fin d → ℝ) → ℝ) := fun j s =>
    (List.finRange d).foldl
      (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) (y : Fin d → ℝ) =>
        match s k with
        | none =>
          ∑ τ : Fin ((2 : ℕ) ^ 0 + 1),
            h (Function.update y k ((τ : ℝ) / ((2 : ℝ) ^ 0))) *
              max (1 - |((2 : ℝ) ^ 0) * y k - (τ : ℝ)|) 0
        | some v =>
          (∑ τ : Fin ((2 : ℕ) ^ (v.val + 1) + 1),
              h (Function.update y k ((τ : ℝ) / ((2 : ℝ) ^ (v.val + 1)))) *
                max (1 - |((2 : ℝ) ^ (v.val + 1)) * y k - (τ : ℝ)|) 0) -
            (∑ τ : Fin ((2 : ℕ) ^ v.val + 1),
              h (Function.update y k ((τ : ℝ) / ((2 : ℝ) ^ v.val))) *
                max (1 - |((2 : ℝ) ^ v.val) * y k - (τ : ℝ)|) 0))
      f
  have foldl_congr : ∀ (l : List (Fin d))
      (u v : ((Fin d → ℝ) → ℝ) → Fin d → ((Fin d → ℝ) → ℝ)),
      (∀ (h : (Fin d → ℝ) → ℝ) (k : Fin d), u h k = v h k) →
      ∀ a : (Fin d → ℝ) → ℝ, l.foldl u a = l.foldl v a := by
    intro l
    induction l with
    | nil => intro u v huv a; rfl
    | cons k l ih =>
      intro u v huv a
      simp only [List.foldl_cons]
      rw [huv a k]
      exact ih u v huv (v a k)
  have hcast : ∀ n : ℕ, ((2 : ℕ) ^ n : ℝ) = (2 : ℝ) ^ n := fun n => by simp
  let Ao : Fin d → Option (Fin J) → ((Fin d → ℝ) → ℝ) →+ ((Fin d → ℝ) → ℝ) := fun k o =>
    o.elim (A k 0) (fun v => A k (v.val + 1) - A k v.val)
  have hAoOp : ∀ (k : Fin d) (o : Option (Fin J)) (h : (Fin d → ℝ) → ℝ), Ao k o h = Op k o h := by
    intro k o h
    cases o with
    | none => rfl
    | some v => rfl
  have hdep : interp0 d (2 ^ J) f x =
      (List.finRange d).foldl
        (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) (y : Fin d → ℝ) =>
          ∑ τ : Fin ((2 : ℕ) ^ J + 1),
            h (Function.update y k ((τ : ℝ) / (((2 : ℕ) ^ J : ℕ) : ℝ))) *
              max (1 - |(((2 : ℕ) ^ J : ℕ) : ℝ) * y k - (τ : ℝ)|) 0) f x :=
    statopia_math_node_3768407780_8c0af945 d ((2 : ℕ) ^ J) hd
      (by
        have h : (0 : ℕ) < 2 ^ J := by positivity
        omega)
      f x hx
  have hL : interp0 d (2 ^ J) f x =
      (List.finRange d).foldl (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) => A k J h) f x := by
    rw [hdep]
    exact congrFun (foldl_congr (List.finRange d) _ _ (fun h k => rfl) f) x
  have hdep1 : interp0 d 1 f x =
      (List.finRange d).foldl
        (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) (y : Fin d → ℝ) =>
          ∑ τ : Fin (1 + 1),
            h (Function.update y k ((τ : ℝ) / ((1 : ℕ) : ℝ))) *
              max (1 - |((1 : ℕ) : ℝ) * y k - (τ : ℝ)|) 0) f x :=
    statopia_math_node_3768407780_8c0af945 d 1 hd (le_refl 1) f x hx
  have hbaseF : Fold (fun _ => none) =
      (List.finRange d).foldl
        (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) (y : Fin d → ℝ) =>
          ∑ τ : Fin (1 + 1),
            h (Function.update y k ((τ : ℝ) / ((1 : ℕ) : ℝ))) *
              max (1 - |((1 : ℕ) : ℝ) * y k - (τ : ℝ)|) 0) f := by
    show (List.finRange d).foldl (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) => A k 0 h) f =
      (List.finRange d).foldl
        (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) (y : Fin d → ℝ) =>
          ∑ τ : Fin (1 + 1),
            h (Function.update y k ((τ : ℝ) / ((1 : ℕ) : ℝ))) *
              max (1 - |((1 : ℕ) : ℝ) * y k - (τ : ℝ)|) 0) f
    exact foldl_congr (List.finRange d) _ _ (fun h k => rfl) f
  have hbase1 : interp0 d 1 f x = Fold (fun _ => none) x :=
    hdep1.trans (congrFun hbaseF x).symm
  have tel : ∀ (n : ℕ) (B : ℕ → ((Fin d → ℝ) → ℝ) →+ ((Fin d → ℝ) → ℝ)),
      ∑ v : Fin n, (B (v.val + 1) - B v.val) = B n - B 0 := by
    intro n
    induction n with
    | zero => intro B; simp
    | succ n ih =>
      intro B
      have expand : (∑ v : Fin (n + 1), (B (↑v + 1) - B ↑v)) =
          (B (0 + 1) - B 0) + ∑ i : Fin n, (B (↑i + 1 + 1) - B (↑i + 1)) := by
        rw [Fin.sum_univ_succ]
        rfl
      rw [expand, ih (fun m => B (m + 1))]
      abel
  have hsum : ∀ k : Fin d,
      (∑ i : Option (Fin J), Ao k i) = A k 0 + ∑ v : Fin J, (A k (v.val + 1) - A k v.val) := by
    intro k
    have h : (Finset.univ : Finset (Option (Fin J))) = insert none (Finset.univ.image some) := by
      ext o
      cases o with
      | none => simp
      | some a => simp
    rw [h, Finset.sum_insert (by simp),
      Finset.sum_image (fun x _ y _ hxy => Option.some.inj hxy)]
    simp [Ao]
  have hA : ∀ k : Fin d, A k J = ∑ i : Option (Fin J), Ao k i := by
    intro k
    rw [hsum k]
    rw [show (∑ v : Fin J, (A k (v.val + 1) - A k v.val)) = A k J - A k 0 from tel J (fun m => A k m)]
    abel
  have foldl_map' : ∀ (α β : Type) (l : List α) (f : α → β)
      (u : ((Fin d → ℝ) → ℝ) → β → ((Fin d → ℝ) → ℝ)) (a : (Fin d → ℝ) → ℝ),
      (l.map f).foldl u a = l.foldl (fun (h : (Fin d → ℝ) → ℝ) (k : α) => u h (f k)) a := by
    intro α β l
    induction l with
    | nil => intro f u a; rfl
    | cons k l ih =>
      intro f u a
      simp only [List.map_cons, List.foldl_cons]
      exact ih f u (u a (f k))
  have foldl_sum' : ∀ (α : Type) (l : List α) (C : α → ((Fin d → ℝ) → ℝ) →+ ((Fin d → ℝ) → ℝ))
      (φ : Option (Fin J) → ((Fin d → ℝ) → ℝ)),
      l.foldl (fun (h : (Fin d → ℝ) → ℝ) (k : α) => C k h) (∑ i, φ i)
      = ∑ i, l.foldl (fun (h : (Fin d → ℝ) → ℝ) (k : α) => C k h) (φ i) := by
    intro α l
    induction l with
    | nil => intro C φ; rfl
    | cons k l ih =>
      intro C φ
      simp only [List.foldl_cons]
      rw [map_sum]
      exact ih C (fun i => C k (φ i))
  have foldl_congrG : ∀ (α : Type) (l : List α)
      (u v : ((Fin d → ℝ) → ℝ) → α → ((Fin d → ℝ) → ℝ)),
      (∀ (h : (Fin d → ℝ) → ℝ) (k : α), u h k = v h k) →
      ∀ a : (Fin d → ℝ) → ℝ, l.foldl u a = l.foldl v a := by
    intro α l
    induction l with
    | nil => intro u v huv a; rfl
    | cons k l ih =>
      intro u v huv a
      simp only [List.foldl_cons]
      rw [huv a k]
      exact ih u v huv (v a k)
  have hz : ∀ n : ℕ, ((0 : Fin (n + 1)) : ℕ) = 0 := fun n => by simp
  let mkTup : (n : ℕ) → ((Fin n → Option (Fin J)) × Option (Fin J)) → (Fin (n + 1) → Option (Fin J)) :=
    fun n p k => if h : k.val = 0 then p.2 else p.1 ⟨k.val - 1, by omega⟩
  have mkTup_zero : ∀ (n : ℕ) (p : (Fin n → Option (Fin J)) × Option (Fin J)), mkTup n p 0 = p.2 := by
    intro n p
    simp only [mkTup]
    rw [dif_pos (hz n)]
  have mkTup_succ : ∀ (n : ℕ) (p : (Fin n → Option (Fin J)) × Option (Fin J)) (i : Fin n),
      mkTup n p i.succ = p.1 i := by
    intro n p i
    have hval : ((i.succ : Fin (n + 1)) : ℕ) = (i : ℕ) + 1 := rfl
    have hne : ((i.succ : Fin (n + 1)) : ℕ) ≠ 0 := by omega
    simp only [mkTup]
    rw [dif_neg hne]
    exact congrArg p.1 (Fin.ext rfl)
  have mkTup_inj : ∀ (n : ℕ) (p p' : (Fin n → Option (Fin J)) × Option (Fin J)),
      mkTup n p = mkTup n p' → p = p' := by
    intro n p p' h
    have h1 : p.1 = p'.1 := funext (fun i => by
      rw [← mkTup_succ n p i, ← mkTup_succ n p' i, h])
    have h2 : p.2 = p'.2 := by
      rw [← mkTup_zero n p, ← mkTup_zero n p', h]
    exact Prod.ext h1 h2
  have mkTup_eta : ∀ (n : ℕ) (c : Fin (n + 1) → Option (Fin J)),
      mkTup n ((fun (i : Fin n) => c i.succ), c 0) = c := by
    intro n c
    funext k
    obtain ⟨m, hm⟩ := k
    cases m with
    | zero =>
      simp only [mkTup]
      rw [dif_pos trivial]
      exact congrArg c (Fin.ext (hz n))
    | succ j =>
      have hne : ((⟨j + 1, hm⟩ : Fin (n + 1)) : ℕ) ≠ 0 := by
        show j + 1 ≠ 0
        omega
      simp only [mkTup]
      rw [dif_neg hne]
      exact congrArg c (Fin.ext rfl)
  have reindex : ∀ (n : ℕ) (G : (Fin (n + 1) → Option (Fin J)) → ((Fin d → ℝ) → ℝ)),
      ∑ c : (Fin (n + 1) → Option (Fin J)), G c
      = ∑ p : ((Fin n → Option (Fin J)) × Option (Fin J)), G (mkTup n p) := by
    intro n G
    have hset : (Finset.univ : Finset (Fin (n + 1) → Option (Fin J)))
        = (Finset.univ : Finset ((Fin n → Option (Fin J)) × Option (Fin J))).image (mkTup n) := by
      ext c
      constructor
      · intro _
        exact Finset.mem_image.mpr
          ⟨((fun (i : Fin n) => c i.succ), c 0), Finset.mem_univ _, mkTup_eta n c⟩
      · intro _
        exact Finset.mem_univ c
    rw [hset, Finset.sum_image]
    intro x _ y _ hxy
    exact mkTup_inj n x y hxy
  have hfin : ∀ n : ℕ, List.finRange (n + 1) = 0 :: (List.finRange n).map Fin.succ :=
    fun n => List.finRange_succ
  have hsumapply : ∀ (ψ : Option (Fin J) → ((Fin d → ℝ) → ℝ) →+ ((Fin d → ℝ) → ℝ))
      (w : (Fin d → ℝ) → ℝ),
      (∑ i : Option (Fin J), ψ i) w = ∑ i : Option (Fin J), ψ i w := fun ψ w => by simp
  have EXP : ∀ (n : ℕ) (B : Fin n → Option (Fin J) → ((Fin d → ℝ) → ℝ) →+ ((Fin d → ℝ) → ℝ))
      (g : (Fin d → ℝ) → ℝ),
      (List.finRange n).foldl (fun (h : (Fin d → ℝ) → ℝ) (k : Fin n) => (∑ i : Option (Fin J), B k i) h) g
      = ∑ c : (Fin n → Option (Fin J)),
          (List.finRange n).foldl (fun (h : (Fin d → ℝ) → ℝ) (k : Fin n) => B k (c k) h) g := by
    intro n
    induction n with
    | zero =>
      intro B g
      have h0 : (List.finRange 0) = ([] : List (Fin 0)) := by decide
      have hone : (∑ c : (Fin 0 → Option (Fin J)), g) = g := by
        have huniq : ∀ c : (Fin 0 → Option (Fin J)), c = (fun _ => none) :=
          fun c => funext (fun i => i.elim0)
        have hset : (Finset.univ : Finset (Fin 0 → Option (Fin J))) = insert (fun _ => none) ∅ := by
          ext c
          constructor
          · intro _
            exact Finset.mem_insert.mpr (Or.inl (huniq c))
          · intro _
            exact Finset.mem_univ c
        rw [hset, Finset.sum_insert (by simp)]
        simp
      simp only [h0, List.foldl_nil]
      exact hone.symm
    | succ n ih =>
      intro B g
      have stepR : ∀ p : ((Fin n → Option (Fin J)) × Option (Fin J)),
          (List.finRange (n + 1)).foldl (fun (h : (Fin d → ℝ) → ℝ) (k : Fin (n + 1)) => B k (mkTup n p k) h) g
          = (List.finRange n).foldl (fun (h : (Fin d → ℝ) → ℝ) (k : Fin n) => B (Fin.succ k) (p.1 k) h) ((B 0 p.2) g) := by
        intro p
        rw [hfin n, List.foldl_cons, foldl_map']
        rw [mkTup_zero]
        exact foldl_congrG (Fin n) (List.finRange n) _ _ (fun h k => by rw [mkTup_succ]) (B 0 p.2 g)
      calc (List.finRange (n + 1)).foldl
              (fun (h : (Fin d → ℝ) → ℝ) (k : Fin (n + 1)) => (∑ i : Option (Fin J), B k i) h) g
          = (List.finRange n).foldl
              (fun (h : (Fin d → ℝ) → ℝ) (k : Fin n) => (∑ i : Option (Fin J), B (Fin.succ k) i) h)
              ((∑ i : Option (Fin J), B 0 i) g) := by
            rw [hfin n, List.foldl_cons, foldl_map']
        _ = ∑ c : (Fin n → Option (Fin J)),
              (List.finRange n).foldl (fun (h : (Fin d → ℝ) → ℝ) (k : Fin n) => B (Fin.succ k) (c k) h)
                ((∑ i : Option (Fin J), B 0 i) g) :=
            ih (fun (k : Fin n) (i : Option (Fin J)) => B (Fin.succ k) i) ((∑ i : Option (Fin J), B 0 i) g)
        _ = ∑ c : (Fin n → Option (Fin J)), ∑ i : Option (Fin J),
              (List.finRange n).foldl (fun (h : (Fin d → ℝ) → ℝ) (k : Fin n) => B (Fin.succ k) (c k) h)
                ((B 0 i) g) := by
            apply Finset.sum_congr rfl
            intro c _
            rw [hsumapply]
            exact foldl_sum' (Fin n) (List.finRange n) (fun k => B (Fin.succ k) (c k)) (fun i => (B 0 i) g)
        _ = ∑ p : ((Fin n → Option (Fin J)) × Option (Fin J)),
              (List.finRange n).foldl (fun (h : (Fin d → ℝ) → ℝ) (k : Fin n) => B (Fin.succ k) (p.1 k) h)
                ((B 0 p.2) g) := by
            rw [← Fintype.sum_prod_type (fun p : ((Fin n → Option (Fin J)) × Option (Fin J)) =>
              (List.finRange n).foldl (fun (h : (Fin d → ℝ) → ℝ) (k : Fin n) => B (Fin.succ k) (p.1 k) h)
                ((B 0 p.2) g))]
        _ = ∑ c' : (Fin (n + 1) → Option (Fin J)),
              (List.finRange (n + 1)).foldl (fun (h : (Fin d → ℝ) → ℝ) (k : Fin (n + 1)) => B k (c' k) h) g := by
            rw [reindex n (fun c' => (List.finRange (n + 1)).foldl
              (fun (h : (Fin d → ℝ) → ℝ) (k : Fin (n + 1)) => B k (c' k) h) g)]
            apply Finset.sum_congr rfl
            intro p _
            exact (stepR p).symm
  let lvl : Option (Fin J) → ℕ := fun o => o.elim 0 (fun v => v.val + 1)
  let mxset : (Fin d → Option (Fin J)) → Finset ℕ := fun c => Finset.univ.image (fun k => lvl (c k))
  have mxne : ∀ c : (Fin d → Option (Fin J)), (Finset.univ.image (fun k => lvl (c k))).Nonempty := by
    intro c
    exact ⟨lvl (c ⟨0, by omega⟩),
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  let mxc : (Fin d → Option (Fin J)) → ℕ := fun c => (mxset c).max' (mxne c)
  have lvl_bound : ∀ o : Option (Fin J), lvl o ≤ J := by
    intro o
    cases o with
    | none => exact Nat.zero_le J
    | some v => show v.val + 1 ≤ J; omega
  have mxc_ge : ∀ (c : Fin d → Option (Fin J)) (k : Fin d), lvl (c k) ≤ mxc c := by
    intro c k
    exact Finset.le_max' (mxset c) (lvl (c k))
      (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have mxc_attained : ∀ (c : Fin d → Option (Fin J)), ∃ k : Fin d, lvl (c k) = mxc c := by
    intro c
    have h : mxc c ∈ Finset.univ.image (fun k => lvl (c k)) :=
      Finset.max'_mem (mxset c) (mxne c)
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp h
    exact ⟨y, hy⟩
  have mxc_le : ∀ (c : Fin d → Option (Fin J)) (t : ℕ), (∀ k, lvl (c k) ≤ t) → mxc c ≤ t := by
    intro c t ht
    refine Finset.max'_le (mxset c) (mxne c) t (fun y hy => ?_)
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hy
    rw [← hk]
    exact ht k
  have mxc_bound : ∀ c : Fin d → Option (Fin J), mxc c ≤ J := fun c => mxc_le c J (fun k => lvl_bound (c k))
  have mxc_none : mxc (fun _ => none) = 0 := by
    refine le_antisymm (mxc_le _ 0 (fun k => ?_)) (Nat.zero_le _)
    exact Nat.zero_le 0
  have mxc_pos : ∀ (c : Fin d → Option (Fin J)), c ≠ (fun _ => none) → 1 ≤ mxc c := by
    intro c hc
    obtain ⟨k, hk⟩ : ∃ k : Fin d, c k ≠ none := by
      by_contra h
      simp only [ne_eq, not_exists, not_not] at h
      exact hc (funext h)
    have h3 := mxc_ge c k
    cases hck : c k with
    | none => exact absurd hck hk
    | some v =>
      have h4 : lvl (c k) = (v : ℕ) + 1 := by
        rw [hck]
        rfl
      rw [h4] at h3
      omega
  have hL2 : interp0 d (2 ^ J) f x = ∑ c : (Fin d → Option (Fin J)), Fold c x := by
    have hstepA : (List.finRange d).foldl (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) => A k J h) f
        = (List.finRange d).foldl
            (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) => (∑ i : Option (Fin J), Ao k i) h) f :=
      foldl_congr (List.finRange d) _ _ (fun h k => by rw [hA k]) f
    have hfoldAo : ∀ c : (Fin d → Option (Fin J)),
        (List.finRange d).foldl (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) => Ao k (c k) h) f = Fold c :=
      fun c => foldl_congr (List.finRange d) _ _ (fun h k => hAoOp k (c k) h) f
    have hsum_pi : ∀ (ψ : (Fin d → Option (Fin J)) → ((Fin d → ℝ) → ℝ)) (y : Fin d → ℝ),
        (∑ c, ψ c) y = ∑ c, ψ c y := fun ψ y => by simp
    rw [hL, hstepA, EXP d (fun k i => Ao k i) f, hsum_pi]
    exact Finset.sum_congr rfl (fun c _ => congrFun (hfoldAo c) x)
  have neEmpty : ∀ {α : Type} (s : Finset α), s ≠ ∅ → ∃ x, x ∈ s := by
    intro α s h
    exact Finset.nonempty_iff_ne_empty.mpr h
  have hnone_eq : (∑ c : (Fin d → Option (Fin J)), (if c = (fun _ => none) then Fold c x else 0))
      = Fold (fun _ => none) x := by
    rw [← Finset.sum_filter]
    have hset : (Finset.univ : Finset (Fin d → Option (Fin J))).filter (fun c => c = (fun _ => none))
        = insert (fun _ => none) ∅ := by
      ext c
      constructor
      · intro hc
        obtain ⟨-, hce⟩ := Finset.mem_filter.mp hc
        exact Finset.mem_insert.mpr (Or.inl hce)
      · intro hc
        rcases Finset.mem_insert.mp hc with hce | hc'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, hce⟩
        · exact absurd hc' (by simp)
    rw [hset, Finset.sum_insert (by simp)]
    simp
  have hmain : (∑ c : (Fin d → Option (Fin J)), (if c ≠ (fun _ => none) then Fold c x else 0))
      = ∑ j ∈ Finset.range J,
          ∑ c ∈ (Finset.univ : Finset (Fin d → Option (Fin J))).filter (fun c => mxc c = j + 1),
            Fold c x := by
    have hpt : ∀ c : (Fin d → Option (Fin J)),
        (if c ≠ (fun _ => none) then Fold c x else 0)
        = ∑ j ∈ Finset.range J, (if mxc c = j + 1 then Fold c x else 0) := by
      intro c
      by_cases hc : c = (fun _ => none)
      · rw [hc, if_neg (by simp), mxc_none]
        have hz : (∑ j ∈ Finset.range J,
            (if (0 : ℕ) = j + 1 then Fold (fun _ => none) x else 0))
            = ∑ j ∈ Finset.range J, (0 : ℝ) :=
          Finset.sum_congr rfl (fun j hj => by rw [if_neg (by omega)])
        rw [hz]
        simp
      · rw [if_pos hc]
        have h1 : 1 ≤ mxc c := mxc_pos c hc
        have h2 : mxc c ≤ J := mxc_bound c
        have hpj : ∀ j ∈ Finset.range J,
            (if mxc c = j + 1 then Fold c x else 0) = (if j = mxc c - 1 then Fold c x else 0) := by
          intro j hj
          rw [Finset.mem_range] at hj
          by_cases h : mxc c = j + 1
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]
        rw [Finset.sum_congr rfl hpj, ← Finset.sum_filter]
        have hset : (Finset.range J).filter (fun j => j = mxc c - 1) = insert (mxc c - 1) ∅ := by
          ext j
          constructor
          · intro hj
            obtain ⟨-, hje⟩ := Finset.mem_filter.mp hj
            rw [hje]
            exact Finset.mem_insert.mpr (Or.inl rfl)
          · intro hj
            rcases Finset.mem_insert.mp hj with hje | hje
            · have h3 : mxc c - 1 < J :=
                Nat.lt_of_lt_of_le (Nat.sub_lt h1 (by decide)) h2
              exact Finset.mem_filter.mpr
                ⟨by rw [hje]; exact Finset.mem_range.mpr h3, hje⟩
            · exact absurd hje (by simp)
        rw [hset, Finset.sum_insert (by simp)]
        simp
    calc (∑ c : (Fin d → Option (Fin J)), (if c ≠ (fun _ => none) then Fold c x else 0))
        = ∑ c : (Fin d → Option (Fin J)),
            ∑ j ∈ Finset.range J, (if mxc c = j + 1 then Fold c x else 0) :=
          Finset.sum_congr rfl (fun c _ => hpt c)
      _ = ∑ j ∈ Finset.range J,
            ∑ c : (Fin d → Option (Fin J)), (if mxc c = j + 1 then Fold c x else 0) :=
          Finset.sum_comm
      _ = ∑ j ∈ Finset.range J,
            ∑ c ∈ (Finset.univ : Finset (Fin d → Option (Fin J))).filter (fun c => mxc c = j + 1),
              Fold c x := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_filter]
  have hsum_split : (∑ c : (Fin d → Option (Fin J)), Fold c x)
      = Fold (fun _ => none) x
        + ∑ j ∈ Finset.range J,
            ∑ c ∈ (Finset.univ : Finset (Fin d → Option (Fin J))).filter (fun c => mxc c = j + 1),
              Fold c x := by
    have hpt : ∀ c : (Fin d → Option (Fin J)), Fold c x
        = (if c = (fun _ => none) then Fold c x else 0)
          + (if c ≠ (fun _ => none) then Fold c x else 0) := by
      intro c
      by_cases hc : c = (fun _ => none)
      · rw [hc, if_pos rfl, if_neg (by simp)]
        ring
      · rw [if_neg hc, if_pos hc]
        ring
    rw [Finset.sum_congr rfl (fun c _ => hpt c), Finset.sum_add_distrib, hnone_eq, hmain]
  let emb : (j : ℕ) → j < J → ((Fin d → Option (Fin (j + 1))) → (Fin d → Option (Fin J))) :=
    fun j hj s k =>
      (s k).map (fun v => (⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.succ_le_of_lt hj)⟩ : Fin J))
  have emb_lvl : ∀ (j : ℕ) (hj : j < J) (s : Fin d → Option (Fin (j + 1))) (k : Fin d),
      lvl (emb j hj s k) = (s k).elim 0 (fun v : Fin (j + 1) => v.val + 1) := by
    intro j hj s k
    simp only [emb]
    cases hsk : s k with
    | none => rfl
    | some v => rfl
  have emb_val : ∀ (j : ℕ) (hj : j < J) (s : Fin d → Option (Fin (j + 1))) (k : Fin d),
      (emb j hj s k).map (fun w : Fin J => w.val) = (s k).map (fun v : Fin (j + 1) => v.val) := by
    intro j hj s k
    simp only [emb]
    cases hsk : s k with
    | none => rfl
    | some v => rfl
  have valInj : ∀ (n : ℕ) (o o' : Option (Fin n)),
      o.map (fun w : Fin n => w.val) = o'.map (fun w : Fin n => w.val) → o = o' := by
    intro n o o'
    cases o with
    | none =>
      cases o' with
      | none => intro _; rfl
      | some w' => intro h; exact absurd h (by simp)
    | some w =>
      cases o' with
      | none => intro h; exact absurd h.symm (by simp)
      | some w' =>
        intro h
        have hv : (w : ℕ) = (w' : ℕ) := Option.some.inj h
        rw [Fin.ext hv]
  have emb_inj : ∀ (j : ℕ) (hj : j < J) (s s' : Fin d → Option (Fin (j + 1))),
      emb j hj s = emb j hj s' → s = s' := by
    intro j hj s s' h
    funext k
    refine valInj (j + 1) (s k) (s' k) ?_
    rw [← emb_val j hj s k, ← emb_val j hj s' k]
    exact congrArg (fun o => o.map (fun w : Fin J => w.val)) (congrFun h k)
  let Lam : (j : ℕ) → Finset (Fin d → Option (Fin (j + 1))) := fun j =>
    (Finset.univ : Finset (Fin d → Option (Fin (j + 1)))).filter
      (fun s =>
        (Finset.univ.filter (fun k : Fin d => s k ≠ none)) ≠ ∅ ∧
        (Finset.univ.filter (fun k : Fin d => s k = some ⟨j, Nat.lt_succ_self j⟩)) ≠ ∅)
  have hfoldS : ∀ (j : ℕ) (hj : j < J) (s : Fin d → Option (Fin (j + 1))),
      FoldS j s = Fold (emb j hj s) := by
    have hcast2 : ∀ n : ℕ, (2 : ℝ) ^ n = (((2 : ℕ) ^ n : ℕ) : ℝ) := fun n => by simp
    intro j hj s
    refine foldl_congr (List.finRange d) _ _ (fun h k => ?_) f
    funext y
    simp only [emb]
    cases hsk : s k with
    | none =>
      show (∑ τ : Fin ((2 : ℕ) ^ 0 + 1),
          h (Function.update y k ((τ : ℝ) / ((2 : ℝ) ^ 0))) *
            max (1 - |((2 : ℝ) ^ 0) * y k - (τ : ℝ)|) 0)
        = ∑ τ : Fin ((2 : ℕ) ^ 0 + 1),
            h (Function.update y k ((τ : ℝ) / (((2 : ℕ) ^ 0 : ℕ) : ℝ))) *
              max (1 - |(((2 : ℕ) ^ 0 : ℕ) : ℝ) * y k - (τ : ℝ)|) 0
      simp only [hcast2]
    | some v =>
      show (∑ τ : Fin ((2 : ℕ) ^ (v.val + 1) + 1),
            h (Function.update y k ((τ : ℝ) / ((2 : ℝ) ^ (v.val + 1)))) *
              max (1 - |((2 : ℝ) ^ (v.val + 1)) * y k - (τ : ℝ)|) 0) -
          (∑ τ : Fin ((2 : ℕ) ^ v.val + 1),
            h (Function.update y k ((τ : ℝ) / ((2 : ℝ) ^ v.val))) *
              max (1 - |((2 : ℝ) ^ v.val) * y k - (τ : ℝ)|) 0)
        = (∑ τ : Fin ((2 : ℕ) ^ (v.val + 1) + 1),
            h (Function.update y k ((τ : ℝ) / (((2 : ℕ) ^ (v.val + 1) : ℕ) : ℝ))) *
              max (1 - |(((2 : ℕ) ^ (v.val + 1) : ℕ) : ℝ) * y k - (τ : ℝ)|) 0) -
          (∑ τ : Fin ((2 : ℕ) ^ v.val + 1),
            h (Function.update y k ((τ : ℝ) / (((2 : ℕ) ^ v.val : ℕ) : ℝ))) *
              max (1 - |(((2 : ℕ) ^ v.val : ℕ) : ℝ) * y k - (τ : ℝ)|) 0)
      simp only [hcast2]
  have hmxcEmb : ∀ (j : ℕ) (hj : j < J) (s : Fin d → Option (Fin (j + 1))),
      s ∈ Lam j → mxc (emb j hj s) = j + 1 := by
    intro j hj s hs
    obtain ⟨-, hP1, hP2⟩ := Finset.mem_filter.mp hs
    have hle : mxc (emb j hj s) ≤ j + 1 := by
      refine mxc_le _ (j + 1) (fun k => ?_)
      rw [emb_lvl j hj s k]
      cases hsk : s k with
      | none => exact Nat.zero_le _
      | some v => show v.val + 1 ≤ j + 1; omega
    have hge : j + 1 ≤ mxc (emb j hj s) := by
      obtain ⟨k, hk⟩ := neEmpty _ hP2
      obtain ⟨-, hks⟩ := Finset.mem_filter.mp hk
      have h1 := mxc_ge (emb j hj s) k
      rw [emb_lvl j hj s k, hks] at h1
      simpa using h1
    exact le_antisymm hle hge
  have hbij : ∀ j ∈ Finset.range J,
      ∑ c ∈ (Finset.univ : Finset (Fin d → Option (Fin J))).filter (fun c => mxc c = j + 1),
        Fold c x
      = ∑ s ∈ ((Finset.univ : Finset (Fin d → Option (Fin (j + 1)))).filter
          (fun s =>
            (Finset.univ.filter (fun k : Fin d => s k ≠ none)) ≠ ∅ ∧
            (Finset.univ.filter (fun k : Fin d => s k = some ⟨j, Nat.lt_succ_self j⟩)) ≠ ∅)),
          FoldS j s x := by
    intro j hj
    rw [Finset.mem_range] at hj
    show ∑ c ∈ (Finset.univ : Finset (Fin d → Option (Fin J))).filter (fun c => mxc c = j + 1),
        Fold c x
      = ∑ s ∈ Lam j, FoldS j s x
    have hset : (Finset.univ : Finset (Fin d → Option (Fin J))).filter (fun c => mxc c = j + 1)
        = (Lam j).image (emb j hj) := by
      ext c
      constructor
      · intro hc
        obtain ⟨-, hc'⟩ := Finset.mem_filter.mp hc
        let shrink : Fin J → Fin (j + 1) := fun v =>
          if hv : v.val < j + 1 then ⟨v.val, hv⟩ else ⟨0, Nat.succ_pos j⟩
        have shrink_val : ∀ v : Fin J, v.val < j + 1 → (shrink v).val = v.val := by
          intro v hv
          show (if hv' : v.val < j + 1 then (⟨v.val, hv'⟩ : Fin (j + 1))
            else ⟨0, Nat.succ_pos j⟩).val = v.val
          rw [dif_pos hv]
        let s : Fin d → Option (Fin (j + 1)) := fun k => (c k).map shrink
        have hbound : ∀ k : Fin d, lvl (c k) ≤ j + 1 := by
          intro k
          have h := mxc_ge c k
          rw [hc'] at h
          exact h
        have hemb : emb j hj s = c := by
          funext k
          refine valInj J (emb j hj s k) (c k) ?_
          rw [emb_val j hj s k]
          show ((c k).map shrink).map (fun v : Fin (j + 1) => v.val)
            = (c k).map (fun w : Fin J => w.val)
          cases hck : c k with
          | none => rfl
          | some w =>
            have hw : w.val < j + 1 := by
              have h := hbound k
              rw [hck] at h
              show w.val + 1 ≤ j + 1
              exact h
            exact congrArg some (shrink_val w hw)
        have hs : s ∈ Lam j := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_, ?_⟩
          · intro hEmpty
            have hcne : c ≠ (fun _ => none) := by
              intro h
              rw [h, mxc_none] at hc'
              omega
            obtain ⟨k, hk⟩ : ∃ k : Fin d, c k ≠ none := by
              by_contra h
              simp only [ne_eq, not_exists, not_not] at h
              exact hcne (funext h)
            have hsne : s k ≠ none := by
              show (c k).map shrink ≠ none
              cases hck : c k with
              | none => exact absurd hck hk
              | some w => intro h; cases h
            have hmem : k ∈ (Finset.univ.filter (fun k : Fin d => s k ≠ none)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsne⟩
            rw [hEmpty] at hmem
            exact absurd hmem (by simp)
          · intro hEmpty
            obtain ⟨k, hk⟩ := mxc_attained c
            rw [hc'] at hk
            have hsome : ∃ w : Fin J, c k = some w := by
              cases h : c k with
              | none =>
                rw [h] at hk
                exact absurd hk (by show (0 : ℕ) ≠ j + 1; omega)
              | some w => exact ⟨w, rfl⟩
            obtain ⟨w, hw⟩ := hsome
            have hwv : w.val = j := by
              have h2 : lvl (c k) = w.val + 1 := by rw [hw]; rfl
              rw [h2] at hk
              omega
            have hsh : shrink w = ⟨j, Nat.lt_succ_self j⟩ := by
              refine Fin.ext ?_
              show (shrink w).val = j
              rw [shrink_val w (by omega)]
              exact hwv
            have hsk : s k = some ⟨j, Nat.lt_succ_self j⟩ := by
              show (c k).map shrink = some ⟨j, Nat.lt_succ_self j⟩
              rw [hw]
              exact congrArg some hsh
            have hmem : k ∈ (Finset.univ.filter
                (fun k : Fin d => s k = some ⟨j, Nat.lt_succ_self j⟩)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsk⟩
            rw [hEmpty] at hmem
            exact absurd hmem (by simp)
        exact Finset.mem_image.mpr ⟨s, hs, hemb⟩
      · intro hc
        obtain ⟨s, hs, hsc⟩ := Finset.mem_image.mp hc
        rw [← hsc]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmxcEmb j hj s hs⟩
    rw [hset, Finset.sum_image (fun a _ b _ h => emb_inj j hj a b h)]
    exact Finset.sum_congr rfl (fun s _ => congrFun (hfoldS j hj s).symm x)
  have hR : (∑ c : (Fin d → Option (Fin J)), Fold c x)
      = interp0 d 1 f x
        + ∑ j ∈ Finset.range J,
            ∑ s ∈ ((Finset.univ : Finset (Fin d → Option (Fin (j + 1)))).filter
              (fun s =>
                (Finset.univ.filter (fun k : Fin d => s k ≠ none)) ≠ ∅ ∧
                (Finset.univ.filter (fun k : Fin d => s k = some ⟨j, Nat.lt_succ_self j⟩)) ≠ ∅)),
              FoldS j s x := by
    rw [hsum_split, ← hbase1]
    exact congrArg (fun t => interp0 d 1 f x + t) (Finset.sum_congr rfl hbij)
  let supf : (j : ℕ) → (Fin d → Option (Fin (j + 1))) → Finset (Fin d) := fun j s =>
    Finset.univ.filter (fun k => s k ≠ none)
  let levFn : (j : ℕ) → (s : Fin d → Option (Fin (j + 1))) → (k : supf j s) → Fin (j + 1) :=
    fun j s k => (s k.val).elim (⟨0, Nat.succ_pos j⟩ : Fin (j + 1)) (fun v => v)
  let Phi : (j : ℕ) → (A : Finset (Fin d)) → ((k : A) → Fin (j + 1)) →
      (Fin d → Option (Fin (j + 1))) :=
    fun j A lev k => if h : k ∈ A then some (lev ⟨k, h⟩) else none
  have hbr : ∀ j : ℕ,
      ∑ s ∈ ((Finset.univ : Finset (Fin d → Option (Fin (j + 1)))).filter
        (fun s =>
          (Finset.univ.filter (fun k : Fin d => s k ≠ none)) ≠ ∅ ∧
          (Finset.univ.filter (fun k : Fin d => s k = some ⟨j, Nat.lt_succ_self j⟩)) ≠ ∅)),
        FoldS j s x
      = ∑ A ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun A => A ≠ ∅),
          ∑ lev : ((k : A) → Fin (j + 1)),
            if (∃ k : A, ((lev k : Fin (j + 1)) : ℕ) = j) then
              ULambda d A
                (fun k => if h : k ∈ A then ((lev ⟨k, h⟩ : Fin (j + 1)) : ℕ) else 0) f x
            else 0 := by
    intro j
    have mem_supf : ∀ (s : Fin d → Option (Fin (j + 1))) (k : Fin d),
        k ∈ supf j s ↔ s k ≠ none := by
      intro s k
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩⟩
    have levFn_spec : ∀ (s : Fin d → Option (Fin (j + 1))) (k : Fin d) (h : k ∈ supf j s)
        (v : Fin (j + 1)), s k = some v → levFn j s ⟨k, h⟩ = v := by
      intro s k h v hv
      show (s k).elim (⟨0, Nat.succ_pos j⟩ : Fin (j + 1)) (fun v => v) = v
      simp [hv]
    have Phi_val : ∀ (A : Finset (Fin d)) (lev : (k : A) → Fin (j + 1)) (k : Fin d),
        Phi j A lev k = if h : k ∈ A then some (lev ⟨k, h⟩) else none := fun A lev k => rfl
    have Phi_supf : ∀ (A : Finset (Fin d)) (lev : (k : A) → Fin (j + 1)),
        A.Nonempty → supf j (Phi j A lev) = A := by
      intro A lev hA
      ext k
      rw [mem_supf, Phi_val]
      by_cases h : k ∈ A
      · rw [dif_pos h]
        exact ⟨fun _ => h, fun _ => by simp⟩
      · rw [dif_neg h]
        exact ⟨fun hc => absurd rfl hc, fun hc => absurd hc h⟩
    have Phi_inj : ∀ (A : Finset (Fin d)) (lev lev' : (k : A) → Fin (j + 1)),
        Phi j A lev = Phi j A lev' → lev = lev' := by
      intro A lev lev' h
      funext k
      have hk : Phi j A lev k.val = Phi j A lev' k.val := congrFun h k.val
      simp only [Phi_val, dif_pos k.2] at hk
      exact Option.some.inj hk
    have Phi_levFn : ∀ (s : Fin d → Option (Fin (j + 1))),
        Phi j (supf j s) (levFn j s) = s := by
      intro s
      funext k
      rw [Phi_val]
      by_cases h : k ∈ supf j s
      · rw [dif_pos h]
        have hne : s k ≠ none := (mem_supf s k).mp h
        cases hk : s k with
        | none => exact absurd hk hne
        | some v => rw [levFn_spec s k h v hk]
      · rw [dif_neg h]
        cases hk : s k with
        | none => rfl
        | some v => exact absurd ((mem_supf s k).mpr (by rw [hk]; simp)) h
    have cond_iff : ∀ (s : Fin d → Option (Fin (j + 1))),
        (∃ k : supf j s, ((levFn j s k : Fin (j + 1)) : ℕ) = j)
        ↔ (Finset.univ.filter (fun k : Fin d => s k = some ⟨j, Nat.lt_succ_self j⟩)) ≠ ∅ := by
      intro s
      constructor
      · rintro ⟨⟨k, hk⟩, hkj⟩ hE
        have hne : s k ≠ none := (mem_supf s k).mp hk
        cases hs : s k with
        | none => exact absurd hs hne
        | some v =>
          have hv : levFn j s ⟨k, hk⟩ = v := levFn_spec s k hk v hs
          rw [hv] at hkj
          have hve : v = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext hkj
          have hmem : k ∈ (Finset.univ.filter (fun k : Fin d => s k = some ⟨j, Nat.lt_succ_self j⟩)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, by rw [hs, hve]⟩
          rw [hE] at hmem
          exact absurd hmem (by simp)
      · intro hE
        obtain ⟨k, hk⟩ := neEmpty _ hE
        obtain ⟨-, hks⟩ := Finset.mem_filter.mp hk
        have hne : s k ≠ none := by rw [hks]; simp
        have hmem : k ∈ supf j s := (mem_supf s k).mpr hne
        refine ⟨⟨k, hmem⟩, ?_⟩
        have hv := levFn_spec s k hmem (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)) hks
        simpa using congrArg (fun z : Fin (j + 1) => (z : ℕ)) hv
    have P_iff : ∀ (s : Fin d → Option (Fin (j + 1))),
        ((Finset.univ.filter (fun k : Fin d => s k ≠ none)) ≠ ∅ ∧
          (Finset.univ.filter (fun k : Fin d => s k = some ⟨j, Nat.lt_succ_self j⟩)) ≠ ∅)
        ↔ (∃ k : supf j s, ((levFn j s k : Fin (j + 1)) : ℕ) = j) := by
      intro s
      constructor
      · rintro ⟨-, h2⟩
        exact (cond_iff s).mpr h2
      · intro h
        obtain ⟨k, hk⟩ := h
        refine ⟨?_, (cond_iff s).mp ⟨k, hk⟩⟩
        intro hE
        have h1 : s k.val ≠ none := (mem_supf s k.val).mp k.2
        have h2 : k.val ∈ (Finset.univ.filter (fun k : Fin d => s k ≠ none)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k.val, h1⟩
        rw [hE] at h2
        exact absurd h2 (by simp)
    have FoldS_ULambda : ∀ (s : Fin d → Option (Fin (j + 1))),
        FoldS j s x = ULambda d (supf j s)
          (fun k => if h : k ∈ supf j s then ((levFn j s ⟨k, h⟩ : Fin (j + 1)) : ℕ) else 0) f x := by
      intro s
      have hstep : ∀ (h : (Fin d → ℝ) → ℝ) (k : Fin d),
          (fun y : Fin d → ℝ =>
            match s k with
            | none =>
              ∑ τ : Fin ((2 : ℕ) ^ 0 + 1),
                h (Function.update y k ((τ : ℝ) / ((2 : ℝ) ^ 0))) *
                  max (1 - |((2 : ℝ) ^ 0) * y k - (τ : ℝ)|) 0
            | some v =>
              (∑ τ : Fin ((2 : ℕ) ^ (v.val + 1) + 1),
                  h (Function.update y k ((τ : ℝ) / ((2 : ℝ) ^ (v.val + 1)))) *
                    max (1 - |((2 : ℝ) ^ (v.val + 1)) * y k - (τ : ℝ)|) 0) -
                (∑ τ : Fin ((2 : ℕ) ^ v.val + 1),
                  h (Function.update y k ((τ : ℝ) / ((2 : ℝ) ^ v.val))) *
                    max (1 - |((2 : ℝ) ^ v.val) * y k - (τ : ℝ)|) 0))
          = (if k ∈ supf j s then
                deltaCoord d k
                  ((fun k => if h : k ∈ supf j s then ((levFn j s ⟨k, h⟩ : Fin (j + 1)) : ℕ) else 0) k)
                  h
              else interpCoord d 0 k h) := by
        intro h k
        funext y
        by_cases hk : k ∈ supf j s
        · rw [if_pos hk]
          simp only [dif_pos hk]
          cases hs : s k with
          | none => exact absurd hs ((mem_supf s k).mp hk)
          | some v =>
            have hv : levFn j s ⟨k, hk⟩ = v := levFn_spec s k hk v hs
            rw [hv]
            show (∑ τ : Fin ((2 : ℕ) ^ (v.val + 1) + 1),
                  h (Function.update y k ((τ : ℝ) / ((2 : ℝ) ^ (v.val + 1)))) *
                    max (1 - |((2 : ℝ) ^ (v.val + 1)) * y k - (τ : ℝ)|) 0) -
                (∑ τ : Fin ((2 : ℕ) ^ v.val + 1),
                  h (Function.update y k ((τ : ℝ) / ((2 : ℝ) ^ v.val))) *
                    max (1 - |((2 : ℝ) ^ v.val) * y k - (τ : ℝ)|) 0)
              = interpCoord d ((v : ℕ) + 1) k h y - interpCoord d (v : ℕ) k h y
            simp only [interpCoord]
        · rw [if_neg hk]
          cases hs : s k with
          | none =>
            show (∑ τ : Fin ((2 : ℕ) ^ 0 + 1),
                h (Function.update y k ((τ : ℝ) / ((2 : ℝ) ^ 0))) *
                  max (1 - |((2 : ℝ) ^ 0) * y k - (τ : ℝ)|) 0) = interpCoord d 0 k h y
            simp only [interpCoord]
          | some v => exact absurd ((mem_supf s k).mpr (by rw [hs]; simp)) hk
      calc FoldS j s x
          = ((List.finRange d).foldl
              (fun (g : (Fin d → ℝ) → ℝ) (k : Fin d) =>
                if k ∈ supf j s then
                  deltaCoord d k
                    ((fun k => if h : k ∈ supf j s then ((levFn j s ⟨k, h⟩ : Fin (j + 1)) : ℕ) else 0) k)
                    g
                else interpCoord d 0 k g) f) x := by
            rw [show FoldS j s = (List.finRange d).foldl
              (fun (g : (Fin d → ℝ) → ℝ) (k : Fin d) =>
                if k ∈ supf j s then
                  deltaCoord d k
                    ((fun k => if h : k ∈ supf j s then ((levFn j s ⟨k, h⟩ : Fin (j + 1)) : ℕ) else 0) k)
                    g
                else interpCoord d 0 k g) f from
              foldl_congr (List.finRange d) _ _ (fun h k => hstep h k) f]
        _ = ULambda d (supf j s)
              (fun k => if h : k ∈ supf j s then ((levFn j s ⟨k, h⟩ : Fin (j + 1)) : ℕ) else 0) f x := rfl
    let ES : (Fin d → Option (Fin (j + 1))) → (Fin d → ℕ) := fun s k =>
      if h : k ∈ supf j s then ((levFn j s ⟨k, h⟩ : Fin (j + 1)) : ℕ) else 0
    let E : (A : Finset (Fin d)) → ((k : A) → Fin (j + 1)) → (Fin d → ℕ) := fun A lev k =>
      if h : k ∈ A then ((lev ⟨k, h⟩ : Fin (j + 1)) : ℕ) else 0
    have hfibre : ∀ (A : Finset (Fin d)), A ≠ ∅ →
        (∑ lev : ((k : A) → Fin (j + 1)),
            (if (∃ k : A, ((lev k : Fin (j + 1)) : ℕ) = j) then ULambda d A (E A lev) f x else 0))
        = (∑ s : (Fin d → Option (Fin (j + 1))),
            (if supf j s = A then
              (if (∃ k : supf j s, ((levFn j s k : Fin (j + 1)) : ℕ) = j) then
                ULambda d (supf j s) (ES s) f x
              else 0)
            else 0)) := by
      intro A hA
      have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
      have hset : (Finset.univ : Finset (Fin d → Option (Fin (j + 1)))).filter (fun s => supf j s = A)
          = (Finset.univ : Finset ((k : A) → Fin (j + 1))).image (Phi j A) := by
        ext s
        constructor
        · intro hs
          obtain ⟨-, hsA⟩ := Finset.mem_filter.mp hs
          let lev : (k : A) → Fin (j + 1) := fun k => levFn j s ⟨k.val, hsA.symm ▸ k.2⟩
          have hlev : Phi j A lev = s := by
            funext m
            rw [Phi_val]
            by_cases hm : m ∈ A
            · rw [dif_pos hm]
              have h2 : (if hh : m ∈ supf j s then some (levFn j s ⟨m, hh⟩) else none) = s m := by
                have h3 := congrFun (Phi_levFn s) m
                rw [Phi_val] at h3
                exact h3
              rw [dif_pos (hsA.symm ▸ hm)] at h2
              exact h2
            · rw [dif_neg hm]
              have hm' : ¬ (m ∈ supf j s) := by rw [hsA]; exact hm
              have hnone : s m = none := by
                by_contra hc
                exact hm' ((mem_supf s m).mpr hc)
              rw [hnone]
          exact Finset.mem_image.mpr ⟨lev, Finset.mem_univ _, hlev⟩
        · intro hs
          obtain ⟨lev, -, hlev⟩ := Finset.mem_image.mp hs
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩
          rw [← hlev]
          exact Phi_supf A lev hne
      have hES : ∀ lev : ((k : A) → Fin (j + 1)), ES (Phi j A lev) = E A lev := by
        intro lev
        have hsup : supf j (Phi j A lev) = A := Phi_supf A lev hne
        funext k
        show (if h : k ∈ supf j (Phi j A lev) then
            ((levFn j (Phi j A lev) ⟨k, h⟩ : Fin (j + 1)) : ℕ) else 0)
          = (if h : k ∈ A then ((lev ⟨k, h⟩ : Fin (j + 1)) : ℕ) else 0)
        by_cases hk : k ∈ A
        · have hk' : k ∈ supf j (Phi j A lev) := hsup.symm ▸ hk
          rw [dif_pos hk', dif_pos hk]
          have hsome : Phi j A lev k = some (lev ⟨k, hk⟩) := by
            rw [Phi_val, dif_pos hk]
          rw [levFn_spec (Phi j A lev) k hk' (lev ⟨k, hk⟩) hsome]
        · have hk' : ¬ (k ∈ supf j (Phi j A lev)) := by rw [hsup]; exact hk
          rw [dif_neg hk', dif_neg hk]
      have hcond : ∀ lev : ((k : A) → Fin (j + 1)),
          (∃ k : supf j (Phi j A lev), ((levFn j (Phi j A lev) k : Fin (j + 1)) : ℕ) = j)
          ↔ (∃ k : A, ((lev k : Fin (j + 1)) : ℕ) = j) := by
        intro lev
        have hsup : supf j (Phi j A lev) = A := Phi_supf A lev hne
        have hlevid : ∀ (m : Fin d) (hm : m ∈ A) (hm' : m ∈ supf j (Phi j A lev)),
            levFn j (Phi j A lev) ⟨m, hm'⟩ = lev ⟨m, hm⟩ := by
          intro m hm hm'
          have hsome : Phi j A lev m = some (lev ⟨m, hm⟩) := by
            rw [Phi_val, dif_pos hm]
          exact levFn_spec (Phi j A lev) m hm' (lev ⟨m, hm⟩) hsome
        constructor
        · rintro ⟨⟨m, hm⟩, hval⟩
          refine ⟨⟨m, hsup ▸ hm⟩, ?_⟩
          rw [← hlevid m (hsup ▸ hm) hm]
          exact hval
        · rintro ⟨⟨m, hm⟩, hval⟩
          refine ⟨⟨m, hsup.symm ▸ hm⟩, ?_⟩
          rw [hlevid m hm (hsup.symm ▸ hm)]
          exact hval
      have hpt2 : ∀ lev : ((k : A) → Fin (j + 1)),
          (if (∃ k : A, ((lev k : Fin (j + 1)) : ℕ) = j) then ULambda d A (E A lev) f x else 0)
          = (if (∃ k : supf j (Phi j A lev), ((levFn j (Phi j A lev) k : Fin (j + 1)) : ℕ) = j) then
              ULambda d (supf j (Phi j A lev)) (ES (Phi j A lev)) f x else 0) := by
        intro lev
        have hsup : supf j (Phi j A lev) = A := Phi_supf A lev hne
        by_cases hc : (∃ k : A, ((lev k : Fin (j + 1)) : ℕ) = j)
        · rw [if_pos hc, if_pos ((hcond lev).mpr hc), hsup, hES lev]
        · rw [if_neg hc, if_neg (fun hh => hc ((hcond lev).mp hh))]
      calc (∑ lev : ((k : A) → Fin (j + 1)),
              (if (∃ k : A, ((lev k : Fin (j + 1)) : ℕ) = j) then ULambda d A (E A lev) f x else 0))
          = ∑ lev : ((k : A) → Fin (j + 1)),
              (if (∃ k : supf j (Phi j A lev), ((levFn j (Phi j A lev) k : Fin (j + 1)) : ℕ) = j) then
                ULambda d (supf j (Phi j A lev)) (ES (Phi j A lev)) f x else 0) :=
            Finset.sum_congr rfl (fun lev _ => hpt2 lev)
        _ = ∑ lev : ((k : A) → Fin (j + 1)),
              (if supf j (Phi j A lev) = A then
                (if (∃ k : supf j (Phi j A lev), ((levFn j (Phi j A lev) k : Fin (j + 1)) : ℕ) = j) then
                  ULambda d (supf j (Phi j A lev)) (ES (Phi j A lev)) f x else 0) else 0) := by
            apply Finset.sum_congr rfl
            intro lev _
            rw [if_pos (Phi_supf A lev hne)]
        _ = ((Finset.univ : Finset ((k : A) → Fin (j + 1))).image (Phi j A)).sum
              (fun s => (if supf j s = A then
                (if (∃ k : supf j s, ((levFn j s k : Fin (j + 1)) : ℕ) = j) then
                  ULambda d (supf j s) (ES s) f x else 0) else 0)) := by
            rw [Finset.sum_image]
            intro a _ b _ h
            exact Phi_inj A a b h
        _ = ((Finset.univ : Finset (Fin d → Option (Fin (j + 1)))).filter (fun s => supf j s = A)).sum
              (fun s => (if supf j s = A then
                (if (∃ k : supf j s, ((levFn j s k : Fin (j + 1)) : ℕ) = j) then
                  ULambda d (supf j s) (ES s) f x else 0) else 0)) := by
            rw [← hset]
        _ = ((Finset.univ : Finset (Fin d → Option (Fin (j + 1)))).filter (fun s => supf j s = A)).sum
              (fun s => (if (∃ k : supf j s, ((levFn j s k : Fin (j + 1)) : ℕ) = j) then
                  ULambda d (supf j s) (ES s) f x else 0)) := by
            apply Finset.sum_congr rfl
            intro s hs
            rw [if_pos (Finset.mem_filter.mp hs).2]
        _ = ∑ s : (Fin d → Option (Fin (j + 1))),
              (if supf j s = A then
                (if (∃ k : supf j s, ((levFn j s k : Fin (j + 1)) : ℕ) = j) then
                  ULambda d (supf j s) (ES s) f x else 0) else 0) := by
            rw [Finset.sum_filter]
    have hLHS : (∑ s ∈ ((Finset.univ : Finset (Fin d → Option (Fin (j + 1)))).filter
        (fun s =>
          (Finset.univ.filter (fun k : Fin d => s k ≠ none)) ≠ ∅ ∧
          (Finset.univ.filter (fun k : Fin d => s k = some ⟨j, Nat.lt_succ_self j⟩)) ≠ ∅)),
        FoldS j s x)
        = ∑ s : (Fin d → Option (Fin (j + 1))),
            (if (∃ k : supf j s, ((levFn j s k : Fin (j + 1)) : ℕ) = j) then
              ULambda d (supf j s) (ES s) f x else 0) := by
      rw [Finset.sum_congr rfl (fun s _ => FoldS_ULambda s)]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hc : (∃ k : supf j s, ((levFn j s k : Fin (j + 1)) : ℕ) = j)
      · rw [if_pos hc, if_pos ((P_iff s).mpr hc)]
      · rw [if_neg hc, if_neg (fun hh => hc ((P_iff s).mp hh))]
    have hRHS : (∑ A ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun A => A ≠ ∅),
          ∑ lev : ((k : A) → Fin (j + 1)),
            if (∃ k : A, ((lev k : Fin (j + 1)) : ℕ) = j) then
              ULambda d A
                (fun k => if h : k ∈ A then ((lev ⟨k, h⟩ : Fin (j + 1)) : ℕ) else 0) f x
            else 0)
        = ∑ s : (Fin d → Option (Fin (j + 1))),
            (if (∃ k : supf j s, ((levFn j s k : Fin (j + 1)) : ℕ) = j) then
              ULambda d (supf j s) (ES s) f x else 0) := by
      calc (∑ A ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun A => A ≠ ∅),
            ∑ lev : ((k : A) → Fin (j + 1)),
              if (∃ k : A, ((lev k : Fin (j + 1)) : ℕ) = j) then
                ULambda d A
                  (fun k => if h : k ∈ A then ((lev ⟨k, h⟩ : Fin (j + 1)) : ℕ) else 0) f x
              else 0)
          = ∑ A ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun A => A ≠ ∅),
              ∑ s : (Fin d → Option (Fin (j + 1))),
                (if supf j s = A then
                  (if (∃ k : supf j s, ((levFn j s k : Fin (j + 1)) : ℕ) = j) then
                    ULambda d (supf j s) (ES s) f x else 0)
                else 0) :=
            Finset.sum_congr rfl (fun A hA => hfibre A (Finset.mem_filter.mp hA).2)
        _ = ∑ s : (Fin d → Option (Fin (j + 1))),
              ∑ A ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun A => A ≠ ∅),
                (if supf j s = A then
                  (if (∃ k : supf j s, ((levFn j s k : Fin (j + 1)) : ℕ) = j) then
                    ULambda d (supf j s) (ES s) f x else 0)
                else 0) :=
            Finset.sum_comm
        _ = ∑ s : (Fin d → Option (Fin (j + 1))),
              (if (∃ k : supf j s, ((levFn j s k : Fin (j + 1)) : ℕ) = j) then
                ULambda d (supf j s) (ES s) f x else 0) := by
            apply Finset.sum_congr rfl
            intro s _
            by_cases hc : (∃ k : supf j s, ((levFn j s k : Fin (j + 1)) : ℕ) = j)
            · rw [if_pos hc]
              obtain ⟨k, -⟩ := hc
              have hne_supf : supf j s ≠ ∅ :=
                Finset.nonempty_iff_ne_empty.mp ⟨k.val, k.2⟩
              have hmemT : supf j s ∈ (Finset.univ : Finset (Finset (Fin d))).filter
                  (fun A => A ≠ ∅) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_supf⟩
              rw [← Finset.sum_filter]
              have hsingle : ((Finset.univ : Finset (Finset (Fin d))).filter
                    (fun A => A ≠ ∅)).filter (fun A => supf j s = A)
                  = insert (supf j s) ∅ := by
                ext A
                constructor
                · intro hA
                  obtain ⟨-, hAs⟩ := Finset.mem_filter.mp hA
                  exact Finset.mem_insert.mpr (Or.inl hAs.symm)
                · intro hA
                  rcases Finset.mem_insert.mp hA with hAs | hA'
                  · rw [hAs]
                    exact Finset.mem_filter.mpr ⟨hmemT, rfl⟩
                  · exact absurd hA' (by simp)
              rw [hsingle, Finset.sum_insert (by simp)]
              simp
            · rw [if_neg hc]
              simp
    exact hLHS.trans hRHS.symm
  rw [hL2, hR]
  exact congrArg (fun t => interp0 d 1 f x + t) (Finset.sum_congr rfl (fun j _ => hbr j))
  /- @proof-region region.target-node.session.1ab0df2c4c5a03c0 end -/

end

end Statlib.Imported

