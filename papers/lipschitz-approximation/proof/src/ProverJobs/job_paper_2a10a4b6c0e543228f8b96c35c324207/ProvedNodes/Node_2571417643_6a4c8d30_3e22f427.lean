import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3768407780_8c0af945_79df2614

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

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
theorem statopia_math_node_2571417643_6a4c8d30 : ∀(d J : ℕ) (hd : 1 ≤ d) (hJ : 1 ≤ J)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (hx : x∈LNN.cube d),
    interp0 d (2^J) f x=∑v : Fin d → Option (Fin J),
      ULambda d (Finset.univ.filter (fun k=>v k≠none)) (fun k=>(v k).elim 0 Fin.val) f x := by
  /- @proof-region region.target-node.session.e3a43e9f90ead7cc begin -/
  classical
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
  rw [hL2]
  apply Finset.sum_congr rfl
  intro v hv
  unfold Fold ULambda
  apply congrFun (foldl_congr (List.finRange d) _ _ ?_ f) x
  intro g k
  cases hvk : v k with
  | none=>
    funext y
    simp [Op,A,hvk,interpCoord,hcast]
  | some l=>
    funext y
    simp only [Op,hvk]
    simp [A,hvk,deltaCoord,interpCoord]
  /- @proof-region region.target-node.session.e3a43e9f90ead7cc end -/

end

end Statlib.Imported

