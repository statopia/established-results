import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_954917466_e2d97fba_7902efde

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
theorem statopia_math_node_2534085357_18ddd108 : ∀ (d : ℕ) (hd : 1 ≤ d)
    (f : (Fin d → ℝ) → ℝ) (A : Finset (Fin d)) (hA : A.Nonempty)
    (lev : Fin d → ℕ) (x : Fin d → ℝ) (hx : x ∈ unitCube d),
    (∑ eps : (k : Fin d) → Fin 2,
        (if ∀ k : Fin d, k ∈ A → eps k = 0 then
          DLambda d A lev f (epsVal eps) x *
            ∏ k ∈ (Finset.univ \ A : Finset (Fin d)), rhoEndpoint (eps k) (x k)
        else 0))
      = (((List.finRange d).filter (fun k => decide (k ∉ A))).foldl
            (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) => fun (z : Fin d → ℝ) =>
              ∑ v : Fin 2 ⊕ (Fin ((2 : ℕ) ^ (lev k + 1) + 1) ⊕ Fin ((2 : ℕ) ^ (lev k) + 1)),
                (match v with
                  | Sum.inl τ => if k ∈ A then 0 else max (1 - |z k - (τ : ℝ)|) 0
                  | Sum.inr (Sum.inl τ) =>
                      if k ∈ A then max (1 - |(2 : ℝ) ^ (lev k + 1) * z k - (τ : ℝ)|) 0 else 0
                  | Sum.inr (Sum.inr τ) =>
                      if k ∈ A then -(max (1 - |(2 : ℝ) ^ (lev k) * z k - (τ : ℝ)|) 0) else 0) *
                h (Function.update z k (match v with
                  | Sum.inl τ => (τ : ℝ) / (2 : ℝ) ^ 0
                  | Sum.inr (Sum.inl τ) => (τ : ℝ) / (2 : ℝ) ^ (lev k + 1)
                  | Sum.inr (Sum.inr τ) => (τ : ℝ) / (2 : ℝ) ^ (lev k))))
            (((List.finRange d).filter (fun k => decide (k ∈ A))).foldl
              (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) => fun (z : Fin d → ℝ) =>
                ∑ v : Fin 2 ⊕ (Fin ((2 : ℕ) ^ (lev k + 1) + 1) ⊕ Fin ((2 : ℕ) ^ (lev k) + 1)),
                  (match v with
                    | Sum.inl τ => if k ∈ A then 0 else max (1 - |z k - (τ : ℝ)|) 0
                    | Sum.inr (Sum.inl τ) =>
                        if k ∈ A then max (1 - |(2 : ℝ) ^ (lev k + 1) * z k - (τ : ℝ)|) 0 else 0
                    | Sum.inr (Sum.inr τ) =>
                        if k ∈ A then -(max (1 - |(2 : ℝ) ^ (lev k) * z k - (τ : ℝ)|) 0) else 0) *
                  h (Function.update z k (match v with
                    | Sum.inl τ => (τ : ℝ) / (2 : ℝ) ^ 0
                    | Sum.inr (Sum.inl τ) => (τ : ℝ) / (2 : ℝ) ^ (lev k + 1)
                    | Sum.inr (Sum.inr τ) => (τ : ℝ) / (2 : ℝ) ^ (lev k))))
              f)) x := by
  /- @proof-region region.target-node.session.601e06298ca6e278 begin -/
  intro d hd f A hA lev x hx
  classical
  obtain ⟨hx0, hx1⟩ := hx
  let K : (k : Fin d) → (Fin 2 ⊕ (Fin ((2 : ℕ) ^ (lev k + 1) + 1) ⊕ Fin ((2 : ℕ) ^ (lev k) + 1))) → ℝ → ℝ :=
    fun k v t =>
      match v with
      | Sum.inl τ => if k ∈ A then 0 else max (1 - |t - ((τ : ℕ) : ℝ)|) 0
      | Sum.inr (Sum.inl τ) =>
          if k ∈ A then max (1 - |(2 : ℝ) ^ (lev k + 1) * t - ((τ : ℕ) : ℝ)|) 0 else 0
      | Sum.inr (Sum.inr τ) =>
          if k ∈ A then -(max (1 - |(2 : ℝ) ^ (lev k) * t - ((τ : ℕ) : ℝ)|) 0) else 0
  let V : (k : Fin d) → (Fin 2 ⊕ (Fin ((2 : ℕ) ^ (lev k + 1) + 1) ⊕ Fin ((2 : ℕ) ^ (lev k) + 1))) → ℝ :=
    fun k v =>
      match v with
      | Sum.inl τ => ((τ : ℕ) : ℝ) / (2 : ℝ) ^ 0
      | Sum.inr (Sum.inl τ) => ((τ : ℕ) : ℝ) / (2 : ℝ) ^ (lev k + 1)
      | Sum.inr (Sum.inr τ) => ((τ : ℕ) : ℝ) / (2 : ℝ) ^ (lev k)
  let Stp : ((Fin d → ℝ) → ℝ) → (k : Fin d) → (Fin d → ℝ) → ℝ :=
    fun h k z => ∑ v, K k v (z k) * h (Function.update z k (V k v))
  let S : ((Fin d → ℝ) → ℝ) → Fin d → (Fin d → ℝ) → ℝ :=
    fun h k => deltaCoord d k (lev k) h
  let nA : List (Fin d) := (List.finRange d).filter (fun k => decide (k ∈ A))
  let nI : List (Fin d) := (List.finRange d).filter (fun k => decide (k ∉ A))
  let cF : (k : Fin d) → Fin 2 → ℝ → ℝ := fun k w t => max (1 - |t - ((w : ℕ) : ℝ)|) 0
  let ddF : (k : Fin d) → Fin 2 → ℝ := fun k w => ((w : ℕ) : ℝ) / (2 : ℝ) ^ 0
  let StpI : ((Fin d → ℝ) → ℝ) → (k : Fin d) → (Fin d → ℝ) → ℝ :=
    fun h k z => ∑ w : Fin 2, cF k w (z k) * h (Function.update z k (ddF k w))
  have hdelA : ∀ (F : ((Fin d → ℝ) → ℝ) → Fin d → (Fin d → ℝ) → ℝ) (l : List (Fin d)) (g : (Fin d → ℝ) → ℝ),
      l.foldl (fun g k => if k ∈ A then F g k else g) g
        = (l.filter (fun k => decide (k ∈ A))).foldl F g := by
    intro F l
    induction l with
    | nil =>
        intro g
        rfl
    | cons a t ih =>
        intro g
        simp only [List.foldl_cons]
        by_cases ha : a ∈ A
        · rw [if_pos ha]
          have hf : (a :: t).filter (fun k => decide (k ∈ A)) = a :: t.filter (fun k => decide (k ∈ A)) := by
            simp [List.filter_cons, ha]
          rw [hf, List.foldl_cons]
          exact ih (F g a)
        · rw [if_neg ha]
          have hf : (a :: t).filter (fun k => decide (k ∈ A)) = t.filter (fun k => decide (k ∈ A)) := by
            simp [List.filter_cons, ha]
          rw [hf]
          exact ih g
  have hD : ∀ (eps : Fin d → ℝ),
      DLambda d A lev f eps x = (nA.foldl S f) (fun k => if k ∈ A then x k else eps k) := by
    intro eps
    have h1 : DLambda d A lev f eps x
        = ((List.finRange d).foldl (fun g k => if k ∈ A then S g k else g) f) (fun k => if k ∈ A then x k else eps k) := rfl
    rw [h1, hdelA S (List.finRange d) f]
  have hmemA : ∀ k : Fin d, k ∈ nA ↔ k ∈ A := by
    intro k
    show k ∈ (List.finRange d).filter (fun j => decide (j ∈ A)) ↔ k ∈ A
    simp
  have hmemI : ∀ k : Fin d, k ∈ nI ↔ k ∉ A := by
    intro k
    show k ∈ (List.finRange d).filter (fun j => decide (j ∉ A)) ↔ k ∉ A
    simp
  have hnItf : nI.toFinset = (Finset.univ \ A : Finset (Fin d)) := by
    ext k
    rw [List.mem_toFinset, hmemI k, Finset.mem_sdiff]
    simp
  have hsplit : ∀ (h : (Fin d → ℝ) → ℝ) (k : Fin d) (z : Fin d → ℝ),
      Stp h k z
        = (∑ w : Fin 2, K k (Sum.inl w) (z k) * h (Function.update z k (V k (Sum.inl w))))
          + ((∑ τ : Fin ((2 : ℕ) ^ (lev k + 1) + 1), K k (Sum.inr (Sum.inl τ)) (z k) * h (Function.update z k (V k (Sum.inr (Sum.inl τ)))))
            + (∑ τ : Fin ((2 : ℕ) ^ (lev k) + 1), K k (Sum.inr (Sum.inr τ)) (z k) * h (Function.update z k (V k (Sum.inr (Sum.inr τ)))))) := by
    intro h k z
    dsimp only [Stp]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hStpA : ∀ (k : Fin d), k ∈ A → ∀ (h : (Fin d → ℝ) → ℝ), Stp h k = deltaCoord d k (lev k) h := by
    intro k hk h
    funext z
    have h0 : (∑ w : Fin 2, K k (Sum.inl w) (z k) * h (Function.update z k (V k (Sum.inl w)))) = 0 := by
      apply Finset.sum_eq_zero
      intro w _
      dsimp only [K]
      rw [if_pos hk, zero_mul]
    have hhi : (∑ τ : Fin ((2 : ℕ) ^ (lev k + 1) + 1), K k (Sum.inr (Sum.inl τ)) (z k) * h (Function.update z k (V k (Sum.inr (Sum.inl τ)))))
        = interpCoord d (lev k + 1) k h z := by
      simp only [interpCoord]
      apply Finset.sum_congr rfl
      intro τ _
      dsimp only [K, V]
      rw [if_pos hk]
      ring
    have hlo : (∑ τ : Fin ((2 : ℕ) ^ (lev k) + 1), K k (Sum.inr (Sum.inr τ)) (z k) * h (Function.update z k (V k (Sum.inr (Sum.inr τ)))))
        = - interpCoord d (lev k) k h z := by
      simp only [interpCoord]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro τ _
      dsimp only [K, V]
      rw [if_pos hk]
      ring
    rw [hsplit h k z, h0, hhi, hlo]
    simp only [deltaCoord]
    ring
  have hStpI : ∀ (k : Fin d), k ∉ A → ∀ (h : (Fin d → ℝ) → ℝ), Stp h k = StpI h k := by
    intro k hk h
    funext z
    have h0hi : (∑ τ : Fin ((2 : ℕ) ^ (lev k + 1) + 1), K k (Sum.inr (Sum.inl τ)) (z k) * h (Function.update z k (V k (Sum.inr (Sum.inl τ))))) = 0 := by
      apply Finset.sum_eq_zero
      intro τ _
      dsimp only [K]
      rw [if_neg hk, zero_mul]
    have h0lo : (∑ τ : Fin ((2 : ℕ) ^ (lev k) + 1), K k (Sum.inr (Sum.inr τ)) (z k) * h (Function.update z k (V k (Sum.inr (Sum.inr τ))))) = 0 := by
      apply Finset.sum_eq_zero
      intro τ _
      dsimp only [K]
      rw [if_neg hk, zero_mul]
    rw [hsplit h k z, h0hi, h0lo, add_zero, add_zero]
    dsimp only [StpI]
    apply Finset.sum_congr rfl
    intro w _
    dsimp only [K, V, cF, ddF]
    rw [if_neg hk]
  have hfold_congr : ∀ (l : List (Fin d)) (F1 F2 : ((Fin d → ℝ) → ℝ) → Fin d → (Fin d → ℝ) → ℝ) (g : (Fin d → ℝ) → ℝ),
      (∀ k ∈ l, ∀ (gg : (Fin d → ℝ) → ℝ), F1 gg k = F2 gg k) →
      l.foldl F1 g = l.foldl F2 g := by
    intro l
    induction l with
    | nil =>
        intro F1 F2 g _
        rfl
    | cons a t ih =>
        intro F1 F2 g hh
        rw [List.foldl_cons, List.foldl_cons, hh a (by simp) g]
        exact ih F1 F2 (F2 g a) (fun k hk gg => hh k (by simp [hk]) gg)
  have hfoldA : nA.foldl Stp f = nA.foldl S f := by
    apply hfold_congr
    intro k hk gg
    exact hStpA k ((hmemA k).1 hk) gg
  have hfoldI : ∀ (g : (Fin d → ℝ) → ℝ), nI.foldl Stp g = nI.foldl StpI g := by
    intro g
    apply hfold_congr
    intro k hk gg
    exact hStpI k ((hmemI k).1 hk) gg
  have hnodupI : nI.Nodup :=
    (List.nodup_finRange d).filter (fun k => decide (k ∉ A))
  have hrho : ∀ (e : Fin 2) (t : ℝ), 0 ≤ t → t ≤ 1 →
      max (1 - |t - ((e : ℕ) : ℝ)|) 0 = rhoEndpoint e t := by
    intro e t h0 h1
    fin_cases e
    · simp only [rhoEndpoint, Fin.val_zero, Nat.cast_zero]
      rw [sub_zero, abs_of_nonneg h0, if_pos (by simp), max_eq_left (by linarith)]
    · simp only [rhoEndpoint, Fin.val_one, Nat.cast_one]
      rw [abs_of_nonpos (by linarith), if_neg (by simp)]
      rw [show (1 : ℝ) - -(t - 1) = t by ring, max_eq_left h0]
  have hguard : ∀ χ : (k : Fin d) → Fin 2,
      ((∀ k : Fin d, k ∉ nI → χ k = 0) ↔ (∀ k : Fin d, k ∈ A → χ k = 0)) := by
    intro χ
    constructor
    · intro hh k hk
      exact hh k (fun hmem => (hmemI k).1 hmem hk)
    · intro hh k hk
      exact hh k (by
        by_contra hc
        exact hk ((hmemI k).2 hc))
  have hDpt : ∀ (χ : (k : Fin d) → Fin 2),
      (nA.foldl S f) (fun j : Fin d => if j ∈ nI.toFinset then ddF j (χ j) else x j)
        = DLambda d A lev f (epsVal χ) x := by
    intro χ
    have hfuneq : (fun j : Fin d => if j ∈ nI.toFinset then ddF j (χ j) else x j)
        = (fun k : Fin d => if k ∈ A then x k else epsVal χ k) := by
      funext j
      by_cases hj : j ∈ A
      · have hjn : j ∉ nI.toFinset := by
          rw [hnItf]
          simp [Finset.mem_sdiff, hj]
        simp [hjn, hj]
      · have hjn : j ∈ nI.toFinset := by
          rw [hnItf]
          simp [Finset.mem_sdiff, hj]
        simp [hjn, hj, ddF, epsVal]
    rw [hfuneq]
    exact (hD (epsVal χ)).symm
  have hprod : ∀ (χ : (k : Fin d) → Fin 2),
      (∏ k ∈ nI.toFinset, cF k (χ k) (x k))
        = ∏ k ∈ (Finset.univ \ A : Finset (Fin d)), rhoEndpoint (χ k) (x k) := by
    intro χ
    rw [hnItf]
    apply Finset.prod_congr rfl
    intro k _
    exact hrho (χ k) (x k) (hx0 k) (hx1 k)
  have hsum_eq : (∑ χ : (k : Fin d) → Fin 2,
        (if (∀ k : Fin d, k ∉ nI → χ k = 0) then
          (∏ k ∈ nI.toFinset, cF k (χ k) (x k)) *
            (nA.foldl S f) (fun j : Fin d => if j ∈ nI.toFinset then ddF j (χ j) else x j)
        else 0))
      = (∑ eps : (k : Fin d) → Fin 2,
        (if (∀ k : Fin d, k ∈ A → eps k = 0) then
          DLambda d A lev f (epsVal eps) x *
            ∏ k ∈ (Finset.univ \ A : Finset (Fin d)), rhoEndpoint (eps k) (x k)
        else 0)) := by
    apply Finset.sum_congr rfl
    intro χ _
    by_cases hg : (∀ k : Fin d, k ∈ A → χ k = 0)
    · have hg' : (∀ k : Fin d, k ∉ nI → χ k = 0) := (hguard χ).2 hg
      rw [if_pos hg', if_pos hg]
      rw [mul_comm (∏ k ∈ nI.toFinset, cF k (χ k) (x k))
        ((nA.foldl S f) (fun j : Fin d => if j ∈ nI.toFinset then ddF j (χ j) else x j))]
      rw [hDpt χ, hprod χ]
    · have hg' : ¬(∀ k : Fin d, k ∉ nI → χ k = 0) := fun hc => hg ((hguard χ).1 hc)
      rw [if_neg hg', if_neg hg]
  have hfold_eq := statopia_math_node_954917466_e2d97fba (d := d) (ι := fun k : Fin d => Fin 2)
    (dflt := fun _ : Fin d => (0 : Fin 2)) (c := cF) (dd := ddF)
    (g := nA.foldl S f) (y := x) (n := nI) (hn := hnodupI)
  have hto : (nI.foldl Stp (nA.foldl Stp f)) x = (nI.foldl StpI (nA.foldl S f)) x := by
    rw [hfoldI (nA.foldl Stp f), hfoldA]
  exact Eq.trans hsum_eq.symm (Eq.trans hfold_eq.symm hto.symm)
  /- @proof-region region.target-node.session.601e06298ca6e278 end -/

end

end Statlib.Imported

