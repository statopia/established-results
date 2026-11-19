import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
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
theorem statopia_math_node_130106188_bd1160f4 : ∀ (d : ℕ) (A : Finset (Fin d)) (lev : Fin d → ℕ)
    (e : Fin A.card ≃ {k : Fin d // k∈A}),
    ∃ E : ((k : Fin d) → Fin (2^levEff d A lev k)) ≃
        ((i : Fin A.card) → Fin (2^lev (e i).val)),
      (∀ b i,(E.symm b (e i).val).val=(b i).val) ∧
      ∀ (coef : ((k : Fin d) → Fin (2^levEff d A lev k)) → ℝ) (x : Fin d → ℝ),
        (∑ a : ((k : Fin d) → Fin (2^levEff d A lev k)),coef a*
          ∏ k : Fin d,if k∈A then
            max (1-|(2:ℝ)^(lev k+1)*x k-((2:ℝ)*((a k).val:ℝ)+1)|) 0 else 1) =
        ∑ b : ((i : Fin A.card) → Fin (2^lev (e i).val)),coef (E.symm b)*
          ∏ i : Fin A.card,
            max (1-|(2:ℝ)^(lev (e i).val+1)*x (e i).val-((2:ℝ)*((b i).val:ℝ)+1)|) 0 := by
  /- @proof-region region.target-node.session.58976cc727420d98 begin -/
  classical
  have zero_active_prod_reindex : ∀ {M : Type} [CommMonoid M]
    (d : ℕ) (A : Finset (Fin d)) (e : Fin A.card ≃ {k : Fin d // k∈A}) (f : Fin d → M),
    (∏ i : Fin A.card,f (e i).val) = ∏ k∈A,f k := by
    intro M _ d A e f
    classical
    letI : Fintype {k : Fin d // k∈A} := Subtype.fintype (fun k => k∈A)
    calc
      (∏ i : Fin A.card,f (e i).val) = ∏ a : {k : Fin d // k∈A},f a.val := e.prod_comp (fun a : {k : Fin d // k∈A} => f a.val)
      _ = ∏ k∈A,f k := (Finset.prod_subtype A (fun _ => Iff.rfl) f).symm
  have zero_active_grid_reindex : ∀ (d : ℕ) (A : Finset (Fin d)) (n : Fin d → ℕ)
    (hn : ∀ k, k ∉ A → n k=1) (e : Fin A.card ≃ {k:Fin d // k ∈ A}),
    ∃ E : ((k:Fin d) → Fin (n k)) ≃ ((i:Fin A.card) → Fin (n (e i).val)),
      (∀ a i, E a i=a (e i).val) ∧
      (∀ b k (hk:k ∈ A), (E.symm b k).val=(b (e.symm ⟨k,hk⟩)).val) ∧
      (∀ b k (hk:k ∉ A), (E.symm b k).val=0) := by
    intro d A n hn e
    classical
    let E : ((k:Fin d) → Fin (n k)) ≃ ((i:Fin A.card) → Fin (n (e i).val)) :=
      { toFun := fun a i => a (e i).val
        invFun := fun b k => if hk:k ∈ A then
          Fin.cast (congrArg (fun ka:{k:Fin d // k ∈ A} => n ka.val) (e.apply_symm_apply ⟨k,hk⟩))
            (b (e.symm ⟨k,hk⟩))
          else Fin.cast (hn k hk).symm (0:Fin 1)
        left_inv := by
          intro a
          funext k
          apply Fin.ext
          dsimp only
          split_ifs with hk
          · simp only [Fin.val_cast]
            rw [e.apply_symm_apply]
          · simp only [Fin.val_cast,Fin.val_zero]
            have hh : (a k).val < 1 := by simpa [hn k hk] using (a k).isLt
            omega
        right_inv := by
          intro b
          funext i
          apply Fin.ext
          simp only [dif_pos (e i).property,Fin.val_cast]
          change (b (e.symm (e i))).val=(b i).val
          rw [e.symm_apply_apply] }
    refine ⟨E,by intros; rfl,?_,?_⟩
    · intro b k hk
      simp [E,hk]
    · intro b k hk
      simp [E,hk]
  intro d A lev e
  classical
  let n : Fin d → ℕ := fun k => 2^levEff d A lev k
  have hn : ∀ k,k∉A → n k=1 := by intro k hk;simp [n,levEff,hk]
  have ha : ∀ i : Fin A.card,n (e i).val=2^lev (e i).val := by
    intro i
    simp [n,levEff,(e i).property]
  obtain ⟨E0,hE0,hInv0,hInvOut⟩ := zero_active_grid_reindex d A n hn e
  let EA : ((i : Fin A.card) → Fin (n (e i).val)) ≃
      ((i : Fin A.card) → Fin (2^lev (e i).val)) :=
    Equiv.piCongrRight (fun i => finCongr (ha i))
  let E := E0.trans EA
  have hInv : ∀ b i,(E.symm b (e i).val).val=(b i).val := by
    intro b i
    change (E0.symm (EA.symm b) (e i).val).val=(b i).val
    rw [hInv0 (EA.symm b) (e i).val (e i).property,e.symm_apply_apply]
    rfl
  refine ⟨E,hInv,?_⟩
  intro coef x
  have hprod : ∀ b : ((i : Fin A.card) → Fin (2^lev (e i).val)),
      (∏ k : Fin d,if k∈A then
        max (1-|(2:ℝ)^(lev k+1)*x k-((2:ℝ)*((E.symm b k).val:ℝ)+1)|) 0 else 1) =
      ∏ i : Fin A.card,
        max (1-|(2:ℝ)^(lev (e i).val+1)*x (e i).val-((2:ℝ)*((b i).val:ℝ)+1)|) 0 := by
    intro b
    rw [Finset.prod_ite_mem_eq]
    rw [← zero_active_prod_reindex d A e (fun k =>
      max (1-|(2:ℝ)^(lev k+1)*x k-((2:ℝ)*((E.symm b k).val:ℝ)+1)|) 0)]
    apply Finset.prod_congr rfl
    intro i _
    rw [hInv b i]
  calc
    _ = ∑ b : ((i : Fin A.card) → Fin (2^lev (e i).val)),coef (E.symm b)*
        ∏ k : Fin d,if k∈A then
          max (1-|(2:ℝ)^(lev k+1)*x k-((2:ℝ)*((E.symm b k).val:ℝ)+1)|) 0 else 1 :=
      (E.symm.sum_comp _).symm
    _ = _ := Finset.sum_congr rfl (fun b _ => by rw [hprod])
  /- @proof-region region.target-node.session.58976cc727420d98 end -/

end

end Statlib.Imported

