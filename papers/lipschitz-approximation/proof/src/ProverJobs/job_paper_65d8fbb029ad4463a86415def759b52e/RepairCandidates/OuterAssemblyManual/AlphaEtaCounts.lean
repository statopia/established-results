import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
set_option maxHeartbeats 1000000

theorem source_alpha_count_le (d r : ℕ) (hd : 1 ≤ d) (hrd : r ≤ d) :
    Fintype.card {a : Fin d→Fin (r+1) // midxNorm (fun j=>((a j:Fin (r+1)):ℕ))=r} ≤ Nd d := by
  classical
  let A := {a : Fin d→Fin (r+1) // midxNorm (fun j=>((a j:Fin (r+1)):ℕ))=r}
  let μ : A→Multiset (Fin d) := fun a=>∑j : Fin d,Multiset.replicate (a.val j).val j
  have hcard (a : A) : (μ a).card=r := by
    have hh (s : Finset (Fin d)) : (∑j∈s,Multiset.replicate (a.val j).val j).card=∑j∈s,(a.val j).val := by
      induction s using Finset.induction_on with
      | empty=>simp
      | @insert i s hi ih=>simp [hi,Multiset.card_add,ih]
    exact (hh Finset.univ).trans a.property
  have hcount (a : A) (j : Fin d) : (μ a).count j=(a.val j).val := by
    have hh (s : Finset (Fin d)) : (∑i∈s,Multiset.replicate (a.val i).val i).count j=
        ∑i∈s,if i=j then (a.val i).val else 0 := by
      induction s using Finset.induction_on with
      | empty=>simp
      | @insert i s hi ih=>
        by_cases heq : i=j
        · subst j;simp [hi,Multiset.count_add,Multiset.count_replicate,ih]
        · simp [hi,Multiset.count_add,Multiset.count_replicate,ih,heq,Ne.symm heq]
    simpa using hh Finset.univ
  let F : A→Sym (Fin d) r := fun a=>⟨μ a,hcard a⟩
  have hinj : Function.Injective F := by
    intro a b hab
    apply Subtype.ext
    funext j
    apply Fin.ext
    have hm := congrArg (fun s : Sym (Fin d) r=>s.val.count j) hab
    simpa only [F,hcount] using hm
  have hcardle := Fintype.card_le_of_injective F hinj
  have hsym : Fintype.card (Sym (Fin d) r)=(d+r-1).choose (d-1) := by
    rw [Sym.card_sym_eq_choose]
    simp only [Fintype.card_fin]
    have he : d+r-1=(d-1)+r := by omega
    rw [he,Nat.choose_symm_of_eq_add rfl]
  exact hcardle.trans (hsym.trans_le (Nat.choose_le_choose (d-1) (by omega)))

theorem source_TKr_subtype (d r K : ℕ) (f : (Fin d→ℝ)→ℝ) (x : Fin d→ℝ) :
    TKr r K f x=∑a : {a : Fin d→Fin (r+1) // midxNorm (fun j=>(a j:ℕ))=r},
      TKalpha K f (fun j=>(a.val j:ℕ)) x := by
  classical
  unfold TKr
  rw [←Finset.sum_filter]
  exact Finset.sum_subtype _ (by intro a;simp) _

theorem source_eta_count_le (q : ℕ) (E : Finset (Fin q→ℕ))
    (hE : ∀η∈E,∀i,η i ≤ 1) : E.card ≤ 2^q := by
  classical
  let F : ↥E→(Fin q→Fin 2) := fun η i=>⟨η.val i,by have := hE η.val η.property i;omega⟩
  have hF : Function.Injective F := by
    intro η μ h
    apply Subtype.ext
    funext i
    exact congrArg Fin.val (congrFun h i)
  have hh := Fintype.card_le_of_injective F hF
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using hh
theorem source_alpha_nonempty (d r : ℕ) (hd : 1 ≤ d) :
    0 < Fintype.card {a : Fin d→Fin (r+1) // midxNorm (fun j=>(a j:ℕ))=r} := by
  classical
  let i0 : Fin d := ⟨0,by omega⟩
  let a : Fin d→Fin (r+1) := fun i=>if i=i0 then ⟨r,by omega⟩ else ⟨0,by omega⟩
  apply Fintype.card_pos_iff.mpr
  refine ⟨⟨a,?_⟩⟩
  have hx (x:Fin d) : (a x:ℕ)=if x=i0 then r else 0 := by
    dsimp [a];split_ifs <;> rfl
  unfold midxNorm
  simp_rw [hx]
  simp

#print axioms source_alpha_count_le
#print axioms source_TKr_subtype
#print axioms source_eta_count_le
#print axioms source_alpha_nonempty
end
end Statlib.Imported

