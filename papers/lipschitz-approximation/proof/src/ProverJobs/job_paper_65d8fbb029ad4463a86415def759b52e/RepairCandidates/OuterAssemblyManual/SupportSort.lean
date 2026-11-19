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

theorem source_sort_support (d : ℕ) (a : Fin d→ℕ) :
    ∃q ≤ d,∃σ : Equiv.Perm (Fin d),∀i,0 < a (σ.symm i) ↔ i.val < q := by
  classical
  let S : Finset (Fin d) := Finset.univ.filter (fun i=>0 < a i)
  let q := S.card
  have hq : q ≤ d := by simpa [q] using Finset.card_le_card (Finset.subset_univ S)
  let ec : ↥(Sᶜ) ≃ {i : Fin d // i∉S} := Equiv.subtypeEquivRight (by intro i;simp)
  let e0 : (↥S ⊕ ↥(Sᶜ)) ≃ Fin d :=
    (Equiv.sumCongr (Equiv.refl ↥S) ec).trans (Equiv.sumCompl (fun i=>i∈S))
  let e1 : (↥S ⊕ ↥(Sᶜ)) ≃ Fin d :=
    ((Equiv.sumCongr S.equivFin (Sᶜ).equivFin).trans finSumFinEquiv).trans
      (finCongr (by simpa using Finset.card_add_card_compl S))
  let σ : Equiv.Perm (Fin d) := e0.symm.trans e1
  refine ⟨q,hq,σ,?_⟩
  intro i
  obtain ⟨u,hu⟩ := e0.surjective (σ.symm i)
  have hi : e1 u=i := by
    change e1 u=i
    have hh := congrArg σ hu
    simpa only [σ,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.symm_apply_apply] using hh
  rw [←hu,←hi]
  cases u with
  | inl x=>
    have hx : 0 < a x.val := (Finset.mem_filter.mp x.property).2
    simpa [e0,ec,e1,q,finSumFinEquiv_apply_left] using And.intro hx (S.equivFin x).isLt
  | inr x=>
    have hx : ¬0 < a x.val := by simpa [S] using x.property
    simp [e0,ec,e1,q,finSumFinEquiv_apply_right,hx]

theorem source_sort_nonzero_multiindex (d r : ℕ) (a : Fin d→ℕ)
    (hr : 1 ≤ r) (ha : midxNorm a=r) :
    ∃q,1 ≤ q ∧ q ≤ d ∧ q ≤ r ∧
      ∃σ : Equiv.Perm (Fin d),∀i,0 < a (σ.symm i) ↔ i.val < q := by
  classical
  obtain ⟨q,hqd,σ,hσ⟩ := source_sort_support d a
  have hqr : q ≤ r := by
    have hh : q ≤ ∑i : Fin d,a (σ.symm i) := by
      have hqcard : (Finset.univ.filter (fun i:Fin d=>i.val < q)).card=q := by
        let e : Fin q ↪ Fin d := ⟨fun j=>⟨j.val,lt_of_lt_of_le j.isLt hqd⟩,
          by intro i j h;apply Fin.ext;exact congrArg (fun x:Fin d=>x.val) h⟩
        have hi : (Finset.univ.filter (fun i:Fin d=>i.val < q))=Finset.univ.map e := by
          ext i
          constructor
          · intro hi
            apply Finset.mem_map.mpr
            refine ⟨⟨i.val,(Finset.mem_filter.mp hi).2⟩,Finset.mem_univ _,?_⟩
            apply Fin.ext;rfl
          · intro hi
            obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩
        calc
          _ = (Finset.univ:Finset (Fin q)).card := by rw [hi,Finset.card_map]
          _ = q := Finset.card_fin q
      calc
        q = ∑i∈Finset.univ.filter (fun i:Fin d=>i.val < q),(1:ℕ) := by simp [hqcard]
        _ ≤ ∑i∈Finset.univ.filter (fun i:Fin d=>i.val < q),a (σ.symm i) :=
          Finset.sum_le_sum (fun i hi=>(hσ i).2 (Finset.mem_filter.mp hi).2)
        _ ≤ ∑i : Fin d,a (σ.symm i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
    have he : (∑i : Fin d,a (σ.symm i))=r := by
      rw [σ.symm.sum_comp]
      exact ha
    omega
  have hq1 : 1 ≤ q := by
    by_contra hh
    have hq0 : q=0 := by omega
    have hz : ∀i,a i=0 := by
      intro i
      have hn := hσ (σ i)
      simp only [Equiv.symm_apply_apply,hq0,Nat.not_lt_zero,iff_false,Nat.not_lt] at hn
      omega
    have : r=0 := by rw [←ha];simp [midxNorm,hz]
    omega
  exact ⟨q,hq1,hqd,hqr,σ,hσ⟩

#print axioms source_sort_support
#print axioms source_sort_nonzero_multiindex
end
end Statlib.Imported

