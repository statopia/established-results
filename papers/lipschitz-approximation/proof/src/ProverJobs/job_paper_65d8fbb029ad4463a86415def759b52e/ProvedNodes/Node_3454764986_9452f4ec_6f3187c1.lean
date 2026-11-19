import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e

open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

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
theorem statopia_math_node_3454764986_9452f4ec : ∀ (d : ℕ) (h : Fin d → ℝ) (l : List (Fin d)) (hl : l.Nodup)
    (f : (Fin d → ℝ) → ℝ) (x0 : Fin d → ℝ),
    Statlib.Imported.IntermediateMixed.iterHolderDelta h l f x0
      = ∑ ν : ↥l.toFinset → Fin 3,
          (∏ j : ↥l.toFinset, Statlib.Imported.IntermediateMixed.holderOmega (ν j)) *
            f (x0 + ∑ j : ↥l.toFinset,
                  (Statlib.Imported.IntermediateMixed.holderEps (ν j) * h (j : Fin d) / 2) •
                    (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ)) := by
  /- @proof-region region.target-node.session.f9f44a1bab681738 begin -/
  intro d h l
  induction l with
  | nil =>
    intro _ f x0
    haveI hbase : IsEmpty ↥(∅ : Finset (Fin d)) := Finset.isEmpty_coe_sort.mpr rfl
    haveI huniq : Unique (↥(∅ : Finset (Fin d)) → Fin 3) :=
      ⟨⟨fun x => (hbase.false x).elim⟩, fun a => funext fun x => (hbase.false x).elim⟩
    rw [List.toFinset_nil]
    rw [show Statlib.Imported.IntermediateMixed.iterHolderDelta h [] f x0 = f x0 from rfl]
    rw [Fintype.sum_unique]
    simp
  | cons a t ih =>
    intro hl f x0
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
    have haT : a ∉ t.toFinset := by rw [List.mem_toFinset]; exact ha
    rw [List.toFinset_cons]
    rw [show Statlib.Imported.IntermediateMixed.iterHolderDelta h (a :: t) f x0 = Statlib.Imported.IntermediateMixed.holderDelta h a (Statlib.Imported.IntermediateMixed.iterHolderDelta h t f) x0 from rfl]
    let eo : (↥t.toFinset ⊕ Unit) ≃ ↥(insert a t.toFinset) :=
      { toFun := fun s =>
          match s with
          | Sum.inl j => ⟨j.1, Finset.mem_insert_of_mem j.2⟩
          | Sum.inr _ => ⟨a, Finset.mem_insert_self a t.toFinset⟩
        invFun := fun x =>
          if h : (x : Fin d) = a then Sum.inr ⟨⟩
          else Sum.inl ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
        left_inv := by
          intro s
          rcases s with j | u
          · dsimp only
            have hj : ¬ (((⟨j.1, Finset.mem_insert_of_mem j.2⟩ : ↥(insert a t.toFinset)) : Fin d) = a) :=
              fun hh => haT (hh ▸ j.2)
            rw [dif_neg hj]
          · dsimp only
            rw [dif_pos (show (((⟨a, Finset.mem_insert_self a t.toFinset⟩ : ↥(insert a t.toFinset)) : Fin d) = a) from rfl)]
        right_inv := by
          intro x
          dsimp only
          by_cases hxa : (x : Fin d) = a
          · rw [dif_pos hxa]
            exact Subtype.ext hxa.symm
          · rw [dif_neg hxa] }
    have hprod_split : ∀ g : (↥(insert a t.toFinset) → ℝ),
        (∏ j : ↥(insert a t.toFinset), g j)
          = (∏ j : ↥t.toFinset, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
            * g ⟨a, Finset.mem_insert_self a t.toFinset⟩ := by
      intro g
      rw [← Equiv.prod_comp eo g]
      rw [Fintype.prod_sum_type]
      rw [Fintype.prod_unique (fun u : Unit => g (eo (Sum.inr u)))]
      congr 1
    have hsum_split : ∀ g : (↥(insert a t.toFinset) → (Fin d → ℝ)),
        (∑ j : ↥(insert a t.toFinset), g j)
          = (∑ j : ↥t.toFinset, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
            + g ⟨a, Finset.mem_insert_self a t.toFinset⟩ := by
      intro g
      rw [← Equiv.sum_comp eo g]
      rw [Fintype.sum_sum_type]
      rw [Fintype.sum_unique (fun u : Unit => g (eo (Sum.inr u)))]
      congr 1
    let e2 : (Fin 3 × (↥t.toFinset → Fin 3)) ≃ (↥(insert a t.toFinset) → Fin 3) :=
      { toFun := fun p => fun x =>
          if h : (x : Fin d) = a then p.1
          else p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
        invFun := fun ν =>
          (ν ⟨a, Finset.mem_insert_self a t.toFinset⟩,
           fun j => ν ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
        left_inv := by
          intro p
          obtain ⟨c, μ⟩ := p
          apply Prod.ext
          · dsimp only
            rw [dif_pos (show (((⟨a, Finset.mem_insert_self a t.toFinset⟩ : ↥(insert a t.toFinset)) : Fin d) = a) from rfl)]
          · funext j
            dsimp only
            have hj : ¬ (((⟨j.1, Finset.mem_insert_of_mem j.2⟩ : ↥(insert a t.toFinset)) : Fin d) = a) :=
              fun hh => haT (hh ▸ j.2)
            rw [dif_neg hj]
        right_inv := by
          intro ν
          funext x
          dsimp only
          by_cases hxa : (x : Fin d) = a
          · rw [dif_pos hxa]
            congr 1
            exact Subtype.ext hxa.symm
          · rw [dif_neg hxa] }
    have key : ∀ (c : Fin 3) (μ : ↥t.toFinset → Fin 3),
        (∏ j : ↥(insert a t.toFinset), Statlib.Imported.IntermediateMixed.holderOmega ((e2 (c, μ)) j)) *
          f (x0 + ∑ j : ↥(insert a t.toFinset), (Statlib.Imported.IntermediateMixed.holderEps ((e2 (c, μ)) j) * h (j : Fin d) / 2) • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ))
        = Statlib.Imported.IntermediateMixed.holderOmega c * ((∏ j : ↥t.toFinset, Statlib.Imported.IntermediateMixed.holderOmega (μ j)) *
            f ((x0 + (Statlib.Imported.IntermediateMixed.holderEps c * h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) + ∑ j : ↥t.toFinset, (Statlib.Imported.IntermediateMixed.holderEps (μ j) * h (j : Fin d) / 2) • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ))) := by
      intro c μ
      have hνa : (e2 (c, μ)) ⟨a, Finset.mem_insert_self a t.toFinset⟩ = c := by
        show (if h : (((⟨a, Finset.mem_insert_self a t.toFinset⟩ : ↥(insert a t.toFinset)) : Fin d) = a) then c else μ ⟨(⟨a, Finset.mem_insert_self a t.toFinset⟩ : ↥(insert a t.toFinset)).1, (Finset.mem_insert.mp (⟨a, Finset.mem_insert_self a t.toFinset⟩ : ↥(insert a t.toFinset)).2).resolve_left h⟩) = c
        rw [dif_pos (rfl : (((⟨a, Finset.mem_insert_self a t.toFinset⟩ : ↥(insert a t.toFinset)) : Fin d) = a))]
      have hνj : ∀ j : ↥t.toFinset, (e2 (c, μ)) ⟨j.1, Finset.mem_insert_of_mem j.2⟩ = μ j := by
        intro j
        have hj : ¬ (((⟨j.1, Finset.mem_insert_of_mem j.2⟩ : ↥(insert a t.toFinset)) : Fin d) = a) :=
          fun hh => haT (hh ▸ j.2)
        show (if h : (((⟨j.1, Finset.mem_insert_of_mem j.2⟩ : ↥(insert a t.toFinset)) : Fin d) = a) then c else μ ⟨(⟨j.1, Finset.mem_insert_of_mem j.2⟩ : ↥(insert a t.toFinset)).1, (Finset.mem_insert.mp (⟨j.1, Finset.mem_insert_of_mem j.2⟩ : ↥(insert a t.toFinset)).2).resolve_left h⟩) = μ j
        rw [dif_neg hj]
      rw [hprod_split (fun j => Statlib.Imported.IntermediateMixed.holderOmega ((e2 (c, μ)) j)),
          hsum_split (fun j => (Statlib.Imported.IntermediateMixed.holderEps ((e2 (c, μ)) j) * h (j : Fin d) / 2) • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ))]
      simp only [hνa, hνj]
      have hshift : x0 + ((∑ j : ↥t.toFinset, (Statlib.Imported.IntermediateMixed.holderEps (μ j) * h (j : Fin d) / 2) • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ)) + (Statlib.Imported.IntermediateMixed.holderEps c * h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ))
          = (x0 + (Statlib.Imported.IntermediateMixed.holderEps c * h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) + ∑ j : ↥t.toFinset, (Statlib.Imported.IntermediateMixed.holderEps (μ j) * h (j : Fin d) / 2) • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ) := by abel
      rw [hshift]
      ring
    rw [← Equiv.sum_comp e2]
    rw [Fintype.sum_prod_type]
    simp only [key]
    simp_rw [← Finset.mul_sum]
    have hinner : (∑ c : Fin 3, Statlib.Imported.IntermediateMixed.holderOmega c * (∑ μ : ↥t.toFinset → Fin 3, (∏ j : ↥t.toFinset, Statlib.Imported.IntermediateMixed.holderOmega (μ j)) * f ((x0 + (Statlib.Imported.IntermediateMixed.holderEps c * h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) + ∑ j : ↥t.toFinset, (Statlib.Imported.IntermediateMixed.holderEps (μ j) * h (j : Fin d) / 2) • (Pi.single (j : Fin d) (1 : ℝ) : Fin d → ℝ)))) = (∑ c : Fin 3, Statlib.Imported.IntermediateMixed.holderOmega c * Statlib.Imported.IntermediateMixed.iterHolderDelta h t f (x0 + (Statlib.Imported.IntermediateMixed.holderEps c * h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ))) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [ih ht f (x0 + (Statlib.Imported.IntermediateMixed.holderEps c * h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ))]
    rw [hinner]
    have hfin : (∑ c : Fin 3, Statlib.Imported.IntermediateMixed.holderOmega c * Statlib.Imported.IntermediateMixed.iterHolderDelta h t f (x0 + (Statlib.Imported.IntermediateMixed.holderEps c * h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ))) = Statlib.Imported.IntermediateMixed.holderDelta h a (Statlib.Imported.IntermediateMixed.iterHolderDelta h t f) x0 := by
      rw [Fin.sum_univ_three]
      simp only [Statlib.Imported.IntermediateMixed.holderDelta]
      simp [Statlib.Imported.IntermediateMixed.holderOmega, Statlib.Imported.IntermediateMixed.holderEps]
      have harg : x0 + (-h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ) = x0 - (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ) := by
        module
      rw [harg]
      ring_nf
    exact hfin.symm
  /- @proof-region region.target-node.session.f9f44a1bab681738 end -/

end Statlib.Imported
end

