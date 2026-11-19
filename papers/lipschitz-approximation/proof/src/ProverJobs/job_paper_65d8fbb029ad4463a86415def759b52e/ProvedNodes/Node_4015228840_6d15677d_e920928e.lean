import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_2025627779_54d66fcb_7cf62a66
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3306475581_8ab3062d_9f4dbb75
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3657822579_995e5e36_149e62d3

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
theorem statopia_math_node_4015228840_6d15677d : ∀ (d : ℕ) (hd : 1 ≤ d) (h : Fin d → ℝ) (n : ℕ) (g : (Fin d → ℝ) → ℝ)
    (l : List (Fin d)) (V : Fin n → Fin d)
    (hl : l.Nodup)
    (hg : ContDiffOn ℝ (((n : ℕ) : ℕ∞) : WithTop ℕ∞) g (Statlib.Imported.IntermediateMixed.unitCube d))
    (y : Fin d → ℝ) (hy : y ∈ Statlib.Imported.IntermediateMixed.unitCube d)
    (hbox : ∀ (v : Fin d → ℝ),
      (∀ j ∈ l, |v j| ≤ |h j| / 2) →
      (∀ j : Fin d, j ∉ l → v j = 0) →
      y + v ∈ Statlib.Imported.IntermediateMixed.unitCube d)
    (hint : ∀ (v : Fin d → ℝ),
      (∀ j ∈ l, |v j| ≤ |h j| / 2) →
      (∀ j : Fin d, j ∉ l → v j = 0) →
      ∀ k : Fin d, (k ∈ l ∨ ∃ i : Fin n, V i = k) → 0 < (y + v) k ∧ (y + v) k < 1),
    (iteratedFDerivWithin ℝ n (Statlib.Imported.IntermediateMixed.iterHolderDelta h l g) (Statlib.Imported.IntermediateMixed.unitCube d) y)
        (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ))
      = Statlib.Imported.IntermediateMixed.iterHolderDelta h l
          (fun z : Fin d → ℝ => (iteratedFDerivWithin ℝ n g (Statlib.Imported.IntermediateMixed.unitCube d) z)
            (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ))) y := by
  /- @proof-region region.target-node.session.6faec9fc27170ca8 begin -/
  intro d hd h n g l V hl hg y hy hbox hint
  classical
  set s : Set (Fin d → ℝ) := Statlib.Imported.IntermediateMixed.unitCube d with hs
  set D : Fin n → (Fin d → ℝ) := fun i => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ) with hD
  have hconv : UniqueDiffOn ℝ s := by
    have hpi : s = Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
      ext x
      simp [hs, Statlib.Imported.IntermediateMixed.unitCube, Set.mem_Icc, Set.mem_univ_pi, Pi.le_def]
    rw [hpi]
    exact UniqueDiffOn.univ_pi (fun _ => uniqueDiffOn_Icc (by norm_num))
  have hg0 : ∀ v : Fin d → ℝ, (∀ j : Fin d, |v j| ≤ |h j| / 2) → (∀ j : Fin d, j ∉ l → v j = 0) →
      ContDiffWithinAt ℝ n g s (y + v) := by
    intro v hv hv0
    exact hg.contDiffWithinAt (hbox v (fun j _ => hv j) hv0)
  have main : ∀ (L : List (Fin d)) (δ : Fin d → ℝ) (u : (Fin d → ℝ) → ℝ),
      L.Nodup →
      (∀ k ∈ L, k ∈ l) →
      (∀ j : Fin d, |δ j| ≤ |h j| / 2) →
      (∀ j : Fin d, j ∉ l → δ j = 0) →
      (∀ j : Fin d, j ∈ L → δ j = 0) →
      (∀ w : Fin d → ℝ, (∀ j, |w j| ≤ |h j| / 2) → (∀ j, j ∉ l → w j = 0) →
        ContDiffWithinAt ℝ n u s (y + w)) →
      ((iteratedFDerivWithin ℝ n (Statlib.Imported.IntermediateMixed.iterHolderDelta h L u) s (y + δ)) D
          = Statlib.Imported.IntermediateMixed.iterHolderDelta h L (fun w => (iteratedFDerivWithin ℝ n u s w) D) (y + δ)) ∧
      (∀ v : Fin d → ℝ, (∀ j, |(δ + v) j| ≤ |h j| / 2) → (∀ j, j ∉ l → v j = 0) →
        (∀ j, j ∈ L → v j = 0) →
        ContDiffWithinAt ℝ n (Statlib.Imported.IntermediateMixed.iterHolderDelta h L u) s ((y + δ) + v)) := by
    intro L
    induction L with
    | nil =>
      intro δ u hnd hsub hδbox hδout hδL hreg
      refine ⟨?_, ?_⟩
      · rfl
      · intro v hv hv0 hvL
        have h := hreg (δ + v) hv (fun j hj => by simp [hδout j hj, hv0 j hj])
        simpa only [add_assoc] using h
    | cons a L' ih =>
      intro δ u hnd hsub hδbox hδout hδL hreg
      have hndC : (a :: L').Nodup := hnd
      rw [List.nodup_cons] at hnd
      obtain ⟨haL', hnd'⟩ := hnd
      have ha_l : a ∈ l := hsub a (by simp)
      have hδa : δ a = 0 := hδL a (by simp)
      have hsub' : ∀ k ∈ L', k ∈ l := fun k hk => hsub k (by simp [hk])
      have hδL' : ∀ j : Fin d, j ∈ L' → δ j = 0 := fun j hj => hδL j (by simp [hj])
      have hc_a : ((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) a = h a / 2 := by simp
      have hc_ne : ∀ j : Fin d, j ≠ a → ((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) j = 0 := by
        intro j hj
        simp [hj]
      have hc_off : ∀ j : Fin d, j ∉ l → ((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) j = 0 :=
        fun j hj => hc_ne j (by rintro rfl; exact hj ha_l)
      have hc_L : ∀ j : Fin d, j ∈ L' → ((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) j = 0 :=
        fun j hj => hc_ne j (by rintro rfl; exact haL' hj)
      have hcm_off : ∀ j : Fin d, j ∉ l →
          (-((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ))) j = 0 := by
        intro j hj
        show -(((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) j) = 0
        rw [hc_off j hj, neg_zero]
      have hcm_L : ∀ j : Fin d, j ∈ L' →
          (-((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ))) j = 0 := by
        intro j hj
        show -(((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) j) = 0
        rw [hc_L j hj, neg_zero]
      have hcomb : ∀ (ε : Fin d → ℝ), (∀ j : Fin d, j ≠ a → ε j = 0) →
          (ε a = 0 ∨ ε a = h a / 2 ∨ ε a = -(h a / 2)) →
          (∀ j : Fin d, |(δ + ε) j| ≤ |h j| / 2) ∧ (∀ j : Fin d, j ∉ l → (δ + ε) j = 0) ∧
            (∀ j : Fin d, j ∈ L' → (δ + ε) j = 0) := by
        intro ε hε0 hεa
        have hεbox : |ε a| ≤ |h a| / 2 := by
          rcases hεa with h0 | h0 | h0
          · rw [h0, abs_zero]; positivity
          · rw [h0, abs_div]; norm_num
          · rw [h0, abs_neg, abs_div]; norm_num
        refine ⟨?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = a
          · have hval : (δ + ε) j = ε j := by
              show δ j + ε j = ε j
              rw [hj, hδa, zero_add]
            have hbox' : |ε j| ≤ |h j| / 2 := by
              rw [hj]
              exact hεbox
            rw [hval]
            exact hbox'
          · have hval : (δ + ε) j = δ j := by
              show δ j + ε j = δ j
              rw [hε0 j hj, add_zero]
            rw [hval]
            exact hδbox j
        · intro j hj
          have hja : j ≠ a := by rintro rfl; exact hj ha_l
          show δ j + ε j = 0
          rw [hδout j hj, hε0 j hja, zero_add]
        · intro j hj
          have hja : j ≠ a := by rintro rfl; exact haL' hj
          show δ j + ε j = 0
          rw [hδL' j hj, hε0 j hja, zero_add]
      have hcombc := hcomb ((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) hc_ne (Or.inr (Or.inl hc_a))
      have hcombm : (∀ j : Fin d, |(δ + -((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ))) j| ≤ |h j| / 2) ∧
          (∀ j : Fin d, j ∉ l → (δ + -((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ))) j = 0) ∧
          (∀ j : Fin d, j ∈ L' → (δ + -((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ))) j = 0) :=
        hcomb (-((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)))
          (fun j hj => by
            show -(((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) j) = 0
            rw [hc_ne j hj, neg_zero])
          (Or.inr (Or.inr (by
            show -(((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) a) = -(h a / 2)
            rw [hc_a])))
      have hregδ : ContDiffWithinAt ℝ n (Statlib.Imported.IntermediateMixed.iterHolderDelta h L' u) s (y + δ) := by
        have h := statopia_math_node_3657822579_995e5e36 d hd h n V l hl y hint L' δ u hnd' hsub'
          hδbox hδout hδL' hreg 0 (fun j => by simpa using hδbox j) (fun j _ => rfl) (fun j _ => rfl)
        simpa using h
      have hregp : ContDiffWithinAt ℝ n (Statlib.Imported.IntermediateMixed.iterHolderDelta h L' u) s
          ((y + δ) + (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) :=
        statopia_math_node_3657822579_995e5e36 d hd h n V l hl y hint L' δ u hnd' hsub'
          hδbox hδout hδL' hreg ((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) hcombc.1 hc_off hc_L
      have hregm : ContDiffWithinAt ℝ n (Statlib.Imported.IntermediateMixed.iterHolderDelta h L' u) s
          ((y + δ) - (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) := by
        have h := statopia_math_node_3657822579_995e5e36 d hd h n V l hl y hint L' δ u hnd' hsub'
          hδbox hδout hδL' hreg (-((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ))) hcombm.1 hcm_off hcm_L
        simpa [sub_eq_add_neg] using h
      have hintp : 0 < ((y + δ) + (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) a ∧
          ((y + δ) + (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) a < 1 := by
        have h := hint (δ + (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ))
          (fun j _ => hcombc.1 j) hcombc.2.1 a (Or.inl ha_l)
        rw [← add_assoc] at h
        exact h
      have hintm : 0 < ((y + δ) - (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) a ∧
          ((y + δ) - (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) a < 1 := by
        have h := hint (δ + -((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)))
          (fun j _ => hcombm.1 j) hcombm.2.1 a (Or.inl ha_l)
        rw [← add_assoc] at h
        simpa [sub_eq_add_neg] using h
      have hz : y + δ ∈ s := by
        rw [hs]
        exact hbox δ (fun j _ => hδbox j) hδout
      have hkey := statopia_math_node_3306475581_8ab3062d d hd h n V (Statlib.Imported.IntermediateMixed.iterHolderDelta h L' u) a (y + δ)
        hconv hz hregδ hregm hregp hintm.1 hintm.2 hintp.1 hintp.2
      have hfold : Statlib.Imported.IntermediateMixed.iterHolderDelta h (a :: L') u = Statlib.Imported.IntermediateMixed.holderDelta h a (Statlib.Imported.IntermediateMixed.iterHolderDelta h L' u) := rfl
      have hfold' : ∀ F : (Fin d → ℝ) → ℝ,
          Statlib.Imported.IntermediateMixed.iterHolderDelta h (a :: L') F = Statlib.Imported.IntermediateMixed.holderDelta h a (Statlib.Imported.IntermediateMixed.iterHolderDelta h L' F) := fun F => rfl
      constructor
      · have h0 := (ih δ u hnd' hsub' hδbox hδout hδL' hreg).1
        have hm := (ih (δ + -((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ))) u hnd' hsub'
          hcombm.1 hcombm.2.1 hcombm.2.2 hreg).1
        have hp := (ih (δ + (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) u hnd' hsub'
          hcombc.1 hcombc.2.1 hcombc.2.2 hreg).1
        have h0' : (iteratedFDerivWithin ℝ n (Statlib.Imported.IntermediateMixed.iterHolderDelta h L' u) (Statlib.Imported.IntermediateMixed.unitCube d) (y + δ))
              (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ))
            = Statlib.Imported.IntermediateMixed.iterHolderDelta h L' (fun w => (iteratedFDerivWithin ℝ n u (Statlib.Imported.IntermediateMixed.unitCube d) w)
                (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ))) (y + δ) := by
          simpa only [hs, hD] using h0
        have hm' : (iteratedFDerivWithin ℝ n (Statlib.Imported.IntermediateMixed.iterHolderDelta h L' u) (Statlib.Imported.IntermediateMixed.unitCube d)
              (y + (δ + -((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)))))
              (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ))
            = Statlib.Imported.IntermediateMixed.iterHolderDelta h L' (fun w => (iteratedFDerivWithin ℝ n u (Statlib.Imported.IntermediateMixed.unitCube d) w)
                (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ)))
              (y + (δ + -((h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ)))) := by
          simpa only [hs, hD] using hm
        have hp' : (iteratedFDerivWithin ℝ n (Statlib.Imported.IntermediateMixed.iterHolderDelta h L' u) (Statlib.Imported.IntermediateMixed.unitCube d)
              (y + (δ + (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ))))
              (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ))
            = Statlib.Imported.IntermediateMixed.iterHolderDelta h L' (fun w => (iteratedFDerivWithin ℝ n u (Statlib.Imported.IntermediateMixed.unitCube d) w)
                (fun i : Fin n => (Pi.single (V i) (1 : ℝ) : Fin d → ℝ)))
              (y + (δ + (h a / 2) • (Pi.single a (1 : ℝ) : Fin d → ℝ))) := by
          simpa only [hs, hD] using hp
        rw [hfold, hfold']
        simp only [hs, hD]
        rw [hkey]
        simp only [Statlib.Imported.IntermediateMixed.holderDelta, sub_eq_add_neg, add_assoc]
        rw [h0', hm', hp']
      · intro v hv hv0 hvL
        exact statopia_math_node_3657822579_995e5e36 d hd h n V l hl y hint (a :: L') δ u hndC hsub
          hδbox hδout hδL hreg v hv hv0 hvL
  have hz0 : ∀ j : Fin d, |(0 : Fin d → ℝ) j| ≤ |h j| / 2 := by
    intro j
    show |(0 : ℝ)| ≤ |h j| / 2
    rw [abs_zero]
    positivity
  simpa using (main l (0 : Fin d → ℝ) g hl (fun k hk => hk) hz0
    (fun j _ => rfl) (fun j _ => rfl) hg0).1
  /- @proof-region region.target-node.session.6faec9fc27170ca8 end -/

end Statlib.Imported
end

