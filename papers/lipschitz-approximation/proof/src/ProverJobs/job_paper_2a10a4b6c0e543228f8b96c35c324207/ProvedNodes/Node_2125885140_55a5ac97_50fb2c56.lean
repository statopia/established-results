import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_487749064_81c77d0c_82621646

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
theorem statopia_math_node_2125885140_55a5ac97 : ∀ (d : ℕ) (s : ℝ) (f : (Fin d → ℝ) → ℝ) (A : Finset (Fin d)) (eps : Fin d → ℝ)
    (heps : ∀ k : Fin d, 0 ≤ eps k ∧ eps k ≤ 1)
    (e : {k : Fin d // k ∈ A} ≃ Fin A.card)
    (hf : ContDiffOn ℝ ((smoothOrder s : ℕ∞) : WithTop ℕ∞) f (unitCube d)),
    (∀ w : Fin A.card → ℕ,
        (∑ k : Fin d, (if hk : k ∈ A then w (e ⟨k, hk⟩) else 0)) = ∑ i : Fin A.card, w i) ∧
      (∀ w : Fin A.card → ℕ, (∑ i : Fin A.card, w i) ≤ smoothOrder s →
        ∀ y : Fin A.card → ℝ, y ∈ unitCube A.card →
          mixedPartial A.card w
              (fun z : Fin A.card → ℝ =>
                f (fun k : Fin d => if hk : k ∈ A then z (e ⟨k, hk⟩) else eps k)) y
            = mixedPartial d
                (fun k : Fin d => if hk : k ∈ A then w (e ⟨k, hk⟩) else 0) f
                (fun k : Fin d => if hk : k ∈ A then y (e ⟨k, hk⟩) else eps k)) := by
  /- @proof-region region.target-node.session.7b66e959eba25f3a begin -/
  intro d s f A eps hε e hf
  constructor
  · intro w
    have hzero : (∑ x ∈ Aᶜ, (if hx : x ∈ A then w (e ⟨x, hx⟩) else 0)) = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      rw [Finset.mem_compl] at hx
      simp [hx]
    have step1 : (∑ k : Fin d, (if hk : k ∈ A then w (e ⟨k, hk⟩) else 0))
        = ∑ k ∈ A, (if hk : k ∈ A then w (e ⟨k, hk⟩) else 0) := by
      have h := Finset.sum_add_sum_compl (s := A)
        (f := fun k : Fin d => (if hk : k ∈ A then w (e ⟨k, hk⟩) else 0))
      rw [hzero, add_zero] at h
      exact h.symm
    have step2 : (∑ k ∈ A, (if hk : k ∈ A then w (e ⟨k, hk⟩) else 0))
        = ∑ x ∈ A.attach, w (e x) := by
      refine (Finset.sum_attach (s := A)
        (f := fun k : Fin d => (if hk : k ∈ A then w (e ⟨k, hk⟩) else 0))).symm.trans ?_
      exact Finset.sum_congr rfl (fun x _ => dif_pos x.2)
    have step3 : (∑ x ∈ A.attach, w (e x)) = ∑ i : Fin A.card, w i := by
      rw [← Finset.univ_eq_attach]
      exact (Fintype.sum_equiv e.symm (fun i => w i) (fun x => w (e x))
        (fun i => by show w i = w (e (e.symm i)); rw [Equiv.apply_symm_apply])).symm
    exact step1.trans (step2.trans step3)
  · intro w hw y hy
    obtain ⟨hmlen, hdir⟩ := statopia_math_node_487749064_81c77d0c d
    have hcube_mem : ∀ (m : ℕ) (z : Fin m → ℝ), (z ∈ unitCube m ↔ ∀ i, z i ∈ Set.Icc (0:ℝ) 1) := by
      intro m z
      simp only [unitCube, Set.mem_Icc, Pi.le_def]
      exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
    let Φ : (Fin A.card → ℝ) → (Fin d → ℝ) := fun z k => if hk : k ∈ A then z (e ⟨k, hk⟩) else 0
    have hΦadd : ∀ p q : Fin A.card → ℝ, Φ (p + q) = Φ p + Φ q := by
      intro p q; funext k; by_cases hk : k ∈ A <;> simp [Φ, hk]
    have hΦsmul : ∀ (a : ℝ) (p : Fin A.card → ℝ), Φ (a • p) = a • Φ p := by
      intro a p; funext k; by_cases hk : k ∈ A <;> simp [Φ, hk]
    let fL : (Fin A.card → ℝ) →ₗ[ℝ] (Fin d → ℝ) := { toFun := Φ, map_add' := hΦadd, map_smul' := hΦsmul }
    let L : (Fin A.card → ℝ) →L[ℝ] (Fin d → ℝ) := fL.toContinuousLinearMap
    have hLapp : ∀ z, L z = Φ z := fun z => rfl
    let c : Fin d → ℝ := fun k => if hk : k ∈ A then 0 else eps k
    let S : Set (Fin d → ℝ) := {z | c + z ∈ unitCube d}
    have hcapp : ∀ z : Fin A.card → ℝ,
        c + L z = fun k : Fin d => if hk : k ∈ A then z (e ⟨k, hk⟩) else eps k := by
      intro z; funext k
      simp only [hLapp z, Φ, c, Pi.add_apply]
      by_cases hk : k ∈ A <;> simp [hk]
    have hιmem : ∀ z : Fin A.card → ℝ,
        (c + L z ∈ unitCube d ↔ ∀ i : Fin A.card, z i ∈ Set.Icc (0:ℝ) 1) := by
      intro z
      simp only [hcapp z, hcube_mem]
      constructor
      · intro h i
        have hk : (e.symm i).1 ∈ A := (e.symm i).2
        have hki := h (e.symm i).1
        rw [dif_pos hk] at hki
        have hE : e ⟨(e.symm i).1, hk⟩ = i := Equiv.apply_symm_apply e i
        rw [hE] at hki
        exact hki
      · intro h k
        by_cases hk : k ∈ A
        · rw [dif_pos hk]
          exact h (e ⟨k, hk⟩)
        · rw [dif_neg hk]
          exact hε k
    have hLSmaps : L ⁻¹' S = unitCube A.card := by
      ext z
      rw [Set.mem_preimage]
      show c + L z ∈ unitCube d ↔ z ∈ unitCube A.card
      rw [hιmem z, hcube_mem]
    have hSbox : S = Set.pi Set.univ (fun k : Fin d => Set.Icc (-c k) (1 - c k)) := by
      ext z
      rw [Set.mem_pi]
      show c + z ∈ unitCube d ↔ ∀ i ∈ Set.univ, z i ∈ Set.Icc (-c i) (1 - c i)
      rw [hcube_mem]
      simp only [Set.mem_univ, true_implies]
      constructor
      · intro h i
        have h1 := (h i).1
        have h2 := (h i).2
        simp only [Pi.add_apply] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · intro h i
        have h1 := (h i).1
        have h2 := (h i).2
        simp only [Pi.add_apply]
        exact ⟨by linarith, by linarith⟩
    have hSuniq : UniqueDiffOn ℝ S := by
      rw [hSbox]
      exact UniqueDiffOn.pi (I := Set.univ) (fun k _ => uniqueDiffOn_Icc (by linarith))
    have hcubeA : unitCube A.card = Set.pi Set.univ (fun _ : Fin A.card => Set.Icc (0:ℝ) 1) := by
      ext z
      rw [hcube_mem, Set.mem_pi]
      simp
    have hcubeU : UniqueDiffOn ℝ (unitCube A.card) := by
      rw [hcubeA]
      exact UniqueDiffOn.pi (I := Set.univ) (fun k _ => uniqueDiffOn_Icc (by norm_num))
    have hshift : iteratedFDerivWithin ℝ (multiIndexList w).length (fun z : Fin d → ℝ => f (c + z)) S (L y)
        = iteratedFDerivWithin ℝ (multiIndexList w).length f (unitCube d) (c + L y) := by
      rw [iteratedFDerivWithin_comp_add_left (multiIndexList w).length c (L y)]
      congr 1
      first
        | change (fun z : Fin d → ℝ => c + z) '' S = unitCube d
        | change (fun z : Fin d → ℝ => z + c) '' S = unitCube d
      ext u
      rw [Set.mem_image]
      constructor
      · rintro ⟨z, hz, hzu⟩
        first | simpa [hzu] using hz | simpa [← hzu] using hz
      · intro hu
        refine ⟨u - c, ?_, ?_⟩
        · show c + (u - c) ∈ unitCube d
          rw [show c + (u - c) = u from by abel]
          exact hu
        · abel
    have hFdiff : ContDiffOn ℝ ((smoothOrder s : ℕ∞) : WithTop ℕ∞) (fun z : Fin d → ℝ => f (c + z)) S := by
      have hcd : ContDiffOn ℝ ((smoothOrder s : ℕ∞) : WithTop ℕ∞) (fun z : Fin d → ℝ => c + z) S :=
        (contDiff_const.add contDiff_id).contDiffOn
      exact hf.comp hcd (fun z hz => hz)
    have hιy : (fun k : Fin d => if hk : k ∈ A then y (e ⟨k, hk⟩) else eps k) ∈ unitCube d := by
      rw [hcube_mem]
      intro k
      by_cases hk : k ∈ A
      · rw [dif_pos hk, hcube_mem] at *
        exact hy (e ⟨k, hk⟩)
      · rw [dif_neg hk]
        exact hε k
    have hLy : L y ∈ S := by
      show c + L y ∈ unitCube d
      rw [hcapp y]
      exact hιy
    have hik : ((multiIndexList w).length : WithTop ℕ∞) ≤ ((smoothOrder s : ℕ∞) : WithTop ℕ∞) := by
      rw [hmlen A.card w]
      exact_mod_cast hw
    have hLsing : ∀ j : Fin A.card, L (Pi.single j (1:ℝ)) = Pi.single ((e.symm j).1) (1:ℝ) := by
      intro j
      funext k
      rw [hLapp]
      simp only [Φ]
      by_cases hk : k ∈ A
      · rw [dif_pos hk, Pi.single_apply, Pi.single_apply]
        have hiff : (e ⟨k, hk⟩ = j) ↔ (k = (e.symm j).1) := by
          constructor
          · intro h
            have h3 : e.symm (e ⟨k, hk⟩) = ⟨k, hk⟩ := Equiv.symm_apply_apply e ⟨k, hk⟩
            rw [h] at h3
            exact congrArg Subtype.val h3.symm
          · intro h
            have h4 : (⟨k, hk⟩ : {k // k ∈ A}) = e.symm j := Subtype.ext h
            rw [h4]
            exact Equiv.apply_symm_apply e j
        by_cases h1 : e ⟨k, hk⟩ = j
        · rw [if_pos h1, if_pos (hiff.mp h1)]
        · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h))]
      · rw [dif_neg hk, Pi.single_apply]
        have h2 : k ≠ (e.symm j).1 := by
          intro h
          apply hk
          have hp := (e.symm j).2
          rwa [← h] at hp
        rw [if_neg h2]
    have hval : mixedPartial A.card w
        (fun z : Fin A.card → ℝ => f (fun k : Fin d => if hk : k ∈ A then z (e ⟨k, hk⟩) else eps k)) y
        = (iteratedFDerivWithin ℝ (multiIndexList w).length f (unitCube d) (c + L y))
            (fun i => (Pi.single ((e.symm ((multiIndexList w).get i)).1) (1:ℝ) : Fin d → ℝ)) := by
      have hcr := ContinuousLinearMap.iteratedFDerivWithin_comp_right (g := L) (s := S)
        (f := fun z : Fin d → ℝ => f (c + z)) (n := ((smoothOrder s : ℕ∞) : WithTop ℕ∞))
        hFdiff hSuniq (by rw [hLSmaps]; exact hcubeU) (x := y) hLy
        (i := (multiIndexList w).length) hik
      rw [hLSmaps, hshift] at hcr
      have hcomp : (fun z : Fin A.card → ℝ => f (fun k : Fin d => if hk : k ∈ A then z (e ⟨k, hk⟩) else eps k))
          = ((fun z : Fin d → ℝ => f (c + z)) ∘ L) := by
        funext z
        rw [Function.comp_apply, hcapp z]
      simp only [mixedPartial]
      rw [hcomp, hcr]
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hLsing]
    have hdir' := hdir (((smoothOrder s : ℕ∞) : WithTop ℕ∞)) f hf A e w hik (c + L y) hLy
    rw [hcapp y] at hdir'
    rw [hval, hcapp y]
    exact hdir'
  /- @proof-region region.target-node.session.7b66e959eba25f3a end -/

end

end Statlib.Imported

