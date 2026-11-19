import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2125885140_55a5ac97_50fb2c56
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_1a93333bc93e46888abb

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
theorem statopia_math_node_1849803667_1f733e00 : ∀ (d : ℕ) (s B : ℝ) (f : (Fin d → ℝ) → ℝ) (A : Finset (Fin d)) (eps : Fin d → ℝ)
    (heps : ∀ k : Fin d, 0 ≤ eps k ∧ eps k ≤ 1)
    (e : {k : Fin d // k ∈ A} ≃ Fin A.card)
    (hf : ContDiffOn ℝ ((smoothOrder s : ℕ∞) : WithTop ℕ∞) f (unitCube d) ∧
      (∀ w : Fin d → ℕ, (∑ j : Fin d, w j) ≤ smoothOrder s →
        ∀ x ∈ unitCube d, |mixedPartial d w f x| ≤ B) ∧
      (∀ w : Fin d → ℕ, (∑ j : Fin d, w j) = smoothOrder s →
        ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, x ≠ y →
          |mixedPartial d w f x - mixedPartial d w f y| ≤
            B * Real.rpow (euclidNorm (x - y)) (s - (smoothOrder s : ℝ)))),
    ContDiffOn ℝ ((smoothOrder s : ℕ∞) : WithTop ℕ∞)
        (fun y : Fin A.card → ℝ =>
          f (fun k : Fin d => if hk : k ∈ A then y (e ⟨k, hk⟩) else eps k))
        (unitCube A.card) ∧
      (∀ w : Fin A.card → ℕ, (∑ j : Fin A.card, w j) ≤ smoothOrder s →
        ∀ y ∈ unitCube A.card,
          |mixedPartial A.card w
            (fun z : Fin A.card → ℝ =>
              f (fun k : Fin d => if hk : k ∈ A then z (e ⟨k, hk⟩) else eps k)) y| ≤ B) ∧
      (∀ w : Fin A.card → ℕ, (∑ j : Fin A.card, w j) = smoothOrder s →
        ∀ x ∈ unitCube A.card, ∀ y ∈ unitCube A.card, x ≠ y →
          |mixedPartial A.card w
              (fun z : Fin A.card → ℝ =>
                f (fun k : Fin d => if hk : k ∈ A then z (e ⟨k, hk⟩) else eps k)) x -
            mixedPartial A.card w
              (fun z : Fin A.card → ℝ =>
                f (fun k : Fin d => if hk : k ∈ A then z (e ⟨k, hk⟩) else eps k)) y| ≤
          B * Real.rpow (euclidNorm (x - y)) (s - (smoothOrder s : ℝ))) := by
  /- @proof-region region.target-node.session.6269a4fc8f9fc9fd begin -/
  intro d s B f A eps heps e hf
  classical
  obtain ⟨hf1, hf2, hf3⟩ := hf
  set c : Fin d → ℝ := fun k => if hk : k ∈ A then 0 else eps k with hc
  set L : (Fin A.card → ℝ) →L[ℝ] (Fin d → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y k => if hk : k ∈ A then y (e ⟨k, hk⟩) else 0
        map_add' := by
          intro y z
          funext k
          by_cases hk : k ∈ A <;> simp [hk]
        map_smul' := by
          intro a y
          funext k
          by_cases hk : k ∈ A <;> simp [hk] } with hL
  have hcapp : ∀ k : Fin d, c k = if hk : k ∈ A then 0 else eps k := by
    intro k
    rw [hc]
  have hLapp : ∀ (y : Fin A.card → ℝ) (k : Fin d),
      L y k = if hk : k ∈ A then y (e ⟨k, hk⟩) else 0 := by
    intro y k
    rw [hL, LinearMap.coe_toContinuousLinearMap']
    rfl
  have hLmap : ∀ y : Fin A.card → ℝ,
      (fun k : Fin d => if hk : k ∈ A then y (e ⟨k, hk⟩) else eps k) = c + L y := by
    intro y
    funext k
    simp only [Pi.add_apply]
    by_cases hk : k ∈ A <;> simp [hk, hLapp, hcapp]
  have hιdiff : ∀ n : WithTop ℕ∞, ContDiff ℝ n (fun y : Fin A.card → ℝ => c + L y) := by
    intro n
    have h1 : ContDiff ℝ n (fun z : Fin d → ℝ => c + z) := by
      simpa [Pi.add_apply] using
        (contDiff_const.add contDiff_id :
          ContDiff ℝ n ((fun _ : Fin d → ℝ => c) + id))
    simpa [Function.comp, Pi.add_apply] using h1.comp_continuousLinearMap (g := L)

  have hmaps : Set.MapsTo (fun y : Fin A.card → ℝ => c + L y) (unitCube A.card) (unitCube d) := by
    intro y hy
    simp only [unitCube, Set.mem_Icc] at hy ⊢
    have key : ∀ k : Fin d, (c + L y) k
        = (if hk : k ∈ A then y (e ⟨k, hk⟩) else eps k) := by
      intro k
      exact congrFun (hLmap y).symm k
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rw [key k]
      split_ifs with hk
      · exact hy.1 (e ⟨k, hk⟩)
      · exact (heps k).1
    · rw [key k]
      split_ifs with hk
      · exact hy.2 (e ⟨k, hk⟩)
      · exact (heps k).2
  have hkey := statopia_math_node_2125885140_55a5ac97 d s f A eps heps e hf1

  refine ⟨?_, ?_, ?_⟩
  · have hfeq : (fun y : Fin A.card → ℝ => f (c + L y))
        = (fun y : Fin A.card → ℝ =>
            f (fun k : Fin d => if hk : k ∈ A then y (e ⟨k, hk⟩) else eps k)) := by
      funext y
      exact congrArg f (hLmap y).symm
    rw [← hfeq]
    intro x hx
    exact hf1.comp ((hιdiff _).contDiffOn) hmaps x hx
  · intro w hw y hy
    have hιy : (fun k : Fin d => if hk : k ∈ A then y (e ⟨k, hk⟩) else eps k) ∈ unitCube d := by
      rw [hLmap y]
      exact hmaps hy
    have hsum' : (∑ k : Fin d, (if hk : k ∈ A then w (e ⟨k, hk⟩) else 0)) ≤ smoothOrder s := by
      rw [hkey.1 w]
      exact hw
    rw [hkey.2 w hw y hy]
    exact hf2 _ hsum' _ hιy
  · intro w hw x hx y hy hxy
    have hx' : (fun k : Fin d => if hk : k ∈ A then x (e ⟨k, hk⟩) else eps k) ∈ unitCube d := by
      rw [hLmap x]
      exact hmaps hx
    have hy' : (fun k : Fin d => if hk : k ∈ A then y (e ⟨k, hk⟩) else eps k) ∈ unitCube d := by
      rw [hLmap y]
      exact hmaps hy
    have hle : (∑ i : Fin A.card, w i) ≤ smoothOrder s := hw.le
    have hsum' : (∑ k : Fin d, (if hk : k ∈ A then w (e ⟨k, hk⟩) else 0)) = smoothOrder s := by
      rw [hkey.1 w]
      exact hw
    have hinj : (fun k : Fin d => if hk : k ∈ A then x (e ⟨k, hk⟩) else eps k)
        ≠ (fun k : Fin d => if hk : k ∈ A then y (e ⟨k, hk⟩) else eps k) := by
      intro h
      apply hxy
      funext i
      have hmem : (e.symm i).1 ∈ A := (e.symm i).2
      have h2 := congrFun h ((e.symm i).1)
      simp only [dif_pos hmem] at h2
      have hse : (⟨(e.symm i).1, hmem⟩ : {k // k ∈ A}) = e.symm i := Subtype.ext rfl
      rw [hse, Equiv.apply_symm_apply] at h2
      exact h2
    have hsumreal : ∀ φ : Fin A.card → ℝ,
        (∑ k : Fin d, (if hk : k ∈ A then φ (e ⟨k, hk⟩) else 0)) = ∑ i : Fin A.card, φ i := by
      intro φ
      obtain ⟨g, hgapp⟩ : ∃ g : Fin d → ℝ, ∀ k : Fin d,
          g k = (if hk : k ∈ A then φ (e ⟨k, hk⟩) else 0) :=
        ⟨fun k => if hk : k ∈ A then φ (e ⟨k, hk⟩) else (0 : ℝ), fun k => rfl⟩
      have hG : (∑ k : Fin d, (if hk : k ∈ A then φ (e ⟨k, hk⟩) else (0 : ℝ)))
          = ∑ k : Fin d, g k := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        exact (hgapp k).symm
      have h0 : (∑ k ∈ Aᶜ, g k) = 0 := by
        refine Finset.sum_eq_zero (fun k hk => ?_)
        have hk' : k ∉ A := by simpa using hk
        rw [hgapp k]
        exact dif_neg hk'
      have hA' : (∑ k : Fin d, g k) = ∑ k ∈ A, g k := by
        have h1 := Finset.sum_add_sum_compl A g
        rw [h0, add_zero] at h1
        exact h1.symm
      let emb : Fin A.card ↪ Fin d :=
        ⟨fun i => (e.symm i).1, fun a b hab => e.symm.injective (Subtype.ext hab)⟩
      have hembapp : ∀ i : Fin A.card, emb i = (e.symm i).1 := fun i => rfl
      have hmap : (Finset.univ : Finset (Fin A.card)).map emb = A := by
        ext k
        simp only [Finset.mem_map, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          exact (e.symm i).2
        · intro hk
          exact ⟨e ⟨k, hk⟩, by rw [hembapp]; simp⟩
      have hB : (∑ k ∈ A, g k) = ∑ i : Fin A.card, φ i := by
        have hpt : ∀ i : Fin A.card, g (emb i) = φ i := by
          intro i
          have hmem : emb i ∈ A := (e.symm i).2
          have hse : (⟨emb i, hmem⟩ : {k // k ∈ A}) = e.symm i := Subtype.ext (hembapp i)
          calc g (emb i)
              = (if hk : emb i ∈ A then φ (e ⟨emb i, hk⟩) else (0 : ℝ)) := hgapp _
            _ = φ (e ⟨emb i, hmem⟩) := dif_pos hmem
            _ = φ (e (e.symm i)) := by rw [hse]
            _ = φ i := by rw [Equiv.apply_symm_apply]
        conv_lhs => rw [← hmap]
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl (fun i _ => hpt i)
      exact hG.trans (hA'.trans hB)
    have hl2 : euclidNorm ((fun k : Fin d => if hk : k ∈ A then x (e ⟨k, hk⟩) else eps k)
        - (fun k : Fin d => if hk : k ∈ A then y (e ⟨k, hk⟩) else eps k)) = euclidNorm (x - y) := by
      have hsub : ((fun k : Fin d => if hk : k ∈ A then x (e ⟨k, hk⟩) else eps k)
          - (fun k : Fin d => if hk : k ∈ A then y (e ⟨k, hk⟩) else eps k))
          = fun k : Fin d => if hk : k ∈ A then (x - y) (e ⟨k, hk⟩) else 0 := by
        funext k
        simp only [Pi.sub_apply]
        by_cases hk : k ∈ A <;> simp [hk]
      rw [hsub]
      simp only [euclidNorm]
      have hsq : (∑ k : Fin d, (((if hk : k ∈ A then (x - y) (e ⟨k, hk⟩) else (0 : ℝ))) ^ 2))
          = ∑ i : Fin A.card, (x - y) i ^ 2 := by
        have h1 : (∑ k : Fin d, (((if hk : k ∈ A then (x - y) (e ⟨k, hk⟩) else (0 : ℝ))) ^ 2))
            = ∑ k : Fin d,
                (if hk : k ∈ A then (fun i : Fin A.card => (x - y) i ^ 2) (e ⟨k, hk⟩) else 0) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          by_cases hk : k ∈ A <;> simp [hk]
        rw [h1, hsumreal (fun i : Fin A.card => (x - y) i ^ 2)]
      rw [hsq]
    rw [hkey.2 w hle x hx, hkey.2 w hle y hy]
    have hmain := hf3 (fun k : Fin d => if hk : k ∈ A then w (e ⟨k, hk⟩) else 0) hsum'
      (fun k : Fin d => if hk : k ∈ A then x (e ⟨k, hk⟩) else eps k) hx'
      (fun k : Fin d => if hk : k ∈ A then y (e ⟨k, hk⟩) else eps k) hy' hinj
    simpa only [hl2] using hmain




  /- @proof-region region.target-node.session.6269a4fc8f9fc9fd end -/

end

end Statlib.Imported

