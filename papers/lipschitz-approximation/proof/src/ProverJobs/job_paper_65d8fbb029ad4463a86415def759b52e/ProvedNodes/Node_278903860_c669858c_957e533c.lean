import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_2153002768_edcfb764_fa033f4c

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
theorem statopia_math_node_278903860_c669858c : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s) (B : ℝ) (hB : 0 ≤ B)
    (f : (Fin d → ℝ) → ℝ) (hf : Statlib.Imported.IntermediateMixed.MemHolderWithin d s B f)
    (w : Fin d → ℕ) (ell : Fin d)
    (hw : (∑ k : Fin d, w k) + 1 ≤ Statlib.Imported.IntermediateMixed.smoothOrder s)
    (y y' : Fin d → ℝ) (hy : y ∈ Statlib.Imported.IntermediateMixed.unitCube d) (hy' : y' ∈ Statlib.Imported.IntermediateMixed.unitCube d)
    (t : ℝ)
    (hshift : y' = y + t • (Pi.single ell (1 : ℝ) : Fin d → ℝ)),
    |Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f y' - Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f y| ≤ B * |t| := by
  /- @proof-region region.target-node.session.9db2320a4e71c200 begin -/
  intro d hd s hs B hB f hf w ell hw y y' hy hy' t hshift
  classical
  obtain ⟨hfC, hfB, hfH⟩ := hf
  have hsum : ∑ i, (w + (Pi.single ell (1 : ℕ) : Fin d → ℕ)) i = ∑ i, w i + 1 := by
    have hsingle : ∑ i, (Pi.single ell (1 : ℕ) : Fin d → ℕ) i = 1 := by
      have hpt : ∀ i, (Pi.single ell (1 : ℕ) : Fin d → ℕ) i = if i = ell then 1 else 0 := by
        intro i
        by_cases h : i = ell
        · subst h
          simp
        · rw [if_neg h]
          simp [Ne.symm h]
      simp only [hpt]
      simp
    simp only [Pi.add_apply, Finset.sum_add_distrib, hsingle]
  have hseg : ∀ σ ∈ Set.Icc (min 0 t) (max 0 t),
      y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ) ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
    intro σ hσ
    obtain ⟨hσ1, hσ2⟩ := hσ
    have hyc : ∀ i : Fin d, 0 ≤ y i ∧ y i ≤ 1 := by
      have h := hy
      rw [Statlib.Imported.IntermediateMixed.unitCube, Set.mem_Icc, Pi.le_def] at h
      intro i
      exact ⟨h.1 i, h.2 i⟩
    have hyc' : ∀ i : Fin d, 0 ≤ y' i ∧ y' i ≤ 1 := by
      have h := hy'
      rw [Statlib.Imported.IntermediateMixed.unitCube, Set.mem_Icc, Pi.le_def] at h
      intro i
      exact ⟨h.1 i, h.2 i⟩
    have hell : y' ell = y ell + t := by
      rw [hshift]
      simp [smul_eq_mul]
    have hb1 : (0 : ℝ) ≤ y ell := (hyc ell).1
    have hb2 : y ell ≤ 1 := (hyc ell).2
    have hb3 : (0 : ℝ) ≤ y ell + t := hell ▸ (hyc' ell).1
    have hb4 : y ell + t ≤ 1 := hell ▸ (hyc' ell).2
    have key : ∀ i : Fin d, 0 ≤ (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) i ∧
        (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) i ≤ 1 := by
      intro i
      by_cases hi : i = ell
      · have hval : (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) i = y ell + σ := by
          rw [hi]
          simp [smul_eq_mul]
        rw [hval]
        rcases le_total 0 t with h | h
        · rw [min_eq_left h] at hσ1
          rw [max_eq_right h] at hσ2
          exact ⟨by linarith, by linarith⟩
        · rw [min_eq_right h] at hσ1
          rw [max_eq_left h] at hσ2
          exact ⟨by linarith, by linarith⟩
      · have hval : (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)) i = y i := by
          simp [smul_eq_mul, Ne.symm hi]
        rw [hval]
        exact hyc i
    rw [Statlib.Imported.IntermediateMixed.unitCube, Set.mem_Icc, Pi.le_def]
    exact ⟨fun i => (key i).1, fun i => (key i).2⟩
  have hbdd : ∀ σ ∈ Set.Icc (min 0 t) (max 0 t),
      |Statlib.Imported.IntermediateMixed.mixedPartialWithin d (w + Pi.single ell (1 : ℕ)) f
        (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ))| ≤ B := by
    intro σ hσ
    exact hfB _ (by rw [hsum]; exact hw) _ (hseg σ hσ)
  have hfin : (∀ σ ∈ Set.Icc (min 0 t) (max 0 t),
      HasDerivWithinAt
        (fun τ : ℝ => Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f (y + τ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
        (Statlib.Imported.IntermediateMixed.mixedPartialWithin d (w + Pi.single ell (1 : ℕ)) f
          (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ)))
        (Set.Icc (min 0 t) (max 0 t)) σ) →
      |Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f y' - Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f y| ≤ B * |t| := by
    intro hD
    have hconv : Convex ℝ (Set.Icc (min 0 t) (max 0 t)) := convex_Icc _ _
    have h0 : (0 : ℝ) ∈ Set.Icc (min 0 t) (max 0 t) := ⟨min_le_left _ _, le_max_left _ _⟩
    have ht : t ∈ Set.Icc (min 0 t) (max 0 t) := ⟨min_le_right _ _, le_max_right _ _⟩
    have hb' : ∀ σ ∈ Set.Icc (min 0 t) (max 0 t),
        ‖Statlib.Imported.IntermediateMixed.mixedPartialWithin d (w + Pi.single ell (1 : ℕ)) f
          (y + σ • (Pi.single ell (1 : ℝ) : Fin d → ℝ))‖ ≤ B := by
      intro σ hσ
      simpa [Real.norm_eq_abs] using hbdd σ hσ
    have hmain := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hb' hconv h0 ht
    have h1 : (fun τ : ℝ => Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f (y + τ • (Pi.single ell (1 : ℝ) : Fin d → ℝ))) t
        = Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f y' := by
      simp [hshift]
    have h2 : (fun τ : ℝ => Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f (y + τ • (Pi.single ell (1 : ℝ) : Fin d → ℝ))) 0
        = Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f y := by
      simp
    simp only [h1, h2, sub_zero, Real.norm_eq_abs] at hmain
    exact hmain
  refine hfin ?_
  intro σ hσ
  exact statopia_math_node_2153002768_edcfb764 d (Statlib.Imported.IntermediateMixed.smoothOrder s) f w ell y t hfC hw hseg σ hσ
  /- @proof-region region.target-node.session.9db2320a4e71c200 end -/

end Statlib.Imported
end

