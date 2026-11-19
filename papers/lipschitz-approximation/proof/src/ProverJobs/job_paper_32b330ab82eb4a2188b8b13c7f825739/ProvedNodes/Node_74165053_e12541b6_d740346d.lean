import Lean
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Vocabulary
import ProverJobs.job_paper_32b330ab82eb4a2188b8b13c7f825739.Base

namespace PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739

open scoped BigOperators
open Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported.Net

open scoped BigOperators
open Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_74165053_e12541b6 : ∀ (c : ℝ) (J : Finset (Fin 5))
    (hc2 : c ^ 2 = 1 / 2) (hcpos : 0 ≤ c)
    (hJ : J ∈ admissible
      (!![c, c, 0; -c, -c, 0; c, -c, 0; -c, c, 0; 0, 0, 1] : Matrix (Fin 5) (Fin 3) ℝ)
      (fun _ : Fin 5 => 0)),
    opNorm (fun (i : ↑(Finset.univ : Finset (Fin 2))) (j : ↑J) =>
      (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) i.1 j.1) ≤ 1 := by
  /- @proof-region region.target-node.session.cb0e7cad0945cf60 begin -/
  intro c J hc2 hcpos hJ
  classical
  have hmem : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      ((!![c, c, 0; -c, -c, 0; c, -c, 0; -c, c, 0; 0, 0, 1] : Matrix (Fin 5) (Fin 3) ℝ) i, (0:ℝ)) ≠
      -((!![c, c, 0; -c, -c, 0; c, -c, 0; -c, c, 0; 0, 0, 1] : Matrix (Fin 5) (Fin 3) ℝ) j, (0:ℝ)) := by
    intro i hi j hj hij
    exact hJ i hi j hj hij
  have hW01 : ((!![c, c, 0; -c, -c, 0; c, -c, 0; -c, c, 0; 0, 0, 1] : Matrix (Fin 5) (Fin 3) ℝ) 0)
      = -((!![c, c, 0; -c, -c, 0; c, -c, 0; -c, c, 0; 0, 0, 1] : Matrix (Fin 5) (Fin 3) ℝ) 1) := by
    funext k
    fin_cases k <;> simp
  have hW23 : ((!![c, c, 0; -c, -c, 0; c, -c, 0; -c, c, 0; 0, 0, 1] : Matrix (Fin 5) (Fin 3) ℝ) 2)
      = -((!![c, c, 0; -c, -c, 0; c, -c, 0; -c, c, 0; 0, 0, 1] : Matrix (Fin 5) (Fin 3) ℝ) 3) := by
    funext k
    fin_cases k <;> simp
  have hnot01 : ¬ ((0 : Fin 5) ∈ J ∧ (1 : Fin 5) ∈ J) := by
    rintro ⟨h0, h1⟩
    refine hmem 0 h0 1 h1 (by decide) ?_
    rw [hW01]
    simp
  have hnot23 : ¬ ((2 : Fin 5) ∈ J ∧ (3 : Fin 5) ∈ J) := by
    rintro ⟨h0, h1⟩
    refine hmem 2 h0 3 h1 (by decide) ?_
    rw [hW23]
    simp
  set M : Matrix ↑(Finset.univ : Finset (Fin 2)) ↑J ℝ :=
    (fun i j => (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) i.1 j.1) with hM
  unfold opNorm
  rw [ContinuousLinearMap.opNorm_le_iff (by norm_num : (0:ℝ) ≤ 1)]
  intro x
  rw [LinearMap.coe_toContinuousLinearMap', one_mul]
  have hL : ‖(Matrix.toEuclideanLin M) x‖ ^ 2
      = ∑ i : ↑(Finset.univ : Finset (Fin 2)), (M.mulVec x.ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.ofLp_toEuclideanLin_apply]
    simp
  have hR : ‖x‖ ^ 2 = ∑ j : ↑J, (x.ofLp j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl (fun j _ => by simp)
  have hmain : (∑ i : ↑(Finset.univ : Finset (Fin 2)), (M.mulVec x.ofLp i) ^ 2)
      ≤ ∑ j : ↑J, (x.ofLp j) ^ 2 := by
    let Y : Fin 5 → ℝ := fun k => if h : k ∈ J then x.ofLp ⟨k, h⟩ else 0
    have hYJ : ∀ j : ↑J, Y (j : Fin 5) = x.ofLp j := by
      intro j
      show (if h : (j : Fin 5) ∈ J then x.ofLp ⟨(j : Fin 5), h⟩ else 0) = x.ofLp j
      simp only [dif_pos j.2]
    have hY0 : ∀ k : Fin 5, k ∉ J → Y k = 0 := by
      intro k hk
      show (if h : k ∈ J then x.ofLp ⟨k, h⟩ else 0) = 0
      simp only [dif_neg hk]
    have h01 : Y 0 * Y 1 = 0 := by
      by_cases h0 : (0 : Fin 5) ∈ J
      · by_cases h1 : (1 : Fin 5) ∈ J
        · exact absurd ⟨h0, h1⟩ hnot01
        · rw [hY0 1 h1, mul_zero]
      · rw [hY0 0 h0, zero_mul]
    have h23 : Y 2 * Y 3 = 0 := by
      by_cases h2 : (2 : Fin 5) ∈ J
      · by_cases h3 : (3 : Fin 5) ∈ J
        · exact absurd ⟨h2, h3⟩ hnot23
        · rw [hY0 3 h3, mul_zero]
      · rw [hY0 2 h2, zero_mul]
    have hcoeJ : ∀ f : Fin 5 → ℝ, (∑ j : ↑J, f (j : Fin 5)) = ∑ k ∈ J, f k := by
      intro f
      exact Finset.sum_attach (s := J) (f := f)
    have hfullJ : ∀ f : Fin 5 → ℝ, (∀ k, k ∉ J → f k = 0) →
        (∑ k ∈ J, f k) = ∑ k : Fin 5, f k := by
      intro f hf
      exact Finset.sum_subset (Finset.subset_univ J) (fun k _ hk => hf k hk)
    have hcoe2 : ∀ g : Fin 2 → ℝ,
        (∑ i : ↑(Finset.univ : Finset (Fin 2)), g (i : Fin 2)) = ∑ k : Fin 2, g k := by
      intro g
      exact Finset.sum_attach (s := Finset.univ) (f := g)
    have hsum2 : ∀ g : Fin 2 → ℝ, (∑ k : Fin 2, g k) = g 0 + g 1 := by
      intro g
      have h : (Finset.univ : Finset (Fin 2)) = insert 0 (insert 1 ∅) := by
        ext k
        fin_cases k <;> simp
      rw [h]
      simp [Finset.sum_insert]
    have hsum5 : ∀ g : Fin 5 → ℝ,
        (∑ k : Fin 5, g k) = g 0 + (g 1 + (g 2 + (g 3 + g 4))) := by
      intro g
      have h : (Finset.univ : Finset (Fin 5)) =
          insert 0 (insert 1 (insert 2 (insert 3 (insert 4 ∅)))) := by
        ext k
        fin_cases k <;> simp
      rw [h]
      simp [Finset.sum_insert]
    have hB00 : (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 0 0 = c := rfl
    have hB01 : (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 0 1 = -c := rfl
    have hB02 : (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 0 2 = c := rfl
    have hB03 : (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 0 3 = c := rfl
    have hB04 : (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 0 4 = 0 := rfl
    have hB10 : (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 1 0 = 0 := rfl
    have hB11 : (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 1 1 = 0 := rfl
    have hB12 : (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 1 2 = 0 := rfl
    have hB13 : (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 1 3 = 0 := rfl
    have hB14 : (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 1 4 = 1 := rfl
    have eS : (∑ j : ↑J, (x.ofLp j) ^ 2) =
        Y 0 ^ 2 + (Y 1 ^ 2 + (Y 2 ^ 2 + (Y 3 ^ 2 + Y 4 ^ 2))) := by
      have e1 : (∑ j : ↑J, (x.ofLp j) ^ 2) = ∑ j : ↑J, Y (j : Fin 5) ^ 2 :=
        Finset.sum_congr rfl (fun j _ => by rw [hYJ j])
      have e2 : (∑ j : ↑J, Y (j : Fin 5) ^ 2) = ∑ k ∈ J, Y k ^ 2 :=
        hcoeJ (fun k => Y k ^ 2)
      have e3 : (∑ k ∈ J, Y k ^ 2) = ∑ k : Fin 5, Y k ^ 2 :=
        hfullJ (fun k => Y k ^ 2) (fun k hk => by simp [hY0 k hk])
      rw [e1, e2, e3, hsum5]
    have eT0 : (∑ j : ↑J,
        (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 0 (j : Fin 5) * x.ofLp j)
        = c * Y 0 - c * Y 1 + c * Y 2 + c * Y 3 := by
      have e1 : (∑ j : ↑J,
          (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 0 (j : Fin 5) * x.ofLp j)
          = ∑ j : ↑J,
          (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 0 (j : Fin 5) * Y (j : Fin 5) :=
        Finset.sum_congr rfl (fun j _ => by rw [hYJ j])
      have e2 : (∑ j : ↑J,
          (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 0 (j : Fin 5) * Y (j : Fin 5))
          = ∑ k ∈ J, (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 0 k * Y k :=
        hcoeJ (fun k => (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 0 k * Y k)
      have e3 : (∑ k ∈ J, (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 0 k * Y k)
          = ∑ k : Fin 5, (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 0 k * Y k :=
        hfullJ _ (fun k hk => by rw [hY0 k hk, mul_zero])
      rw [e1, e2, e3, hsum5]
      simp only [hB00, hB01, hB02, hB03, hB04]
      ring
    have eT1 : (∑ j : ↑J,
        (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 1 (j : Fin 5) * x.ofLp j)
        = Y 4 := by
      have e1 : (∑ j : ↑J,
          (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 1 (j : Fin 5) * x.ofLp j)
          = ∑ j : ↑J,
          (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 1 (j : Fin 5) * Y (j : Fin 5) :=
        Finset.sum_congr rfl (fun j _ => by rw [hYJ j])
      have e2 : (∑ j : ↑J,
          (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 1 (j : Fin 5) * Y (j : Fin 5))
          = ∑ k ∈ J, (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 1 k * Y k :=
        hcoeJ (fun k => (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 1 k * Y k)
      have e3 : (∑ k ∈ J, (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 1 k * Y k)
          = ∑ k : Fin 5, (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 1 k * Y k :=
        hfullJ _ (fun k hk => by rw [hY0 k hk, mul_zero])
      rw [e1, e2, e3, hsum5]
      simp only [hB10, hB11, hB12, hB13, hB14]
      ring
    have hmv0 : M.mulVec x.ofLp ⟨0, Finset.mem_univ 0⟩ =
        ∑ j : ↑J, (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 0 (j : Fin 5) * x.ofLp j := by
      rw [hM]
      rfl
    have hmv1 : M.mulVec x.ofLp ⟨1, Finset.mem_univ 1⟩ =
        ∑ j : ↑J, (!![c, -c, c, c, 0; 0, 0, 0, 0, 1] : Matrix (Fin 2) (Fin 5) ℝ) 1 (j : Fin 5) * x.ofLp j := by
      rw [hM]
      rfl
    have hrow : (∑ i : ↑(Finset.univ : Finset (Fin 2)), (M.mulVec x.ofLp i) ^ 2)
        = (M.mulVec x.ofLp ⟨0, Finset.mem_univ 0⟩) ^ 2
          + (M.mulVec x.ofLp ⟨1, Finset.mem_univ 1⟩) ^ 2 := by
      have f1 : (∑ i : ↑(Finset.univ : Finset (Fin 2)), (M.mulVec x.ofLp i) ^ 2)
          = ∑ i : ↑(Finset.univ : Finset (Fin 2)),
            (fun k : Fin 2 => (M.mulVec x.ofLp ⟨k, Finset.mem_univ k⟩) ^ 2) (i : Fin 2) :=
        Finset.sum_congr rfl (fun i _ => rfl)
      have f2 : (∑ i : ↑(Finset.univ : Finset (Fin 2)),
            (fun k : Fin 2 => (M.mulVec x.ofLp ⟨k, Finset.mem_univ k⟩) ^ 2) (i : Fin 2))
          = ∑ k : Fin 2, (M.mulVec x.ofLp ⟨k, Finset.mem_univ k⟩) ^ 2 :=
        hcoe2 (fun k => (M.mulVec x.ofLp ⟨k, Finset.mem_univ k⟩) ^ 2)
      rw [f1, f2, hsum2]
    have hgoal : (M.mulVec x.ofLp ⟨0, Finset.mem_univ 0⟩) ^ 2
          + (M.mulVec x.ofLp ⟨1, Finset.mem_univ 1⟩) ^ 2
        = (c * Y 0 - c * Y 1 + c * Y 2 + c * Y 3) ^ 2 + Y 4 ^ 2 := by
      rw [hmv0, hmv1, eT0, eT1]
    have hkey2 : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
      intro u v
      have h : 2 * (u ^ 2 + v ^ 2) - (u + v) ^ 2 = (u - v) ^ 2 := by ring
      have h2 : (0:ℝ) ≤ (u - v) ^ 2 := sq_nonneg _
      linarith
    have hkey3 : ∀ u v : ℝ, (u - v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
      intro u v
      have h : 2 * (u ^ 2 + v ^ 2) - (u - v) ^ 2 = (u + v) ^ 2 := by ring
      have h2 : (0:ℝ) ≤ (u + v) ^ 2 := sq_nonneg _
      linarith
    have hgen : ∀ u v : ℝ, (c * u + c * v) ^ 2 ≤ u ^ 2 + v ^ 2 := by
      intro u v
      calc (c * u + c * v) ^ 2 = c ^ 2 * (u + v) ^ 2 := by ring
        _ = (1 / 2) * (u + v) ^ 2 := by rw [hc2]
        _ ≤ (1 / 2) * (2 * (u ^ 2 + v ^ 2)) := by linarith [hkey2 u v]
        _ = u ^ 2 + v ^ 2 := by ring
    have hgen' : ∀ u v : ℝ, (c * u - c * v) ^ 2 ≤ u ^ 2 + v ^ 2 := by
      intro u v
      calc (c * u - c * v) ^ 2 = c ^ 2 * (u - v) ^ 2 := by ring
        _ = (1 / 2) * (u - v) ^ 2 := by rw [hc2]
        _ ≤ (1 / 2) * (2 * (u ^ 2 + v ^ 2)) := by linarith [hkey3 u v]
        _ = u ^ 2 + v ^ 2 := by ring
    have key : ∀ a b d e : ℝ, a * b = 0 → d * e = 0 →
        (c * a - c * b + c * d + c * e) ^ 2 ≤ a ^ 2 + b ^ 2 + d ^ 2 + e ^ 2 := by
      intro a b d e hab hde
      rcases mul_eq_zero.mp hab with h | h <;> rcases mul_eq_zero.mp hde with h' | h'
      · rw [h, h']
        calc (c * 0 - c * b + c * 0 + c * e) ^ 2 = (c * e - c * b) ^ 2 := by ring
          _ ≤ e ^ 2 + b ^ 2 := hgen' e b
          _ = 0 ^ 2 + b ^ 2 + 0 ^ 2 + e ^ 2 := by ring
      · rw [h, h']
        calc (c * 0 - c * b + c * d + c * 0) ^ 2 = (c * d - c * b) ^ 2 := by ring
          _ ≤ d ^ 2 + b ^ 2 := hgen' d b
          _ = 0 ^ 2 + b ^ 2 + d ^ 2 + 0 ^ 2 := by ring
      · rw [h, h']
        calc (c * a - c * 0 + c * 0 + c * e) ^ 2 = (c * a + c * e) ^ 2 := by ring
          _ ≤ a ^ 2 + e ^ 2 := hgen a e
          _ = a ^ 2 + 0 ^ 2 + 0 ^ 2 + e ^ 2 := by ring
      · rw [h, h']
        calc (c * a - c * 0 + c * d + c * 0) ^ 2 = (c * a + c * d) ^ 2 := by ring
          _ ≤ a ^ 2 + d ^ 2 := hgen a d
          _ = a ^ 2 + 0 ^ 2 + d ^ 2 + 0 ^ 2 := by ring
    have hk := key (Y 0) (Y 1) (Y 2) (Y 3) h01 h23
    have hfin : (c * Y 0 - c * Y 1 + c * Y 2 + c * Y 3) ^ 2 + Y 4 ^ 2
        ≤ Y 0 ^ 2 + (Y 1 ^ 2 + (Y 2 ^ 2 + (Y 3 ^ 2 + Y 4 ^ 2))) := by
      linarith [hk]
    calc (∑ i : ↑(Finset.univ : Finset (Fin 2)), (M.mulVec x.ofLp i) ^ 2)
        = (M.mulVec x.ofLp ⟨0, Finset.mem_univ 0⟩) ^ 2
          + (M.mulVec x.ofLp ⟨1, Finset.mem_univ 1⟩) ^ 2 := hrow
      _ = (c * Y 0 - c * Y 1 + c * Y 2 + c * Y 3) ^ 2 + Y 4 ^ 2 := hgoal
      _ ≤ Y 0 ^ 2 + (Y 1 ^ 2 + (Y 2 ^ 2 + (Y 3 ^ 2 + Y 4 ^ 2))) := hfin
      _ = ∑ j : ↑J, (x.ofLp j) ^ 2 := eS.symm
  have h2 : ‖(Matrix.toEuclideanLin M) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hL, hR]
    exact hmain
  calc ‖(Matrix.toEuclideanLin M) x‖ = Real.sqrt (‖(Matrix.toEuclideanLin M) x‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖x‖ ^ 2) := Real.sqrt_le_sqrt h2
    _ = ‖x‖ := Real.sqrt_sq (norm_nonneg _)
  /- @proof-region region.target-node.session.cb0e7cad0945cf60 end -/

end Statlib.Imported

