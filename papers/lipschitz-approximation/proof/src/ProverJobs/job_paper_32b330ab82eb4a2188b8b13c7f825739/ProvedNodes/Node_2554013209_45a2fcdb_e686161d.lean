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
theorem statopia_math_node_2554013209_45a2fcdb : ∀ (c t h : ℝ) (hc : 0 ≤ c) (hh : 0 < h)
    (Theta : Net)
    (hD : Theta.D = 1)
    (hp0 : Theta.p 0 = 2) (hp1 : Theta.p 1 = 4) (hp2 : Theta.p 2 = 3)
    (hW0 : ∀ (i : Fin (Theta.p 1)) (j : Fin (Theta.p 0)),
      Theta.W 0 i j =
        if (i : ℕ) = 0 then (if (j : ℕ) = 0 then (1 : ℝ) else 0)
        else if (i : ℕ) = 1 then (if (j : ℕ) = 0 then (0 : ℝ) else 1)
        else if (i : ℕ) = 2 then (if (j : ℕ) = 0 then (0 : ℝ) else c)
        else (if (j : ℕ) = 0 then (0 : ℝ) else -c))
    (hb0 : ∀ i : Fin (Theta.p 1),
      Theta.b 0 i =
        if (i : ℕ) = 0 then (0 : ℝ)
        else if (i : ℕ) = 1 then (0 : ℝ)
        else if (i : ℕ) = 2 then -(c * t)
        else c * t)
    (hW1 : ∀ (i : Fin (Theta.p 2)) (j : Fin (Theta.p 1)),
      Theta.W 1 i j =
        if (i : ℕ) = 0 then (if (j : ℕ) = 0 then (1 : ℝ) else 0)
        else if (i : ℕ) = 1 then
          (if (j : ℕ) = 2 then (-1 : ℝ) else if (j : ℕ) = 3 then (-1 : ℝ) else 0)
        else (if (j : ℕ) = 1 then (1 : ℝ) else 0))
    (hb1 : ∀ i : Fin (Theta.p 2),
      Theta.b 1 i =
        if (i : ℕ) = 0 then (0 : ℝ)
        else if (i : ℕ) = 1 then c * h / 2
        else 0),
    ∀ (H z : ℝ), 0 ≤ H → 0 ≤ z → ∀ i : Fin (Theta.p (Theta.D + 1)),
      (((i : ℕ) = 0 →
          Theta.eval (fun j : Fin (Theta.p 0) => if (j : ℕ) = 0 then H else z) i = H) ∧
        ((i : ℕ) = 1 →
          Theta.eval (fun j : Fin (Theta.p 0) => if (j : ℕ) = 0 then H else z) i =
            c * (h / 2 - relu (z - t) - relu (t - z))) ∧
        ((i : ℕ) = 2 →
          Theta.eval (fun j : Fin (Theta.p 0) => if (j : ℕ) = 0 then H else z) i = z)) := by
  /- @proof-region region.target-node.session.d1dc017fc93cc24b begin -/
  intro c t h hc hh Theta hD hp0 hp1 hp2 hW0 hb0 hW1 hb1 H z hH hz
  cases Theta with
  | mk D p W b =>
  subst hD
  simp only [] at *
  intro i
  have relu_nonneg : ∀ {u : ℝ}, 0 ≤ u → relu u = u := by
    intro u hu
    exact le_antisymm (max_le le_rfl hu) (le_max_left u 0)
  have hrelu_smul : ∀ u : ℝ, relu (c * u) = c * relu u := by
    intro u
    simp only [relu]
    rw [mul_max_of_nonneg (a := c) u 0 hc, mul_zero]
  let k0 : Fin (p 0) := ⟨0, by omega⟩
  let k1 : Fin (p 0) := ⟨1, by omega⟩
  let j0 : Fin (p 1) := ⟨0, by omega⟩
  let j1 : Fin (p 1) := ⟨1, by omega⟩
  let j2 : Fin (p 1) := ⟨2, by omega⟩
  let j3 : Fin (p 1) := ⟨3, by omega⟩
  have hk0 : (k0 : ℕ) = 0 := rfl
  have hk1 : (k1 : ℕ) = 1 := rfl
  have hj0 : (j0 : ℕ) = 0 := rfl
  have hj1 : (j1 : ℕ) = 1 := rfl
  have hj2 : (j2 : ℕ) = 2 := rfl
  have hj3 : (j3 : ℕ) = 3 := rfl
  have hk01 : k0 ≠ k1 := by
    intro hh'; have hv := congrArg Fin.val hh'; rw [hk0, hk1] at hv
    exact absurd hv (by norm_num)
  have h01 : j0 ≠ j1 := by
    intro hh'; have hv := congrArg Fin.val hh'; rw [hj0, hj1] at hv
    exact absurd hv (by norm_num)
  have h02 : j0 ≠ j2 := by
    intro hh'; have hv := congrArg Fin.val hh'; rw [hj0, hj2] at hv
    exact absurd hv (by norm_num)
  have h03 : j0 ≠ j3 := by
    intro hh'; have hv := congrArg Fin.val hh'; rw [hj0, hj3] at hv
    exact absurd hv (by norm_num)
  have h12 : j1 ≠ j2 := by
    intro hh'; have hv := congrArg Fin.val hh'; rw [hj1, hj2] at hv
    exact absurd hv (by norm_num)
  have h13 : j1 ≠ j3 := by
    intro hh'; have hv := congrArg Fin.val hh'; rw [hj1, hj3] at hv
    exact absurd hv (by norm_num)
  have h23 : j2 ≠ j3 := by
    intro hh'; have hv := congrArg Fin.val hh'; rw [hj2, hj3] at hv
    exact absurd hv (by norm_num)
  have sum_two : ∀ f : Fin (p 0) → ℝ, ∑ k, f k = f k0 + f k1 := by
    intro f
    have huniv : (Finset.univ : Finset (Fin (p 0))) = {k0, k1} := by
      ext k
      constructor
      · intro _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hk : (k : ℕ) = 0 ∨ (k : ℕ) = 1 := by have := k.isLt; omega
        rcases hk with h | h
        · left; exact Fin.ext (by rw [h, hk0])
        · right; exact Fin.ext (by rw [h, hk1])
      · intro _; exact Finset.mem_univ k
    rw [huniv, Finset.sum_insert, Finset.sum_singleton]
    intro hmem
    simp only [Finset.mem_singleton] at hmem
    exact hk01 hmem
  have sum_four : ∀ g : Fin (p 1) → ℝ, ∑ j, g j = g j0 + (g j1 + (g j2 + g j3)) := by
    intro g
    have huniv : (Finset.univ : Finset (Fin (p 1))) = {j0, j1, j2, j3} := by
      ext j
      constructor
      · intro _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hk : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 ∨ (j : ℕ) = 3 := by
          have := j.isLt; omega
        rcases hk with h | h | h | h
        · left; exact Fin.ext (by rw [h, hj0])
        · right; left; exact Fin.ext (by rw [h, hj1])
        · right; right; left; exact Fin.ext (by rw [h, hj2])
        · right; right; right; exact Fin.ext (by rw [h, hj3])
      · intro _; exact Finset.mem_univ j
    rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp only [Finset.mem_singleton]
      exact h23
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h12, h13⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h01, h02, h03⟩
  have dot_eq : ∀ {n : ℕ} (v w : Fin n → ℝ), v ⬝ᵥ w = ∑ j, v j * w j := by
    intro n v w
    rfl
  have hhs : hiddenState ⟨1, p, W, b⟩ 1 (fun j : Fin (p 0) => if (j : ℕ) = 0 then H else z)
      = reluVec (W 0 *ᵥ (fun j : Fin (p 0) => if (j : ℕ) = 0 then H else z) + b 0) := rfl
  have h1_0 : hiddenState ⟨1, p, W, b⟩ 1 (fun j : Fin (p 0) => if (j : ℕ) = 0 then H else z) j0 = H := by
    rw [hhs]
    show relu ((W 0 *ᵥ (fun j : Fin (p 0) => if (j : ℕ) = 0 then H else z) + b 0) j0) = H
    have e : (W 0 *ᵥ (fun j : Fin (p 0) => if (j : ℕ) = 0 then H else z) + b 0) j0 = H := by
      simp [Pi.add_apply, Matrix.mulVec, dot_eq, sum_two, hW0, hb0, hk0, hk1, hj0]
    rw [e, relu_nonneg hH]
  have h1_1 : hiddenState ⟨1, p, W, b⟩ 1 (fun j : Fin (p 0) => if (j : ℕ) = 0 then H else z) j1 = z := by
    rw [hhs]
    show relu ((W 0 *ᵥ (fun j : Fin (p 0) => if (j : ℕ) = 0 then H else z) + b 0) j1) = z
    have e : (W 0 *ᵥ (fun j : Fin (p 0) => if (j : ℕ) = 0 then H else z) + b 0) j1 = z := by
      simp [Pi.add_apply, Matrix.mulVec, dot_eq, sum_two, hW0, hb0, hk0, hk1, hj1]
    rw [e, relu_nonneg hz]
  have h1_2 : hiddenState ⟨1, p, W, b⟩ 1 (fun j : Fin (p 0) => if (j : ℕ) = 0 then H else z) j2 = c * relu (z - t) := by
    rw [hhs]
    show relu ((W 0 *ᵥ (fun j : Fin (p 0) => if (j : ℕ) = 0 then H else z) + b 0) j2) = c * relu (z - t)
    have e : (W 0 *ᵥ (fun j : Fin (p 0) => if (j : ℕ) = 0 then H else z) + b 0) j2 = c * (z - t) := by
      simp [Pi.add_apply, Matrix.mulVec, dot_eq, sum_two, hW0, hb0, hk0, hk1, hj2]
      try ring
    rw [e, hrelu_smul (z - t)]
  have h1_3 : hiddenState ⟨1, p, W, b⟩ 1 (fun j : Fin (p 0) => if (j : ℕ) = 0 then H else z) j3 = c * relu (t - z) := by
    rw [hhs]
    show relu ((W 0 *ᵥ (fun j : Fin (p 0) => if (j : ℕ) = 0 then H else z) + b 0) j3) = c * relu (t - z)
    have e : (W 0 *ᵥ (fun j : Fin (p 0) => if (j : ℕ) = 0 then H else z) + b 0) j3 = c * (t - z) := by
      simp [Pi.add_apply, Matrix.mulVec, dot_eq, sum_two, hW0, hb0, hk0, hk1, hj3]
      try ring
    rw [e, hrelu_smul (t - z)]
  refine ⟨?_, ?_, ?_⟩
  · intro hi0
    simp only [eval, Matrix.mulVec, dot_eq, Pi.add_apply]
    rw [sum_four, h1_0, h1_1, h1_2, h1_3]
    simp [hW1, hb1, hi0, hj0, hj1, hj2, hj3]
  · intro hi1
    simp only [eval, Matrix.mulVec, dot_eq, Pi.add_apply]
    rw [sum_four, h1_0, h1_1, h1_2, h1_3]
    simp [hW1, hb1, hi1, hj0, hj1, hj2, hj3]
    try ring
  · intro hi2
    simp only [eval, Matrix.mulVec, dot_eq, Pi.add_apply]
    rw [sum_four, h1_0, h1_1, h1_2, h1_3]
    simp [hW1, hb1, hi2, hj0, hj1, hj2, hj3]
  /- @proof-region region.target-node.session.d1dc017fc93cc24b end -/

end Statlib.Imported

