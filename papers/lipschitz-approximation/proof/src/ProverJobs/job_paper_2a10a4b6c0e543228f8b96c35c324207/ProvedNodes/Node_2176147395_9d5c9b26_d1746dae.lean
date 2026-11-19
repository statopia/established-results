import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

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
theorem statopia_math_node_2176147395_9d5c9b26 : ∀ (d : ℕ) (k : Fin d) (ℓ : ℕ)
    (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) (hy0 : 0 ≤ y k) (hy1 : y k ≤ 1),
    deltaCoord d k ℓ g y =
      ∑ a : Fin (2 ^ ℓ), ∑ ν : Fin 3,
        (weightStep ν *
            max (1 - |(2 : ℝ) ^ (ℓ + 1) * y k - ((2 : ℝ) * (a : ℕ) + 1)|) 0) *
          g (Function.update y k (dyadicMid ℓ (a : ℕ) + shiftStep ν * (hScale ℓ / 2))) := by
  /- @proof-region region.target-node.session.c00607df641db822 begin -/
  intro d k ℓ g y hy0 hy1
  have h2 : (2:ℝ)^(ℓ+1) = 2 * (2:ℝ)^ℓ := by rw [pow_succ]; ring
  have h2p : (2:ℝ)^ℓ ≠ 0 := pow_ne_zero _ (by norm_num)
  have hinv2 : (2:ℝ)⁻¹ = 1/2 := by norm_num
  have hs2 : hScale ℓ = 2 * hScale (ℓ+1) := by
    unfold hScale
    rw [pow_succ, mul_inv_rev, hinv2]
    ring
  have hw0 : weightStep (0:Fin 3) = -(1/2) := by
    simp [weightStep]
    norm_num
  have hw1 : weightStep (1:Fin 3) = 1 := by simp [weightStep]
  have hw2 : weightStep (2:Fin 3) = -(1/2) := by
    simp [weightStep]
    norm_num
  have hsh0 : shiftStep (0:Fin 3) = -1 := by simp [shiftStep]
  have hsh1 : shiftStep (1:Fin 3) = 0 := by simp [shiftStep]
  have hsh2 : shiftStep (2:Fin 3) = 1 := by simp [shiftStep]
  have hmid0 : ∀ a : ℕ, dyadicMid ℓ a + shiftStep (0:Fin 3) * (hScale ℓ / 2) = (a:ℝ) * hScale ℓ := by
    intro a
    unfold dyadicMid
    rw [hsh0]
    ring
  have hmid1 : ∀ a : ℕ, dyadicMid ℓ a + shiftStep (1:Fin 3) * (hScale ℓ / 2) = ((a:ℝ) + 1/2) * hScale ℓ := by
    intro a
    unfold dyadicMid
    rw [hsh1]
    ring
  have hmid2 : ∀ a : ℕ, dyadicMid ℓ a + shiftStep (2:Fin 3) * (hScale ℓ / 2) = ((a:ℝ) + 1) * hScale ℓ := by
    intro a
    unfold dyadicMid
    rw [hsh2]
    ring
  have hpt0 : ∀ a : ℕ, dyadicMid ℓ a + shiftStep (0:Fin 3) * (hScale ℓ / 2) = (((2*a:ℕ)):ℝ) * hScale (ℓ+1) := by
    intro a
    rw [hmid0 a, hs2]
    push_cast
    ring
  have hpt1 : ∀ a : ℕ, dyadicMid ℓ a + shiftStep (1:Fin 3) * (hScale ℓ / 2) = (((2*a+1:ℕ)):ℝ) * hScale (ℓ+1) := by
    intro a
    rw [hmid1 a, hs2]
    push_cast
    ring
  have hpt2 : ∀ a : ℕ, dyadicMid ℓ a + shiftStep (2:Fin 3) * (hScale ℓ / 2) = (((2*a+2:ℕ)):ℝ) * hScale (ℓ+1) := by
    intro a
    rw [hmid2 a, hs2]
    push_cast
    ring
  have hdivf : ∀ i : ℕ, (i:ℝ) / (2:ℝ)^(ℓ+1) = (i:ℝ) * hScale (ℓ+1) := by
    intro i
    unfold hScale
    rw [div_eq_mul_inv]
  have hdivc : ∀ i : ℕ, (i:ℝ) / (2:ℝ)^ℓ = (i:ℝ) * hScale ℓ := by
    intro i
    unfold hScale
    rw [div_eq_mul_inv]
  have hdelta : deltaCoord d k ℓ g y =
      (∑ τ ∈ Finset.range ((2:ℕ)^(ℓ+1) + 1),
          g (Function.update y k ((τ:ℝ) * hScale (ℓ+1))) *
            max (1 - |(2:ℝ)^(ℓ+1) * y k - (τ:ℝ)|) 0)
        - (∑ b ∈ Finset.range ((2:ℕ)^ℓ + 1),
          g (Function.update y k ((b:ℝ) * hScale ℓ)) *
            max (1 - |(2:ℝ)^ℓ * y k - (b:ℝ)|) 0) := by
    have h1 : interpCoord d (ℓ+1) k g y
        = ∑ τ ∈ Finset.range ((2:ℕ)^(ℓ+1) + 1),
            g (Function.update y k ((τ:ℝ) * hScale (ℓ+1))) *
              max (1 - |(2:ℝ)^(ℓ+1) * y k - (τ:ℝ)|) 0 := by
      rw [show interpCoord d (ℓ+1) k g y
          = ∑ τ ∈ Finset.range ((2:ℕ)^(ℓ+1) + 1),
              g (Function.update y k ((τ:ℝ) / (2:ℝ)^(ℓ+1))) *
                max (1 - |(2:ℝ)^(ℓ+1) * y k - (τ:ℝ)|) 0 from
        Fin.sum_univ_eq_sum_range
          (fun i : ℕ => g (Function.update y k ((i:ℝ) / (2:ℝ)^(ℓ+1))) *
            max (1 - |(2:ℝ)^(ℓ+1) * y k - (i:ℝ)|) 0) ((2:ℕ)^(ℓ+1) + 1)]
      exact Finset.sum_congr rfl (fun τ _ => by rw [hdivf τ])
    have h1' : interpCoord d ℓ k g y
        = ∑ b ∈ Finset.range ((2:ℕ)^ℓ + 1),
            g (Function.update y k ((b:ℝ) * hScale ℓ)) *
              max (1 - |(2:ℝ)^ℓ * y k - (b:ℝ)|) 0 := by
      rw [show interpCoord d ℓ k g y
          = ∑ b ∈ Finset.range ((2:ℕ)^ℓ + 1),
              g (Function.update y k ((b:ℝ) / (2:ℝ)^ℓ)) *
                max (1 - |(2:ℝ)^ℓ * y k - (b:ℝ)|) 0 from
        Fin.sum_univ_eq_sum_range
          (fun i : ℕ => g (Function.update y k ((i:ℝ) / (2:ℝ)^ℓ)) *
            max (1 - |(2:ℝ)^ℓ * y k - (i:ℝ)|) 0) ((2:ℕ)^ℓ + 1)]
      exact Finset.sum_congr rfl (fun b _ => by rw [hdivc b])
    unfold deltaCoord
    rw [h1, h1']
  have hmain :
      (∑ τ ∈ Finset.range ((2:ℕ)^(ℓ+1) + 1),
          g (Function.update y k ((τ:ℝ) * hScale (ℓ+1))) *
            max (1 - |(2:ℝ)^(ℓ+1) * y k - (τ:ℝ)|) 0)
        - (∑ b ∈ Finset.range ((2:ℕ)^ℓ + 1),
          g (Function.update y k ((b:ℝ) * hScale ℓ)) *
            max (1 - |(2:ℝ)^ℓ * y k - (b:ℝ)|) 0)
      = ∑ a ∈ Finset.range ((2:ℕ)^ℓ),
          max (1 - |(2:ℝ)^(ℓ+1) * y k - (((2*a+1:ℕ)):ℝ)|) 0 *
            (-(1/2) * g (Function.update y k ((((2*a:ℕ)):ℝ) * hScale (ℓ+1)))
              + g (Function.update y k ((((2*a+1:ℕ)):ℝ) * hScale (ℓ+1)))
              - (1/2) * g (Function.update y k ((((2*a+2:ℕ)):ℝ) * hScale (ℓ+1)))) := by
    have hX0 : (0:ℝ) ≤ (2:ℝ)^(ℓ+1) * y k := mul_nonneg (by positivity) hy0
    have hX1 : (2:ℝ)^(ℓ+1) * y k ≤ (2:ℝ)^(ℓ+1) := by
      have hpos : (0:ℝ) < (2:ℝ)^(ℓ+1) := by positivity
      nlinarith [hy1]
    have hvan : ∀ x : ℝ, 1 ≤ x → max (1 - |x|) 0 = 0 := by
      intro x hx
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x)]
      exact max_eq_right (by linarith)
    have hvan' : ∀ x : ℝ, x ≤ -1 → max (1 - |x|) 0 = 0 := by
      intro x hx
      rw [abs_of_nonpos (by linarith : x ≤ 0)]
      exact max_eq_right (by linarith)
    set H : ℕ → ℝ := fun τ => max (1 - |(2:ℝ)^(ℓ+1) * y k - (τ:ℝ)|) 0 with hH
    set H1 : ℕ → ℝ := fun b => max (1 - |(2:ℝ)^(ℓ+1) * y k - (2*(b:ℝ) - 1)|) 0 with hH1
    set K : ℕ → ℝ := fun b => max (1 - |(2:ℝ)^ℓ * y k - (b:ℝ)|) 0 with hK
    set P : ℕ → ℝ := fun i => g (Function.update y k ((i:ℝ) * hScale (ℓ+1))) with hP
    set f : ℕ → ℝ := fun i => P i * H i with hf
    have hkey : ∀ s : ℝ, max (1 - |s|) 0
        = (1/2) * (max (1 - |2*s + 1|) 0 + 2 * max (1 - |2*s|) 0 + max (1 - |2*s - 1|) 0) := by
      intro s
      have neg_lt : ∀ a b : ℝ, ¬ (a ≤ b) → b < a := by
        intro a b h
        by_contra hc
        push_neg at hc
        exact h hc
      by_cases h1 : (1:ℝ) ≤ s
      · rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ s),
            abs_of_nonneg (by linarith : (0:ℝ) ≤ 2*s + 1),
            abs_of_nonneg (by linarith : (0:ℝ) ≤ 2*s),
            abs_of_nonneg (by linarith : (0:ℝ) ≤ 2*s - 1)]
        rw [max_eq_right (by linarith : 1 - s ≤ 0),
            max_eq_right (by linarith : 1 - (2*s + 1) ≤ 0),
            max_eq_right (by linarith : 1 - 2*s ≤ 0),
            max_eq_right (by linarith : 1 - (2*s - 1) ≤ 0)]
        ring
      · have h1' : s < 1 := neg_lt 1 s h1
        by_cases h2 : (1/2:ℝ) ≤ s
        · rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ s),
              abs_of_nonneg (by linarith : (0:ℝ) ≤ 2*s + 1),
              abs_of_nonneg (by linarith : (0:ℝ) ≤ 2*s),
              abs_of_nonneg (by linarith : (0:ℝ) ≤ 2*s - 1)]
          rw [max_eq_left (by linarith : (0:ℝ) ≤ 1 - s),
              max_eq_right (by linarith : 1 - (2*s + 1) ≤ 0),
              max_eq_right (by linarith : 1 - 2*s ≤ 0),
              max_eq_left (by linarith : (0:ℝ) ≤ 1 - (2*s - 1))]
          ring
        · have h2' : s < 1/2 := neg_lt (1/2) s h2
          by_cases h3 : (0:ℝ) ≤ s
          · rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ s),
                abs_of_nonneg (by linarith : (0:ℝ) ≤ 2*s + 1),
                abs_of_nonneg (by linarith : (0:ℝ) ≤ 2*s),
                abs_of_nonpos (by linarith : 2*s - 1 ≤ 0)]
            rw [max_eq_left (by linarith : (0:ℝ) ≤ 1 - s),
                max_eq_right (by linarith : 1 - (2*s + 1) ≤ 0),
                max_eq_left (by linarith : (0:ℝ) ≤ 1 - 2*s),
                max_eq_left (by linarith : (0:ℝ) ≤ 1 - -(2*s - 1))]
            ring
          · have h3' : s < 0 := neg_lt 0 s h3
            by_cases h4 : (-(1/2):ℝ) ≤ s
            · rw [abs_of_nonpos (by linarith : s ≤ 0),
                  abs_of_nonneg (by linarith : (0:ℝ) ≤ 2*s + 1),
                  abs_of_nonpos (by linarith : 2*s ≤ 0),
                  abs_of_nonpos (by linarith : 2*s - 1 ≤ 0)]
              rw [max_eq_left (by linarith : (0:ℝ) ≤ 1 - -s),
                  max_eq_left (by linarith : (0:ℝ) ≤ 1 - (2*s + 1)),
                  max_eq_left (by linarith : (0:ℝ) ≤ 1 - -(2*s)),
                  max_eq_right (by linarith : 1 - -(2*s - 1) ≤ 0)]
              ring
            · have h4' : s < -(1/2) := neg_lt (-(1/2)) s h4
              by_cases h5 : (-1:ℝ) ≤ s
              · rw [abs_of_nonpos (by linarith : s ≤ 0),
                    abs_of_nonpos (by linarith : 2*s + 1 ≤ 0),
                    abs_of_nonpos (by linarith : 2*s ≤ 0),
                    abs_of_nonpos (by linarith : 2*s - 1 ≤ 0)]
                rw [max_eq_left (by linarith : (0:ℝ) ≤ 1 - -s),
                    max_eq_left (by linarith : (0:ℝ) ≤ 1 - -(2*s + 1)),
                    max_eq_right (by linarith : 1 - -(2*s) ≤ 0),
                    max_eq_right (by linarith : 1 - -(2*s - 1) ≤ 0)]
                ring
              · have h5' : s < -1 := neg_lt (-1) s h5
                rw [abs_of_nonpos (by linarith : s ≤ 0),
                    abs_of_nonpos (by linarith : 2*s + 1 ≤ 0),
                    abs_of_nonpos (by linarith : 2*s ≤ 0),
                    abs_of_nonpos (by linarith : 2*s - 1 ≤ 0)]
                rw [max_eq_right (by linarith : 1 - -s ≤ 0),
                    max_eq_right (by linarith : 1 - -(2*s + 1) ≤ 0),
                    max_eq_right (by linarith : 1 - -(2*s) ≤ 0),
                    max_eq_right (by linarith : 1 - -(2*s - 1) ≤ 0)]
                ring
    have hKref : ∀ b : ℕ, K b = (1/2) * (H1 b + 2 * H (2*b) + H (2*b+1)) := by
      intro b
      have hb := hkey ((2:ℝ)^ℓ * y k - (b:ℝ))
      have e1 : 2 * ((2:ℝ)^ℓ * y k - (b:ℝ)) + 1 = (2:ℝ)^(ℓ+1) * y k - (2*(b:ℝ) - 1) := by
        rw [h2]; ring
      have e2 : 2 * ((2:ℝ)^ℓ * y k - (b:ℝ)) = (2:ℝ)^(ℓ+1) * y k - (((2*b:ℕ)):ℝ) := by
        rw [h2]; push_cast; ring
      have e3 : 2 * ((2:ℝ)^ℓ * y k - (b:ℝ)) - 1 = (2:ℝ)^(ℓ+1) * y k - (((2*b+1:ℕ)):ℝ) := by
        rw [h2]; push_cast; ring
      rw [e1, e3, e2] at hb
      simp only [hK, hH, hH1]
      exact hb
    have hN : (2:ℕ)^(ℓ+1) = 2 * (2:ℕ)^ℓ := by rw [pow_succ]; ring
    have hptc : ∀ b : ℕ, (b:ℝ) * hScale ℓ = (((2*b:ℕ)):ℝ) * hScale (ℓ+1) :=
      fun b => (hmid0 b).symm.trans (hpt0 b)
    set Fe : ℝ := ∑ j ∈ Finset.range ((2:ℕ)^ℓ + 1), f (2*j) with hFe
    set Fo : ℝ := ∑ a ∈ Finset.range ((2:ℕ)^ℓ), f (2*a+1) with hFo
    set Tl : ℝ := ∑ b ∈ Finset.range ((2:ℕ)^ℓ + 1), P (2*b) * H1 b with hTl
    set Tr : ℝ := ∑ b ∈ Finset.range ((2:ℕ)^ℓ + 1), P (2*b) * H (2*b+1) with hTr
    set Tl2 : ℝ := ∑ a ∈ Finset.range ((2:ℕ)^ℓ), P (2*a+2) * H (2*a+1) with hTl2
    set Tr2 : ℝ := ∑ a ∈ Finset.range ((2:ℕ)^ℓ), P (2*a) * H (2*a+1) with hTr2
    have bridgeF : (∑ τ ∈ Finset.range ((2:ℕ)^(ℓ+1) + 1),
          g (Function.update y k ((τ:ℝ) * hScale (ℓ+1))) *
            max (1 - |(2:ℝ)^(ℓ+1) * y k - (τ:ℝ)|) 0)
        = ∑ τ ∈ Finset.range ((2:ℕ)^(ℓ+1) + 1), f τ :=
      Finset.sum_congr rfl (fun τ _ => by simp only [hf, hP, hH])
    have bridgeC : (∑ b ∈ Finset.range ((2:ℕ)^ℓ + 1),
          g (Function.update y k ((b:ℝ) * hScale ℓ)) *
            max (1 - |(2:ℝ)^ℓ * y k - (b:ℝ)|) 0)
        = ∑ b ∈ Finset.range ((2:ℕ)^ℓ + 1), P (2*b) * K b := by
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [hptc b]
    have hFE : ∀ (m : ℕ) (φ : ℕ → ℝ),
        (∑ i ∈ Finset.range (2*m), φ i) = ∑ j ∈ Finset.range m, (φ (2*j) + φ (2*j+1)) := by
      intro m
      induction m with
      | zero => intro φ; simp
      | succ m ih =>
        intro φ
        rw [show 2*(m+1) = (2*m+1)+1 by ring]
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        rw [ih φ]
        rw [Finset.sum_range_succ]
        ring
    have hFs : (∑ τ ∈ Finset.range ((2:ℕ)^(ℓ+1) + 1), f τ) = Fe + Fo := by
      rw [hFe, hFo]
      rw [show (2:ℕ)^(ℓ+1) + 1 = 2*(2:ℕ)^ℓ + 1 by rw [hN]]
      rw [Finset.sum_range_succ f (2*(2:ℕ)^ℓ)]
      rw [hFE ((2:ℕ)^ℓ) f]
      rw [Finset.sum_add_distrib]
      rw [Finset.sum_range_succ (fun j => f (2*j)) ((2:ℕ)^ℓ)]
      ring
    have hH1step : ∀ a : ℕ, H1 (a+1) = H (2*a+1) := by
      intro a
      simp only [hH1, hH]
      rw [show (2:ℝ) * (((a+1:ℕ)):ℝ) - 1 = (((2*a+1:ℕ)):ℝ) by push_cast; ring]
    have hH10 : H1 0 = 0 := by
      simp only [hH1]
      rw [show (2:ℝ) * (((0:ℕ)):ℝ) - 1 = -1 by norm_num]
      rw [show (2:ℝ)^(ℓ+1) * y k - -1 = (2:ℝ)^(ℓ+1) * y k + 1 by ring]
      exact hvan ((2:ℝ)^(ℓ+1) * y k + 1) (by linarith)
    have hHz : H (2*(2:ℕ)^ℓ + 1) = 0 := by
      simp only [hH]
      rw [show (((2*(2:ℕ)^ℓ + 1 : ℕ)):ℝ) = (2:ℝ)^(ℓ+1) + 1 by rw [← hN]; push_cast; ring]
      refine hvan' ((2:ℝ)^(ℓ+1) * y k - ((2:ℝ)^(ℓ+1) + 1)) ?_
      linarith
    have hCsplit : (∑ b ∈ Finset.range ((2:ℕ)^ℓ + 1), P (2*b) * K b)
        = (1/2) * Tl + Fe + (1/2) * Tr := by
      rw [hTl, hTr, hFe]
      have hstep : ∀ b : ℕ, P (2*b) * K b
          = (1/2) * (P (2*b) * H1 b) + f (2*b) + (1/2) * (P (2*b) * H (2*b+1)) := by
        intro b
        rw [hKref b]
        simp only [hf]
        ring
      simp only [hstep]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [← Finset.mul_sum]
      rw [← Finset.mul_sum]
    have hTl_eq : Tl = Tl2 := by
      rw [hTl, hTl2]
      rw [Finset.sum_range_succ']
      rw [hH10]
      rw [mul_zero, add_zero]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [hH1step a, show 2*(a+1) = 2*a+2 by ring]
    have hTr_eq : Tr = Tr2 := by
      rw [hTr, hTr2]
      rw [Finset.sum_range_succ]
      rw [hHz]
      rw [mul_zero, add_zero]
    have hR : (∑ a ∈ Finset.range ((2:ℕ)^ℓ),
          max (1 - |(2:ℝ)^(ℓ+1) * y k - (((2*a+1:ℕ)):ℝ)|) 0 *
            (-(1/2) * g (Function.update y k ((((2*a:ℕ)):ℝ) * hScale (ℓ+1)))
              + g (Function.update y k ((((2*a+1:ℕ)):ℝ) * hScale (ℓ+1)))
              - (1/2) * g (Function.update y k ((((2*a+2:ℕ)):ℝ) * hScale (ℓ+1)))))
        = -(1/2) * Tr2 + Fo - (1/2) * Tl2 := by
      rw [hTr2, hFo, hTl2]
      have hstep : ∀ a : ℕ,
          max (1 - |(2:ℝ)^(ℓ+1) * y k - (((2*a+1:ℕ)):ℝ)|) 0 *
            (-(1/2) * g (Function.update y k ((((2*a:ℕ)):ℝ) * hScale (ℓ+1)))
              + g (Function.update y k ((((2*a+1:ℕ)):ℝ) * hScale (ℓ+1)))
              - (1/2) * g (Function.update y k ((((2*a+2:ℕ)):ℝ) * hScale (ℓ+1))))
          = -(1/2) * (P (2*a) * H (2*a+1)) + f (2*a+1) - (1/2) * (P (2*a+2) * H (2*a+1)) := by
        intro a
        simp only [hP, hH, hf]
        ring
      simp only [hstep]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [← Finset.mul_sum]
      rw [← Finset.mul_sum]
    rw [bridgeF, hFs, bridgeC, hCsplit, hTl_eq, hTr_eq, hR]
    ring
  have hrhs :
      (∑ a : Fin (2 ^ ℓ), ∑ ν : Fin 3,
        (weightStep ν *
            max (1 - |(2 : ℝ) ^ (ℓ + 1) * y k - ((2 : ℝ) * (a : ℕ) + 1)|) 0) *
          g (Function.update y k (dyadicMid ℓ (a : ℕ) + shiftStep ν * (hScale ℓ / 2))))
      = ∑ a ∈ Finset.range ((2:ℕ)^ℓ),
          max (1 - |(2:ℝ)^(ℓ+1) * y k - (((2*a+1:ℕ)):ℝ)|) 0 *
            (-(1/2) * g (Function.update y k ((((2*a:ℕ)):ℝ) * hScale (ℓ+1)))
              + g (Function.update y k ((((2*a+1:ℕ)):ℝ) * hScale (ℓ+1)))
              - (1/2) * g (Function.update y k ((((2*a+2:ℕ)):ℝ) * hScale (ℓ+1)))) := by
    have hnu : ∀ a : ℕ,
        (∑ ν : Fin 3,
          (weightStep ν * max (1 - |(2:ℝ)^(ℓ+1) * y k - ((2:ℝ) * (a:ℝ) + 1)|) 0) *
            g (Function.update y k (dyadicMid ℓ a + shiftStep ν * (hScale ℓ / 2))))
        = max (1 - |(2:ℝ)^(ℓ+1) * y k - (((2*a+1:ℕ)):ℝ)|) 0 *
            (-(1/2) * g (Function.update y k ((((2*a:ℕ)):ℝ) * hScale (ℓ+1)))
              + g (Function.update y k ((((2*a+1:ℕ)):ℝ) * hScale (ℓ+1)))
              - (1/2) * g (Function.update y k ((((2*a+2:ℕ)):ℝ) * hScale (ℓ+1)))) := by
      intro a
      rw [Fin.sum_univ_three]
      rw [hw0, hw1, hw2]
      rw [hpt0 a, hpt1 a, hpt2 a]
      rw [show ((2:ℝ) * (a:ℝ) + 1) = (((2*a+1:ℕ)):ℝ) by push_cast; ring]
      ring
    rw [show (∑ a : Fin (2 ^ ℓ), ∑ ν : Fin 3,
        (weightStep ν *
            max (1 - |(2 : ℝ) ^ (ℓ + 1) * y k - ((2 : ℝ) * (a : ℕ) + 1)|) 0) *
          g (Function.update y k (dyadicMid ℓ (a : ℕ) + shiftStep ν * (hScale ℓ / 2))))
        = ∑ a ∈ Finset.range ((2:ℕ)^ℓ), ∑ ν : Fin 3,
          (weightStep ν * max (1 - |(2:ℝ)^(ℓ+1) * y k - ((2:ℝ) * (a:ℝ) + 1)|) 0) *
            g (Function.update y k (dyadicMid ℓ a + shiftStep ν * (hScale ℓ / 2))) from
      Fin.sum_univ_eq_sum_range (fun i : ℕ => ∑ ν : Fin 3,
          (weightStep ν * max (1 - |(2:ℝ)^(ℓ+1) * y k - ((2:ℝ) * (i:ℝ) + 1)|) 0) *
            g (Function.update y k (dyadicMid ℓ i + shiftStep ν * (hScale ℓ / 2)))) ((2:ℕ)^ℓ)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    exact hnu a
  rw [hdelta, hmain, ← hrhs]
  /- @proof-region region.target-node.session.c00607df641db822 end -/

end

end Statlib.Imported

