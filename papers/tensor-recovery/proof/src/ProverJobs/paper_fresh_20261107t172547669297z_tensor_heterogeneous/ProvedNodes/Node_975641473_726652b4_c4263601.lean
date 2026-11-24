import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.Vocabulary.SVD
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_31856810_f55a5dc3_25b9ee60
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_3535158698_bddbccd8_51904771


open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_975641473_726652b4 : ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω]
    (D : HetDesign d) (F : TensorFrame k E)
    (X : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → E)
    (y : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → ℝ)
    (ℙ : Measure Ω) (ω : Ω)
    (Mstar Mtilde : E)
    (lamLR lamSP : ℝ) (I_LR I_SP : Finset (Fin k))
    (hlamLR : I_LR.Nonempty → 0 ≤ lamLR)
    (hlamSP : I_SP.Nonempty → 0 ≤ lamSP),
    ∃ (H : (l : Fin k) → Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ)
      (G : (p : Fin k) → Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ),
      (∀ (l : Fin k), l ∈ I_LR →
        ∀ B : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ,
          Statlib.HighDim.MatrixAnalysis.traceInner (H l) B ≤
            Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mstar + B) -
              Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mstar)) ∧
      (∀ (p : Fin k), p ∈ I_SP →
        ∀ B : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ,
          Statlib.HighDim.MatrixAnalysis.traceInner (G p) B ≤
            l21Norm (F.unf p Mstar + B) - l21Norm (F.unf p Mstar)) ∧
      inner ℝ
        (lamLR • (∑ l ∈ I_LR, (F.unf l).symm (H l)) +
          lamSP • (∑ p ∈ I_SP, (F.unf p).symm (G p)))
        (Mtilde - Mstar) ≤
        Rpen F lamLR lamSP I_LR I_SP Mtilde - Rpen F lamLR lamSP I_LR I_SP Mstar := by
  /- @proof-region region.target-node.session.d37afdc1434a39c1 begin -/
  classical
  intro k d E _ _ _ _ Ω _ D F X y ℙ ω Mstar Mtilde lamLR lamSP I_LR I_SP hLR hSP
  have hLRex : ∀ l : Fin k, l ∈ I_LR → ∃ Hl : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ,
      ∀ B : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ,
        Statlib.HighDim.MatrixAnalysis.traceInner Hl B ≤
          Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mstar + B) -
            Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mstar) := by
    intro l hl
    obtain ⟨_, _, _, Hl, -, -, -, -, -, -, -, -, hsub, -⟩ :=
      statopia_math_node_31856810_f55a5dc3 F Mstar (Mtilde - Mstar) I_LR l hl
    exact ⟨Hl, hsub⟩
  have hSPex : ∀ p : Fin k, p ∈ I_SP → ∃ Gp : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ,
      ∀ B : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ,
        Statlib.HighDim.MatrixAnalysis.traceInner Gp B ≤
          l21Norm (F.unf p Mstar + B) - l21Norm (F.unf p Mstar) := by
    intro p hp
    obtain ⟨Gp, -, -, -, hsub, -⟩ :=
      statopia_math_node_3535158698_bddbccd8 F Mstar (Mtilde - Mstar) I_SP p hp
    exact ⟨Gp, hsub⟩
  let H : (l : Fin k) → Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ :=
    fun l => if h : l ∈ I_LR then Classical.choose (hLRex l h) else 0
  let G : (p : Fin k) → Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ :=
    fun p => if h : p ∈ I_SP then Classical.choose (hSPex p h) else 0
  have hHsub : ∀ (l : Fin k), l ∈ I_LR → ∀ B : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ,
      Statlib.HighDim.MatrixAnalysis.traceInner (H l) B ≤
        Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mstar + B) -
          Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mstar) := by
    intro l hl B
    have hHl : H l = Classical.choose (hLRex l hl) := by
      dsimp only [H]
      rw [dif_pos hl]
    rw [hHl]
    exact Classical.choose_spec (hLRex l hl) B
  have hGsub : ∀ (p : Fin k), p ∈ I_SP → ∀ B : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ,
      Statlib.HighDim.MatrixAnalysis.traceInner (G p) B ≤
        l21Norm (F.unf p Mstar + B) - l21Norm (F.unf p Mstar) := by
    intro p hp B
    have hGp : G p = Classical.choose (hSPex p hp) := by
      dsimp only [G]
      rw [dif_pos hp]
    rw [hGp]
    exact Classical.choose_spec (hSPex p hp) B
  refine ⟨H, G, hHsub, hGsub, ?_⟩
  have hti : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ),
      Statlib.HighDim.MatrixAnalysis.traceInner A B = ∑ i, ∑ j, A i j * B i j := by
    intro m n A B
    simp [Statlib.HighDim.MatrixAnalysis.traceInner, Matrix.trace, Matrix.mul_apply]
    try rw [Finset.sum_comm]
  have hP : ∀ x y : E, inner ℝ x y = (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) / 4 := by
    intro x y
    have h1 : inner ℝ (x + y) (x + y) = ‖x‖ ^ 2 + 2 * inner ℝ x y + ‖y‖ ^ 2 := by
      rw [inner_add_add_self, real_inner_comm (y : E) x, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
      ring
    have h2 : inner ℝ (x - y) (x - y) = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := by
      rw [inner_sub_sub_self, real_inner_comm (y : E) x, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
      ring
    rw [← real_inner_self_eq_norm_sq (x + y), ← real_inner_self_eq_norm_sq (x - y), h1, h2]
    ring
  have hfs : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ),
      frobSq (A + B) - frobSq (A - B) = 4 * Statlib.HighDim.MatrixAnalysis.traceInner A B := by
    intro m n A B
    rw [hti]
    simp only [frobSq, Matrix.add_apply, Matrix.sub_apply]
    rw [← Finset.sum_sub_distrib]
    first | rw [Finset.mul_sum] | rw [← Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← Finset.sum_sub_distrib]
    first | rw [Finset.mul_sum] | rw [← Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have hpair : ∀ (l : Fin k) (A : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ) (x : E),
      inner ℝ ((F.unf l).symm A) x =
        Statlib.HighDim.MatrixAnalysis.traceInner A (F.unf l x) := by
    intro l A x
    rw [hP, F.frob_norm l, F.frob_norm l]
    simp only [map_add, map_sub, LinearEquiv.apply_symm_apply]
    rw [hfs]
    ring
  have hAe : ∀ l : Fin k, F.unf l Mstar + F.unf l (Mtilde - Mstar) = F.unf l Mtilde := by
    intro l
    rw [← map_add]
    congr 1
    abel
  have hpt_l : ∀ l : Fin k, l ∈ I_LR →
      Statlib.HighDim.MatrixAnalysis.traceInner (H l) (F.unf l (Mtilde - Mstar)) ≤
        Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mtilde) -
          Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mstar) := by
    intro l hl
    have h := hHsub l hl (F.unf l (Mtilde - Mstar))
    rwa [hAe l] at h
  have hpt_p : ∀ p : Fin k, p ∈ I_SP →
      Statlib.HighDim.MatrixAnalysis.traceInner (G p) (F.unf p (Mtilde - Mstar)) ≤
        l21Norm (F.unf p Mtilde) - l21Norm (F.unf p Mstar) := by
    intro p hp
    have h := hGsub p hp (F.unf p (Mtilde - Mstar))
    rwa [hAe p] at h
  have hstep1 : lamLR * (∑ l ∈ I_LR,
        Statlib.HighDim.MatrixAnalysis.traceInner (H l) (F.unf l (Mtilde - Mstar))) ≤
      lamLR * (∑ l ∈ I_LR, (Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mtilde) -
        Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mstar))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun l hl => mul_le_mul_of_nonneg_left (hpt_l l hl) (hLR ⟨l, hl⟩))
  have hstep2 : lamSP * (∑ p ∈ I_SP,
        Statlib.HighDim.MatrixAnalysis.traceInner (G p) (F.unf p (Mtilde - Mstar))) ≤
      lamSP * (∑ p ∈ I_SP, (l21Norm (F.unf p Mtilde) - l21Norm (F.unf p Mstar))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hpt_p p hp) (hSP ⟨p, hp⟩))
  have hLHS : inner ℝ (lamLR • (∑ l ∈ I_LR, (F.unf l).symm (H l)) +
        lamSP • (∑ p ∈ I_SP, (F.unf p).symm (G p))) (Mtilde - Mstar) =
      lamLR * (∑ l ∈ I_LR,
          Statlib.HighDim.MatrixAnalysis.traceInner (H l) (F.unf l (Mtilde - Mstar))) +
        lamSP * (∑ p ∈ I_SP,
          Statlib.HighDim.MatrixAnalysis.traceInner (G p) (F.unf p (Mtilde - Mstar))) := by
    have h1 : inner ℝ (∑ l ∈ I_LR, (F.unf l).symm (H l)) (Mtilde - Mstar) =
        ∑ l ∈ I_LR, Statlib.HighDim.MatrixAnalysis.traceInner (H l) (F.unf l (Mtilde - Mstar)) := by
      rw [sum_inner]
      exact Finset.sum_congr rfl (fun l _ => hpair l (H l) (Mtilde - Mstar))
    have h2 : inner ℝ (∑ p ∈ I_SP, (F.unf p).symm (G p)) (Mtilde - Mstar) =
        ∑ p ∈ I_SP, Statlib.HighDim.MatrixAnalysis.traceInner (G p) (F.unf p (Mtilde - Mstar)) := by
      rw [sum_inner]
      exact Finset.sum_congr rfl (fun p _ => hpair p (G p) (Mtilde - Mstar))
    rw [inner_add_left, inner_smul_left, inner_smul_left, h1, h2]
    try simp
  have hRHS : Rpen F lamLR lamSP I_LR I_SP Mtilde - Rpen F lamLR lamSP I_LR I_SP Mstar =
      lamLR * (∑ l ∈ I_LR, (Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mtilde) -
          Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mstar))) +
        lamSP * (∑ p ∈ I_SP, (l21Norm (F.unf p Mtilde) - l21Norm (F.unf p Mstar))) := by
    simp only [Rpen, RLR, RSP, Finset.sum_sub_distrib, mul_sub]
    ring
  rw [hLHS, hRHS]
  linarith [hstep1, hstep2]
  /- @proof-region region.target-node.session.d37afdc1434a39c1 end -/

end Statlib.Imported
