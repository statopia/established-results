import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixRecovery.MatrixRipRecoveryBound
import Statlib.HighDim.Vocabulary.SVD
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base

open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_3782139043_d3aaaf1a : ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (D : HetDesign d) (F : TensorFrame k E)
    (X : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → E)
    (y : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → ℝ)
    (ω : Ω) (lamLR lamSP : ℝ)
    (I_LR I_SP : Finset (Fin k))
    (htuneLR : 0 < I_LR.card →
      lamLR * (I_LR.card : ℝ) ≥
        WLR F I_LR (Zscore D X y ℙ ω) /
          (1 + if 0 < I_SP.card then (1 : ℝ) else 0))
    (htuneSP : 0 < I_SP.card →
      lamSP * (I_SP.card : ℝ) ≥
        WSP F I_SP (Zscore D X y ℙ ω) /
          (1 + if 0 < I_LR.card then (1 : ℝ) else 0))
    (hne : 0 < I_LR.card + I_SP.card)
    (H : E),
    - inner ℝ (Zscore D X y ℙ ω) H ≤ Rpen F lamLR lamSP I_LR I_SP H := by
  /- @proof-region region.target-node.session.e6b43bfbce2ac4bf begin -/
  intros
  rename_i k d E i1 i2 i3 i4 Ω i5 ℙ i6 D F X y ω lamLR lamSP I_LR I_SP htuneLR htuneSP hne H
  have trace_entry : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ),
      Statlib.HighDim.MatrixAnalysis.traceInner A B = ∑ i, ∑ j, A i j * B i j := by
    intro m n A B
    simp only [Statlib.HighDim.MatrixAnalysis.traceInner, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  have trace_neg : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ),
      Statlib.HighDim.MatrixAnalysis.traceInner (-A) B
        = - Statlib.HighDim.MatrixAnalysis.traceInner A B := by
    intro m n A B
    simp only [Statlib.HighDim.MatrixAnalysis.traceInner, Matrix.transpose_neg, Matrix.neg_mul,
      Matrix.trace_neg]
  have trace_self : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
      Statlib.HighDim.MatrixAnalysis.traceInner A A = frobSq A := by
    intro m n A
    rw [trace_entry A A]
    simp only [frobSq, pow_two]
  have norm_expand : ∀ (x y : E), ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x y + ‖y‖ ^ 2 := by
    intro x y
    calc ‖x + y‖ ^ 2 = inner ℝ (x + y) (x + y) := (real_inner_self_eq_norm_sq (x + y)).symm
      _ = inner ℝ x (x + y) + inner ℝ y (x + y) := by rw [inner_add_left]
      _ = (inner ℝ x x + inner ℝ x y) + (inner ℝ y x + inner ℝ y y) := by
            rw [inner_add_right, inner_add_right]
      _ = ‖x‖ ^ 2 + 2 * inner ℝ x y + ‖y‖ ^ 2 := by
            rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm y x]
            ring
  have frob_add : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ),
      frobSq (A + B) = frobSq A + 2 * (∑ i, ∑ j, A i j * B i j) + frobSq B := by
    intro m n A B
    have key : ∀ i : Fin m, ∑ j, (A i j + B i j) ^ 2
        = (∑ j, A i j ^ 2) + 2 * (∑ j, A i j * B i j) + (∑ j, B i j ^ 2) := by
      intro i
      have hBA : (∑ j, B i j * A i j) = ∑ j, A i j * B i j :=
        Finset.sum_congr rfl (fun j _ => mul_comm _ _)
      simp only [pow_two, add_mul, mul_add, Finset.sum_add_distrib]
      rw [hBA]
      ring
    simp only [frobSq, Matrix.add_apply]
    rw [Finset.sum_congr rfl (fun i _ => key i)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have isom : ∀ (l : Fin k) (x y : E), inner ℝ x y
      = Statlib.HighDim.MatrixAnalysis.traceInner (F.unf l x) (F.unf l y) := by
    intro l x y
    have h2 : frobSq (F.unf l x + F.unf l y)
        = ‖x‖ ^ 2 + 2 * Statlib.HighDim.MatrixAnalysis.traceInner (F.unf l x) (F.unf l y)
          + ‖y‖ ^ 2 := by
      rw [frob_add, ← trace_entry (F.unf l x) (F.unf l y), ← F.frob_norm l x, ← F.frob_norm l y]
    have h1 : ‖x + y‖ ^ 2
        = ‖x‖ ^ 2 + 2 * Statlib.HighDim.MatrixAnalysis.traceInner (F.unf l x) (F.unf l y)
          + ‖y‖ ^ 2 := by
      rw [F.frob_norm l (x + y), map_add]
      exact h2
    have h3 := norm_expand x y
    linarith [h1, h3]
  set Z : E := Zscore D X y ℙ ω with hZdef
  have nuc_nn : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
      0 ≤ Statlib.HighDim.Vocabulary.nuclearNorm A := by
    intro m n A
    exact (Statlib.HighDim.MatrixAnalysis.nuclearNorm_nonneg A).1
  have rowL2_nn : ∀ {n : ℕ} (v : Fin n → ℝ), 0 ≤ rowL2 v := by
    intro n v
    exact Real.sqrt_nonneg _
  have l21_nn : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ), 0 ≤ l21Norm A := by
    intro m n A
    exact Finset.sum_nonneg (fun i _ => rowL2_nn (A i))
  have dual_nuc : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ),
      - Statlib.HighDim.MatrixAnalysis.opNorm A * Statlib.HighDim.Vocabulary.nuclearNorm B
        ≤ Statlib.HighDim.MatrixAnalysis.traceInner A B := by
    intro m n A B
    have hsym : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ),
        Statlib.HighDim.MatrixAnalysis.traceInner A B
          = Statlib.HighDim.MatrixAnalysis.traceInner B A := by
      intro m n A B
      rw [trace_entry A B, trace_entry B A]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => mul_comm _ _))
    have hright : Statlib.HighDim.MatrixAnalysis.traceInner A (-B)
        = - Statlib.HighDim.MatrixAnalysis.traceInner A B := by
      rw [trace_entry A (-B), trace_entry A B]
      simp only [Matrix.neg_apply, mul_neg, ← Finset.sum_neg_distrib]
    have hupper : Statlib.HighDim.MatrixAnalysis.traceInner A (-B)
        ≤ Statlib.HighDim.MatrixAnalysis.opNorm A
          * Statlib.HighDim.Vocabulary.nuclearNorm (-B) := by
      calc Statlib.HighDim.MatrixAnalysis.traceInner A (-B)
          = Statlib.HighDim.MatrixAnalysis.traceInner (-B) A := hsym _ _
        _ ≤ Statlib.HighDim.Vocabulary.nuclearNorm (-B)
              * Statlib.HighDim.MatrixAnalysis.opNorm A :=
            Statlib.HighDim.MatrixAnalysis.trace_dual_nuclear_op _ _
        _ = Statlib.HighDim.MatrixAnalysis.opNorm A
              * Statlib.HighDim.Vocabulary.nuclearNorm (-B) := by ring
    rw [hright, Statlib.HighDim.MatrixRecovery.nuclearNorm_neg] at hupper
    nlinarith [hupper]
  have dual_l21 : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ),
      - l2InfNorm A * l21Norm B ≤ Statlib.HighDim.MatrixAnalysis.traceInner A B := by
    intro m n A B
    have hrow : ∀ i : Fin m, - (rowL2 (A i) * rowL2 (B i)) ≤ ∑ j, A i j * B i j := by
      intro i
      have hp : (0:ℝ) ≤ ∑ j, A i j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun j => A i j) (fun j => B i j)
      have h1 : |∑ j, A i j * B i j| ≤ rowL2 (A i) * rowL2 (B i) := by
        have h2 : Real.sqrt ((∑ j, A i j * B i j) ^ 2)
            ≤ Real.sqrt ((∑ j, A i j ^ 2) * ∑ j, B i j ^ 2) := Real.sqrt_le_sqrt hcs
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hp] at h2
        exact h2
      have h3 := neg_abs_le (∑ j, A i j * B i j)
      linarith [h1, h3]
    have hsum2 : ∑ i, (- (rowL2 (A i) * rowL2 (B i)))
        ≤ ∑ i, ∑ j, A i j * B i j := Finset.sum_le_sum (fun i _ => hrow i)
    have hle : ∑ i, (rowL2 (A i) * rowL2 (B i)) ≤ l2InfNorm A * l21Norm B := by
      have hpt : ∀ i : Fin m, rowL2 (A i) * rowL2 (B i) ≤ l2InfNorm A * rowL2 (B i) := by
        intro i
        have hb : rowL2 (A i) ≤ l2InfNorm A := by
          rw [l2InfNorm,
            dif_pos (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨i, Finset.mem_univ i⟩)]
          exact Finset.le_sup' (f := fun i => rowL2 (A i)) (Finset.mem_univ i)
        exact mul_le_mul_of_nonneg_right hb (rowL2_nn _)
      calc ∑ i, (rowL2 (A i) * rowL2 (B i)) ≤ ∑ i, l2InfNorm A * rowL2 (B i) :=
            Finset.sum_le_sum (fun i _ => hpt i)
        _ = l2InfNorm A * l21Norm B := by simp only [l21Norm, ← Finset.mul_sum]
    rw [trace_entry A B]
    have h4 : - (l2InfNorm A * l21Norm B) ≤ - ∑ i, (rowL2 (A i) * rowL2 (B i)) := by
      linarith [hle]
    calc - l2InfNorm A * l21Norm B = - (l2InfNorm A * l21Norm B) := by ring
      _ ≤ - ∑ i, (rowL2 (A i) * rowL2 (B i)) := h4
      _ = ∑ i, (- (rowL2 (A i) * rowL2 (B i))) := by rw [Finset.sum_neg_distrib]
      _ ≤ ∑ i, ∑ j, A i j * B i j := hsum2

  have boundLR : 0 < I_LR.card →
      - inner ℝ Z H ≤ (1 + (if 0 < I_SP.card then (1 : ℝ) else 0)) * RLR F lamLR I_LR H := by
    intro hcard
    have hLRne : I_LR.Nonempty := Finset.card_pos.mp hcard
    have hcode : (0:ℝ) < 1 + (if 0 < I_SP.card then (1 : ℝ) else 0) := by
      have h : (0:ℝ) ≤ if 0 < I_SP.card then (1 : ℝ) else 0 := by split <;> norm_num
      linarith
    have hterm : ∀ l ∈ I_LR,
        - WLR F I_LR Z * Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H)
          ≤ Statlib.HighDim.MatrixAnalysis.traceInner (F.unf l Z) (F.unf l H) := by
      intro l hl
      have h1 : - Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l Z)
          * Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H)
          ≤ Statlib.HighDim.MatrixAnalysis.traceInner (F.unf l Z) (F.unf l H) := dual_nuc _ _
      have h2 : Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l Z) ≤ WLR F I_LR Z := by
        rw [WLR, dif_pos hLRne]
        exact Finset.le_sup' (f := fun l => Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l Z)) hl
      have h3 : (0:ℝ) ≤ Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H) := nuc_nn _
      have h4 : - WLR F I_LR Z * Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H)
          ≤ - Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l Z)
            * Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H) := by
        have hm := mul_le_mul_of_nonneg_right h2 h3
        rw [neg_mul, neg_mul]
        exact neg_le_neg hm
      linarith [h1, h4]
    have hsum : ∑ l ∈ I_LR, (- WLR F I_LR Z
          * Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H))
        ≤ ∑ l ∈ I_LR, Statlib.HighDim.MatrixAnalysis.traceInner (F.unf l Z) (F.unf l H) :=
      Finset.sum_le_sum hterm
    have hL : ∑ l ∈ I_LR, (- WLR F I_LR Z
          * Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H))
        = - WLR F I_LR Z
          * ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H) := by
      rw [Finset.mul_sum]
    have hR : ∑ l ∈ I_LR, Statlib.HighDim.MatrixAnalysis.traceInner (F.unf l Z) (F.unf l H)
        = (I_LR.card : ℝ) * inner ℝ Z H := by
      have hc : ∀ l ∈ I_LR, Statlib.HighDim.MatrixAnalysis.traceInner (F.unf l Z) (F.unf l H)
          = inner ℝ Z H := fun l _ => (isom l Z H).symm
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    have hstep : (I_LR.card : ℝ) * (- inner ℝ Z H)
        ≤ WLR F I_LR Z
          * ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H) := by
      have h := hsum
      rw [hL, hR] at h
      nlinarith [h]
    have htune : WLR F I_LR Z / (1 + (if 0 < I_SP.card then (1 : ℝ) else 0))
        ≤ lamLR * (I_LR.card : ℝ) := htuneLR hcard
    have hW : WLR F I_LR Z
        ≤ (1 + (if 0 < I_SP.card then (1 : ℝ) else 0)) * (lamLR * (I_LR.card : ℝ)) := by
      have hDne : (1 + (if 0 < I_SP.card then (1 : ℝ) else 0)) ≠ 0 := ne_of_gt hcode
      have hm := mul_le_mul_of_nonneg_right htune (le_of_lt hcode)
      rw [div_mul_cancel₀ _ hDne] at hm
      nlinarith [hm]
    have hSnn : (0:ℝ) ≤ ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H) :=
      Finset.sum_nonneg (fun l _ => nuc_nn _)
    have hcardpos : (0:ℝ) < (I_LR.card : ℝ) := by exact_mod_cast hcard
    have key : (I_LR.card : ℝ) * (- inner ℝ Z H)
        ≤ (I_LR.card : ℝ) * ((1 + (if 0 < I_SP.card then (1 : ℝ) else 0))
            * (lamLR * ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H))) := by
      have hm := mul_le_mul_of_nonneg_right hW hSnn
      nlinarith [hstep, hm]
    have hfin := le_of_mul_le_mul_left key hcardpos
    simpa only [RLR] using hfin
  have boundSP : 0 < I_SP.card →
      - inner ℝ Z H ≤ (1 + (if 0 < I_LR.card then (1 : ℝ) else 0)) * RSP F lamSP I_SP H := by
    intro hcard
    have hSPne : I_SP.Nonempty := Finset.card_pos.mp hcard
    have hcode : (0:ℝ) < 1 + (if 0 < I_LR.card then (1 : ℝ) else 0) := by
      have h : (0:ℝ) ≤ if 0 < I_LR.card then (1 : ℝ) else 0 := by split <;> norm_num
      linarith
    have hterm : ∀ p ∈ I_SP, - WSP F I_SP Z * l21Norm (F.unf p H)
        ≤ Statlib.HighDim.MatrixAnalysis.traceInner (F.unf p Z) (F.unf p H) := by
      intro p hp
      have h1 : - l2InfNorm (F.unf p Z) * l21Norm (F.unf p H)
          ≤ Statlib.HighDim.MatrixAnalysis.traceInner (F.unf p Z) (F.unf p H) := dual_l21 _ _
      have h2 : l2InfNorm (F.unf p Z) ≤ WSP F I_SP Z := by
        rw [WSP, dif_pos hSPne]
        exact Finset.le_sup' (f := fun p => l2InfNorm (F.unf p Z)) hp
      have h3 : (0:ℝ) ≤ l21Norm (F.unf p H) := l21_nn _
      have h4 : - WSP F I_SP Z * l21Norm (F.unf p H)
          ≤ - l2InfNorm (F.unf p Z) * l21Norm (F.unf p H) := by
        have hm := mul_le_mul_of_nonneg_right h2 h3
        rw [neg_mul, neg_mul]
        exact neg_le_neg hm
      linarith [h1, h4]
    have hsum : ∑ p ∈ I_SP, (- WSP F I_SP Z * l21Norm (F.unf p H))
        ≤ ∑ p ∈ I_SP, Statlib.HighDim.MatrixAnalysis.traceInner (F.unf p Z) (F.unf p H) :=
      Finset.sum_le_sum hterm
    have hL : ∑ p ∈ I_SP, (- WSP F I_SP Z * l21Norm (F.unf p H))
        = - WSP F I_SP Z * ∑ p ∈ I_SP, l21Norm (F.unf p H) := by
      rw [Finset.mul_sum]
    have hR : ∑ p ∈ I_SP, Statlib.HighDim.MatrixAnalysis.traceInner (F.unf p Z) (F.unf p H)
        = (I_SP.card : ℝ) * inner ℝ Z H := by
      have hc : ∀ p ∈ I_SP, Statlib.HighDim.MatrixAnalysis.traceInner (F.unf p Z) (F.unf p H)
          = inner ℝ Z H := fun p _ => (isom p Z H).symm
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    have hstep : (I_SP.card : ℝ) * (- inner ℝ Z H)
        ≤ WSP F I_SP Z * ∑ p ∈ I_SP, l21Norm (F.unf p H) := by
      have h := hsum
      rw [hL, hR] at h
      nlinarith [h]
    have htune : WSP F I_SP Z / (1 + (if 0 < I_LR.card then (1 : ℝ) else 0))
        ≤ lamSP * (I_SP.card : ℝ) := htuneSP hcard
    have hW : WSP F I_SP Z
        ≤ (1 + (if 0 < I_LR.card then (1 : ℝ) else 0)) * (lamSP * (I_SP.card : ℝ)) := by
      have hDne : (1 + (if 0 < I_LR.card then (1 : ℝ) else 0)) ≠ 0 := ne_of_gt hcode
      have hm := mul_le_mul_of_nonneg_right htune (le_of_lt hcode)
      rw [div_mul_cancel₀ _ hDne] at hm
      nlinarith [hm]
    have hSnn : (0:ℝ) ≤ ∑ p ∈ I_SP, l21Norm (F.unf p H) :=
      Finset.sum_nonneg (fun p _ => l21_nn _)
    have hcardpos : (0:ℝ) < (I_SP.card : ℝ) := by exact_mod_cast hcard
    have key : (I_SP.card : ℝ) * (- inner ℝ Z H)
        ≤ (I_SP.card : ℝ) * ((1 + (if 0 < I_LR.card then (1 : ℝ) else 0))
            * (lamSP * ∑ p ∈ I_SP, l21Norm (F.unf p H))) := by
      have hm := mul_le_mul_of_nonneg_right hW hSnn
      nlinarith [hstep, hm]
    have hfin := le_of_mul_le_mul_left key hcardpos
    simpa only [RSP] using hfin
  by_cases hLRpos : 0 < I_LR.card
  · by_cases hSPpos : 0 < I_SP.card
    · have h1 := boundLR hLRpos
      have h2 := boundSP hSPpos
      rw [if_pos hSPpos] at h1
      rw [if_pos hLRpos] at h2
      have hRpen : Rpen F lamLR lamSP I_LR I_SP H
          = RLR F lamLR I_LR H + RSP F lamSP I_SP H := by simp only [Rpen]
      rw [hRpen]
      linarith [h1, h2]
    · have hSP0 : I_SP.card = 0 := by omega
      have h1 := boundLR hLRpos
      rw [if_neg hSPpos] at h1
      have hSPempty : I_SP = ∅ := Finset.card_eq_zero.mp hSP0
      have hRSP0 : RSP F lamSP I_SP H = 0 := by
        simp only [RSP, hSPempty, Finset.sum_empty, mul_zero]
      have hRpen : Rpen F lamLR lamSP I_LR I_SP H = RLR F lamLR I_LR H := by
        simp only [Rpen]
        rw [hRSP0, add_zero]
      rw [hRpen]
      linarith [h1]
  · by_cases hSPpos : 0 < I_SP.card
    · have h2 := boundSP hSPpos
      rw [if_neg hLRpos] at h2
      have hLR0 : I_LR.card = 0 := by omega
      have hLRempty : I_LR = ∅ := Finset.card_eq_zero.mp hLR0
      have hRLR0 : RLR F lamLR I_LR H = 0 := by
        simp only [RLR, hLRempty, Finset.sum_empty, mul_zero]
      have hRpen : Rpen F lamLR lamSP I_LR I_SP H = RSP F lamSP I_SP H := by
        simp only [Rpen]
        rw [hRLR0, zero_add]
      rw [hRpen]
      linarith [h2]
    · exfalso
      omega
  /- @proof-region region.target-node.session.e6b43bfbce2ac4bf end -/

end Statlib.Imported
