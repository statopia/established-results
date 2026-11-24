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
theorem statopia_math_node_4007658740_17b05639 : ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (D : HetDesign d) (F : TensorFrame k E)
    (X : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → E)
    (y : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → ℝ)
    (ω : Ω) (lamLR lamSP : ℝ) (I_LR I_SP : Finset (Fin k))
    (htuneLR : 0 < I_LR.card →
      lamLR * (I_LR.card : ℝ) ≥
        WLR F I_LR (Zscore D X y ℙ ω) /
          (1 + (if 0 < I_SP.card then (1 : ℝ) else 0)))
    (htuneSP : 0 < I_SP.card →
      lamSP * (I_SP.card : ℝ) ≥
        WSP F I_SP (Zscore D X y ℙ ω) /
          (1 + (if 0 < I_LR.card then (1 : ℝ) else 0)))
    (hfam : 0 < I_LR.card + I_SP.card),
    ∀ H : E, - inner ℝ (Zscore D X y ℙ ω) H ≤ Rpen F lamLR lamSP I_LR I_SP H := by
  /- @proof-region region.target-node.session.3f2c0310fa2c5a85 begin -/
  intro k d E _ _ _ _ Ω _ ℙ _ D F X y ω lamLR lamSP I_LR I_SP htuneLR htuneSP hfam H
  have hTI : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ),
      Statlib.HighDim.MatrixAnalysis.traceInner A B = ∑ i, ∑ j, A i j * B i j := by
    intro m n A B
    have e1 : Statlib.HighDim.MatrixAnalysis.traceInner A B = ∑ i, ∑ j, A j i * B j i := by
      simp [Statlib.HighDim.MatrixAnalysis.traceInner, Matrix.trace, Matrix.mul_apply,
        Matrix.transpose_apply]
    rw [e1, Finset.sum_comm]
  have hTI_symm : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ),
      Statlib.HighDim.MatrixAnalysis.traceInner A B
        = Statlib.HighDim.MatrixAnalysis.traceInner B A := by
    intro m n A B
    rw [hTI, hTI]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have hTI_smul_right : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (c : ℝ),
      Statlib.HighDim.MatrixAnalysis.traceInner A (c • B)
        = c * Statlib.HighDim.MatrixAnalysis.traceInner A B := by
    intro m n A B c
    rw [hTI, hTI, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  have hfrob_add : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ),
      frobSq (A + B)
        = frobSq A + frobSq B + 2 * Statlib.HighDim.MatrixAnalysis.traceInner A B := by
    intro m n A B
    have hpoint : ∀ i j, (A i j + B i j) ^ 2 = A i j ^ 2 + B i j ^ 2 + 2 * (A i j * B i j) := by
      intro i j
      ring
    have hstep : ∀ i, ∑ j, (A i j + B i j) ^ 2
        = (∑ j, A i j ^ 2) + (∑ j, B i j ^ 2) + 2 * (∑ j, A i j * B i j) := by
      intro i
      calc ∑ j, (A i j + B i j) ^ 2
          = ∑ j, (A i j ^ 2 + B i j ^ 2 + 2 * (A i j * B i j)) :=
            Finset.sum_congr rfl (fun j _ => hpoint i j)
        _ = (∑ j, A i j ^ 2) + (∑ j, B i j ^ 2) + 2 * (∑ j, A i j * B i j) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc frobSq (A + B) = ∑ i, ∑ j, (A i j + B i j) ^ 2 := by
          simp [frobSq, Matrix.add_apply]
      _ = ∑ i, ((∑ j, A i j ^ 2) + (∑ j, B i j ^ 2) + 2 * (∑ j, A i j * B i j)) :=
            Finset.sum_congr rfl (fun i _ => hstep i)
      _ = (∑ i, ∑ j, A i j ^ 2) + (∑ i, ∑ j, B i j ^ 2) + 2 * (∑ i, ∑ j, A i j * B i j) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = frobSq A + frobSq B + 2 * Statlib.HighDim.MatrixAnalysis.traceInner A B := by
            simp [frobSq, hTI]
  have htrans : ∀ (l : Fin k) (M N : E),
      inner ℝ M N
        = Statlib.HighDim.MatrixAnalysis.traceInner (F.unf l M) (F.unf l N) := by
    intro l M N
    have h1 : ‖M + N‖ ^ 2 = frobSq (F.unf l M) + frobSq (F.unf l N)
        + 2 * Statlib.HighDim.MatrixAnalysis.traceInner (F.unf l M) (F.unf l N) := by
      rw [F.frob_norm l (M + N), map_add (F.unf l) M N, hfrob_add]
    have h2 : ‖M‖ ^ 2 = frobSq (F.unf l M) := F.frob_norm l M
    have h3 : ‖N‖ ^ 2 = frobSq (F.unf l N) := F.frob_norm l N
    have h4 : ‖M + N‖ ^ 2 = ‖M‖ ^ 2 + 2 * inner ℝ M N + ‖N‖ ^ 2 := by
      rw [norm_add_sq_real]
    linarith
  have hdual : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ),
      -Statlib.HighDim.MatrixAnalysis.traceInner A B
        ≤ Statlib.HighDim.MatrixAnalysis.opNorm A
          * Statlib.HighDim.Vocabulary.nuclearNorm B := by
    intro m n A B
    have h1 : Statlib.HighDim.MatrixAnalysis.traceInner (-B) A
        = -Statlib.HighDim.MatrixAnalysis.traceInner A B := by
      rw [hTI_symm (-B) A,
        show (-B : Matrix (Fin m) (Fin n) ℝ) = (-1 : ℝ) • B from by simp,
        hTI_smul_right]
      ring
    rw [← h1]
    have h2 := Statlib.HighDim.MatrixAnalysis.trace_dual_nuclear_op (-B) A
    rw [Statlib.HighDim.MatrixRecovery.nuclearNorm_neg B] at h2
    calc Statlib.HighDim.MatrixAnalysis.traceInner (-B) A
        ≤ Statlib.HighDim.Vocabulary.nuclearNorm B
          * Statlib.HighDim.MatrixAnalysis.opNorm A := h2
      _ = Statlib.HighDim.MatrixAnalysis.opNorm A
          * Statlib.HighDim.Vocabulary.nuclearNorm B := by ring
  have hrowCS : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (i : Fin m),
      -(∑ j, A i j * B i j) ≤ rowL2 (A i) * rowL2 (B i) := by
    intro m n A B i
    have hS : -(∑ j, A i j * B i j) = ∑ j, A i j * (-(B i j)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hS]
    have hQ : (∑ j, (-(B i j)) ^ 2) = (∑ j, (B i j) ^ 2) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    have hmain := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
      (fun j => A i j) (fun j => -(B i j))
    rw [hQ] at hmain
    simpa [rowL2] using hmain
  have hrowL2_nonneg : ∀ {n : ℕ} (v : Fin n → ℝ), 0 ≤ rowL2 v := by
    intro n v
    rw [rowL2]
    exact Real.sqrt_nonneg _
  have hl21_nonneg : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ), 0 ≤ l21Norm A := by
    intro m n A
    rw [l21Norm]
    exact Finset.sum_nonneg (fun i _ => hrowL2_nonneg _)
  have hsupRow : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
      (hm : (Finset.univ : Finset (Fin m)).Nonempty) (i : Fin m),
      rowL2 (A i) ≤ l2InfNorm A := by
    intro m n A hm i
    rw [l2InfNorm, dif_pos hm]
    exact Finset.le_sup' (fun i => rowL2 (A i)) (Finset.mem_univ i)
  have hrow : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
      (hm : (Finset.univ : Finset (Fin m)).Nonempty),
      -Statlib.HighDim.MatrixAnalysis.traceInner A B ≤ l2InfNorm A * l21Norm B := by
    intro m n A B hm
    have hexp : -Statlib.HighDim.MatrixAnalysis.traceInner A B
        = ∑ i, ∑ j, A i j * (-(B i j)) := by
      rw [hTI, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hexp]
    have hle1 : ∀ i, (∑ j, A i j * (-(B i j))) ≤ rowL2 (A i) * rowL2 (B i) := by
      intro i
      have hS : (∑ j, A i j * (-(B i j))) = -(∑ j, A i j * B i j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [hS]
      exact hrowCS A B i
    calc ∑ i, ∑ j, A i j * (-(B i j))
        ≤ ∑ i, rowL2 (A i) * rowL2 (B i) := Finset.sum_le_sum (fun i _ => hle1 i)
      _ ≤ ∑ i, l2InfNorm A * rowL2 (B i) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          exact mul_le_mul_of_nonneg_right (hsupRow A hm i) (hrowL2_nonneg (B i))
      _ = l2InfNorm A * ∑ i, rowL2 (B i) := by rw [Finset.mul_sum]
      _ = l2InfNorm A * l21Norm B := by rw [l21Norm]
  set Z := Zscore D X y ℙ ω
  have hWLRle : ∀ l ∈ I_LR,
      Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l Z) ≤ WLR F I_LR Z := by
    intro l hl
    have hne : I_LR.Nonempty := ⟨l, hl⟩
    rw [WLR, dif_pos hne]
    exact Finset.le_sup' (fun l => Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l Z)) hl
  have hWSPle : ∀ p ∈ I_SP, l2InfNorm (F.unf p Z) ≤ WSP F I_SP Z := by
    intro p hp
    have hne : I_SP.Nonempty := ⟨p, hp⟩
    rw [WSP, dif_pos hne]
    exact Finset.le_sup' (fun p => l2InfNorm (F.unf p Z)) hp
  have hLRsum_nonneg : 0 ≤ ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H) :=
    Finset.sum_nonneg (fun l _ => (Statlib.HighDim.MatrixAnalysis.nuclearNorm_nonneg _).1)
  have hSPsum_nonneg : 0 ≤ ∑ p ∈ I_SP, l21Norm (F.unf p H) :=
    Finset.sum_nonneg (fun p _ => hl21_nonneg _)
  have hLRterm : ∀ l ∈ I_LR, -inner ℝ Z H
      ≤ WLR F I_LR Z * Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H) := by
    intro l hl
    have h1 : -inner ℝ Z H
        = -Statlib.HighDim.MatrixAnalysis.traceInner (F.unf l Z) (F.unf l H) := by
      rw [htrans l Z H]
    rw [h1]
    have h2 := hdual (F.unf l Z) (F.unf l H)
    have h3 : Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l Z)
        * Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H)
        ≤ WLR F I_LR Z * Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H) :=
      mul_le_mul_of_nonneg_right (hWLRle l hl)
        (Statlib.HighDim.MatrixAnalysis.nuclearNorm_nonneg _).1
    linarith
  have hSPterm : ∀ p ∈ I_SP, -inner ℝ Z H ≤ WSP F I_SP Z * l21Norm (F.unf p H) := by
    intro p hp
    have h1 : -inner ℝ Z H
        = -Statlib.HighDim.MatrixAnalysis.traceInner (F.unf p Z) (F.unf p H) := by
      rw [htrans p Z H]
    rw [h1]
    haveI : Nonempty (Fin (F.nrows p)) := ⟨⟨0, F.pos_nrows p⟩⟩
    have hm : (Finset.univ : Finset (Fin (F.nrows p))).Nonempty := Finset.univ_nonempty
    have h2 := hrow (F.unf p Z) (F.unf p H) hm
    have h3 : l2InfNorm (F.unf p Z) * l21Norm (F.unf p H)
        ≤ WSP F I_SP Z * l21Norm (F.unf p H) :=
      mul_le_mul_of_nonneg_right (hWSPle p hp) (hl21_nonneg _)
    linarith
  have hLRbound : ∀ (K : ℝ), WLR F I_LR Z ≤ K * (I_LR.card : ℝ) → 0 < I_LR.card →
      -inner ℝ Z H
        ≤ K * ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H) := by
    intro K hK hpos
    have hsum : (I_LR.card : ℝ) * (-inner ℝ Z H)
        ≤ WLR F I_LR Z
          * ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H) := by
      have h := Finset.sum_le_sum (s := I_LR) (f := fun _ => -inner ℝ Z H)
        (g := fun l => WLR F I_LR Z * Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H))
        (fun l hl => hLRterm l hl)
      simpa [Finset.sum_const, Finset.mul_sum, nsmul_eq_mul] using h
    have hcpos : (0 : ℝ) < (I_LR.card : ℝ) := by exact_mod_cast hpos
    have key : (I_LR.card : ℝ) * (-inner ℝ Z H)
        ≤ (I_LR.card : ℝ)
          * (K * ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H)) := by
      calc (I_LR.card : ℝ) * (-inner ℝ Z H)
          ≤ WLR F I_LR Z
            * ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H) := hsum
        _ ≤ (K * (I_LR.card : ℝ))
            * ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H) :=
              mul_le_mul_of_nonneg_right hK hLRsum_nonneg
        _ = (I_LR.card : ℝ)
            * (K * ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H)) := by ring
    have hcne : (I_LR.card : ℝ) ≠ 0 := ne_of_gt hcpos
    have hinv : (0 : ℝ) ≤ (I_LR.card : ℝ)⁻¹ := le_of_lt (inv_pos.mpr hcpos)
    have hstep := mul_le_mul_of_nonneg_left key hinv
    have hLX : (I_LR.card : ℝ)⁻¹ * ((I_LR.card : ℝ) * (-inner ℝ Z H)) = -inner ℝ Z H := by
      rw [← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
    have hRY : (I_LR.card : ℝ)⁻¹
        * ((I_LR.card : ℝ)
          * (K * ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H)))
        = K * ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H) := by
      rw [← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
    rwa [hLX, hRY] at hstep
  have hSPbound : ∀ (K : ℝ), WSP F I_SP Z ≤ K * (I_SP.card : ℝ) → 0 < I_SP.card →
      -inner ℝ Z H ≤ K * ∑ p ∈ I_SP, l21Norm (F.unf p H) := by
    intro K hK hpos
    have hsum : (I_SP.card : ℝ) * (-inner ℝ Z H)
        ≤ WSP F I_SP Z * ∑ p ∈ I_SP, l21Norm (F.unf p H) := by
      have h := Finset.sum_le_sum (s := I_SP) (f := fun _ => -inner ℝ Z H)
        (g := fun p => WSP F I_SP Z * l21Norm (F.unf p H))
        (fun p hp => hSPterm p hp)
      simpa [Finset.sum_const, Finset.mul_sum, nsmul_eq_mul] using h
    have hcpos : (0 : ℝ) < (I_SP.card : ℝ) := by exact_mod_cast hpos
    have key : (I_SP.card : ℝ) * (-inner ℝ Z H)
        ≤ (I_SP.card : ℝ) * (K * ∑ p ∈ I_SP, l21Norm (F.unf p H)) := by
      calc (I_SP.card : ℝ) * (-inner ℝ Z H)
          ≤ WSP F I_SP Z * ∑ p ∈ I_SP, l21Norm (F.unf p H) := hsum
        _ ≤ (K * (I_SP.card : ℝ)) * ∑ p ∈ I_SP, l21Norm (F.unf p H) :=
              mul_le_mul_of_nonneg_right hK hSPsum_nonneg
        _ = (I_SP.card : ℝ) * (K * ∑ p ∈ I_SP, l21Norm (F.unf p H)) := by ring
    have hcne : (I_SP.card : ℝ) ≠ 0 := ne_of_gt hcpos
    have hinv : (0 : ℝ) ≤ (I_SP.card : ℝ)⁻¹ := le_of_lt (inv_pos.mpr hcpos)
    have hstep := mul_le_mul_of_nonneg_left key hinv
    have hLX : (I_SP.card : ℝ)⁻¹ * ((I_SP.card : ℝ) * (-inner ℝ Z H)) = -inner ℝ Z H := by
      rw [← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
    have hRY : (I_SP.card : ℝ)⁻¹
        * ((I_SP.card : ℝ) * (K * ∑ p ∈ I_SP, l21Norm (F.unf p H)))
        = K * ∑ p ∈ I_SP, l21Norm (F.unf p H) := by
      rw [← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
    rwa [hLX, hRY] at hstep
  show -inner ℝ Z H
      ≤ lamLR * ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H)
        + lamSP * ∑ p ∈ I_SP, l21Norm (F.unf p H)
  by_cases hLR0 : I_LR.card = 0
  · have hLRsum0 :
        ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H) = 0 := by
      rw [Finset.card_eq_zero.mp hLR0]
      simp
    by_cases hSP0 : I_SP.card = 0
    · exfalso
      omega
    · have hSPpos : 0 < I_SP.card := Nat.pos_of_ne_zero hSP0
      have htune : WSP F I_SP Z ≤ lamSP * (I_SP.card : ℝ) := by
        have h := htuneSP hSPpos
        simp [hLR0] at h
        linarith
      have hgoal := hSPbound lamSP htune hSPpos
      rw [hLRsum0, mul_zero, zero_add]
      exact hgoal
  · have hLRpos : 0 < I_LR.card := Nat.pos_of_ne_zero hLR0
    by_cases hSP0 : I_SP.card = 0
    · have hSPsum0 : ∑ p ∈ I_SP, l21Norm (F.unf p H) = 0 := by
        rw [Finset.card_eq_zero.mp hSP0]
        simp
      have htune : WLR F I_LR Z ≤ lamLR * (I_LR.card : ℝ) := by
        have h := htuneLR hLRpos
        simp [hSP0] at h
        linarith
      have hgoal := hLRbound lamLR htune hLRpos
      rw [hSPsum0, mul_zero, add_zero]
      exact hgoal
    · have hSPpos : 0 < I_SP.card := Nat.pos_of_ne_zero hSP0
      have htuneL : WLR F I_LR Z ≤ (2 * lamLR) * (I_LR.card : ℝ) := by
        have h := htuneLR hLRpos
        have hne : I_SP.Nonempty := Finset.card_pos.mp hSPpos
        simp [hne] at h
        have h3 : WLR F I_LR Z ≤ 2 * (lamLR * (I_LR.card : ℝ)) := by linarith
        calc WLR F I_LR Z ≤ 2 * (lamLR * (I_LR.card : ℝ)) := h3
          _ = (2 * lamLR) * (I_LR.card : ℝ) := by ring
      have htuneS : WSP F I_SP Z ≤ (2 * lamSP) * (I_SP.card : ℝ) := by
        have h := htuneSP hSPpos
        simp [hLRpos] at h
        have h3 : WSP F I_SP Z ≤ 2 * (lamSP * (I_SP.card : ℝ)) := by linarith
        calc WSP F I_SP Z ≤ 2 * (lamSP * (I_SP.card : ℝ)) := h3
          _ = (2 * lamSP) * (I_SP.card : ℝ) := by ring
      have hA := hLRbound (2 * lamLR) htuneL hLRpos
      have hB := hSPbound (2 * lamSP) htuneS hSPpos
      have hsplit : -inner ℝ Z H
          = (1 / 2) * (-inner ℝ Z H) + (1 / 2) * (-inner ℝ Z H) := by ring
      calc -inner ℝ Z H
          = (1 / 2) * (-inner ℝ Z H) + (1 / 2) * (-inner ℝ Z H) := hsplit
        _ ≤ (1 / 2)
              * ((2 * lamLR)
                * ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H))
            + (1 / 2) * ((2 * lamSP) * ∑ p ∈ I_SP, l21Norm (F.unf p H)) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left hA (by norm_num)
            · exact mul_le_mul_of_nonneg_left hB (by norm_num)
        _ = lamLR
              * ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l H)
            + lamSP * ∑ p ∈ I_SP, l21Norm (F.unf p H) := by ring
  /- @proof-region region.target-node.session.3f2c0310fa2c5a85 end -/

end Statlib.Imported
