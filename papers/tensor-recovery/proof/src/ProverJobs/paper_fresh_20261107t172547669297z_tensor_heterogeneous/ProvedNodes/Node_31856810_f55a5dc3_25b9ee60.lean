import Statlib.HighDim.MatrixAnalysis.FenchelDualNuclearNormProx
import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.SVDFoundation
import Statlib.HighDim.MatrixAnalysis.SingularValueProperties
import Statlib.HighDim.MatrixAnalysis.SvdSortedExists
import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Statlib.HighDim.MatrixRecovery.MatrixRipRecoveryBound
import Statlib.HighDim.Vocabulary.SVD
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_1489213375_e7e91ae1_a906c2db
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_237706061_c892bce4_7beaf01f
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_264348802_5d703669_a278c5c7
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_2748078332_d0c9637b_fe86b26f
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_3252733567_2ad20fcd_ea8773dd
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_3518455474_f761235f_bfe1bd6b
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_3652286582_c38ffb49_52633c0a
open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_31856810_f55a5dc3 : ∀ {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : TensorFrame k E) (Mstar Delta : E) (I_LR : Finset (Fin k)),
    ∀ l ∈ I_LR,
      ∃ (U : Matrix (Fin (F.nrows l)) (Fin (Matrix.rank (F.unf l Mstar))) ℝ)
        (V : Matrix (Fin (F.ncols l)) (Fin (Matrix.rank (F.unf l Mstar))) ℝ)
        (Sig : Matrix (Fin (Matrix.rank (F.unf l Mstar)))
          (Fin (Matrix.rank (F.unf l Mstar))) ℝ)
        (H : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ),
        Matrix.transpose U * U = 1 ∧
        Matrix.transpose V * V = 1 ∧
        (∀ i j : Fin (Matrix.rank (F.unf l Mstar)), i ≠ j → Sig i j = 0) ∧
        (∀ i : Fin (Matrix.rank (F.unf l Mstar)), 0 ≤ Sig i i) ∧
        F.unf l Mstar = U * Sig * Matrix.transpose V ∧
        (let PT : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ →
            Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ :=
          fun B => U * Matrix.transpose U * B +
            ((1 : Matrix (Fin (F.nrows l)) (Fin (F.nrows l)) ℝ) - U * Matrix.transpose U) * B *
              (V * Matrix.transpose V);
          let PN : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ →
            Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ :=
          fun B =>
            ((1 : Matrix (Fin (F.nrows l)) (Fin (F.nrows l)) ℝ) - U * Matrix.transpose U) * B *
              ((1 : Matrix (Fin (F.ncols l)) (Fin (F.ncols l)) ℝ) - V * Matrix.transpose V);
          Statlib.HighDim.MatrixAnalysis.opNorm H ≤ 1 ∧
          Statlib.HighDim.MatrixAnalysis.traceInner H (F.unf l Mstar) =
            Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mstar) ∧
          Statlib.HighDim.MatrixAnalysis.traceInner H (F.unf l Delta) ≥
            -(Real.sqrt (Matrix.rank (F.unf l Mstar) : ℝ)) * ‖Delta‖ +
              Statlib.HighDim.Vocabulary.nuclearNorm (PN (F.unf l Delta)) ∧
          (∀ B : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ,
            Statlib.HighDim.MatrixAnalysis.traceInner H B ≤
              Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mstar + B) -
                Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mstar)) ∧
          (∀ B : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ, PT B + PN B = B) ∧
          (∀ B : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ,
            Real.sqrt (frobSq (PT B)) ≤ Real.sqrt (frobSq B)) ∧
          (∀ B : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ,
            Statlib.HighDim.Vocabulary.nuclearNorm (PT B) ≤
                Real.sqrt (2 * (Matrix.rank (F.unf l Mstar) : ℝ)) *
                  Real.sqrt (frobSq (PT B)) ∧
              Real.sqrt (2 * (Matrix.rank (F.unf l Mstar) : ℝ)) *
                  Real.sqrt (frobSq (PT B)) ≤
                Real.sqrt (2 * (Matrix.rank (F.unf l Mstar) : ℝ)) *
                  Real.sqrt (frobSq B)) ∧
          Matrix.rank (PT (F.unf l Delta)) ≤ 2 * Matrix.rank (F.unf l Mstar) ∧
          Statlib.HighDim.Vocabulary.nuclearNorm (PT (F.unf l Delta)) ≤
            Real.sqrt (2 * (Matrix.rank (F.unf l Mstar) : ℝ)) * ‖Delta‖ ∧
          Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Delta) ≤
            Statlib.HighDim.Vocabulary.nuclearNorm (PT (F.unf l Delta)) +
              Statlib.HighDim.Vocabulary.nuclearNorm (PN (F.unf l Delta))) := by
  /- @proof-region region.target-node.session.091aa9c742617db7 begin -/
  intro k E _ _ F Mstar Delta I_LR l hl
  classical
  set A : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ := (F.unf l) Mstar with hA
  set D : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ := (F.unf l) Delta with hD
  have hrm : A.rank ≤ F.nrows l := by
    have h := Matrix.rank_le_card_width A.transpose
    rw [Matrix.rank_transpose] at h
    simpa using h
  have hrn : A.rank ≤ F.ncols l := by
    have h := Matrix.rank_le_card_width A
    simpa using h
  obtain ⟨s, hs⟩ := Statlib.HighDim.MatrixAnalysis.svd_sorted_exists A
  obtain ⟨U₀, V₀, σ₀, hU₀, hV₀, hdiag₀, hnonneg₀, hdecomp₀⟩ := s
  let U : Matrix (Fin (F.nrows l)) (Fin A.rank) ℝ :=
    Statlib.HighDim.MatrixAnalysis.topCols U₀ hrm
  let V : Matrix (Fin (F.ncols l)) (Fin A.rank) ℝ :=
    Statlib.HighDim.MatrixAnalysis.topCols V₀ hrn
  let sig : Fin A.rank → ℝ := fun j => σ₀ (Fin.castLE hrm j) (Fin.castLE hrn j)
  let X : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ :=
    ((1 : Matrix (Fin (F.nrows l)) (Fin (F.nrows l)) ℝ) - U * Matrix.transpose U) * D *
      ((1 : Matrix (Fin (F.ncols l)) (Fin (F.ncols l)) ℝ) - V * Matrix.transpose V)
  have hXm : X.rank ≤ F.nrows l := by
    have h := Matrix.rank_le_card_width X.transpose
    rw [Matrix.rank_transpose] at h
    simpa using h
  have hXn : X.rank ≤ F.ncols l := by
    have h := Matrix.rank_le_card_width X
    simpa using h
  obtain ⟨sX, hsX⟩ := Statlib.HighDim.MatrixAnalysis.svd_sorted_exists X
  obtain ⟨sU, sV, sσ, hsU, hsV, hsdiag, hsnonneg, hsdecomp⟩ := sX
  let W : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ :=
    Statlib.HighDim.MatrixAnalysis.svdPosU (Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists X)) *
      Matrix.transpose (Statlib.HighDim.MatrixAnalysis.svdPosV (Classical.choice (Statlib.HighDim.MatrixAnalysis.svd_exists X)))
  let H : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ := U * Matrix.transpose V + W
  have hsplit : ∀ B : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ,
      U * Matrix.transpose U * B
        + ((1 : Matrix (Fin (F.nrows l)) (Fin (F.nrows l)) ℝ) - U * Matrix.transpose U) * B
          * (V * Matrix.transpose V)
        + ((1 : Matrix (Fin (F.nrows l)) (Fin (F.nrows l)) ℝ) - U * Matrix.transpose U) * B
          * ((1 : Matrix (Fin (F.ncols l)) (Fin (F.ncols l)) ℝ) - V * Matrix.transpose V) = B := by
    intro B
    have hR : V * Matrix.transpose V
        + ((1 : Matrix (Fin (F.ncols l)) (Fin (F.ncols l)) ℝ) - V * Matrix.transpose V) = 1 := by
      abel
    have hP : U * Matrix.transpose U
        + ((1 : Matrix (Fin (F.nrows l)) (Fin (F.nrows l)) ℝ) - U * Matrix.transpose U) = 1 := by
      abel
    rw [add_assoc, ← Matrix.mul_add, hR, Matrix.mul_one, ← Matrix.add_mul, hP, Matrix.one_mul]
  have hrank : ∀ B : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ,
      (U * Matrix.transpose U * B
        + ((1 : Matrix (Fin (F.nrows l)) (Fin (F.nrows l)) ℝ) - U * Matrix.transpose U) * B
          * (V * Matrix.transpose V)).rank ≤ 2 * A.rank := by
    intro B
    set W1 : Matrix (Fin (F.nrows l)) (Sum (Fin A.rank) (Fin A.rank)) ℝ :=
      fun i kk => Sum.elim (fun t => U i t)
        (fun t => (((1 : Matrix (Fin (F.nrows l)) (Fin (F.nrows l)) ℝ) - U * Matrix.transpose U) * B
          * V) i t) kk with hW1
    set W2 : Matrix (Sum (Fin A.rank) (Fin A.rank)) (Fin (F.ncols l)) ℝ :=
      fun kk j => Sum.elim (fun t => (Matrix.transpose U * B) t j)
        (fun t => Matrix.transpose V t j) kk with hW2
    have hprod : W1 * W2 = U * (Matrix.transpose U * B)
        + ((((1 : Matrix (Fin (F.nrows l)) (Fin (F.nrows l)) ℝ) - U * Matrix.transpose U) * B
          * V) * Matrix.transpose V) := by
      ext i j
      simp only [hW1, hW2, Matrix.add_apply]
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [Sum.elim_inl, Sum.elim_inr, Matrix.transpose_apply]
    have hre : U * Matrix.transpose U * B
        + ((1 : Matrix (Fin (F.nrows l)) (Fin (F.nrows l)) ℝ) - U * Matrix.transpose U) * B
          * (V * Matrix.transpose V)
        = U * (Matrix.transpose U * B)
          + ((((1 : Matrix (Fin (F.nrows l)) (Fin (F.nrows l)) ℝ) - U * Matrix.transpose U) * B
            * V) * Matrix.transpose V) := by
      rw [Matrix.mul_assoc U (Matrix.transpose U) B,
        ← Matrix.mul_assoc
          (((1 : Matrix (Fin (F.nrows l)) (Fin (F.nrows l)) ℝ) - U * Matrix.transpose U) * B) V
          (Matrix.transpose V)]
    rw [hre, ← hprod]
    calc (W1 * W2).rank ≤ W1.rank := Matrix.rank_mul_le_left W1 W2
      _ ≤ Fintype.card (Sum (Fin A.rank) (Fin A.rank)) := Matrix.rank_le_card_width W1
      _ = 2 * A.rank := by simp [two_mul]
  have hdecompA : A = U * Matrix.diagonal sig * Matrix.transpose V := by
    have hUentry : ∀ (i : Fin (F.nrows l)) (t : Fin A.rank), U i t = U₀ i (Fin.castLE hrm t) := by
      intro i t
      simp only [U, Statlib.HighDim.MatrixAnalysis.topCols, Matrix.submatrix_apply]
    have hVentry : ∀ (j : Fin (F.ncols l)) (t : Fin A.rank), V j t = V₀ j (Fin.castLE hrn t) := by
      intro j t
      simp only [V, Statlib.HighDim.MatrixAnalysis.topCols, Matrix.submatrix_apply]
    have hmin : A.rank ≤ min (F.nrows l) (F.ncols l) := by
      rw [Nat.min_def]
      split <;> assumption
    have htail : ∀ (k : Fin (min (F.nrows l) (F.ncols l))), A.rank ≤ k.1 →
        σ₀ (Fin.castLE (Nat.min_le_left (F.nrows l) (F.ncols l)) k)
          (Fin.castLE (Nat.min_le_right (F.nrows l) (F.ncols l)) k) = 0 := by
      intro k hk
      have h1 : σ₀ (Fin.castLE (Nat.min_le_left (F.nrows l) (F.ncols l)) k)
          (Fin.castLE (Nat.min_le_right (F.nrows l) (F.ncols l)) k)
          = HighDim.Vocabulary.singularValues A k := hs k
      rw [h1, ← Statlib.HighDim.MatrixAnalysis.singularValues_eq_vocabulary A k]
      exact (Statlib.HighDim.MatrixAnalysis.singular_value_properties A
        (Or.inl ⟨⟨0, F.pos_nrows l⟩⟩)).2.2.2 k (by omega)
    have hreindex : ∀ (f : Fin (min (F.nrows l) (F.ncols l)) → ℝ),
        (∀ k, A.rank ≤ k.1 → f k = 0) →
        (∑ k : Fin (min (F.nrows l) (F.ncols l)), f k)
          = ∑ t : Fin A.rank, f (Fin.castLE hmin t) := by
      intro f hf
      have h1 : (∑ k ∈ Finset.univ.image (Fin.castLE hmin), f k)
          = ∑ k : Fin (min (F.nrows l) (F.ncols l)), f k := by
        refine Finset.sum_subset (fun x _ => Finset.mem_univ x) ?_
        intro x _ hx
        have hxr : ¬ (x.1 < A.rank) := by
          intro hlt
          exact hx (Finset.mem_image.mpr ⟨⟨x.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        exact hf x (Nat.le_of_not_lt hxr)
      have h2 : (∑ k ∈ Finset.univ.image (Fin.castLE hmin), f k)
          = ∑ t : Fin A.rank, f (Fin.castLE hmin t) := by
        rw [Finset.sum_image]
        intro x _ y _ hxy
        exact Fin.castLE_injective hmin hxy
      rw [← h1, h2]
    have hzero_l : ∀ (k : Fin (F.nrows l)), A.rank ≤ k.1 →
        ∀ (j : Fin (F.ncols l)), j.1 = k.1 → σ₀ k j = 0 := by
      intro k hk j hj
      have hklt : k.1 < min (F.nrows l) (F.ncols l) := by
        rw [Nat.min_def]
        split
        · exact k.2
        · omega
      have hk' : k = ⟨k.1, k.2⟩ := Fin.ext rfl
      have hj' : j = ⟨k.1, by omega⟩ := Fin.ext hj
      rw [hk', hj']
      have hstep : σ₀ ⟨k.1, k.2⟩ ⟨k.1, by omega⟩
          = σ₀ (Fin.castLE (Nat.min_le_left (F.nrows l) (F.ncols l)) ⟨k.1, hklt⟩)
              (Fin.castLE (Nat.min_le_right (F.nrows l) (F.ncols l)) ⟨k.1, hklt⟩) := rfl
      rw [hstep, htail ⟨k.1, hklt⟩ hk]
    have hinner_lo : ∀ (k : Fin (F.nrows l)) (j : Fin (F.ncols l)) (hk : k.1 < A.rank),
        (∑ l₁ : Fin (F.ncols l), σ₀ k l₁ * V₀ j l₁)
          = sig ⟨k.1, hk⟩ * V₀ j (Fin.castLE hrn ⟨k.1, hk⟩) := by
      intro k j hk
      have key : (∑ l₁ : Fin (F.ncols l), σ₀ k l₁ * V₀ j l₁)
          = σ₀ k ⟨k.1, by omega⟩ * V₀ j ⟨k.1, by omega⟩ := by
        refine Finset.sum_eq_single (f := fun l₁ => σ₀ k l₁ * V₀ j l₁) ⟨k.1, by omega⟩ ?_ ?_
        · intro b _ hb
          have h0 : σ₀ k b = 0 := hdiag₀ k b (by
            intro hEq
            exact hb (Fin.ext hEq.symm))
          show σ₀ k b * V₀ j b = 0
          rw [h0, zero_mul]
        · intro ha
          exact absurd (Finset.mem_univ _) ha
      rw [key]
      show σ₀ ⟨k.1, k.2⟩ ⟨k.1, by omega⟩ * V₀ j ⟨k.1, by omega⟩
        = sig ⟨k.1, hk⟩ * V₀ j (Fin.castLE hrn ⟨k.1, hk⟩)
      simp only [sig]
      rfl
    have hinner_hi : ∀ (k : Fin (F.nrows l)) (j : Fin (F.ncols l)) (hk : A.rank ≤ k.1),
        (∑ l₁ : Fin (F.ncols l), σ₀ k l₁ * V₀ j l₁) = 0 := by
      intro k j hk
      refine Finset.sum_eq_zero (fun l₁ _ => ?_)
      by_cases hj : l₁.1 = k.1
      · rw [hzero_l k hk l₁ hj, zero_mul]
      · have h0 : σ₀ k l₁ = 0 := hdiag₀ k l₁ (by omega)
        rw [h0, zero_mul]
    have hreindex' : ∀ (f : Fin (F.nrows l) → ℝ),
        (∀ k, A.rank ≤ k.1 → f k = 0) →
        (∑ k : Fin (F.nrows l), f k) = ∑ t : Fin A.rank, f (Fin.castLE hrm t) := by
      intro f hf
      have h1 : (∑ k ∈ Finset.univ.image (Fin.castLE hrm), f k)
          = ∑ k : Fin (F.nrows l), f k := by
        refine Finset.sum_subset (fun x _ => Finset.mem_univ x) ?_
        intro x _ hx
        have hxr : ¬ (x.1 < A.rank) := by
          intro hlt
          exact hx (Finset.mem_image.mpr ⟨⟨x.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        exact hf x (Nat.le_of_not_lt hxr)
      have h2 : (∑ k ∈ Finset.univ.image (Fin.castLE hrm), f k)
          = ∑ t : Fin A.rank, f (Fin.castLE hrm t) := by
        rw [Finset.sum_image]
        intro x _ y _ hxy
        exact Fin.castLE_injective hrm hxy
      rw [← h1, h2]
    have hL : ∀ i j, A i j
        = ∑ t : Fin A.rank, U₀ i (Fin.castLE hrm t) * sig t * V₀ j (Fin.castLE hrn t) := by
      intro i j
      rw [show A i j = (U₀ * σ₀ * Matrix.transpose V₀) i j from by rw [hdecomp₀]]
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      have hstep : ∀ k : Fin (F.nrows l),
          U₀ i k * (σ₀ * Matrix.transpose V₀) k j
            = U₀ i k * (∑ l₁ : Fin (F.ncols l), σ₀ k l₁ * V₀ j l₁) := by
        intro k
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
      simp only [hstep]
      rw [hreindex' (fun k => U₀ i k * (∑ l₁ : Fin (F.ncols l), σ₀ k l₁ * V₀ j l₁))
        (fun k hk => by
          show U₀ i k * (∑ l₁ : Fin (F.ncols l), σ₀ k l₁ * V₀ j l₁) = 0
          rw [hinner_hi k j hk, mul_zero])]
      apply Finset.sum_congr rfl
      intro t _
      rw [hinner_lo (Fin.castLE hrm t) j t.2, mul_assoc]
      simp only [sig]
      rfl
    have hR : ∀ i j, (U * Matrix.diagonal sig * Matrix.transpose V) i j
        = ∑ t : Fin A.rank, U₀ i (Fin.castLE hrm t) * sig t * V₀ j (Fin.castLE hrn t) := by
      intro i j
      have hd : (U * Matrix.diagonal sig * Matrix.transpose V) i j
          = ∑ t : Fin A.rank, (U i t * sig t) * V j t := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro t _
        rw [Matrix.mul_apply, Matrix.transpose_apply]
        have hsingle : (∑ s : Fin A.rank, U i s * Matrix.diagonal sig s t) = U i t * sig t := by
          rw [show U i t * sig t = U i t * Matrix.diagonal sig t t from by
            rw [Matrix.diagonal_apply_eq]]
          exact Finset.sum_eq_single t
            (fun s _ hst => by rw [Matrix.diagonal_apply_ne sig hst, mul_zero])
            (fun ht => absurd (Finset.mem_univ t) ht)
        rw [hsingle]
      rw [hd]
      apply Finset.sum_congr rfl
      intro t _
      rw [hUentry i t, hVentry j t]
    ext i j
    rw [hR i j]
    exact hL i j
  refine ⟨U, V, Matrix.diagonal sig, H, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Statlib.HighDim.MatrixAnalysis.topCols_orth U₀ hU₀ hrm
  · exact Statlib.HighDim.MatrixAnalysis.topCols_orth V₀ hV₀ hrn
  · intro i j hij
    simp [Matrix.diagonal, hij]
  · intro i
    simpa [sig, Matrix.diagonal] using hnonneg₀ (Fin.castLE hrm i) (Fin.castLE hrn i)
  · exact hdecompA
  · have hUorth : Matrix.transpose U * U = 1 :=
      Statlib.HighDim.MatrixAnalysis.topCols_orth U₀ hU₀ hrm
    have hVorth : Matrix.transpose V * V = 1 :=
      Statlib.HighDim.MatrixAnalysis.topCols_orth V₀ hV₀ hrn
    have hcontract : ∀ B : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ,
        Real.sqrt (frobSq (U * Matrix.transpose U * B
          + ((1 : Matrix (Fin (F.nrows l)) (Fin (F.nrows l)) ℝ) - U * Matrix.transpose U) * B
            * (V * Matrix.transpose V))) ≤ Real.sqrt (frobSq B) := by
      intro B
      exact Real.sqrt_le_sqrt
        (statopia_math_node_264348802_5d703669 _ _ _ U V B hUorth hVorth)
    have hDnorm : ‖Delta‖ = Real.sqrt (frobSq D) := by
      have h := F.frob_norm l Delta
      rw [← hD] at h
      rw [← h, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg Delta)]
    have hUX : Matrix.transpose X * U = 0 := by
      have hQU : ((1 : Matrix (Fin (F.nrows l)) (Fin (F.nrows l)) ℝ) - U * Matrix.transpose U)
          * U = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hUorth, Matrix.mul_one, sub_self]
      simp only [X, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_transpose]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hQU]
      simp
    have hXV : X * V = 0 := by
      have hSV : ((1 : Matrix (Fin (F.ncols l)) (Fin (F.ncols l)) ℝ) - V * Matrix.transpose V)
          * V = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hVorth, Matrix.mul_one, sub_self]
      simp only [X]
      rw [Matrix.mul_assoc, hSV]
      simp
    have hUX' : Matrix.transpose U * X = 0 := by
      have h := congrArg Matrix.transpose hUX
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using h
    have hc := statopia_math_node_1489213375_e7e91ae1 (F.nrows l) (F.ncols l) X
    have hWop : Statlib.HighDim.MatrixAnalysis.opNorm W ≤ 1 := hc.1
    have hWX : Statlib.HighDim.MatrixAnalysis.traceInner W X
        = Statlib.HighDim.Vocabulary.nuclearNorm X := hc.2.1
    have hUtW : Matrix.transpose U * W = 0 :=
      hc.2.2.1 (Matrix.rank (F.unf l Mstar)) U hUX'
    have hWV : W * V = 0 := hc.2.2.2 (Matrix.rank (F.unf l Mstar)) V hXV
    have hHA : Statlib.HighDim.MatrixAnalysis.traceInner H A = Statlib.HighDim.Vocabulary.nuclearNorm A := by
      have htr : (Matrix.transpose W * A).trace = 0 := by
        have hz : Matrix.transpose W * U = 0 := by
          have h := congrArg Matrix.transpose hUtW
          simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using h
        rw [hdecompA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hz]
        simp
      have hsig_gen : ∀ (B : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ),
          B = U * Matrix.diagonal sig * Matrix.transpose V →
          (V * (Matrix.transpose U * B)).trace = ∑ t : Fin A.rank, sig t := by
        intro B hB
        rw [hB]
        rw [← Matrix.mul_assoc (Matrix.transpose U) (U * Matrix.diagonal sig) (Matrix.transpose V)]
        rw [← Matrix.mul_assoc (Matrix.transpose U) U (Matrix.diagonal sig)]
        rw [hUorth, Matrix.one_mul]
        rw [← Matrix.mul_assoc V (Matrix.diagonal sig) (Matrix.transpose V)]
        rw [Matrix.trace_mul_comm (V * Matrix.diagonal sig) (Matrix.transpose V)]
        rw [← Matrix.mul_assoc (Matrix.transpose V) V (Matrix.diagonal sig)]
        rw [hVorth, Matrix.one_mul, Matrix.trace_diagonal]
      have hsig : (V * (Matrix.transpose U * A)).trace = ∑ t : Fin A.rank, sig t :=
        hsig_gen A hdecompA
      have hnuc : Statlib.HighDim.Vocabulary.nuclearNorm A = ∑ t : Fin A.rank, sig t := by
        simp only [Statlib.HighDim.Vocabulary.nuclearNorm,
          Statlib.HighDim.MatrixAnalysis.singularValues_eq_vocabulary]
        have hmin : A.rank ≤ min (F.nrows l) (F.ncols l) := by
          rw [Nat.min_def]
          split <;> assumption
        have hzero : ∀ k : Fin (min (F.nrows l) (F.ncols l)),
            A.rank ≤ k.1 → HighDim.Vocabulary.singularValues A k = 0 := by
          intro k hk
          rw [← Statlib.HighDim.MatrixAnalysis.singularValues_eq_vocabulary A k]
          exact (Statlib.HighDim.MatrixAnalysis.singular_value_properties A
            (Or.inl ⟨⟨0, F.pos_nrows l⟩⟩)).2.2.2 k (by omega)
        have hre : (∑ k : Fin (min (F.nrows l) (F.ncols l)),
              HighDim.Vocabulary.singularValues A k)
            = ∑ t : Fin A.rank,
                HighDim.Vocabulary.singularValues A (Fin.castLE hmin t) := by
          have h1 : (∑ k ∈ Finset.univ.image (Fin.castLE hmin),
                HighDim.Vocabulary.singularValues A k)
              = ∑ k : Fin (min (F.nrows l) (F.ncols l)),
                  HighDim.Vocabulary.singularValues A k := by
            refine Finset.sum_subset (fun x _ => Finset.mem_univ x) ?_
            intro x _ hx
            have hxr : ¬ (x.1 < A.rank) := by
              intro hlt
              exact hx (Finset.mem_image.mpr ⟨⟨x.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            exact hzero x (Nat.le_of_not_lt hxr)
          have h2 : (∑ k ∈ Finset.univ.image (Fin.castLE hmin),
                HighDim.Vocabulary.singularValues A k)
              = ∑ t : Fin A.rank,
                  HighDim.Vocabulary.singularValues A (Fin.castLE hmin t) := by
            rw [Finset.sum_image]
            intro x _ y _ hxy
            exact Fin.castLE_injective hmin hxy
          rw [← h1, h2]
        rw [hre]
        apply Finset.sum_congr rfl
        intro t _
        rw [← hs (Fin.castLE hmin t)]
        simp only [sig]
        rfl
      simp only [Statlib.HighDim.MatrixAnalysis.traceInner, H]
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.add_mul,
        Matrix.trace_add, Matrix.mul_assoc, htr, hsig, hnuc]
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact statopia_math_node_3652286582_c38ffb49 _ _ _ U V W hUorth hVorth hUtW hWV hWop
    · exact hHA
    · have h3 := statopia_math_node_3252733567_2ad20fcd (F.nrows l) (F.ncols l)
        (Matrix.rank (F.unf l Mstar)) U V W D hUorth hVorth hUtW hWV hWX
      rw [hDnorm]
      exact h3
    · have hHop : Statlib.HighDim.MatrixAnalysis.opNorm H ≤ 1 :=
        statopia_math_node_3652286582_c38ffb49 _ _ _ U V W hUorth hVorth hUtW hWV hWop
      exact statopia_math_node_3518455474_f761235f (F.nrows l) (F.ncols l) H A hHop hHA
    · intro B
      exact hsplit B
    · intro B
      exact hcontract B
    · intro B
      refine ⟨?_, ?_⟩
      · exact Statlib.HighDim.MatrixRecovery.nuclearNorm_le_sqrt_two_mul_rank_mul_frobenius_of_rank_le
          (r := A.rank) (hrank B)
      · exact mul_le_mul_of_nonneg_left (hcontract B) (Real.sqrt_nonneg _)
    · exact hrank D
    · calc Statlib.HighDim.Vocabulary.nuclearNorm (U * Matrix.transpose U * D
            + ((1 : Matrix (Fin (F.nrows l)) (Fin (F.nrows l)) ℝ) - U * Matrix.transpose U) * D
              * (V * Matrix.transpose V))
          ≤ Real.sqrt (2 * (A.rank : ℝ)) * Real.sqrt (frobSq (U * Matrix.transpose U * D
              + ((1 : Matrix (Fin (F.nrows l)) (Fin (F.nrows l)) ℝ) - U * Matrix.transpose U) * D
                * (V * Matrix.transpose V))) :=
            Statlib.HighDim.MatrixRecovery.nuclearNorm_le_sqrt_two_mul_rank_mul_frobenius_of_rank_le
              (r := A.rank) (hrank D)
      _ ≤ Real.sqrt (2 * (A.rank : ℝ)) * Real.sqrt (frobSq D) :=
            mul_le_mul_of_nonneg_left (hcontract D) (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * (A.rank : ℝ)) * ‖Delta‖ := by rw [hDnorm]
    · have h1 : HighDim.Vocabulary.nuclearNorm D
          = HighDim.Vocabulary.nuclearNorm
              (U * U.transpose * D + (1 - U * U.transpose) * D * (V * V.transpose)
                + (1 - U * U.transpose) * D * (1 - V * V.transpose)) := by
        rw [hsplit D]
      rw [h1]
      exact Statlib.HighDim.MatrixAnalysis.nuclearNorm_add_le _ _
  /- @proof-region region.target-node.session.091aa9c742617db7 end -/

end Statlib.Imported
