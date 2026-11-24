import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.Vocabulary.SVD
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_1219623350_122bf110_63490b13
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_171138981_9b56beaf_d34fbe06
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_2851232268_70a9b5a2_7b2f6b1f
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_31856810_f55a5dc3_25b9ee60
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_3535158698_bddbccd8_51904771





open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_4020351893_11e32062 : ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (D : HetDesign d) (F : TensorFrame k E)
    (X : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → E)
    (y : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → ℝ)
    (ω : Ω) (lamLR lamSP : ℝ) (I_LR I_SP : Finset (Fin k)) (Mstar : E)
    (htuneLR : 0 < I_LR.card →
      lamLR * (I_LR.card : ℝ) ≥
        WLR F I_LR (Zscore D X y ℙ ω) /
          (1 + (if 0 < I_SP.card then (1 : ℝ) else 0)))
    (htuneSP : 0 < I_SP.card →
      lamSP * (I_SP.card : ℝ) ≥
        WSP F I_SP (Zscore D X y ℙ ω) /
          (1 + (if 0 < I_LR.card then (1 : ℝ) else 0)))
    (hsignLR : I_LR.Nonempty → 0 ≤ lamLR)
    (hsignSP : I_SP.Nonempty → 0 ≤ lamSP)
    (Delta : E)
    (hWLRnonneg : 0 ≤ WLR F I_LR (Zscore D X y ℙ ω))
    (hWSPnonneg : 0 ≤ WSP F I_SP (Zscore D X y ℙ ω))
    (hNucNonneg : ∀ (m n : ℕ) (B : Matrix (Fin m) (Fin n) ℝ),
      0 ≤ Statlib.HighDim.Vocabulary.nuclearNorm B)
    (hOpNonneg : ∀ (m n : ℕ) (B : Matrix (Fin m) (Fin n) ℝ),
      0 ≤ Statlib.HighDim.MatrixAnalysis.opNorm B)
    (hL21Nonneg : ∀ (m n : ℕ) (B : Matrix (Fin m) (Fin n) ℝ), 0 ≤ l21Norm B)
    (hL2InfNonneg : ∀ (m n : ℕ) (B : Matrix (Fin m) (Fin n) ℝ), 0 ≤ l2InfNorm B)
    (hRowL2Nonneg : ∀ (n : ℕ) (v : Fin n → ℝ), 0 ≤ rowL2 v)
    (Umat : (l : Fin k) → Matrix (Fin (F.nrows l)) (Fin (Matrix.rank (F.unf l Mstar))) ℝ)
    (Vmat : (l : Fin k) → Matrix (Fin (F.ncols l)) (Fin (Matrix.rank (F.unf l Mstar))) ℝ)
    (Sig : (l : Fin k) → Matrix (Fin (Matrix.rank (F.unf l Mstar)))
      (Fin (Matrix.rank (F.unf l Mstar))) ℝ)
    (Hmat : (l : Fin k) → Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ)
    (hLR : ∀ l ∈ I_LR,
      Matrix.transpose (Umat l) * Umat l = 1 ∧
      Matrix.transpose (Vmat l) * Vmat l = 1 ∧
      (∀ i j : Fin (Matrix.rank (F.unf l Mstar)), i ≠ j → Sig l i j = 0) ∧
      (∀ i : Fin (Matrix.rank (F.unf l Mstar)), 0 ≤ Sig l i i) ∧
      F.unf l Mstar = Umat l * Sig l * Matrix.transpose (Vmat l) ∧
      (let PT : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ →
          Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ :=
        fun B => Umat l * Matrix.transpose (Umat l) * B +
          ((1 : Matrix (Fin (F.nrows l)) (Fin (F.nrows l)) ℝ) -
              Umat l * Matrix.transpose (Umat l)) * B *
            (Vmat l * Matrix.transpose (Vmat l));
        let PN : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ →
          Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ :=
        fun B =>
          ((1 : Matrix (Fin (F.nrows l)) (Fin (F.nrows l)) ℝ) -
              Umat l * Matrix.transpose (Umat l)) * B *
            ((1 : Matrix (Fin (F.ncols l)) (Fin (F.ncols l)) ℝ) -
              Vmat l * Matrix.transpose (Vmat l));
        Statlib.HighDim.MatrixAnalysis.opNorm (Hmat l) ≤ 1 ∧
        Statlib.HighDim.MatrixAnalysis.traceInner (Hmat l) (F.unf l Mstar) =
          Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mstar) ∧
        Statlib.HighDim.MatrixAnalysis.traceInner (Hmat l) (F.unf l Delta) ≥
          -(Real.sqrt (Matrix.rank (F.unf l Mstar) : ℝ)) * ‖Delta‖ +
            Statlib.HighDim.Vocabulary.nuclearNorm (PN (F.unf l Delta)) ∧
        (∀ B : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ,
          Statlib.HighDim.MatrixAnalysis.traceInner (Hmat l) B ≤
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
            Statlib.HighDim.Vocabulary.nuclearNorm (PN (F.unf l Delta))))
    (Gmat : (p : Fin k) → Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ)
    (hSP : ∀ p ∈ I_SP,
      let S : Finset (Fin (F.nrows p)) := Finset.univ.filter (fun i => F.unf p Mstar i ≠ 0);
      let PS : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ →
          Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ :=
        fun D i j => if i ∈ S then D i j else 0;
      let PSc : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ →
          Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ :=
        fun D i j => if i ∈ S then 0 else D i j;
      (l2InfNorm (Gmat p) ≤ 1 ∧
        Statlib.HighDim.MatrixAnalysis.traceInner (Gmat p) (F.unf p Mstar)
            = l21Norm (F.unf p Mstar) ∧
        Statlib.HighDim.MatrixAnalysis.traceInner (Gmat p) (F.unf p Delta)
            = Statlib.HighDim.MatrixAnalysis.traceInner (PS (Gmat p)) (PS (F.unf p Delta))
              + l21Norm (PSc (F.unf p Delta)) ∧
        (∀ B : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ,
          Statlib.HighDim.MatrixAnalysis.traceInner (Gmat p) B
            ≤ l21Norm (F.unf p Mstar + B) - l21Norm (F.unf p Mstar)) ∧
        l21Norm (F.unf p Delta)
            = l21Norm (PS (F.unf p Delta)) + l21Norm (PSc (F.unf p Delta)) ∧
        l21Norm (PS (F.unf p Delta))
            ≤ Real.sqrt (suppCard (F.unf p Mstar) : ℝ)
                * Real.sqrt (frobSq (F.unf p Delta)) ∧
        Real.sqrt (frobSq (F.unf p Delta)) = ‖Delta‖))
    (hPair : ∀ (l : Fin k) (M : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ),
      inner ℝ ((F.unf l).symm M) Delta =
        Statlib.HighDim.MatrixAnalysis.traceInner M (F.unf l Delta))
    (hNorm : ∀ (l : Fin k) (M : E), ‖M‖ = Real.sqrt (frobSq (F.unf l M))),
    - inner ℝ ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω) Delta -
        inner ℝ (lamLR • (∑ l ∈ I_LR, (F.unf l).symm (Hmat l)) +
            lamSP • (∑ p ∈ I_SP, (F.unf p).symm (Gmat p))) Delta
      ≤ (xiVal D X y ℙ Mstar I_LR I_SP ω +
          2 * PsiComplex F lamLR lamSP I_LR I_SP Mstar) * ‖Delta‖ := by
  /- @proof-region region.target-node.session.e68aed71a8e6802d begin -/
  classical
  intro k d E instNACG instIPS instMeasE instBorelE Ω instMeasΩ ℙ instProb
    D F X y ω lamLR lamSP I_LR I_SP Mstar htuneLR htuneSP hsignLR hsignSP Delta
    hWLRnonneg hWSPnonneg hNucNonneg hOpNonneg hL21Nonneg hL2InfNonneg hRowL2Nonneg
    Umat Vmat Sig Hmat hLR Gmat hSP hPair hNorm
  have hscore :=
    (statopia_math_node_2851232268_70a9b5a2 D F X y ω lamLR lamSP I_LR I_SP Mstar
      htuneLR htuneSP).1 Delta
  have hinner : inner ℝ (lamLR • (∑ l ∈ I_LR, (F.unf l).symm (Hmat l))
        + lamSP • (∑ p ∈ I_SP, (F.unf p).symm (Gmat p))) Delta
      = lamLR * (∑ l ∈ I_LR, Statlib.HighDim.MatrixAnalysis.traceInner (Hmat l) (F.unf l Delta))
        + lamSP * (∑ p ∈ I_SP, Statlib.HighDim.MatrixAnalysis.traceInner (Gmat p) (F.unf p Delta)) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, sum_inner, sum_inner]
    rw [Finset.sum_congr rfl (fun l _ => hPair l (Hmat l)),
      Finset.sum_congr rfl (fun p _ => hPair p (Gmat p))]
  have hTI : ∀ {m n : ℕ} (B D : Matrix (Fin m) (Fin n) ℝ),
      Statlib.HighDim.MatrixAnalysis.traceInner B D = ∑ i, ∑ j, B i j * D i j := by
    intro m n B D
    simp [Statlib.HighDim.MatrixAnalysis.traceInner, Matrix.trace, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [Finset.sum_comm]
  have hrowCS : ∀ {n : ℕ} (v w : Fin n → ℝ),
      -(rowL2 v * rowL2 w) ≤ ∑ j, v j * w j ∧ (∑ j, v j * w j) ≤ rowL2 v * rowL2 w := by
    intro n v w
    have hsq : (∑ j, v j * w j) ^ 2 ≤ (rowL2 v * rowL2 w) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) v w
      have hv : rowL2 v ^ 2 = ∑ j, v j ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _))
      have hw : rowL2 w ^ 2 = ∑ j, w j ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _))
      calc (∑ j, v j * w j) ^ 2 ≤ (∑ j, v j ^ 2) * ∑ j, w j ^ 2 := h
        _ = (rowL2 v * rowL2 w) ^ 2 := by rw [mul_pow, hv, hw]
    have hR : 0 ≤ rowL2 v * rowL2 w :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact ⟨by nlinarith, by nlinarith⟩
  have hsup : ∀ {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ),
      (∀ i, 0 ≤ c i) → (∑ i, rowL2 (B i) * c i) ≤ l2InfNorm B * ∑ i, c i := by
    intro m n B c hc
    rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin m)) with hem | hne
    · rw [hem]; simp [l2InfNorm]
    · have hB : l2InfNorm B
          = (Finset.univ : Finset (Fin m)).sup' hne (fun i => rowL2 (B i)) := by
        unfold l2InfNorm
        rw [dif_pos hne]
      rw [hB]
      calc ∑ i, rowL2 (B i) * c i
          ≤ ∑ i, (Finset.univ : Finset (Fin m)).sup' hne (fun i => rowL2 (B i)) * c i :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
              (Finset.le_sup' (fun i => rowL2 (B i)) (Finset.mem_univ i)) (hc i))
        _ = (Finset.univ : Finset (Fin m)).sup' hne (fun i => rowL2 (B i)) * ∑ i, c i := by
            rw [Finset.mul_sum]
  have hCSlow : ∀ {m n : ℕ} (B D : Matrix (Fin m) (Fin n) ℝ),
      -(l2InfNorm B * l21Norm D) ≤ Statlib.HighDim.MatrixAnalysis.traceInner B D := by
    intro m n B D
    simp only [hTI, l21Norm]
    calc -(l2InfNorm B * ∑ i, rowL2 (D i))
        ≤ ∑ i, -(rowL2 (B i) * rowL2 (D i)) := by
          have hh := hsup B (fun i => rowL2 (D i)) (fun i => Real.sqrt_nonneg _)
          rw [Finset.sum_neg_distrib]
          linarith
      _ ≤ ∑ i, ∑ j, B i j * D i j :=
          Finset.sum_le_sum (fun i _ => (hrowCS (B i) (D i)).1)
  have hl2Inf_mono : ∀ {m n : ℕ} (B C : Matrix (Fin m) (Fin n) ℝ),
      (∀ i, rowL2 (C i) ≤ rowL2 (B i)) → l2InfNorm C ≤ l2InfNorm B := by
    intro m n B C h
    rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin m)) with hem | hne
    · have hne0 : ¬ (Finset.univ : Finset (Fin m)).Nonempty := by
        rw [hem]; simp
      have hC0 : l2InfNorm C = 0 := by
        unfold l2InfNorm
        rw [dif_neg hne0]
      have hB0 : l2InfNorm B = 0 := by
        unfold l2InfNorm
        rw [dif_neg hne0]
      exact le_of_eq (by rw [hC0, hB0])
    · have hC : l2InfNorm C
          = (Finset.univ : Finset (Fin m)).sup' hne (fun i => rowL2 (C i)) := by
        unfold l2InfNorm
        rw [dif_pos hne]
      have hB : l2InfNorm B
          = (Finset.univ : Finset (Fin m)).sup' hne (fun i => rowL2 (B i)) := by
        unfold l2InfNorm
        rw [dif_pos hne]
      rw [hC, hB]
      exact Finset.sup'_le hne _ (fun i _ => le_trans (h i)
        (Finset.le_sup' (fun i => rowL2 (B i)) (Finset.mem_univ i)))
  have hrowRes : ∀ {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin m)) (i : Fin m),
      rowL2 (((fun M' i' j => if i' ∈ S then M' i' j else 0) B) i) ≤ rowL2 (B i) := by
    intro m n B S i
    by_cases hi : i ∈ S
    · have h1 : ((fun M' i' j => if i' ∈ S then M' i' j else 0) B) i = B i := by
        funext j
        show (if i ∈ S then B i j else 0) = B i j
        rw [if_pos hi]
      rw [h1]
    · have h1 : ((fun M' i' j => if i' ∈ S then M' i' j else 0) B) i = 0 := by
        funext j
        show (if i ∈ S then B i j else 0) = (0 : ℝ)
        rw [if_neg hi]
      rw [h1]
      simp [rowL2]
  have hrestrictGen : ∀ {m n : ℕ} (B Dm : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin m)),
      l2InfNorm B ≤ 1 →
      - Statlib.HighDim.MatrixAnalysis.traceInner
          ((fun M' i j => if i ∈ S then M' i j else 0) B)
          ((fun M' i j => if i ∈ S then M' i j else 0) Dm)
        ≤ l21Norm ((fun M' i j => if i ∈ S then M' i j else 0) Dm) := by
    intro m n B Dm S hB
    have hmono : l2InfNorm ((fun M' i j => if i ∈ S then M' i j else 0) B) ≤ 1 :=
      le_trans (hl2Inf_mono B _ (fun i => hrowRes B S i)) hB
    have hlow := hCSlow ((fun M' i j => if i ∈ S then M' i j else 0) B)
      ((fun M' i j => if i ∈ S then M' i j else 0) Dm)
    have hnn : 0 ≤ l21Norm ((fun M' i j => if i ∈ S then M' i j else 0) Dm) :=
      hL21Nonneg m n _
    have h2 : l2InfNorm ((fun M' i j => if i ∈ S then M' i j else 0) B)
          * l21Norm ((fun M' i j => if i ∈ S then M' i j else 0) Dm)
        ≤ 1 * l21Norm ((fun M' i j => if i ∈ S then M' i j else 0) Dm) :=
      mul_le_mul_of_nonneg_right hmono hnn
    linarith
  have hLRmode : ∀ l ∈ I_LR,
      Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Delta)
        - Statlib.HighDim.MatrixAnalysis.traceInner (Hmat l) (F.unf l Delta)
      ≤ (1 + Real.sqrt 2) * Real.sqrt (Matrix.rank (F.unf l Mstar) : ℝ) * ‖Delta‖ := by
    intro l hl
    obtain ⟨-, -, hlow, -, -, -, -, -, htan, hsplit⟩ := (hLR l hl).2.2.2.2.2
    have hs : Real.sqrt (2 * (Matrix.rank (F.unf l Mstar) : ℝ))
        = Real.sqrt 2 * Real.sqrt (Matrix.rank (F.unf l Mstar) : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Delta)
        - Statlib.HighDim.MatrixAnalysis.traceInner (Hmat l) (F.unf l Delta)
        ≤ Real.sqrt (2 * (Matrix.rank (F.unf l Mstar) : ℝ)) * ‖Delta‖
          + Real.sqrt (Matrix.rank (F.unf l Mstar) : ℝ) * ‖Delta‖ := by
      linarith [hlow, htan, hsplit]
    rw [hs] at h1
    linarith
  have hLRsumCore : (∑ l ∈ I_LR, (Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Delta)
        - Statlib.HighDim.MatrixAnalysis.traceInner (Hmat l) (F.unf l Delta)))
      ≤ ∑ l ∈ I_LR, ((1 + Real.sqrt 2) * Real.sqrt (Matrix.rank (F.unf l Mstar) : ℝ) * ‖Delta‖) :=
    Finset.sum_le_sum fun l hl => hLRmode l hl
  have hLRwt : lamLR * (∑ l ∈ I_LR, (Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Delta)
        - Statlib.HighDim.MatrixAnalysis.traceInner (Hmat l) (F.unf l Delta)))
      ≤ lamLR * (∑ l ∈ I_LR, ((1 + Real.sqrt 2) * Real.sqrt (Matrix.rank (F.unf l Mstar) : ℝ) * ‖Delta‖)) := by
    rcases Finset.eq_empty_or_nonempty (s := I_LR) with hem | hne
    · rw [hem]; simp
    · exact mul_le_mul_of_nonneg_left hLRsumCore (hsignLR hne)
  have hSPmode : ∀ p ∈ I_SP,
      l21Norm (F.unf p Delta)
        - Statlib.HighDim.MatrixAnalysis.traceInner (Gmat p) (F.unf p Delta)
      ≤ 2 * Real.sqrt (suppCard (F.unf p Mstar) : ℝ) * ‖Delta‖ := by
    intro p hp
    obtain ⟨hinf, -, hpairD, -, hsplit, hbound, hnormD⟩ := hSP p hp
    have hres := hrestrictGen (Gmat p) (F.unf p Delta)
      (Finset.univ.filter (fun i => F.unf p Mstar i ≠ 0)) hinf
    rw [hpairD, hsplit]
    rw [hnormD] at hbound
    linarith [hres, hbound]
  have hSPsumCore : (∑ p ∈ I_SP, (l21Norm (F.unf p Delta)
        - Statlib.HighDim.MatrixAnalysis.traceInner (Gmat p) (F.unf p Delta)))
      ≤ ∑ p ∈ I_SP, (2 * Real.sqrt (suppCard (F.unf p Mstar) : ℝ) * ‖Delta‖) :=
    Finset.sum_le_sum fun p hp => hSPmode p hp
  have hSPwt : lamSP * (∑ p ∈ I_SP, (l21Norm (F.unf p Delta)
        - Statlib.HighDim.MatrixAnalysis.traceInner (Gmat p) (F.unf p Delta)))
      ≤ lamSP * (∑ p ∈ I_SP, (2 * Real.sqrt (suppCard (F.unf p Mstar) : ℝ) * ‖Delta‖)) := by
    rcases Finset.eq_empty_or_nonempty (s := I_SP) with hem | hne
    · rw [hem]; simp
    · exact mul_le_mul_of_nonneg_left hSPsumCore (hsignSP hne)
  have hcore : Rpen F lamLR lamSP I_LR I_SP Delta
        - inner ℝ (lamLR • (∑ l ∈ I_LR, (F.unf l).symm (Hmat l))
            + lamSP • (∑ p ∈ I_SP, (F.unf p).symm (Gmat p))) Delta
      ≤ 2 * PsiComplex F lamLR lamSP I_LR I_SP Mstar * ‖Delta‖ := by
    have hLRfac : lamLR * (∑ l ∈ I_LR, ((1 + Real.sqrt 2) * Real.sqrt (Matrix.rank (F.unf l Mstar) : ℝ) * ‖Delta‖))
        = ((1 + Real.sqrt 2) * lamLR * (∑ l ∈ I_LR, Real.sqrt (Matrix.rank (F.unf l Mstar) : ℝ))) * ‖Delta‖ := by
      have e1 : (∑ l ∈ I_LR, ((1 + Real.sqrt 2) * Real.sqrt (Matrix.rank (F.unf l Mstar) : ℝ) * ‖Delta‖))
          = (∑ l ∈ I_LR, ((1 + Real.sqrt 2) * Real.sqrt (Matrix.rank (F.unf l Mstar) : ℝ))) * ‖Delta‖ := by
        rw [Finset.sum_mul]
      have e2 : (∑ l ∈ I_LR, ((1 + Real.sqrt 2) * Real.sqrt (Matrix.rank (F.unf l Mstar) : ℝ)))
          = (1 + Real.sqrt 2) * (∑ l ∈ I_LR, Real.sqrt (Matrix.rank (F.unf l Mstar) : ℝ)) := by
        rw [Finset.mul_sum]
      rw [e1, e2]; ring
    have hSPfac : lamSP * (∑ p ∈ I_SP, (2 * Real.sqrt (suppCard (F.unf p Mstar) : ℝ) * ‖Delta‖))
        = (2 * lamSP * (∑ p ∈ I_SP, Real.sqrt (suppCard (F.unf p Mstar) : ℝ))) * ‖Delta‖ := by
      have e1 : (∑ p ∈ I_SP, (2 * Real.sqrt (suppCard (F.unf p Mstar) : ℝ) * ‖Delta‖))
          = (∑ p ∈ I_SP, (2 * Real.sqrt (suppCard (F.unf p Mstar) : ℝ))) * ‖Delta‖ := by
        rw [Finset.sum_mul]
      have e2 : (∑ p ∈ I_SP, (2 * Real.sqrt (suppCard (F.unf p Mstar) : ℝ)))
          = 2 * (∑ p ∈ I_SP, Real.sqrt (suppCard (F.unf p Mstar) : ℝ)) := by
        rw [Finset.mul_sum]
      rw [e1, e2]; ring
    have hrew : Rpen F lamLR lamSP I_LR I_SP Delta
        - inner ℝ (lamLR • (∑ l ∈ I_LR, (F.unf l).symm (Hmat l))
            + lamSP • (∑ p ∈ I_SP, (F.unf p).symm (Gmat p))) Delta
        = (lamLR * (∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Delta))
            - lamLR * (∑ l ∈ I_LR, Statlib.HighDim.MatrixAnalysis.traceInner (Hmat l) (F.unf l Delta)))
          + (lamSP * (∑ p ∈ I_SP, l21Norm (F.unf p Delta))
            - lamSP * (∑ p ∈ I_SP, Statlib.HighDim.MatrixAnalysis.traceInner (Gmat p) (F.unf p Delta))) := by
      rw [hinner]; simp only [Rpen, RLR, RSP]; ring
    have hLRw : lamLR * (∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Delta))
          - lamLR * (∑ l ∈ I_LR, Statlib.HighDim.MatrixAnalysis.traceInner (Hmat l) (F.unf l Delta))
        ≤ lamLR * (∑ l ∈ I_LR, ((1 + Real.sqrt 2) * Real.sqrt (Matrix.rank (F.unf l Mstar) : ℝ) * ‖Delta‖)) := by
      have hEq : lamLR * (∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Delta))
            - lamLR * (∑ l ∈ I_LR, Statlib.HighDim.MatrixAnalysis.traceInner (Hmat l) (F.unf l Delta))
          = lamLR * (∑ l ∈ I_LR, (Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Delta)
              - Statlib.HighDim.MatrixAnalysis.traceInner (Hmat l) (F.unf l Delta))) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hEq]; exact hLRwt
    have hSPw : lamSP * (∑ p ∈ I_SP, l21Norm (F.unf p Delta))
          - lamSP * (∑ p ∈ I_SP, Statlib.HighDim.MatrixAnalysis.traceInner (Gmat p) (F.unf p Delta))
        ≤ lamSP * (∑ p ∈ I_SP, (2 * Real.sqrt (suppCard (F.unf p Mstar) : ℝ) * ‖Delta‖)) := by
      have hEq : lamSP * (∑ p ∈ I_SP, l21Norm (F.unf p Delta))
            - lamSP * (∑ p ∈ I_SP, Statlib.HighDim.MatrixAnalysis.traceInner (Gmat p) (F.unf p Delta))
          = lamSP * (∑ p ∈ I_SP, (l21Norm (F.unf p Delta)
              - Statlib.HighDim.MatrixAnalysis.traceInner (Gmat p) (F.unf p Delta))) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hEq]; exact hSPwt
    have hPsi : 2 * PsiComplex F lamLR lamSP I_LR I_SP Mstar * ‖Delta‖
        = lamLR * (∑ l ∈ I_LR, ((1 + Real.sqrt 2) * Real.sqrt (Matrix.rank (F.unf l Mstar) : ℝ) * ‖Delta‖))
          + lamSP * (∑ p ∈ I_SP, (2 * Real.sqrt (suppCard (F.unf p Mstar) : ℝ) * ‖Delta‖)) := by
      simp only [PsiComplex]
      rw [hLRfac, hSPfac]
      ring
    rw [hrew, hPsi]
    linarith [hLRw, hSPw]
  linarith [hscore, hcore]
  /- @proof-region region.target-node.session.e68aed71a8e6802d end -/

end Statlib.Imported
