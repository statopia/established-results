import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Statlib.HighDim.Vocabulary.SVD
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

theorem heterogeneous_deterministic_bound
    {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (D : HetDesign d) (F : TensorFrame k E)
    (X : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → E)
    (y : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → ℝ)
    (hX : ∀ j, Measurable (X j)) (hy : ∀ j, Measurable (y j))
    (hX2 : ∀ j, MemLp (X j) 2 ℙ)
    (hBint : Integrable (fun ω => Bhat D X y ω) ℙ)
    (hSint : ∀ H : E,
      Integrable (fun ω => ∑ j ∈ Jidx D, (afun D j * inner ℝ (X j ω) H) • X j ω) ℙ)
    (Mstar Mtilde : E) (ω : Ω)
    (lamLR lamSP lamGEO lamAR φ : ℝ) (t : Fin k)
    (I_LR I_SP I_GEO : Finset (Fin k))
    (Lg : (g : Fin k) → Matrix (Fin (F.nrows g)) (Fin (F.nrows g)) ℝ)
    (hLg : ∀ g ∈ I_GEO, Matrix.PosSemidef (Lg g))
    (hlamGEO : 0 ≤ lamGEO)
    (hlamAR : 0 ≤ lamAR)
    (hphi : |φ| < 1)
    (μ : ℝ) (hμ : 0 < μ)
    (hcurve : ∀ H : E, μ * ‖H‖ ^ 2 ≤ inner ℝ H (Sfun D X ℙ H))
    (htuneLR : 0 < I_LR.card →
      lamLR * (I_LR.card : ℝ) ≥
        WLR F I_LR (Zscore D X y ℙ ω) /
          (1 + if 0 < I_SP.card then (1 : ℝ) else 0))
    (htuneSP : 0 < I_SP.card →
      lamSP * (I_SP.card : ℝ) ≥
        WSP F I_SP (Zscore D X y ℙ ω) /
          (1 + if 0 < I_LR.card then (1 : ℝ) else 0))
    (hmin : ∀ M : E,
      Ltilde D X y ℙ ω Mtilde + Rpen F lamLR lamSP I_LR I_SP Mtilde
          + Qpen F lamGEO lamAR I_GEO φ t Lg Mtilde ≤
        Ltilde D X y ℙ ω M + Rpen F lamLR lamSP I_LR I_SP M
          + Qpen F lamGEO lamAR I_GEO φ t Lg M) :
    ‖Mtilde - Mstar‖ ≤
        min (oracleBound1 (xiVal D X y ℙ Mstar I_LR I_SP ω)
                (PsiComplex F lamLR lamSP I_LR I_SP Mstar) μ
                (Qpen F lamGEO lamAR I_GEO φ t Lg Mstar))
            (oracleBound2 (xiVal D X y ℙ Mstar I_LR I_SP ω) μ
                (Rpen F lamLR lamSP I_LR I_SP Mstar)
                (Qpen F lamGEO lamAR I_GEO φ t Lg Mstar))
      ∧
      Qpen F lamGEO lamAR I_GEO φ t Lg (Mtilde - Mstar) ≤
        Qpen F lamGEO lamAR I_GEO φ t Lg Mstar
          + (xiVal D X y ℙ Mstar I_LR I_SP ω
              + 2 * PsiComplex F lamLR lamSP I_LR I_SP Mstar) ^ 2 / (8 * μ)
:= by
  /- @proof-region region.root.a7594e645df5 begin -/
  have hL2Inf_nonneg : ∀ {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ), 0 ≤ l2InfNorm B := by
    intro m n B
    unfold l2InfNorm
    by_cases hm : (Finset.univ : Finset (Fin m)).Nonempty
    · rw [dif_pos hm]
      obtain ⟨i, hi⟩ := hm
      exact le_trans (Real.sqrt_nonneg _)
        (Finset.le_sup' (fun i => rowL2 (B i)) hi)
    · simp only [dif_neg hm]
      exact le_refl 0
  have hWLR_nonneg : 0 ≤ WLR F I_LR (Zscore D X y ℙ ω) := by
    by_cases hne : I_LR.Nonempty
    · simp only [WLR, dif_pos hne]
      obtain ⟨i, hi⟩ := hne
      exact le_trans
        (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg (F.unf i (Zscore D X y ℙ ω)))
        (Finset.le_sup'
          (fun l => Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l (Zscore D X y ℙ ω))) hi)
    · simp only [WLR, dif_neg hne]
      exact le_refl 0
  have hWSP_nonneg : 0 ≤ WSP F I_SP (Zscore D X y ℙ ω) := by
    by_cases hne : I_SP.Nonempty
    · simp only [WSP, dif_pos hne]
      obtain ⟨i, hi⟩ := hne
      exact le_trans (hL2Inf_nonneg (F.unf i (Zscore D X y ℙ ω)))
        (Finset.le_sup' (fun p => l2InfNorm (F.unf p (Zscore D X y ℙ ω))) hi)
    · simp only [WSP, dif_neg hne]
      exact le_refl 0
  have hdenLR_pos : (0 : ℝ) < 1 + (if 0 < I_SP.card then (1 : ℝ) else 0) := by
    split <;> norm_num
  have hdenSP_pos : (0 : ℝ) < 1 + (if 0 < I_LR.card then (1 : ℝ) else 0) := by
    split <;> norm_num
  have hlamLR : I_LR.Nonempty → 0 ≤ lamLR := by
    intro hne
    have hcard : 0 < I_LR.card := Finset.card_pos.mpr hne
    have htune := htuneLR hcard
    have hquot : 0 ≤ WLR F I_LR (Zscore D X y ℙ ω) /
        (1 + (if 0 < I_SP.card then (1 : ℝ) else 0)) :=
      div_nonneg hWLR_nonneg hdenLR_pos.le
    have hcardR : (0 : ℝ) < (I_LR.card : ℝ) := by exact_mod_cast hcard
    by_contra hneg
    rw [not_le] at hneg
    have hprod : lamLR * (I_LR.card : ℝ) < 0 := mul_neg_of_neg_of_pos hneg hcardR
    linarith
  have hlamSP : I_SP.Nonempty → 0 ≤ lamSP := by
    intro hne
    have hcard : 0 < I_SP.card := Finset.card_pos.mpr hne
    have htune := htuneSP hcard
    have hquot : 0 ≤ WSP F I_SP (Zscore D X y ℙ ω) /
        (1 + (if 0 < I_LR.card then (1 : ℝ) else 0)) :=
      div_nonneg hWSP_nonneg hdenSP_pos.le
    have hcardR : (0 : ℝ) < (I_SP.card : ℝ) := by exact_mod_cast hcard
    by_contra hneg
    rw [not_le] at hneg
    have hprod : lamSP * (I_SP.card : ℝ) < 0 := mul_neg_of_neg_of_pos hneg hcardR
    linarith
  have hRowL2Nonneg : ∀ (n : ℕ) (v : Fin n → ℝ), 0 ≤ rowL2 v := by
    intro n v
    exact Real.sqrt_nonneg _
  have hL21Nonneg : ∀ (m n : ℕ) (B : Matrix (Fin m) (Fin n) ℝ), 0 ≤ l21Norm B := by
    intro m n B
    unfold l21Norm
    exact Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
  have hOpNonneg : ∀ (m n : ℕ) (B : Matrix (Fin m) (Fin n) ℝ),
      0 ≤ Statlib.HighDim.MatrixAnalysis.opNorm B := by
    intro m n B
    exact Statlib.HighDim.MatrixAnalysis.opNorm_nonneg B
  have hNucNonneg : ∀ (m n : ℕ) (B : Matrix (Fin m) (Fin n) ℝ),
      0 ≤ Statlib.HighDim.Vocabulary.nuclearNorm B := by
    intro m n B
    exact (Statlib.HighDim.MatrixAnalysis.nuclearNorm_nonneg B).1
  have hL2InfNonneg' : ∀ (m n : ℕ) (B : Matrix (Fin m) (Fin n) ℝ), 0 ≤ l2InfNorm B :=
    fun m n B => hL2Inf_nonneg B
  obtain ⟨B, _, _, _, _, _, hBexp, _, hQnn, _, hBCauchy⟩ :=
    statopia_math_node_4197509073_ddcdc5dc (F := F) lamGEO lamAR φ t I_GEO Lg hlamGEO hlamAR hLg
  have hscore : ∀ H : E,
      - inner ℝ ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω) H ≤
        xiVal D X y ℙ Mstar I_LR I_SP ω * ‖H‖ + Rpen F lamLR lamSP I_LR I_SP H :=
    fun H => statopia_math_node_3893310817_82cc95a6 D F X y Mstar ω lamLR lamSP φ t I_LR I_SP I_GEO
      Lg htuneLR htuneSP H
  have hpen := statopia_math_node_260531927_35bed4c0 D F X y Mstar Mtilde ω lamLR lamSP lamGEO lamAR φ t
    I_LR I_SP I_GEO Lg hSint μ hμ hcurve hLg hlamGEO hlamAR hlamLR hlamSP hscore hmin
  have key : ∀ (xi C x : ℝ), μ * x ^ 2 - xi * x - C ≤ 0 →
      x ≤ xi / (2 * μ) + Real.sqrt (xi ^ 2 / (4 * μ ^ 2) + C / μ) := by
    intro xi C x hq
    have hid : μ * (x - xi / (2 * μ)) ^ 2 = μ * x ^ 2 - xi * x + xi ^ 2 / (4 * μ) := by
      field_simp
      ring
    have hmul : μ * (x - xi / (2 * μ)) ^ 2 ≤ C + xi ^ 2 / (4 * μ) := by
      rw [hid]
      linarith
    have hR : (xi ^ 2 / (4 * μ ^ 2) + C / μ) * μ = C + xi ^ 2 / (4 * μ) := by
      field_simp
      ring
    have hsq : (x - xi / (2 * μ)) ^ 2 ≤ xi ^ 2 / (4 * μ ^ 2) + C / μ := by
      nlinarith [hmul, hR, hμ]
    have hsqrt : x - xi / (2 * μ) ≤ Real.sqrt (xi ^ 2 / (4 * μ ^ 2) + C / μ) :=
      calc x - xi / (2 * μ) ≤ |x - xi / (2 * μ)| := le_abs_self _
        _ = Real.sqrt ((x - xi / (2 * μ)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (xi ^ 2 / (4 * μ ^ 2) + C / μ) := Real.sqrt_le_sqrt hsq
    linarith
  have hTwoBounds : ∀ (S QM QD x : ℝ), 0 ≤ QM → 0 ≤ QD →
      2 * μ * x ^ 2 + 2 * QD ≤ S * x + 2 * (Real.sqrt QM * Real.sqrt QD) →
      (x ≤ (S + Real.sqrt (S ^ 2 + 4 * μ * QM)) / (4 * μ)) ∧
      (QD ≤ QM + S ^ 2 / (8 * μ)) := by
    intro Sc QMc QDc xc hQM hQD hc
    have ha2 : Real.sqrt QMc ^ 2 = QMc := Real.sq_sqrt hQM
    have hq2 : Real.sqrt QDc ^ 2 = QDc := Real.sq_sqrt hQD
    have hS0 : μ * xc ^ 2 - (Sc / 2) * xc - QMc / 4 ≤ 0 := by
      nlinarith [hc, ha2, hq2, sq_nonneg (Real.sqrt QDc - Real.sqrt QMc / 2)]
    have hb := key (Sc / 2) (QMc / 4) xc hS0
    have hrad : (Sc / 2) ^ 2 / (4 * μ ^ 2) + (QMc / 4) / μ
        = (Sc ^ 2 + 4 * μ * QMc) / (4 * μ) ^ 2 := by
      have hμne : μ ≠ 0 := ne_of_gt hμ
      field_simp
      ring
    have hsqid : Real.sqrt ((Sc ^ 2 + 4 * μ * QMc) / (4 * μ) ^ 2)
        = Real.sqrt (Sc ^ 2 + 4 * μ * QMc) / (4 * μ) := by
      have hrw : (Sc ^ 2 + 4 * μ * QMc) / (4 * μ) ^ 2
          = (1 / (4 * μ)) ^ 2 * (Sc ^ 2 + 4 * μ * QMc) := by
        ring
      rw [hrw, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (1 / (4 * μ)) ^ 2)]
      rw [Real.sqrt_sq_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * μ))]
      ring
    refine ⟨?_, ?_⟩
    · have hstep : (Sc / 2) / (2 * μ)
            + Real.sqrt ((Sc / 2) ^ 2 / (4 * μ ^ 2) + (QMc / 4) / μ)
          = (Sc + Real.sqrt (Sc ^ 2 + 4 * μ * QMc)) / (4 * μ) := by
        rw [hrad, hsqid]
        have hμne : μ ≠ 0 := ne_of_gt hμ
        field_simp
        ring
      rw [← hstep]
      exact hb
    · have h1 : Real.sqrt QDc ^ 2 ≤ QMc + Sc * xc - 2 * μ * xc ^ 2 := by
        nlinarith [hc, ha2, hq2, sq_nonneg (Real.sqrt QDc - Real.sqrt QMc)]
      have h2 : Sc * xc - 2 * μ * xc ^ 2 ≤ Sc ^ 2 / (8 * μ) := by
        have h8 : (0 : ℝ) < 8 * μ := by positivity
        have h8ne : 8 * μ ≠ 0 := ne_of_gt h8
        have hkey : Sc ^ 2 - (Sc * xc - 2 * μ * xc ^ 2) * (8 * μ)
            = (Sc - 4 * μ * xc) ^ 2 := by ring
        have hsq : (0 : ℝ) ≤ (Sc - 4 * μ * xc) ^ 2 := sq_nonneg _
        have hmul : (Sc * xc - 2 * μ * xc ^ 2) * (8 * μ) ≤ Sc ^ 2 := by linarith
        calc Sc * xc - 2 * μ * xc ^ 2
            = (Sc * xc - 2 * μ * xc ^ 2) * (8 * μ) * (8 * μ)⁻¹ := by
              field_simp
          _ ≤ Sc ^ 2 * (8 * μ)⁻¹ := mul_le_mul_of_nonneg_right hmul (by positivity)
          _ = Sc ^ 2 / (8 * μ) := by ring
      rw [← hq2]
      linarith
  
  have hbound2 : ‖Mtilde - Mstar‖ ≤
      oracleBound2 (xiVal D X y ℙ Mstar I_LR I_SP ω) μ
        (Rpen F lamLR lamSP I_LR I_SP Mstar)
        (Qpen F lamGEO lamAR I_GEO φ t Lg Mstar) := by
    have h := key (xiVal D X y ℙ Mstar I_LR I_SP ω)
      (2 * Rpen F lamLR lamSP I_LR I_SP Mstar + Qpen F lamGEO lamAR I_GEO φ t Lg Mstar)
      ‖Mtilde - Mstar‖ (by linarith [hpen])
    rw [oracleBound2]
    exact h
  have hTI : ∀ {m n : ℕ} (A1 A2 : Matrix (Fin m) (Fin n) ℝ),
      Statlib.HighDim.MatrixAnalysis.traceInner A1 A2 = ∑ i, ∑ j, A1 i j * A2 i j := by
    intro m n A1 A2
    simp only [Statlib.HighDim.MatrixAnalysis.traceInner, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  have hIN : ∀ (X1 X2 : E), inner ℝ X1 X2 = (‖X1 + X2‖ ^ 2 - ‖X1 - X2‖ ^ 2) / 4 := by
    intro X1 X2
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  have hpol : ∀ {m n : ℕ} (A1 A2 : Matrix (Fin m) (Fin n) ℝ),
      (frobSq (A1 + A2) - frobSq (A1 - A2)) / 4 = ∑ i, ∑ j, A1 i j * A2 i j := by
    intro m n A1 A2
    rw [div_eq_iff (by norm_num : (4 : ℝ) ≠ 0)]
    simp only [Finset.sum_mul]
    unfold frobSq
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [Matrix.add_apply, Matrix.sub_apply]
    ring
  have hNorm : ∀ (l : Fin k) (M : E), ‖M‖ = Real.sqrt (frobSq (F.unf l M)) := by
    intro l M
    rw [← F.frob_norm l M, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg M)]
  have hPair : ∀ (l : Fin k) (M : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ),
      inner ℝ ((F.unf l).symm M) (Mtilde - Mstar) =
        Statlib.HighDim.MatrixAnalysis.traceInner M (F.unf l (Mtilde - Mstar)) := by
    intro l M
    set D := F.unf l (Mtilde - Mstar) with hD
    have h1 : ‖(F.unf l).symm M + (Mtilde - Mstar)‖ ^ 2 = frobSq (M + D) := by
      rw [F.frob_norm l]
      simp [D]
    have h2 : ‖(F.unf l).symm M - (Mtilde - Mstar)‖ ^ 2 = frobSq (M - D) := by
      rw [F.frob_norm l]
      simp [D]
    calc inner ℝ ((F.unf l).symm M) (Mtilde - Mstar)
        = (‖(F.unf l).symm M + (Mtilde - Mstar)‖ ^ 2
            - ‖(F.unf l).symm M - (Mtilde - Mstar)‖ ^ 2) / 4 := hIN _ _
      _ = (frobSq (M + D) - frobSq (M - D)) / 4 := by rw [h1, h2]
      _ = ∑ i, ∑ j, M i j * D i j := hpol M D
      _ = Statlib.HighDim.MatrixAnalysis.traceInner M D := (hTI M D).symm
      _ = Statlib.HighDim.MatrixAnalysis.traceInner M (F.unf l (Mtilde - Mstar)) := by rw [hD]
  have hdataLR : ∀ l : Fin k,
      ∃ (U : Matrix (Fin (F.nrows l)) (Fin (Matrix.rank (F.unf l Mstar))) ℝ)
        (V : Matrix (Fin (F.ncols l)) (Fin (Matrix.rank (F.unf l Mstar))) ℝ)
        (Sig : Matrix (Fin (Matrix.rank (F.unf l Mstar)))
          (Fin (Matrix.rank (F.unf l Mstar))) ℝ)
        (H : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ),
        (l ∈ I_LR →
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
            Statlib.HighDim.MatrixAnalysis.traceInner H (F.unf l (Mtilde - Mstar)) ≥
              -(Real.sqrt (Matrix.rank (F.unf l Mstar) : ℝ)) * ‖Mtilde - Mstar‖ +
                Statlib.HighDim.Vocabulary.nuclearNorm (PN (F.unf l (Mtilde - Mstar))) ∧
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
            Matrix.rank (PT (F.unf l (Mtilde - Mstar))) ≤ 2 * Matrix.rank (F.unf l Mstar) ∧
            Statlib.HighDim.Vocabulary.nuclearNorm (PT (F.unf l (Mtilde - Mstar))) ≤
              Real.sqrt (2 * (Matrix.rank (F.unf l Mstar) : ℝ)) * ‖Mtilde - Mstar‖ ∧
            Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l (Mtilde - Mstar)) ≤
              Statlib.HighDim.Vocabulary.nuclearNorm (PT (F.unf l (Mtilde - Mstar))) +
                Statlib.HighDim.Vocabulary.nuclearNorm (PN (F.unf l (Mtilde - Mstar))))) := by
    intro l
    by_cases hl : l ∈ I_LR
    · obtain ⟨U, V, Sig, H, hbody⟩ :=
        statopia_math_node_31856810_f55a5dc3 F Mstar (Mtilde - Mstar) I_LR l hl
      exact ⟨U, V, Sig, H, fun _ => hbody⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hl⟩
  choose Umat Vmat Sigmat Hmat hLR using hdataLR
  have hdataSP : ∀ p : Fin k,
      ∃ G : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ,
        (p ∈ I_SP →
          let S : Finset (Fin (F.nrows p)) := Finset.univ.filter (fun i => F.unf p Mstar i ≠ 0);
          let PS : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ →
              Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ :=
            fun D i j => if i ∈ S then D i j else 0;
          let PSc : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ →
              Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ :=
            fun D i j => if i ∈ S then 0 else D i j;
          l2InfNorm G ≤ 1 ∧
            Statlib.HighDim.MatrixAnalysis.traceInner G (F.unf p Mstar)
                = l21Norm (F.unf p Mstar) ∧
            Statlib.HighDim.MatrixAnalysis.traceInner G (F.unf p (Mtilde - Mstar))
                = Statlib.HighDim.MatrixAnalysis.traceInner (PS G)
                    (PS (F.unf p (Mtilde - Mstar)))
                  + l21Norm (PSc (F.unf p (Mtilde - Mstar))) ∧
            (∀ B : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ,
              Statlib.HighDim.MatrixAnalysis.traceInner G B
                ≤ l21Norm (F.unf p Mstar + B) - l21Norm (F.unf p Mstar)) ∧
            l21Norm (F.unf p (Mtilde - Mstar))
                = l21Norm (PS (F.unf p (Mtilde - Mstar)))
                  + l21Norm (PSc (F.unf p (Mtilde - Mstar))) ∧
            l21Norm (PS (F.unf p (Mtilde - Mstar)))
                ≤ Real.sqrt (suppCard (F.unf p Mstar) : ℝ)
                    * Real.sqrt (frobSq (F.unf p (Mtilde - Mstar))) ∧
            Real.sqrt (frobSq (F.unf p (Mtilde - Mstar))) = ‖Mtilde - Mstar‖) := by
    intro p
    by_cases hp : p ∈ I_SP
    · obtain ⟨G, hbody⟩ :=
        statopia_math_node_3535158698_bddbccd8 F Mstar (Mtilde - Mstar) I_SP p hp
      exact ⟨G, fun _ => hbody⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose Gmat hSP using hdataSP
  have hsumInner : ∀ (s : Finset (Fin k)) (f : Fin k → E),
      inner ℝ (∑ l ∈ s, f l) (Mtilde - Mstar) = ∑ l ∈ s, inner ℝ (f l) (Mtilde - Mstar) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, inner_add_left, ih]
  have hsmulInner : ∀ (c : ℝ) (x : E),
      inner ℝ (c • x) (Mtilde - Mstar) = c * inner ℝ x (Mtilde - Mstar) := by
    intro c x
    rw [real_inner_smul_left]
  have hS1 : (∑ l ∈ I_LR,
        Statlib.HighDim.MatrixAnalysis.traceInner (Hmat l) (F.unf l (Mtilde - Mstar)))
      = inner ℝ (∑ l ∈ I_LR, (F.unf l).symm (Hmat l)) (Mtilde - Mstar) := by
    rw [hsumInner]
    exact Finset.sum_congr rfl (fun l _ => (hPair l (Hmat l)).symm)
  have hS2 : (∑ p ∈ I_SP,
        Statlib.HighDim.MatrixAnalysis.traceInner (Gmat p) (F.unf p (Mtilde - Mstar)))
      = inner ℝ (∑ p ∈ I_SP, (F.unf p).symm (Gmat p)) (Mtilde - Mstar) := by
    rw [hsumInner]
    exact Finset.sum_congr rfl (fun p _ => (hPair p (Gmat p)).symm)
  have hS1le : (∑ l ∈ I_LR,
        Statlib.HighDim.MatrixAnalysis.traceInner (Hmat l) (F.unf l (Mtilde - Mstar)))
      ≤ ∑ l ∈ I_LR, (Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mtilde)
          - Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mstar)) := by
    refine Finset.sum_le_sum (fun l hl => ?_)
    have hsub := (hLR l hl).2.2.2.2.2
    dsimp only at hsub
    have hA : F.unf l Mstar + F.unf l (Mtilde - Mstar) = F.unf l Mtilde := by
      rw [← map_add]
      congr 1
      abel
    have h4 := hsub.2.2.2.1 (F.unf l (Mtilde - Mstar))
    rw [hA] at h4
    exact h4
  have hS2le : (∑ p ∈ I_SP,
        Statlib.HighDim.MatrixAnalysis.traceInner (Gmat p) (F.unf p (Mtilde - Mstar)))
      ≤ ∑ p ∈ I_SP, (l21Norm (F.unf p Mtilde) - l21Norm (F.unf p Mstar)) := by
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hsub := hSP p hp
    dsimp only at hsub
    have hA : F.unf p Mstar + F.unf p (Mtilde - Mstar) = F.unf p Mtilde := by
      rw [← map_add]
      congr 1
      abel
    have h4 := hsub.2.2.2.1 (F.unf p (Mtilde - Mstar))
    rw [hA] at h4
    exact h4
  have hfin : lamLR * (∑ l ∈ I_LR,
        Statlib.HighDim.MatrixAnalysis.traceInner (Hmat l) (F.unf l (Mtilde - Mstar)))
      + lamSP * (∑ p ∈ I_SP,
        Statlib.HighDim.MatrixAnalysis.traceInner (Gmat p) (F.unf p (Mtilde - Mstar)))
      ≤ Rpen F lamLR lamSP I_LR I_SP Mtilde - Rpen F lamLR lamSP I_LR I_SP Mstar := by
    have b1 : lamLR * (∑ l ∈ I_LR,
          Statlib.HighDim.MatrixAnalysis.traceInner (Hmat l) (F.unf l (Mtilde - Mstar)))
        ≤ lamLR * ((∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mtilde))
            - ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mstar)) := by
      rcases Finset.eq_empty_or_nonempty I_LR with hem | hne
      · subst hem
        simp
      · refine mul_le_mul_of_nonneg_left ?_ (hlamLR hne)
        rw [← Finset.sum_sub_distrib]
        exact hS1le
    have b2 : lamSP * (∑ p ∈ I_SP,
          Statlib.HighDim.MatrixAnalysis.traceInner (Gmat p) (F.unf p (Mtilde - Mstar)))
        ≤ lamSP * ((∑ p ∈ I_SP, l21Norm (F.unf p Mtilde))
            - ∑ p ∈ I_SP, l21Norm (F.unf p Mstar)) := by
      rcases Finset.eq_empty_or_nonempty I_SP with hem | hne
      · subst hem
        simp
      · refine mul_le_mul_of_nonneg_left ?_ (hlamSP hne)
        rw [← Finset.sum_sub_distrib]
        exact hS2le
    have hRt : Rpen F lamLR lamSP I_LR I_SP Mtilde - Rpen F lamLR lamSP I_LR I_SP Mstar
        = lamLR * ((∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mtilde))
              - ∑ l ∈ I_LR, Statlib.HighDim.Vocabulary.nuclearNorm (F.unf l Mstar))
          + lamSP * ((∑ p ∈ I_SP, l21Norm (F.unf p Mtilde))
              - ∑ p ∈ I_SP, l21Norm (F.unf p Mstar)) := by
      unfold Rpen RLR RSP
      ring
    rw [hRt]
    exact add_le_add b1 b2
  have hVstar : inner ℝ
      (lamLR • (∑ l ∈ I_LR, (F.unf l).symm (Hmat l))
        + lamSP • (∑ p ∈ I_SP, (F.unf p).symm (Gmat p))) (Mtilde - Mstar)
      ≤ Rpen F lamLR lamSP I_LR I_SP Mtilde - Rpen F lamLR lamSP I_LR I_SP Mstar := by
    have e1 : inner ℝ (lamLR • (∑ l ∈ I_LR, (F.unf l).symm (Hmat l))) (Mtilde - Mstar)
        = lamLR * (∑ l ∈ I_LR,
            Statlib.HighDim.MatrixAnalysis.traceInner (Hmat l) (F.unf l (Mtilde - Mstar))) := by
      rw [hsmulInner, hS1]
    have e2 : inner ℝ (lamSP • (∑ p ∈ I_SP, (F.unf p).symm (Gmat p))) (Mtilde - Mstar)
        = lamSP * (∑ p ∈ I_SP,
            Statlib.HighDim.MatrixAnalysis.traceInner (Gmat p) (F.unf p (Mtilde - Mstar))) := by
      rw [hsmulInner, hS2]
    rw [inner_add_left, e1, e2]
    exact hfin
  have hBp : ∀ M H : E, Bpen F lamGEO lamAR I_GEO φ t Lg M H = B M H := by
    intro M H
    unfold Bpen
    rw [hBexp M H]
    ring
  have hCS : -(2 * Bpen F lamGEO lamAR I_GEO φ t Lg Mstar (Mtilde - Mstar)) ≤
      2 * (Real.sqrt (Qpen F lamGEO lamAR I_GEO φ t Lg Mstar) *
        Real.sqrt (Qpen F lamGEO lamAR I_GEO φ t Lg (Mtilde - Mstar))) := by
    have hle : -(B Mstar (Mtilde - Mstar)) ≤
        Real.sqrt (Qpen F lamGEO lamAR I_GEO φ t Lg Mstar) *
          Real.sqrt (Qpen F lamGEO lamAR I_GEO φ t Lg (Mtilde - Mstar)) := by
      calc -(B Mstar (Mtilde - Mstar))
          ≤ |B Mstar (Mtilde - Mstar)| := neg_le_abs _
        _ = Real.sqrt ((B Mstar (Mtilde - Mstar)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (Qpen F lamGEO lamAR I_GEO φ t Lg Mstar *
              Qpen F lamGEO lamAR I_GEO φ t Lg (Mtilde - Mstar)) :=
            Real.sqrt_le_sqrt (hBCauchy Mstar (Mtilde - Mstar))
        _ = Real.sqrt (Qpen F lamGEO lamAR I_GEO φ t Lg Mstar) *
              Real.sqrt (Qpen F lamGEO lamAR I_GEO φ t Lg (Mtilde - Mstar)) :=
            Real.sqrt_mul (hQnn Mstar) _
    rw [hBp]
    linarith
  have hhom := statopia_math_node_551815785_8a7e1dd0 D F X y ω Mstar Mtilde
    (lamLR • (∑ l ∈ I_LR, (F.unf l).symm (Hmat l))
      + lamSP • (∑ p ∈ I_SP, (F.unf p).symm (Gmat p)))
    lamLR lamSP lamGEO lamAR φ t I_LR I_SP I_GEO Lg hSint hLg hlamGEO hlamAR hlamLR hlamSP
    μ hμ hcurve hmin hVstar
  have hscoreAlloc := statopia_math_node_4020351893_11e32062 D F X y ω lamLR lamSP I_LR I_SP Mstar
    htuneLR htuneSP hlamLR hlamSP (Mtilde - Mstar) hWLR_nonneg hWSP_nonneg hNucNonneg hOpNonneg
    hL21Nonneg hL2InfNonneg' hRowL2Nonneg Umat Vmat Sigmat Hmat hLR Gmat hSP hPair hNorm
  have hcentral : 2 * μ * ‖Mtilde - Mstar‖ ^ 2
      + 2 * Qpen F lamGEO lamAR I_GEO φ t Lg (Mtilde - Mstar)
      ≤ (xiVal D X y ℙ Mstar I_LR I_SP ω + 2 * PsiComplex F lamLR lamSP I_LR I_SP Mstar)
          * ‖Mtilde - Mstar‖
        + 2 * (Real.sqrt (Qpen F lamGEO lamAR I_GEO φ t Lg Mstar)
            * Real.sqrt (Qpen F lamGEO lamAR I_GEO φ t Lg (Mtilde - Mstar))) := by
    linarith [hhom.2, hscoreAlloc, hCS]
  obtain ⟨Sx, hSx⟩ : ∃ Sx : ℝ, Sx = xiVal D X y ℙ Mstar I_LR I_SP ω := ⟨_, rfl⟩
  obtain ⟨Pc, hP⟩ : ∃ Pc : ℝ, Pc = PsiComplex F lamLR lamSP I_LR I_SP Mstar := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = Sx + 2 * Pc := ⟨_, rfl⟩
  obtain ⟨QM, hQM⟩ : ∃ QM : ℝ, QM = Qpen F lamGEO lamAR I_GEO φ t Lg Mstar := ⟨_, rfl⟩
  obtain ⟨QD, hQD⟩ : ∃ QD : ℝ, QD = Qpen F lamGEO lamAR I_GEO φ t Lg (Mtilde - Mstar) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ‖Mtilde - Mstar‖ := ⟨_, rfl⟩
  have hQMnn : 0 ≤ QM := by
    rw [hQM]
    exact hQnn Mstar
  have hQDnn : 0 ≤ QD := by
    rw [hQD]
    exact hQnn _
  rw [← hx, ← hSx, ← hP, ← hS, ← hQM, ← hQD] at hcentral
  have hfinal := hTwoBounds S QM QD x hQMnn hQDnn hcentral
  refine ⟨le_min ?_ hbound2, ?_⟩
  · rw [oracleBound1, ← hx, ← hSx, ← hP, ← hS, ← hQM]
    exact hfinal.1
  · rw [← hQD, ← hQM, ← hSx, ← hP, ← hS]
    exact hfinal.2
  /- @proof-region region.root.a7594e645df5 end -/

-- Paper root revision 369729ef-695f-4e8c-bee6-da610c934841
