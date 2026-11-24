import Lean
import ProverJobs.paper_fresh_20261108t030912895486z_tensor_theorem2.Vocabulary
import ProverJobs.paper_fresh_20261108t030912895486z_tensor_theorem2.Base
import ProverJobs.paper_fresh_20261108t030912895486z_tensor_theorem2.ExternalNodes.Node_b54a79c8f8344b2b9866

namespace PaperProofTasks.paper_fresh_20261108t030912895486z_tensor_theorem2

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261108t030912895486z_tensor_theorem2.Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_1019889822_9ad9f386 : ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (D : HetDesign d) (F : TensorFrame k E)
    (s : ↥D.loc) (Mloc : ↥D.loc → E)
    (X : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → E)
    (y : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → ℝ)
    (hX : ∀ j, Measurable (X j))
    (hy : ∀ j, Measurable (y j))
    (hX2 : ∀ j, MemLp (X j) 2 ℙ)
    (hBint : Integrable (fun ω => Bhat D X y ω) ℙ)
    (hSint : ∀ H : E,
      Integrable (fun ω => ∑ j ∈ Jidx D, (afun D j * inner ℝ (X j ω) H) • X j ω) ℙ)
    (lamGEO lamAR φ : ℝ) (tmode : Fin k)
    (I_LR I_SP I_GEO : Finset (Fin k))
    (Lg : (g : Fin k) → Matrix (Fin (F.nrows g)) (Fin (F.nrows g)) ℝ)
    (hLg : ∀ g ∈ I_GEO, Matrix.PosSemidef (Lg g))
    (hphi : |φ| < 1) (hlamGEO : 0 ≤ lamGEO) (hlamAR : 0 ≤ lamAR)
    (μ : ℝ) (hμ : 0 < μ)
    (hcurve : ∀ H : E, μ * ‖H‖ ^ 2 ≤ inner ℝ H (Sfun D X ℙ H))
    (ωLR ωSP ωF : ℝ → ℝ)
    (Mtilde : ℝ → Ω → E)
    (t : ℝ) (ht : 1 ≤ t)
    (hcard : I_LR.card + I_SP.card = 0)
    (hmin : ∀ (ω : Ω) (M : E),
      Ltilde D X y ℙ ω (Mtilde t ω)
          + Rpen F (lamLRstat I_LR I_SP ωLR t) (lamSPstat I_LR I_SP ωSP t) I_LR I_SP
              (Mtilde t ω)
          + Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mtilde t ω) ≤
        Ltilde D X y ℙ ω M
          + Rpen F (lamLRstat I_LR I_SP ωLR t) (lamSPstat I_LR I_SP ωSP t) I_LR I_SP M
          + Qpen F lamGEO lamAR I_GEO φ tmode Lg M),
    ScoreEvent D F X y ℙ I_LR I_SP ωLR ωSP ωF t ⊆
      {ω : Ω |
        ‖Mtilde t ω - Mloc s‖ ≤
            min (oracleBound1 (xiStat D X y ℙ (Mloc s) I_LR I_SP ωF t)
                    (PsiStat F I_LR I_SP (Mloc s) ωLR ωSP t) μ
                    (Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mloc s)))
                (oracleBound2 (xiStat D X y ℙ (Mloc s) I_LR I_SP ωF t) μ
                    (Rpen F (lamLRstat I_LR I_SP ωLR t) (lamSPstat I_LR I_SP ωSP t)
                        I_LR I_SP (Mloc s))
                    (Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mloc s)))
          ∧
          Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mtilde t ω - Mloc s) ≤
            Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mloc s)
              + (etaStat D F X y ℙ (Mloc s) I_LR I_SP ωLR ωSP ωF t) ^ 2 / (8 * μ)} := by
  /- @proof-region region.target-node.session.c45dea77b6dd5790 begin -/
  intro k d E _ _ _ _ Ω _ ℙ _ D F s Mloc X y hX hy hX2 hBint hSint lamGEO lamAR φ tmode I_LR I_SP I_GEO Lg hLg hphi hlamGEO hlamAR μ hμ hcurve ωLR ωSP ωF Mtilde t ht hcard hmin ω hω
  have hLR : I_LR.card = 0 := by omega
  have hSP : I_SP.card = 0 := by omega
  have hLR0 : I_LR = ∅ := Finset.card_eq_zero.mp hLR
  have hSP0 : I_SP = ∅ := Finset.card_eq_zero.mp hSP
  have hpos : ¬ (0 < I_LR.card + I_SP.card) := by omega
  have hscore : ‖Zscore D X y ℙ ω‖ ≤ ωF t := by
    simpa [ScoreEvent, hpos] using hω
  have hξle : biasB D X y ℙ (Mloc s) + ‖Zscore D X y ℙ ω‖
      ≤ biasB D X y ℙ (Mloc s) + ωF t := by
    linarith
  have hlamLR : lamLRstat I_LR I_SP ωLR t = 0 := by
    simp [lamLRstat, hLR]
  have hlamSP : lamSPstat I_LR I_SP ωSP t = 0 := by
    simp [lamSPstat, hSP]
  have hxi : xiStat D X y ℙ (Mloc s) I_LR I_SP ωF t
      = biasB D X y ℙ (Mloc s) + ωF t := by
    simp [xiStat, hpos]
  have hpsi : PsiStat F I_LR I_SP (Mloc s) ωLR ωSP t
      = PsiComplex F 0 0 ∅ ∅ (Mloc s) := by
    simp [PsiStat, lamLRstat, lamSPstat, hLR0, hSP0]
  have heta : etaStat D F X y ℙ (Mloc s) I_LR I_SP ωLR ωSP ωF t
      = xiStat D X y ℙ (Mloc s) I_LR I_SP ωF t
        + 2 * PsiStat F I_LR I_SP (Mloc s) ωLR ωSP t := rfl
  have hPsi0 : PsiComplex F 0 0 ∅ ∅ (Mloc s) = 0 := by
    simp [PsiComplex]
  have hPsiStat0 : PsiStat F I_LR I_SP (Mloc s) ωLR ωSP t = 0 := by
    rw [hpsi, hPsi0]
  have hηeq : etaStat D F X y ℙ (Mloc s) I_LR I_SP ωLR ωSP ωF t
      = biasB D X y ℙ (Mloc s) + ωF t := by
    rw [heta, hxi, hPsiStat0]
    ring
  have hbias_nonneg : 0 ≤ biasB D X y ℙ (Mloc s) := by
    unfold biasB
    positivity
  have hξ_nonneg : 0 ≤ biasB D X y ℙ (Mloc s) + ‖Zscore D X y ℙ ω‖ := by
    linarith [hbias_nonneg, norm_nonneg (Zscore D X y ℙ ω)]
  have hξ_le_η : biasB D X y ℙ (Mloc s) + ‖Zscore D X y ℙ ω‖
      ≤ etaStat D F X y ℙ (Mloc s) I_LR I_SP ωLR ωSP ωF t := by
    rw [hηeq]
    exact hξle
  have hsum_nonneg : 0 ≤ etaStat D F X y ℙ (Mloc s) I_LR I_SP ωLR ωSP ωF t
      + (biasB D X y ℙ (Mloc s) + ‖Zscore D X y ℙ ω‖) := by
    linarith [hξ_nonneg, hξ_le_η]
  have h8pos : 0 < 8 * μ := by linarith
  have h2pos : 0 < 2 * μ := by linarith
  have h4pos : 0 < 4 * μ ^ 2 := by nlinarith [hμ]
  have hsq_div : (biasB D X y ℙ (Mloc s) + ‖Zscore D X y ℙ ω‖) ^ 2 / (8 * μ)
      ≤ (etaStat D F X y ℙ (Mloc s) I_LR I_SP ωLR ωSP ωF t) ^ 2 / (8 * μ) := by
    gcongr <;> nlinarith [hξ_nonneg, hξ_le_η, hsum_nonneg, hμ, h8pos]
  have hdiv_2μ : (biasB D X y ℙ (Mloc s) + ‖Zscore D X y ℙ ω‖) / (2 * μ)
      ≤ etaStat D F X y ℙ (Mloc s) I_LR I_SP ωLR ωSP ωF t / (2 * μ) := by
    gcongr <;> nlinarith [hξ_nonneg, hξ_le_η, hμ, h2pos]
  have hdiv_4μ : (biasB D X y ℙ (Mloc s) + ‖Zscore D X y ℙ ω‖) ^ 2 / (4 * μ ^ 2)
      ≤ (etaStat D F X y ℙ (Mloc s) I_LR I_SP ωLR ωSP ωF t) ^ 2 / (4 * μ ^ 2) := by
    gcongr <;> nlinarith [hξ_nonneg, hξ_le_η, hsum_nonneg, hμ, h4pos]
  have hφlt : φ < 1 := (abs_lt.mp hphi).2
  have hφgt : -1 < φ := (abs_lt.mp hphi).1
  have hφnum : 0 < 1 + φ := by linarith
  have hφden : 0 < 1 - φ := by linarith
  have hφratio : 0 < (1 + φ) / (1 - φ) := div_pos hφnum hφden
  have hφne : 1 - φ ≠ 0 := by linarith
  have hmin0 : ∀ M : E,
      Ltilde D X y ℙ ω (Mtilde t ω) + Rpen F 0 0 I_LR I_SP (Mtilde t ω)
          + Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mtilde t ω) ≤
        Ltilde D X y ℙ ω M + Rpen F 0 0 I_LR I_SP M
          + Qpen F lamGEO lamAR I_GEO φ tmode Lg M := by
    intro M
    have h := hmin ω M
    rw [hlamLR, hlamSP] at h
    exact h
  have hxiVal : xiVal D X y ℙ (Mloc s) I_LR I_SP ω
      = biasB D X y ℙ (Mloc s) + ‖Zscore D X y ℙ ω‖ := by
    simp [xiVal, hpos]
  have hPsiI : PsiComplex F 0 0 I_LR I_SP (Mloc s) = 0 := by
    rw [hLR0, hSP0]
    exact hPsi0
  have hengine :=
    PaperProofTasks.job_paper_536ca7b617ad43d59d0980b8aab5669b.Statlib.Imported.paper_536ca7b617ad43d59d0980b8aab5669b
      D F X y hX hy hX2 hBint hSint (Mloc s) (Mtilde t ω) ω 0 0 lamGEO lamAR φ tmode
      I_LR I_SP I_GEO Lg hLg hlamGEO hlamAR hphi μ hμ hcurve
      (fun hk => absurd hk (by omega)) (fun hk => absurd hk (by omega)) hmin0
  have hbase : Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mtilde t ω - Mloc s)
      ≤ Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mloc s)
        + (biasB D X y ℙ (Mloc s) + ‖Zscore D X y ℙ ω‖) ^ 2 / (8 * μ) := by
    simpa [hxiVal, hPsiI] using hengine.2
  have hQ : Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mtilde t ω - Mloc s)
      ≤ Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mloc s)
        + (etaStat D F X y ℙ (Mloc s) I_LR I_SP ωLR ωSP ωF t) ^ 2 / (8 * μ) := by
    calc Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mtilde t ω - Mloc s)
        ≤ Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mloc s)
            + (biasB D X y ℙ (Mloc s) + ‖Zscore D X y ℙ ω‖) ^ 2 / (8 * μ) := hbase
      _ ≤ Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mloc s)
            + (etaStat D F X y ℙ (Mloc s) I_LR I_SP ωLR ωSP ωF t) ^ 2 / (8 * μ) := by
          linarith [hsq_div]
  have hcurveΔ : μ * ‖Mtilde t ω - Mloc s‖ ^ 2
      ≤ inner ℝ (Mtilde t ω - Mloc s) (Sfun D X ℙ (Mtilde t ω - Mloc s)) :=
    hcurve (Mtilde t ω - Mloc s)
  have hinner_nonneg :
      0 ≤ inner ℝ (Mtilde t ω - Mloc s) (Sfun D X ℙ (Mtilde t ω - Mloc s)) := by
    have hsq : 0 ≤ ‖Mtilde t ω - Mloc s‖ ^ 2 := sq_nonneg _
    have hμn : 0 ≤ μ * ‖Mtilde t ω - Mloc s‖ ^ 2 := mul_nonneg (le_of_lt hμ) hsq
    linarith [hcurveΔ]
  have habs2 : (biasB D X y ℙ (Mloc s) + ‖Zscore D X y ℙ ω‖) ^ 2
      ≤ (biasB D X y ℙ (Mloc s) + ωF t) ^ 2 := by
    have hsum : 0 ≤ (biasB D X y ℙ (Mloc s) + ωF t)
        + (biasB D X y ℙ (Mloc s) + ‖Zscore D X y ℙ ω‖) := by linarith
    nlinarith [hξle, hsum]
  have hmono1 : ∀ (x y q : ℝ), x ≤ y → x ^ 2 ≤ y ^ 2 →
      oracleBound1 x 0 μ q ≤ oracleBound1 y 0 μ q := by
    intro x y q hxy hsq
    unfold oracleBound1
    have h4 : (0 : ℝ) < 4 * μ := by linarith [hμ]
    have h4' : (0 : ℝ) ≤ 4 * μ := le_of_lt h4
    have hrad : Real.sqrt ((x + 2 * 0) ^ 2 + 4 * μ * q)
        ≤ Real.sqrt ((y + 2 * 0) ^ 2 + 4 * μ * q) := by
      apply Real.sqrt_le_sqrt
      linarith [hsq]
    have hxy' : x + 2 * 0 ≤ y + 2 * 0 := by linarith [hxy]
    gcongr
  have hmono2 : ∀ (x y R q : ℝ), x ≤ y → x ^ 2 ≤ y ^ 2 →
      oracleBound2 x μ R q ≤ oracleBound2 y μ R q := by
    intro x y R q hxy hsq
    unfold oracleBound2
    have h2 : (0 : ℝ) < 2 * μ := by linarith [hμ]
    have h4 : (0 : ℝ) < 4 * μ ^ 2 := by nlinarith only [hμ]
    have hfirst : x / (2 * μ) ≤ y / (2 * μ) := by
      gcongr
    have hq : x ^ 2 / (4 * μ ^ 2) ≤ y ^ 2 / (4 * μ ^ 2) := by
      gcongr
    have hrad : Real.sqrt (x ^ 2 / (4 * μ ^ 2) + (2 * R + q) / μ)
        ≤ Real.sqrt (y ^ 2 / (4 * μ ^ 2) + (2 * R + q) / μ) := by
      apply Real.sqrt_le_sqrt
      linarith [hq]
    have hgoal : x / (2 * μ) + Real.sqrt (x ^ 2 / (4 * μ ^ 2) + (2 * R + q) / μ)
        ≤ y / (2 * μ) + Real.sqrt (y ^ 2 / (4 * μ ^ 2) + (2 * R + q) / μ) := by
      linarith [hfirst, hrad]
    exact hgoal
  simp only [hxi, hPsiStat0, hηeq, hlamLR, hlamSP]
  refine ⟨?_, ?_⟩
  · refine le_min ?_ ?_
    · have h1 : ‖Mtilde t ω - Mloc s‖ ≤
          oracleBound1 (biasB D X y ℙ (Mloc s) + ‖Zscore D X y ℙ ω‖) 0 μ
            (Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mloc s)) := by
        have h := le_trans hengine.1 (min_le_left _ _)
        simpa [hxiVal, hPsiI] using h
      exact le_trans h1 (hmono1 _ _ _ hξle habs2)
    · have h2 : ‖Mtilde t ω - Mloc s‖ ≤
          oracleBound2 (biasB D X y ℙ (Mloc s) + ‖Zscore D X y ℙ ω‖) μ
            (Rpen F 0 0 I_LR I_SP (Mloc s))
            (Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mloc s)) := by
        have h := le_trans hengine.1 (min_le_right _ _)
        simpa [hxiVal] using h
      exact le_trans h2 (hmono2 _ _ _ _ hξle habs2)
  · calc Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mtilde t ω - Mloc s)
        ≤ Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mloc s)
            + (etaStat D F X y ℙ (Mloc s) I_LR I_SP ωLR ωSP ωF t) ^ 2 / (8 * μ) := hQ
      _ = Qpen F lamGEO lamAR I_GEO φ tmode Lg (Mloc s)
            + (biasB D X y ℙ (Mloc s) + ωF t) ^ 2 / (8 * μ) := by rw [hηeq]
  /- @proof-region region.target-node.session.c45dea77b6dd5790 end -/

end Statlib.Imported

