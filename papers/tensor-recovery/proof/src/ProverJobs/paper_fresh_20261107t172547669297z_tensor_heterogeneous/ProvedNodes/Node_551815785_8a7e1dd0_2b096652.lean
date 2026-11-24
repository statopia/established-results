import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_124871735_c0d03ec6_736c5603
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_2361963976_e7c2ac88_4eb80913
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_347961510_78744c38_a26667db
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_4197509073_ddcdc5dc_325fb204
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_661690433_af59b830_a0b23e3b
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_755660480_eeb1d56f_ed167416
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_975641473_726652b4_c4263601








open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_551815785_8a7e1dd0 : ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    (D : HetDesign d) (F : TensorFrame k E)
    (X : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → E)
    (y : (Σ v : ↥D.loc, Fin (D.mc v)) → Ω → ℝ)
    (ω : Ω) (Mstar Mtilde Vstar : E)
    (lamLR lamSP lamGEO lamAR phi : ℝ) (t : Fin k)
    (I_LR I_SP I_GEO : Finset (Fin k))
    (Lg : (g : Fin k) → Matrix (Fin (F.nrows g)) (Fin (F.nrows g)) ℝ)
    (hSint : ∀ H : E,
      Integrable (fun ω' => ∑ j ∈ Jidx D, (afun D j * inner ℝ (X j ω') H) • X j ω') ℙ)
    (hLg : ∀ g ∈ I_GEO, Matrix.PosSemidef (Lg g))
    (hlamGEO : 0 ≤ lamGEO) (hlamAR : 0 ≤ lamAR)
    (hlamLR : I_LR.Nonempty → 0 ≤ lamLR) (hlamSP : I_SP.Nonempty → 0 ≤ lamSP)
    (mu : ℝ) (hmu : 0 < mu)
    (hcurve : ∀ H : E, mu * ‖H‖ ^ 2 ≤ inner ℝ H (Sfun D X ℙ H))
    (hmin : ∀ M : E,
      Ltilde D X y ℙ ω Mtilde + Rpen F lamLR lamSP I_LR I_SP Mtilde
          + Qpen F lamGEO lamAR I_GEO phi t Lg Mtilde ≤
        Ltilde D X y ℙ ω M + Rpen F lamLR lamSP I_LR I_SP M
          + Qpen F lamGEO lamAR I_GEO phi t Lg M)
    (hVstar : inner ℝ Vstar (Mtilde - Mstar) ≤
      Rpen F lamLR lamSP I_LR I_SP Mtilde - Rpen F lamLR lamSP I_LR I_SP Mstar),
    (inner ℝ ((2 : ℝ) • Sfun D X ℙ Mtilde - (2 : ℝ) • Bhat D X y ω) (Mtilde - Mstar)
        + 2 * Bpen F lamGEO lamAR I_GEO phi t Lg Mtilde (Mtilde - Mstar)
        + inner ℝ Vstar (Mtilde - Mstar) ≤ 0)
      ∧
      (2 * mu * ‖Mtilde - Mstar‖ ^ 2
          + 2 * Qpen F lamGEO lamAR I_GEO phi t Lg (Mtilde - Mstar)
        ≤ - (inner ℝ ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω)
                (Mtilde - Mstar)
            + 2 * Bpen F lamGEO lamAR I_GEO phi t Lg Mstar (Mtilde - Mstar)
            + inner ℝ Vstar (Mtilde - Mstar))) := by
  /- @proof-region region.target-node.session.c44ae8af80d1d7b3 begin -/
  intro k d E _ _ _ _ Ω _ ℙ _ D F X y ω Mstar Mtilde Vstar lamLR lamSP lamGEO lamAR phi t I_LR I_SP I_GEO Lg hSint hLg hlamGEO hlamAR hlamLR hlamSP mu hmu hcurve hmin hVstar
  haveI : FiniteDimensional ℝ E := (F.unf t).symm.finiteDimensional
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨⟨_, hSsmul, _⟩, ⟨hLexp, _⟩, hgrad⟩ :=
    statopia_math_node_661690433_af59b830 D X y ω mu hSint hmu hcurve
  obtain ⟨_, hBsym, hBadd1, hBadd2, hBsmul1, hBsmul2, hBdiag, _, _, _, hBexp, hBdiff⟩ :=
    statopia_math_node_755660480_eeb1d56f F I_GEO Lg hLg lamGEO lamAR phi t hlamGEO hlamAR
  obtain ⟨_, _, _, _, hRseg, _⟩ :=
    statopia_math_node_124871735_c0d03ec6 F lamLR lamSP I_LR I_SP hlamLR hlamSP
  have hQW : ∀ (s : ℝ) (W : E),
      Qpen F lamGEO lamAR I_GEO phi t Lg (s • W) = s ^ 2 * Qpen F lamGEO lamAR I_GEO phi t Lg W := by
    intro s W
    rw [← hBdiag (s • W), hBsmul1 s W (s • W), hBsym W (s • W), hBsmul1 s W W, ← hBdiag W]
    ring
  have hSW : ∀ (s : ℝ) (W : E),
      inner ℝ (s • W) (Sfun D X ℙ (s • W)) = s ^ 2 * inner ℝ W (Sfun D X ℙ W) := by
    intro s W
    rw [hSsmul s W, real_inner_smul_left, real_inner_smul_right]
    ring
  have hBneg : ∀ A B1 : E,
      Bpen F lamGEO lamAR I_GEO phi t Lg A (-B1) = -Bpen F lamGEO lamAR I_GEO phi t Lg A B1 := by
    intro A B1
    have h1 : (-B1 : E) = (-1 : ℝ) • B1 := by simp
    rw [h1, hBsym A ((-1 : ℝ) • B1), hBsmul1 (-1) B1 A, hBsym B1 A]
    ring
  have key : ∀ b c : ℝ, (∀ s : ℝ, 0 < s → s < 1 → 0 ≤ s * b + s ^ 2 * c) → 0 ≤ b := by
    intro b c hin
    by_contra hcon
    rw [not_le] at hcon
    have hbn : 0 < -b := by linarith
    have hden : 0 < 4 * (|c| + 1) := by positivity
    set s : ℝ := min (1 / 2 : ℝ) (-b / (4 * (|c| + 1))) with hsdef
    have hspos : 0 < s := by
      rw [hsdef]
      exact lt_min (by norm_num) (div_pos hbn hden)
    have hslt : s < 1 := by
      rw [hsdef]
      exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hsle : s ≤ -b / (4 * (|c| + 1)) := by
      rw [hsdef]
      exact min_le_right _ _
    have h2 : s * (4 * (|c| + 1)) ≤ -b := by
      have h := mul_le_mul_of_nonneg_right hsle (le_of_lt hden)
      rwa [div_mul_cancel₀ _ (ne_of_gt hden)] at h
    have h3 : s * |c| ≤ -b / 4 := by nlinarith [h2, hspos]
    have h4 : s * c ≤ s * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) (le_of_lt hspos)
    have h5 : b + s * c < 0 := by nlinarith [h3, h4, hcon]
    have h6 : s * (b + s * c) < 0 := mul_neg_of_pos_of_neg hspos h5
    have h7 := hin s hspos hslt
    have h8 : s * b + s ^ 2 * c = s * (b + s * c) := by ring
    linarith [h6, h7, h8]
  have hstep : ∀ s : ℝ, 0 < s → s < 1 →
      0 ≤ s * (inner ℝ ((2 : ℝ) • Sfun D X ℙ Mtilde - (2 : ℝ) • Bhat D X y ω) (Mstar - Mtilde)
            + 2 * Bpen F lamGEO lamAR I_GEO phi t Lg Mtilde (Mstar - Mtilde)
            + (Rpen F lamLR lamSP I_LR I_SP Mstar - Rpen F lamLR lamSP I_LR I_SP Mtilde))
        + s ^ 2 * (inner ℝ (Mstar - Mtilde) (Sfun D X ℙ (Mstar - Mtilde))
            + Qpen F lamGEO lamAR I_GEO phi t Lg (Mstar - Mtilde)) := by
    intro s hs0 hs1
    have hmin' := hmin (Mtilde + s • (Mstar - Mtilde))
    have hL := hLexp Mtilde (s • (Mstar - Mtilde))
    have hQ := hBexp Mtilde (s • (Mstar - Mtilde))
    have hR' := hRseg Mtilde (Mstar - Mtilde) s hs0 hs1
    have hMs : Mtilde + (Mstar - Mtilde) = Mstar := by abel
    rw [hMs] at hR'
    have hi1 : inner ℝ ((2 : ℝ) • Sfun D X ℙ Mtilde - (2 : ℝ) • Bhat D X y ω) (s • (Mstar - Mtilde))
        = s * inner ℝ ((2 : ℝ) • Sfun D X ℙ Mtilde - (2 : ℝ) • Bhat D X y ω) (Mstar - Mtilde) := by
      rw [real_inner_smul_right]
    have hb1 : Bpen F lamGEO lamAR I_GEO phi t Lg Mtilde (s • (Mstar - Mtilde))
        = s * Bpen F lamGEO lamAR I_GEO phi t Lg Mtilde (Mstar - Mtilde) :=
      hBsmul2 s Mtilde (Mstar - Mtilde)
    have hi2 := hSW s (Mstar - Mtilde)
    have hq2 := hQW s (Mstar - Mtilde)
    have e1 : Ltilde D X y ℙ ω (Mtilde + s • (Mstar - Mtilde))
        = Ltilde D X y ℙ ω Mtilde
          + s * inner ℝ ((2 : ℝ) • Sfun D X ℙ Mtilde - (2 : ℝ) • Bhat D X y ω) (Mstar - Mtilde)
          + s ^ 2 * inner ℝ (Mstar - Mtilde) (Sfun D X ℙ (Mstar - Mtilde)) := by
      rw [hL, hi1, hi2]
    have e2 : Qpen F lamGEO lamAR I_GEO phi t Lg (Mtilde + s • (Mstar - Mtilde))
        = Qpen F lamGEO lamAR I_GEO phi t Lg Mtilde
          + 2 * s * Bpen F lamGEO lamAR I_GEO phi t Lg Mtilde (Mstar - Mtilde)
          + s ^ 2 * Qpen F lamGEO lamAR I_GEO phi t Lg (Mstar - Mtilde) := by
      rw [hQ, hb1, hq2]
      ring
    have e3 : Rpen F lamLR lamSP I_LR I_SP (Mtilde + s • (Mstar - Mtilde))
        ≤ Rpen F lamLR lamSP I_LR I_SP Mtilde
          + s * (Rpen F lamLR lamSP I_LR I_SP Mstar - Rpen F lamLR lamSP I_LR I_SP Mtilde) := by
      have hlin : (1 - s) * Rpen F lamLR lamSP I_LR I_SP Mtilde
            + s * Rpen F lamLR lamSP I_LR I_SP Mstar
          = Rpen F lamLR lamSP I_LR I_SP Mtilde
            + s * (Rpen F lamLR lamSP I_LR I_SP Mstar - Rpen F lamLR lamSP I_LR I_SP Mtilde) := by
        ring
      linarith [hR', hlin]
    have hcomb : 0 ≤ (s * inner ℝ ((2 : ℝ) • Sfun D X ℙ Mtilde - (2 : ℝ) • Bhat D X y ω) (Mstar - Mtilde)
          + s ^ 2 * inner ℝ (Mstar - Mtilde) (Sfun D X ℙ (Mstar - Mtilde)))
        + (2 * s * Bpen F lamGEO lamAR I_GEO phi t Lg Mtilde (Mstar - Mtilde)
          + s ^ 2 * Qpen F lamGEO lamAR I_GEO phi t Lg (Mstar - Mtilde))
        + s * (Rpen F lamLR lamSP I_LR I_SP Mstar - Rpen F lamLR lamSP I_LR I_SP Mtilde) := by
      linarith [hmin', e1, e2, e3]
    have hEq : s * (inner ℝ ((2 : ℝ) • Sfun D X ℙ Mtilde - (2 : ℝ) • Bhat D X y ω) (Mstar - Mtilde)
            + 2 * Bpen F lamGEO lamAR I_GEO phi t Lg Mtilde (Mstar - Mtilde)
            + (Rpen F lamLR lamSP I_LR I_SP Mstar - Rpen F lamLR lamSP I_LR I_SP Mtilde))
        + s ^ 2 * (inner ℝ (Mstar - Mtilde) (Sfun D X ℙ (Mstar - Mtilde))
            + Qpen F lamGEO lamAR I_GEO phi t Lg (Mstar - Mtilde))
        = (s * inner ℝ ((2 : ℝ) • Sfun D X ℙ Mtilde - (2 : ℝ) • Bhat D X y ω) (Mstar - Mtilde)
          + s ^ 2 * inner ℝ (Mstar - Mtilde) (Sfun D X ℙ (Mstar - Mtilde)))
        + (2 * s * Bpen F lamGEO lamAR I_GEO phi t Lg Mtilde (Mstar - Mtilde)
          + s ^ 2 * Qpen F lamGEO lamAR I_GEO phi t Lg (Mstar - Mtilde))
        + s * (Rpen F lamLR lamSP I_LR I_SP Mstar - Rpen F lamLR lamSP I_LR I_SP Mtilde) := by
      ring
    linarith [hcomb, hEq]
  have hFOC : 0 ≤ inner ℝ ((2 : ℝ) • Sfun D X ℙ Mtilde - (2 : ℝ) • Bhat D X y ω) (Mstar - Mtilde)
      + 2 * Bpen F lamGEO lamAR I_GEO phi t Lg Mtilde (Mstar - Mtilde)
      + (Rpen F lamLR lamSP I_LR I_SP Mstar - Rpen F lamLR lamSP I_LR I_SP Mtilde) :=
    key _ _ hstep
  have hnegW : Mstar - Mtilde = -(Mtilde - Mstar) := by abel
  have hgoal1 : inner ℝ ((2 : ℝ) • Sfun D X ℙ Mtilde - (2 : ℝ) • Bhat D X y ω) (Mtilde - Mstar)
      + 2 * Bpen F lamGEO lamAR I_GEO phi t Lg Mtilde (Mtilde - Mstar)
      + inner ℝ Vstar (Mtilde - Mstar) ≤ 0 := by
    have hi : inner ℝ ((2 : ℝ) • Sfun D X ℙ Mtilde - (2 : ℝ) • Bhat D X y ω) (Mstar - Mtilde)
        = - inner ℝ ((2 : ℝ) • Sfun D X ℙ Mtilde - (2 : ℝ) • Bhat D X y ω) (Mtilde - Mstar) := by
      rw [hnegW, inner_neg_right]
    have hb : Bpen F lamGEO lamAR I_GEO phi t Lg Mtilde (Mstar - Mtilde)
        = - Bpen F lamGEO lamAR I_GEO phi t Lg Mtilde (Mtilde - Mstar) := by
      rw [hnegW, hBneg]
    linarith [hFOC, hi, hb, hVstar]
  obtain ⟨hgd1, hgd2⟩ := hgrad Mtilde Mstar
  have hgd1' : inner ℝ ((2 : ℝ) • Sfun D X ℙ Mtilde - (2 : ℝ) • Bhat D X y ω) (Mtilde - Mstar)
      - inner ℝ ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω) (Mtilde - Mstar)
      = 2 * inner ℝ (Mtilde - Mstar) (Sfun D X ℙ (Mtilde - Mstar)) := by
    simpa only [inner_sub_left] using hgd1
  obtain ⟨hBd1, hBd2⟩ := hBdiff Mstar Mtilde (Mtilde - Mstar) (by abel)
  have hgoal2 : 2 * mu * ‖Mtilde - Mstar‖ ^ 2
      + 2 * Qpen F lamGEO lamAR I_GEO phi t Lg (Mtilde - Mstar)
      ≤ - (inner ℝ ((2 : ℝ) • Sfun D X ℙ Mstar - (2 : ℝ) • Bhat D X y ω) (Mtilde - Mstar)
            + 2 * Bpen F lamGEO lamAR I_GEO phi t Lg Mstar (Mtilde - Mstar)
            + inner ℝ Vstar (Mtilde - Mstar)) := by
    linarith [hgoal1, hgd1', hgd2, hBd1, hBd2]
  exact ⟨hgoal1, hgoal2⟩
  /- @proof-region region.target-node.session.c44ae8af80d1d7b3 end -/

end Statlib.Imported
