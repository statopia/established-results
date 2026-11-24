import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.SvSoftThreshold
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.ProvedNodes.Node_4227425196_8c928d62_88c43323

open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_410647288_6759a39a : ∀ (m n : ℕ)
    (A Delta : Matrix (Fin m) (Fin n) ℝ),
    ∃ G : Matrix (Fin m) (Fin n) ℝ,
      l2InfNorm G ≤ 1 ∧
      Statlib.HighDim.MatrixAnalysis.traceInner G A = l21Norm A ∧
      Statlib.HighDim.MatrixAnalysis.traceInner G Delta ≥
        -(Real.sqrt (suppCard A : ℝ) *
            Statlib.HighDim.MatrixAnalysis.frobeniusNorm Delta) +
          l21Norm (Delta - Matrix.of (fun i => if A i ≠ 0 then Delta i else 0)) ∧
      ∀ B : Matrix (Fin m) (Fin n) ℝ,
        Statlib.HighDim.MatrixAnalysis.traceInner G B ≤ l21Norm (A + B) - l21Norm A := by
  /- @proof-region region.target-node.session.841006215d34f934 begin -/
  intro m n A Delta
  classical
  set P : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun i => if A i ≠ 0 then Delta i else 0) with hP
  set D : Matrix (Fin m) (Fin n) ℝ := Delta - P with hD
  set G : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of (fun i j => if A i ≠ 0 then A i j / rowL2 (A i)
      else if Delta i ≠ 0 then Delta i j / rowL2 (Delta i) else 0) with hG
  have hGapply : ∀ (i : Fin m) (j : Fin n),
      G i j = (if A i ≠ 0 then A i j / rowL2 (A i)
        else if Delta i ≠ 0 then Delta i j / rowL2 (Delta i) else 0) := by
    intro i j
    simp only [hG, Matrix.of_apply]
  have hDapply : ∀ (i : Fin m) (j : Fin n), D i j = if A i ≠ 0 then 0 else Delta i j := by
    intro i j
    by_cases hAi : A i = 0
    · simp [hD, hP, Matrix.sub_apply, hAi]
    · simp [hD, hP, Matrix.sub_apply, hAi]
  have rowL2_zero' : rowL2 (0 : Fin n → ℝ) = 0 := by
    simp [rowL2]
  have rowL2_pos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < rowL2 v := by
    intro v hv
    have hex : ∃ j, v j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv (funext h)
    obtain ⟨j, hj⟩ := hex
    have hpos : (0 : ℝ) < (v j) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg (v j)) (Ne.symm (pow_ne_zero 2 hj))
    have hle : (v j) ^ 2 ≤ ∑ t, (v t) ^ 2 :=
      Finset.single_le_sum (s := Finset.univ) (f := fun t => (v t) ^ 2)
        (fun t _ => sq_nonneg (v t)) (Finset.mem_univ j)
    have hsum : 0 < ∑ t, (v t) ^ 2 := lt_of_lt_of_le hpos hle
    simpa [rowL2] using Real.sqrt_pos.2 hsum
  have rowL2_smul : ∀ (c : ℝ) (v : Fin n → ℝ), rowL2 (c • v) = |c| * rowL2 v := by
    intro c v
    have h1 : ∑ j, (c * v j) ^ 2 = c ^ 2 * ∑ j, (v j) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    calc rowL2 (c • v) = Real.sqrt (c ^ 2 * ∑ j, (v j) ^ 2) := by
          simp only [rowL2, Pi.smul_apply, smul_eq_mul]
          rw [h1]
      _ = Real.sqrt (c ^ 2) * Real.sqrt (∑ j, (v j) ^ 2) := Real.sqrt_mul (sq_nonneg c) _
      _ = |c| * rowL2 v := by rw [Real.sqrt_sq_eq_abs, rowL2]
  have hrow_le : ∀ i : Fin m, rowL2 (G i) ≤ 1 := by
    intro i
    by_cases hAi : A i = 0
    · by_cases hDi : Delta i = 0
      · have hz : G i = 0 := by
          funext j
          rw [hGapply i j, if_neg (fun h => h hAi), if_neg (fun h => h hDi)]
          rfl
        rw [hz, rowL2_zero']
        norm_num
      · have hn : rowL2 (Delta i) ≠ 0 := ne_of_gt (rowL2_pos (Delta i) hDi)
        have hg : G i = (rowL2 (Delta i))⁻¹ • Delta i := by
          funext j
          rw [hGapply i j, if_neg (fun h => h hAi), if_pos hDi, Pi.smul_apply, smul_eq_mul,
            div_eq_inv_mul, mul_comm]
        rw [hg, rowL2_smul, abs_inv, abs_of_pos (rowL2_pos (Delta i) hDi), inv_mul_cancel₀ hn]
    · have hn : rowL2 (A i) ≠ 0 := ne_of_gt (rowL2_pos (A i) hAi)
      have hg : G i = (rowL2 (A i))⁻¹ • A i := by
        funext j
        rw [hGapply i j, if_pos hAi, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, mul_comm]
      rw [hg, rowL2_smul, abs_inv, abs_of_pos (rowL2_pos (A i) hAi), inv_mul_cancel₀ hn]
  have hnorm_le : l2InfNorm G ≤ 1 := by
    unfold l2InfNorm
    split_ifs with hm
    · rw [Finset.sup'_le_iff]
      intro i _
      exact hrow_le i
    · norm_num
  have htrace : ∀ X Y : Matrix (Fin m) (Fin n) ℝ,
      Statlib.HighDim.MatrixAnalysis.traceInner X Y = ∑ i, ∑ j, X i j * Y i j := by
    intro X Y
    simp only [Statlib.HighDim.MatrixAnalysis.traceInner, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  have hfrob : ∀ M : Matrix (Fin m) (Fin n) ℝ,
      Statlib.HighDim.MatrixAnalysis.frobeniusNorm M =
        Real.sqrt (∑ i, ∑ j, (M i j) ^ 2) := by
    intro M
    simp [Statlib.HighDim.MatrixAnalysis.frobeniusNorm]
  have hCS : ∀ x y : Fin n → ℝ, ∑ j, x j * y j ≤ rowL2 x * rowL2 y := by
    intro x y
    have hsq : (∑ j, x j * y j) ^ 2 ≤ (∑ j, (x j) ^ 2) * (∑ j, (y j) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
    have hx : 0 ≤ ∑ j, (x j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (x j))
    have hy : 0 ≤ ∑ j, (y j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (y j))
    have hxy : 0 ≤ rowL2 x * rowL2 y :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rcases le_total (∑ j, x j * y j) 0 with hneg | hpos
    · linarith
    · have hle : ∑ j, x j * y j ≤ Real.sqrt ((∑ j, (x j) ^ 2) * (∑ j, (y j) ^ 2)) := by
        rw [← Real.sqrt_sq hpos]
        exact Real.sqrt_le_sqrt hsq
      calc ∑ j, x j * y j ≤ Real.sqrt ((∑ j, (x j) ^ 2) * (∑ j, (y j) ^ 2)) := hle
        _ = rowL2 x * rowL2 y := by rw [Real.sqrt_mul hx, rowL2, rowL2]
  have hCSneg : ∀ x y : Fin n → ℝ, -(∑ j, x j * y j) ≤ rowL2 x * rowL2 y := by
    intro x y
    have h := hCS (-x) y
    simp only [Pi.neg_apply] at h
    have hrow' : rowL2 (-x) = rowL2 x := by
      have hneg : (-x : Fin n → ℝ) = (-1 : ℝ) • x := by
        funext j
        simp
      rw [hneg, rowL2_smul, abs_neg, abs_one, one_mul]
    rw [hrow'] at h
    have hsum : ∑ j, (-x j) * y j = -∑ j, x j * y j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => by rw [neg_mul])
    rwa [hsum] at h
  have hrow_self : ∀ v : Fin n → ℝ,
      ∑ j, (if v ≠ 0 then v j / rowL2 v else 0) * v j = rowL2 v := by
    intro v
    by_cases hv : v = 0
    · have h0 : ∀ j, v j = 0 := fun j => by rw [hv]; rfl
      have hterm : ∀ j, (if v ≠ 0 then v j / rowL2 v else 0) * v j = 0 := by
        intro j
        split_ifs with hc
        · rw [h0 j, mul_zero]
        · rw [zero_mul]
      rw [Finset.sum_eq_zero (fun j _ => hterm j), hv, rowL2_zero']
    · have hn : rowL2 v ≠ 0 := ne_of_gt (rowL2_pos v hv)
      have hj : ∀ j, (if v ≠ 0 then v j / rowL2 v else 0) * v j = (v j) ^ 2 / rowL2 v := by
        intro j
        rw [if_pos hv]
        field_simp
      have hsq : (rowL2 v) ^ 2 = ∑ j, (v j) ^ 2 := by
        calc (rowL2 v) ^ 2 = (Real.sqrt (∑ j, (v j) ^ 2)) ^ 2 := by simp only [rowL2]
          _ = ∑ j, (v j) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg (v j)))
      calc ∑ j, (if v ≠ 0 then v j / rowL2 v else 0) * v j = ∑ j, (v j) ^ 2 / rowL2 v :=
            Finset.sum_congr rfl (fun j _ => hj j)
        _ = (∑ j, (v j) ^ 2) / rowL2 v := by rw [Finset.sum_div]
        _ = (rowL2 v) ^ 2 / rowL2 v := by rw [hsq]
        _ = rowL2 v := by field_simp
  have hdual : ∀ B : Matrix (Fin m) (Fin n) ℝ,
      Statlib.HighDim.MatrixAnalysis.traceInner G B ≤ l21Norm B := by
    intro B
    rw [htrace G B]
    simp only [l21Norm]
    calc ∑ i, ∑ j, G i j * B i j ≤ ∑ i, rowL2 (G i) * rowL2 (B i) :=
          Finset.sum_le_sum (fun i _ => hCS (G i) (B i))
      _ ≤ ∑ i, 1 * rowL2 (B i) :=
          Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_right (hrow_le i) (Real.sqrt_nonneg _))
      _ = ∑ i, rowL2 (B i) := by simp
  have htrace_A : Statlib.HighDim.MatrixAnalysis.traceInner G A = l21Norm A := by
    have hrow : ∀ i : Fin m, ∑ j, G i j * A i j = if A i ≠ 0 then rowL2 (A i) else 0 := by
      intro i
      by_cases hAi : A i = 0
      · have h0 : ∀ j, A i j = 0 := fun j => by rw [hAi]; rfl
        have hz : ∀ j, G i j * A i j = 0 := fun j => by rw [h0 j, mul_zero]
        rw [Finset.sum_eq_zero (fun j _ => hz j), if_neg (fun h => h hAi)]
      · have hn : rowL2 (A i) ≠ 0 := ne_of_gt (rowL2_pos (A i) hAi)
        have hj : ∀ j, G i j * A i j = (A i j) ^ 2 / rowL2 (A i) := by
          intro j
          rw [hGapply i j, if_pos hAi]
          field_simp
        have hsq : (rowL2 (A i)) ^ 2 = ∑ j, (A i j) ^ 2 := by
          calc (rowL2 (A i)) ^ 2 = (Real.sqrt (∑ j, (A i j) ^ 2)) ^ 2 := by simp only [rowL2]
            _ = ∑ j, (A i j) ^ 2 :=
              Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg (A i j)))
        calc ∑ j, G i j * A i j = ∑ j, (A i j) ^ 2 / rowL2 (A i) :=
              Finset.sum_congr rfl (fun j _ => hj j)
          _ = (∑ j, (A i j) ^ 2) / rowL2 (A i) := by rw [Finset.sum_div]
          _ = (rowL2 (A i)) ^ 2 / rowL2 (A i) := by rw [hsq]
          _ = rowL2 (A i) := by field_simp
          _ = if A i ≠ 0 then rowL2 (A i) else 0 := by rw [if_pos hAi]
    rw [htrace G A]
    calc ∑ i, ∑ j, G i j * A i j = ∑ i, (if A i ≠ 0 then rowL2 (A i) else 0) :=
          Finset.sum_congr rfl (fun i _ => hrow i)
      _ = ∑ i, rowL2 (A i) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases hAi : A i = 0
          · rw [if_neg (fun h => h hAi), hAi, rowL2_zero']
          · rw [if_pos hAi]
      _ = l21Norm A := by simp only [l21Norm]
  have hP_row : ∀ i : Fin m, -rowL2 (P i) ≤ ∑ j, G i j * P i j := by
    intro i
    have h1 : -(∑ j, G i j * P i j) ≤ rowL2 (G i) * rowL2 (P i) := hCSneg (G i) (P i)
    have h2 : rowL2 (G i) * rowL2 (P i) ≤ 1 * rowL2 (P i) :=
      mul_le_mul_of_nonneg_right (hrow_le i) (Real.sqrt_nonneg _)
    linarith
  have hP_bound : -(l21Norm P) ≤ Statlib.HighDim.MatrixAnalysis.traceInner G P := by
    rw [htrace G P]
    simp only [l21Norm]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun i _ => hP_row i)
  have hdep : l21Norm P ≤
      Real.sqrt (suppCard A : ℝ) * Statlib.HighDim.MatrixAnalysis.frobeniusNorm P := by
    have h := statopia_math_node_4227425196_8c928d62 m n A Delta
    simpa [hP] using h
  have hfrob_le : Statlib.HighDim.MatrixAnalysis.frobeniusNorm P ≤
      Statlib.HighDim.MatrixAnalysis.frobeniusNorm Delta := by
    rw [hfrob P, hfrob Delta]
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum (fun i _ => ?_)
    refine Finset.sum_le_sum (fun j _ => ?_)
    by_cases hAi : A i = 0
    · have hPij : P i j = 0 := by
        rw [hP]
        simp [hAi]
      rw [hPij]
      have hs := sq_nonneg (Delta i j)
      nlinarith
    · have hPij : P i j = Delta i j := by
        rw [hP]
        simp [hAi]
      rw [hPij]
  have hPle : l21Norm P ≤
      Real.sqrt (suppCard A : ℝ) * Statlib.HighDim.MatrixAnalysis.frobeniusNorm Delta :=
    le_trans hdep (mul_le_mul_of_nonneg_left hfrob_le (Real.sqrt_nonneg _))
  have htrace_D : Statlib.HighDim.MatrixAnalysis.traceInner G D = l21Norm D := by
    rw [htrace G D]
    simp only [l21Norm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hAi : A i = 0
    · have hDi : D i = Delta i := by
        funext j
        rw [hDapply i j]
        split_ifs with hc
        · exact absurd hAi hc
        · rfl
      have hGi : ∀ j, G i j = (if Delta i ≠ 0 then Delta i j / rowL2 (Delta i) else 0) := by
        intro j
        rw [hGapply i j, if_neg (fun h => h hAi)]
      rw [hDi]
      calc ∑ j, G i j * Delta i j =
            ∑ j, (if Delta i ≠ 0 then Delta i j / rowL2 (Delta i) else 0) * Delta i j :=
            Finset.sum_congr rfl (fun j _ => by rw [hGi j])
        _ = rowL2 (Delta i) := hrow_self (Delta i)
    · have hDi : D i = 0 := by
        funext j
        rw [hDapply i j, if_pos hAi]
        rfl
      have hzero : ∀ j, D i j = 0 := fun j => by rw [hDi]; rfl
      have hz : ∀ j, G i j * D i j = 0 := fun j => by rw [hzero j, mul_zero]
      rw [Finset.sum_eq_zero (fun j _ => hz j), hDi, rowL2_zero']
  have hsplit : Statlib.HighDim.MatrixAnalysis.traceInner G Delta =
      Statlib.HighDim.MatrixAnalysis.traceInner G P +
        Statlib.HighDim.MatrixAnalysis.traceInner G D := by
    have hsum : P + D = Delta := by
      rw [hD]
      abel
    calc Statlib.HighDim.MatrixAnalysis.traceInner G Delta
        = Statlib.HighDim.MatrixAnalysis.traceInner G (P + D) := by rw [hsum]
      _ = Statlib.HighDim.MatrixAnalysis.traceInner G P +
            Statlib.HighDim.MatrixAnalysis.traceInner G D := by
          rw [htrace G (P + D), htrace G P, htrace G D]
          simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  refine ⟨G, hnorm_le, htrace_A, ?_, ?_⟩
  · rw [hsplit, htrace_D]
    linarith
  · intro B
    have h1 : Statlib.HighDim.MatrixAnalysis.traceInner G (A + B) ≤ l21Norm (A + B) :=
      hdual (A + B)
    have hadd : Statlib.HighDim.MatrixAnalysis.traceInner G (A + B) =
        Statlib.HighDim.MatrixAnalysis.traceInner G A +
          Statlib.HighDim.MatrixAnalysis.traceInner G B := by
      rw [htrace G (A + B), htrace G A, htrace G B]
      simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hadd, htrace_A] at h1
    linarith
  /- @proof-region region.target-node.session.841006215d34f934 end -/

end Statlib.Imported
