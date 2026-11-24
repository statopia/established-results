import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base

open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_3535158698_bddbccd8 : ∀ {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : TensorFrame k E) (Mstar Delta : E) (I_SP : Finset (Fin k)),
    ∀ p ∈ I_SP, ∃ G : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ,
      let S : Finset (Fin (F.nrows p)) := Finset.univ.filter (fun i => F.unf p Mstar i ≠ 0);
      let PS : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ →
          Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ :=
        fun D i j => if i ∈ S then D i j else 0;
      let PSc : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ →
          Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ :=
        fun D i j => if i ∈ S then 0 else D i j;
      (l2InfNorm G ≤ 1 ∧
        Statlib.HighDim.MatrixAnalysis.traceInner G (F.unf p Mstar)
            = l21Norm (F.unf p Mstar) ∧
        Statlib.HighDim.MatrixAnalysis.traceInner G (F.unf p Delta)
            = Statlib.HighDim.MatrixAnalysis.traceInner (PS G) (PS (F.unf p Delta))
              + l21Norm (PSc (F.unf p Delta)) ∧
        (∀ B : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ,
          Statlib.HighDim.MatrixAnalysis.traceInner G B
            ≤ l21Norm (F.unf p Mstar + B) - l21Norm (F.unf p Mstar)) ∧
        l21Norm (F.unf p Delta)
            = l21Norm (PS (F.unf p Delta)) + l21Norm (PSc (F.unf p Delta)) ∧
        l21Norm (PS (F.unf p Delta))
            ≤ Real.sqrt (suppCard (F.unf p Mstar) : ℝ)
                * Real.sqrt (frobSq (F.unf p Delta)) ∧
        Real.sqrt (frobSq (F.unf p Delta)) = ‖Delta‖) := by
  /- @proof-region region.target-node.session.23d86a164f2ff803 begin -/
  intro k E _ _ F Mstar Delta I_SP p hp
  classical
  let G : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ := fun i j =>
    if F.unf p Mstar i = 0 then F.unf p Delta i j / rowL2 (F.unf p Delta i)
    else F.unf p Mstar i j / rowL2 (F.unf p Mstar i)
  have htI : ∀ (X Y : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ),
      Statlib.HighDim.MatrixAnalysis.traceInner X Y = ∑ i, ∑ j, X i j * Y i j := by
    intro X Y
    simp only [Statlib.HighDim.MatrixAnalysis.traceInner, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  have hrowL2_sq : ∀ v : Fin (F.ncols p) → ℝ, rowL2 v ^ 2 = ∑ j, v j ^ 2 := by
    intro v
    rw [rowL2, Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg (v j)))]
  have hrowL2_zero : rowL2 (0 : Fin (F.ncols p) → ℝ) = 0 := by
    rw [rowL2]
    simp
  have hrowL2_pos : ∀ v : Fin (F.ncols p) → ℝ, v ≠ 0 → 0 < rowL2 v := by
    intro v hv
    have hex : ∃ j, v j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv (funext h)
    obtain ⟨j, hj⟩ := hex
    rw [rowL2, Real.sqrt_pos]
    refine Finset.sum_pos' (fun i _ => sq_nonneg (v i)) ⟨j, Finset.mem_univ j, ?_⟩
    rcases lt_trichotomy (v j ^ 2) 0 with h | h | h
    · nlinarith [sq_nonneg (v j)]
    · exact absurd (sq_eq_zero_iff.mp h) hj
    · exact h
  have hrowL2_div : ∀ v : Fin (F.ncols p) → ℝ, v ≠ 0 → rowL2 (fun j => v j / rowL2 v) = 1 := by
    intro v hv
    have hc : 0 < rowL2 v := hrowL2_pos v hv
    have hsum : ∑ j, (v j / rowL2 v) ^ 2 = 1 := by
      calc ∑ j, (v j / rowL2 v) ^ 2
          = ∑ j, v j ^ 2 / (rowL2 v) ^ 2 := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [div_pow]
        _ = (∑ j, v j ^ 2) / (rowL2 v) ^ 2 := (Finset.sum_div _ _ _).symm
        _ = (rowL2 v) ^ 2 / (rowL2 v) ^ 2 := by rw [hrowL2_sq v]
        _ = 1 := div_self (ne_of_gt (pow_pos hc 2))
    rw [rowL2, hsum, Real.sqrt_one]
  have hnorm_row : ∀ v : Fin (F.ncols p) → ℝ, rowL2 (fun j => v j / rowL2 v) ≤ 1 := by
    intro v
    by_cases hv : v = 0
    · subst hv
      have h1 : (fun j => (0 : Fin (F.ncols p) → ℝ) j / rowL2 (0 : Fin (F.ncols p) → ℝ)) = (0 : Fin (F.ncols p) → ℝ) := by
        funext j
        simp
      calc rowL2 (fun j => (0 : Fin (F.ncols p) → ℝ) j / rowL2 (0 : Fin (F.ncols p) → ℝ))
          = rowL2 (0 : Fin (F.ncols p) → ℝ) := by rw [h1]
        _ = 0 := hrowL2_zero
        _ ≤ 1 := by norm_num
    · rw [hrowL2_div v hv]
  have hdot : ∀ v : Fin (F.ncols p) → ℝ, (∑ j, (v j / rowL2 v) * v j) = rowL2 v := by
    intro v
    by_cases hv : v = 0
    · subst hv
      calc (∑ j, (0 : Fin (F.ncols p) → ℝ) j / rowL2 (0 : Fin (F.ncols p) → ℝ) * (0 : Fin (F.ncols p) → ℝ) j)
          = ∑ j, (0 : ℝ) := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              simp
        _ = 0 := by simp
        _ = rowL2 (0 : Fin (F.ncols p) → ℝ) := hrowL2_zero.symm
    · have hc : 0 < rowL2 v := hrowL2_pos v hv
      calc ∑ j, (v j / rowL2 v) * v j
          = ∑ j, v j ^ 2 / rowL2 v := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [div_mul_eq_mul_div, pow_two]
        _ = (∑ j, v j ^ 2) / rowL2 v := (Finset.sum_div _ _ _).symm
        _ = (rowL2 v) ^ 2 / rowL2 v := by rw [hrowL2_sq v]
        _ = rowL2 v := by field_simp
  have hrow01 : ∀ i : Fin (F.nrows p), rowL2 (G i) ≤ 1 := by
    intro i
    by_cases hi : F.unf p Mstar i = 0
    · have hGi : G i = fun j => F.unf p Delta i j / rowL2 (F.unf p Delta i) := by
        funext j
        show (if F.unf p Mstar i = 0 then F.unf p Delta i j / rowL2 (F.unf p Delta i) else F.unf p Mstar i j / rowL2 (F.unf p Mstar i)) = F.unf p Delta i j / rowL2 (F.unf p Delta i)
        rw [if_pos hi]
      rw [hGi]
      exact hnorm_row (F.unf p Delta i)
    · have hGi : G i = fun j => F.unf p Mstar i j / rowL2 (F.unf p Mstar i) := by
        funext j
        show (if F.unf p Mstar i = 0 then F.unf p Delta i j / rowL2 (F.unf p Delta i) else F.unf p Mstar i j / rowL2 (F.unf p Mstar i)) = F.unf p Mstar i j / rowL2 (F.unf p Mstar i)
        rw [if_neg hi]
      rw [hGi]
      exact hnorm_row (F.unf p Mstar i)
  have hkey : ∀ i : Fin (F.nrows p),
      (∑ j, G i j * F.unf p Mstar i j) = rowL2 (F.unf p Mstar i) := by
    intro i
    by_cases hi : F.unf p Mstar i = 0
    · have hMi : ∀ j, F.unf p Mstar i j = 0 := fun j => by rw [hi]; rfl
      have hrow : rowL2 (F.unf p Mstar i) = 0 := by rw [hi]; exact hrowL2_zero
      have hGi : G i = fun j => F.unf p Delta i j / rowL2 (F.unf p Delta i) := by
        funext j
        show (if F.unf p Mstar i = 0 then F.unf p Delta i j / rowL2 (F.unf p Delta i) else F.unf p Mstar i j / rowL2 (F.unf p Mstar i)) = F.unf p Delta i j / rowL2 (F.unf p Delta i)
        rw [if_pos hi]
      rw [hGi, hrow]
      simp [hMi]
    · have hGi : G i = fun j => F.unf p Mstar i j / rowL2 (F.unf p Mstar i) := by
        funext j
        show (if F.unf p Mstar i = 0 then F.unf p Delta i j / rowL2 (F.unf p Delta i) else F.unf p Mstar i j / rowL2 (F.unf p Mstar i)) = F.unf p Mstar i j / rowL2 (F.unf p Mstar i)
        rw [if_neg hi]
      rw [hGi]
      exact hdot (F.unf p Mstar i)
  refine ⟨G, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · haveI : Nonempty (Fin (F.nrows p)) := ⟨⟨0, F.pos_nrows p⟩⟩
    have hne : (Finset.univ : Finset (Fin (F.nrows p))).Nonempty := Finset.univ_nonempty
    rw [l2InfNorm, dif_pos hne]
    refine Finset.sup'_le hne (fun i => rowL2 (G i)) ?_
    intro b _
    exact hrow01 b
  · rw [htI]
    simp only [l21Norm]
    exact Finset.sum_congr rfl (fun i _ => hkey i)
  · set S : Finset (Fin (F.nrows p)) := Finset.univ.filter (fun i => F.unf p Mstar i ≠ 0) with hS
    set PSg : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ := fun i j => if i ∈ S then G i j else 0 with hPSg
    set PSd : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ := fun i j => if i ∈ S then F.unf p Delta i j else 0 with hPSd
    set PScD : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ :=
      fun i j => if i ∈ S then (0 : ℝ) else F.unf p Delta i j with hPScD
    have hL : Statlib.HighDim.MatrixAnalysis.traceInner PSg PSd =
        ∑ i, (if i ∈ S then (∑ j, G i j * F.unf p Delta i j) else 0) := by
      rw [htI]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hi : i ∈ S
      · rw [if_pos hi]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [show PSg i j = G i j from if_pos hi]
        rw [show PSd i j = F.unf p Delta i j from if_pos hi]
      · rw [if_neg hi]
        refine Finset.sum_eq_zero (fun j _ => ?_)
        rw [show PSg i j = (0 : ℝ) from if_neg hi, zero_mul]
    have hR : l21Norm PScD = ∑ i, (if i ∈ S then (0 : ℝ) else rowL2 (F.unf p Delta i)) := by
      simp only [l21Norm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hi : i ∈ S
      · rw [show PScD i = (0 : Fin (F.ncols p) → ℝ) from by funext j; exact if_pos hi,
          hrowL2_zero, if_pos hi]
      · rw [show PScD i = F.unf p Delta i from by funext j; exact if_neg hi, if_neg hi]
    calc Statlib.HighDim.MatrixAnalysis.traceInner G (F.unf p Delta)
        = ∑ i, ∑ j, G i j * F.unf p Delta i j := htI G (F.unf p Delta)
      _ = ∑ i, ((if i ∈ S then (∑ j, G i j * F.unf p Delta i j) else 0) +
            (if i ∈ S then (0 : ℝ) else rowL2 (F.unf p Delta i))) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            by_cases hi : i ∈ S
            · rw [if_pos hi, if_pos hi]
              ring
            · rw [if_neg hi, if_neg hi]
              have hMi : F.unf p Mstar i = 0 := by
                by_contra hc
                exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩)
              have hG : ∀ j, G i j = F.unf p Delta i j / rowL2 (F.unf p Delta i) := by
                intro j
                show (if F.unf p Mstar i = 0 then F.unf p Delta i j / rowL2 (F.unf p Delta i) else F.unf p Mstar i j / rowL2 (F.unf p Mstar i)) = F.unf p Delta i j / rowL2 (F.unf p Delta i)
                rw [if_pos hMi]
              simp only [hG]
              rw [hdot (F.unf p Delta i)]
              ring
      _ = (∑ i, (if i ∈ S then (∑ j, G i j * F.unf p Delta i j) else 0)) +
            ∑ i, (if i ∈ S then (0 : ℝ) else rowL2 (F.unf p Delta i)) := Finset.sum_add_distrib
      _ = Statlib.HighDim.MatrixAnalysis.traceInner PSg PSd + l21Norm PScD := by rw [hL, hR]
  · intro B
    rw [htI]
    have hB : ∀ i : Fin (F.nrows p),
        (∑ j, G i j * B i j) ≤ rowL2 ((F.unf p Mstar + B) i) - rowL2 (F.unf p Mstar i) := by
      intro i
      have hcs : (∑ j, G i j * (F.unf p Mstar + B) i j) ≤
          rowL2 (G i) * rowL2 ((F.unf p Mstar + B) i) := by
        have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (F.ncols p)))
          (G i) ((F.unf p Mstar + B) i)
        simpa [rowL2] using h
      have hstep : (∑ j, G i j * (F.unf p Mstar + B) i j) ≤ rowL2 ((F.unf p Mstar + B) i) := by
        have h2 : rowL2 (G i) * rowL2 ((F.unf p Mstar + B) i) ≤ 1 * rowL2 ((F.unf p Mstar + B) i) :=
          mul_le_mul_of_nonneg_right (hrow01 i) (Real.sqrt_nonneg _)
        linarith
      have hsplit : (∑ j, G i j * (F.unf p Mstar + B) i j) =
          (∑ j, G i j * F.unf p Mstar i j) + (∑ j, G i j * B i j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hadd : (F.unf p Mstar + B) i j = F.unf p Mstar i j + B i j := rfl
        rw [hadd]
        ring
      have hk : (∑ j, G i j * F.unf p Mstar i j) = rowL2 (F.unf p Mstar i) := hkey i
      linarith
    calc (∑ i, ∑ j, G i j * B i j)
        ≤ ∑ i, (rowL2 ((F.unf p Mstar + B) i) - rowL2 (F.unf p Mstar i)) :=
          Finset.sum_le_sum (fun i _ => hB i)
      _ = l21Norm (F.unf p Mstar + B) - l21Norm (F.unf p Mstar) := by
          simp only [l21Norm, Finset.sum_sub_distrib]
  · set S : Finset (Fin (F.nrows p)) := Finset.univ.filter (fun i => F.unf p Mstar i ≠ 0) with hS
    have hpoint : ∀ i, rowL2 (F.unf p Delta i) =
        rowL2 ((fun i j => if i ∈ S then F.unf p Delta i j else 0) i) +
        rowL2 ((fun i j => if i ∈ S then (0 : ℝ) else F.unf p Delta i j) i) := by
      intro i
      by_cases hi : i ∈ S
      · rw [show (fun i j => if i ∈ S then F.unf p Delta i j else 0) i = F.unf p Delta i from by
              funext j; exact if_pos hi]
        rw [show (fun i j => if i ∈ S then (0 : ℝ) else F.unf p Delta i j) i = (0 : Fin (F.ncols p) → ℝ) from by
              funext j; exact if_pos hi]
        rw [hrowL2_zero]
        ring
      · rw [show (fun i j => if i ∈ S then F.unf p Delta i j else 0) i = (0 : Fin (F.ncols p) → ℝ) from by
              funext j; exact if_neg hi]
        rw [show (fun i j => if i ∈ S then (0 : ℝ) else F.unf p Delta i j) i = F.unf p Delta i from by
              funext j; exact if_neg hi]
        rw [hrowL2_zero]
        ring
    simp only [l21Norm]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hpoint i)
  · set S : Finset (Fin (F.nrows p)) := Finset.univ.filter (fun i => F.unf p Mstar i ≠ 0) with hS
    set PSd : Matrix (Fin (F.nrows p)) (Fin (F.ncols p)) ℝ := fun i j => if i ∈ S then F.unf p Delta i j else 0 with hPSd
    have hPF : l21Norm PSd = ∑ i, (if i ∈ S then rowL2 (F.unf p Delta i) else 0) := by
      simp only [l21Norm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hi : i ∈ S
      · rw [show PSd i = F.unf p Delta i from by funext j; exact if_pos hi, if_pos hi]
      · rw [show PSd i = (0 : Fin (F.ncols p) → ℝ) from by funext j; exact if_neg hi, hrowL2_zero,
          if_neg hi]
    have hif : (∑ i, (if i ∈ S then rowL2 (F.unf p Delta i) else 0)) = ∑ i ∈ S, rowL2 (F.unf p Delta i) := by
      rw [← Finset.sum_filter]
      rw [show (Finset.univ.filter (fun i => i ∈ S)) = S from by ext i; simp]
    have hsq : (∑ i ∈ S, rowL2 (F.unf p Delta i) ^ 2) ≤ frobSq (F.unf p Delta) := by
      have h1 : (∑ i ∈ S, rowL2 (F.unf p Delta i) ^ 2) ≤ ∑ i, rowL2 (F.unf p Delta i) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => by positivity)
      have h2 : (∑ i, rowL2 (F.unf p Delta i) ^ 2) = frobSq (F.unf p Delta) := by
        simp only [frobSq]
        exact Finset.sum_congr rfl (fun i _ => hrowL2_sq (F.unf p Delta i))
      linarith
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => (1 : ℝ)) (fun i => rowL2 (F.unf p Delta i))
    have hleft : (∑ i ∈ S, (fun _ => (1 : ℝ)) i * rowL2 (F.unf p Delta i)) =
        ∑ i ∈ S, rowL2 (F.unf p Delta i) := by
      simp
    have hcard : (∑ i ∈ S, (fun _ => (1 : ℝ)) i ^ 2) = (S.card : ℝ) := by
      simp [Finset.sum_const]
    calc l21Norm PSd = ∑ i ∈ S, rowL2 (F.unf p Delta i) := by rw [hPF, hif]
      _ = ∑ i ∈ S, (fun _ => (1 : ℝ)) i * rowL2 (F.unf p Delta i) := by rw [hleft]
      _ ≤ Real.sqrt (∑ i ∈ S, (fun _ => (1 : ℝ)) i ^ 2) *
            Real.sqrt (∑ i ∈ S, rowL2 (F.unf p Delta i) ^ 2) := hCS
      _ = Real.sqrt (S.card : ℝ) * Real.sqrt (∑ i ∈ S, rowL2 (F.unf p Delta i) ^ 2) := by rw [hcard]
      _ ≤ Real.sqrt (S.card : ℝ) * Real.sqrt (frobSq (F.unf p Delta)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _)
  · have hfrob : frobSq (F.unf p Delta) = ‖Delta‖ ^ 2 := (F.frob_norm p Delta).symm
    rw [hfrob, Real.sqrt_sq (norm_nonneg Delta)]
  /- @proof-region region.target-node.session.23d86a164f2ff803 end -/

end Statlib.Imported
