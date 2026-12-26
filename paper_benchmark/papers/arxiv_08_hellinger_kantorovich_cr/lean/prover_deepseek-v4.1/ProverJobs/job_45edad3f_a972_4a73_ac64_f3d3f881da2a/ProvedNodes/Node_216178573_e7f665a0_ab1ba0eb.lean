import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem exists_uniform_smooth_cutoff_sequence_e7f665a0 : ∀ (d : ℕ),
    ∃ (χ : ℕ → DataSpace d → ℝ) (C : ℝ),
      0 ≤ C ∧
      ∀ n : ℕ,
        SmoothCompactSupport (χ n) ∧
        (∀ x : DataSpace d, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
        (∀ x : DataSpace d,
          Real.sqrt (euclidNormSq x) ≤ (n : ℝ) + 1 → χ n x = 1) ∧
        (∀ x : DataSpace d,
          2 * ((n : ℝ) + 1) ≤ Real.sqrt (euclidNormSq x) → χ n x = 0) ∧
        (∀ x : DataSpace d, gradSq (χ n) x ≤ C) := by
  /- @proof-region region.target-node.session.56c975f837f1d66a begin -/
  intro d
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := 2, rOut := 3,
      rIn_pos := by norm_num,
      rIn_lt_rOut := by norm_num }
  let χ : ℕ → DataSpace d → ℝ := fun n x =>
    b (euclidNormSq x / (((n : ℝ) + 1) ^ 2))
  have hb_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (b : ℝ → ℝ) := by
    simpa using b.contDiff (n := (⊤ : ℕ∞))
  have hb_compact : HasCompactSupport (b : ℝ → ℝ) := b.hasCompactSupport
  have hnsq_nonneg : ∀ x : DataSpace d, 0 ≤ euclidNormSq x := by
    intro x
    unfold euclidNormSq
    exact Finset.sum_nonneg (fun a _ => sq_nonneg (x a))
  have hnsq_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (euclidNormSq : DataSpace d → ℝ) := by
    unfold euclidNormSq
    fun_prop
  have hχ_smooth : ∀ n : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ n) := by
    intro n
    have harg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : DataSpace d => euclidNormSq x / (((n : ℝ) + 1) ^ 2)) :=
      hnsq_contDiff.div_const _
    exact hb_smooth.comp harg
  have hχ_compact : ∀ n : ℕ, HasCompactSupport (χ n) := by
    intro n
    let s : ℝ := (n : ℝ) + 1
    let R : ℝ := Real.sqrt (3 * s ^ 2)
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hden_pos : 0 < s ^ 2 := by positivity
    have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
    have hsupp : Function.support (χ n) ⊆ Metric.closedBall (0 : DataSpace d) R := by
      intro x hx
      have hnn := hnsq_nonneg x
      have hy_nn : 0 ≤ euclidNormSq x / s ^ 2 :=
        div_nonneg hnn (le_of_lt hden_pos)
      have hy_lt_three : euclidNormSq x / s ^ 2 < 3 := by
        by_contra hnot
        have h3 : (3 : ℝ) ≤ dist (euclidNormSq x / s ^ 2) 0 := by
          rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hy_nn]
          exact le_of_not_gt hnot
        have hb0 : b (euclidNormSq x / s ^ 2) = 0 := b.zero_of_le_dist h3
        have hχ0 : χ n x = 0 := by simpa [χ, s] using hb0
        exact hx hχ0
      have hnsq_lt : euclidNormSq x < 3 * s ^ 2 := by
        exact (div_lt_iff₀ hden_pos).1 hy_lt_three
      have hcoord : ∀ a : Fin d, ‖x a‖ ≤ R := by
        intro a
        rw [Real.norm_eq_abs]
        have hsq_mem : (x a) ^ 2 ≤ euclidNormSq x := by
          unfold euclidNormSq
          exact Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ a)
        have hsq_three : (x a) ^ 2 ≤ 3 * s ^ 2 := le_trans hsq_mem (le_of_lt hnsq_lt)
        have hR_sq : R ^ 2 = 3 * s ^ 2 := by
          dsimp [R]
          exact Real.sq_sqrt (by positivity)
        have hsq_le : (|x a|) ^ 2 ≤ R ^ 2 := by
          simpa [sq_abs, hR_sq] using hsq_three
        simpa [abs_of_nonneg hR_nonneg] using (sq_le_sq.mp hsq_le)
      have hnorm_le : ‖x‖ ≤ R := (pi_norm_le_iff_of_nonneg hR_nonneg).2 hcoord
      simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le
    have hts_subset : tsupport (χ n) ⊆ Metric.closedBall (0 : DataSpace d) R :=
      closure_minimal hsupp Metric.isClosed_closedBall
    have hts_compact : IsCompact (tsupport (χ n)) :=
      IsCompact.of_isClosed_subset
        (ProperSpace.isCompact_closedBall (0 : DataSpace d) R)
        isClosed_closure hts_subset
    exact hts_compact
  have hχ_bounds : ∀ (n : ℕ) (x : DataSpace d), 0 ≤ χ n x ∧ χ n x ≤ 1 := by
    intro n x
    exact ⟨b.nonneg, b.le_one⟩
  have hχ_one : ∀ (n : ℕ) (x : DataSpace d),
      Real.sqrt (euclidNormSq x) ≤ (n : ℝ) + 1 → χ n x = 1 := by
    intro n x hx
    have hnn := hnsq_nonneg x
    have hsqrt_nn := Real.sqrt_nonneg (euclidNormSq x)
    have hs_nn : 0 ≤ (n : ℝ) + 1 := by positivity
    have hsq : euclidNormSq x ≤ ((n : ℝ) + 1) ^ 2 := by
      nlinarith [Real.sq_sqrt hnn, sq_nonneg (((n : ℝ) + 1) - Real.sqrt (euclidNormSq x))]
    have hden_pos : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
    have hy_nn : 0 ≤ euclidNormSq x / (((n : ℝ) + 1) ^ 2) :=
      div_nonneg hnn (le_of_lt hden_pos)
    have hy_le_one : euclidNormSq x / (((n : ℝ) + 1) ^ 2) ≤ 1 := by
      rw [div_le_one hden_pos]
      exact hsq
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hy_nn]
    change euclidNormSq x / (((n : ℝ) + 1) ^ 2) ≤ 2
    linarith
  have hχ_zero : ∀ (n : ℕ) (x : DataSpace d),
      2 * ((n : ℝ) + 1) ≤ Real.sqrt (euclidNormSq x) → χ n x = 0 := by
    intro n x hx
    have hnn := hnsq_nonneg x
    have hsqrt_nn := Real.sqrt_nonneg (euclidNormSq x)
    have hs_nn : 0 ≤ 2 * ((n : ℝ) + 1) := by positivity
    have hsq : (2 * ((n : ℝ) + 1)) ^ 2 ≤ euclidNormSq x := by
      nlinarith [Real.sq_sqrt hnn, sq_nonneg (Real.sqrt (euclidNormSq x) - 2 * ((n : ℝ) + 1))]
    have hden_pos : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
    have hy_nn : 0 ≤ euclidNormSq x / (((n : ℝ) + 1) ^ 2) :=
      div_nonneg hnn (le_of_lt hden_pos)
    have hy_ge_four : 4 ≤ euclidNormSq x / (((n : ℝ) + 1) ^ 2) := by
      rw [le_div_iff₀ hden_pos]
      nlinarith
    apply b.zero_of_le_dist
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hy_nn]
    change (3 : ℝ) ≤ euclidNormSq x / (((n : ℝ) + 1) ^ 2)
    linarith
  have hb_fderiv_cont : Continuous (fderiv ℝ (b : ℝ → ℝ)) := by
    exact hb_smooth.continuous_fderiv (by simp)
  have hb_fderiv_compact : HasCompactSupport (fderiv ℝ (b : ℝ → ℝ)) :=
    hb_compact.fderiv ℝ
  obtain ⟨M, hM⟩ := hb_fderiv_compact.exists_bound_of_continuous hb_fderiv_cont
  have hM_nonneg : 0 ≤ M := by
    exact le_trans (norm_nonneg (fderiv ℝ (b : ℝ → ℝ) 0)) (hM 0)
  have hb_fderiv_zero_large : ∀ y : ℝ, 3 < |y| →
      fderiv ℝ (b : ℝ → ℝ) y = 0 := by
    intro y hy
    have hev : (fun z : ℝ => b z) =ᶠ[nhds y] (fun _ : ℝ => (0 : ℝ)) := by
      change ∀ᶠ z in nhds y, b z = (0 : ℝ)
      rw [Metric.eventually_nhds_iff]
      refine ⟨|y| - 3, sub_pos.mpr hy, ?_⟩
      intro z hz
      have htri : dist y 0 ≤ dist y z + dist z 0 := dist_triangle y z 0
      have hdist_yz : dist y z = dist z y := dist_comm y z
      have hy_abs : dist y 0 = |y| := by simp [Real.dist_eq]
      have hz_abs0 : dist z 0 = |z| := by simp [Real.dist_eq]
      have hz_ge_three : 3 ≤ |z| := by
        nlinarith
      have hbz : b z = 0 := b.zero_of_le_dist (by
        change (3 : ℝ) ≤ dist z 0
        simpa [hz_abs0] using hz_ge_three)
      exact hbz
    rw [hev.fderiv_eq]
    simp
  have hpderiv_formula : ∀ (n : ℕ) (x : DataSpace d) (a : Fin d),
      pderiv (χ n) x a =
        (2 * x a / (((n : ℝ) + 1) ^ 2)) *
          (fderiv ℝ (b : ℝ → ℝ)
            (euclidNormSq x / (((n : ℝ) + 1) ^ 2)) 1) := by
    intro n x a
    let s : ℝ := (n : ℝ) + 1
    let L : DataSpace d →L[ℝ] ℝ :=
      ∑ i : Fin d, (2 * x i) •
        (ContinuousLinearMap.proj i : DataSpace d →L[ℝ] ℝ)
    have hL : HasFDerivAt (euclidNormSq : DataSpace d → ℝ) L x := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          HasFDerivAt (fun y : DataSpace d => (y i) ^ 2)
            ((2 * x i) •
              (ContinuousLinearMap.proj i : DataSpace d →L[ℝ] ℝ)) x := by
        intro i _
        have h := (hasFDerivAt_apply (𝕜 := ℝ) i x).pow 2
        simpa using h
      have hsum := HasFDerivAt.fun_sum hterm
      simpa [euclidNormSq, L] using hsum
    have hL_apply : L (Pi.single a (1 : ℝ)) = 2 * x a := by
      simp [L, ContinuousLinearMap.smul_apply, Pi.single_apply]
    have hscale : HasFDerivAt
        (fun y : DataSpace d => euclidNormSq y / s ^ 2)
        (((s ^ 2)⁻¹) • L) x := by
      have h := hL.const_smul ((s ^ 2)⁻¹)
      simpa [Pi.smul_apply, div_eq_mul_inv, smul_eq_mul, mul_comm] using h
    have hb_at : HasFDerivAt (fun z : ℝ => b z)
        (fderiv ℝ (b : ℝ → ℝ) (euclidNormSq x / s ^ 2))
        (euclidNormSq x / s ^ 2) := by
      exact DifferentiableAt.hasFDerivAt
        ((ContDiff.differentiable hb_smooth (by simp))
          (euclidNormSq x / s ^ 2))
    have hcomp := hb_at.comp x hscale
    have hderiv : fderiv ℝ (χ n) x =
        (fderiv ℝ (b : ℝ → ℝ) (euclidNormSq x / s ^ 2)).comp
          (((s ^ 2)⁻¹) • L) := by
      simpa [χ, s] using hcomp.fderiv
    unfold pderiv
    rw [hderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.map_smul, hL_apply]
    simp [div_eq_mul_inv, smul_eq_mul]
    ring
  have hgrad_bound : ∀ (n : ℕ) (x : DataSpace d),
      gradSq (χ n) x ≤ (d : ℝ) * (12 * M ^ 2) := by
    intro n x
    let s : ℝ := (n : ℝ) + 1
    let y : ℝ := euclidNormSq x / s ^ 2
    have hn_nonneg : (0 : ℝ) ≤ n := by positivity
    have hs_ge_one : 1 ≤ s := by dsimp [s]; linarith
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge_one
    have hden_pos : 0 < s ^ 2 := by positivity
    have hy_nn : 0 ≤ y :=
      div_nonneg (hnsq_nonneg x) (le_of_lt hden_pos)
    have hterm_bound : ∀ a : Fin d,
        (pderiv (χ n) x a) ^ 2 ≤ 12 * M ^ 2 := by
      intro a
      by_cases hy_large : 3 < |y|
      · have hzero : fderiv ℝ (b : ℝ → ℝ) y = 0 :=
          hb_fderiv_zero_large y hy_large
        have hdzero : fderiv ℝ (b : ℝ → ℝ) y 1 = 0 := by
          rw [hzero]
          simp
        have hpzero : pderiv (χ n) x a = 0 := by
          have hp := hpderiv_formula n x a
          rw [hp]
          change (2 * x a / s ^ 2) *
            (fderiv ℝ (b : ℝ → ℝ) y 1) = 0
          rw [hdzero, mul_zero]
        rw [hpzero]
        nlinarith [sq_nonneg M]
      · have hy_abs_le : |y| ≤ 3 := le_of_not_gt hy_large
        have hy_le : y ≤ 3 := by
          rwa [abs_of_nonneg hy_nn] at hy_abs_le
        have hnsq_le : euclidNormSq x ≤ 3 * s ^ 2 := by
          change euclidNormSq x / s ^ 2 ≤ 3 at hy_le
          exact (div_le_iff₀ hden_pos).mp hy_le
        have hcoord_sq : (x a) ^ 2 ≤ 3 * s ^ 2 := by
          have hmem : (x a) ^ 2 ≤ euclidNormSq x := by
            unfold euclidNormSq
            exact Finset.single_le_sum
              (fun i _ => sq_nonneg (x i)) (Finset.mem_univ a)
          exact le_trans hmem hnsq_le
        have hd_abs : |fderiv ℝ (b : ℝ → ℝ) y 1| ≤ M := by
          have hop := ContinuousLinearMap.le_opNorm
            (fderiv ℝ (b : ℝ → ℝ) y) (1 : ℝ)
          have hbound := hM y
          have hcalc : ‖fderiv ℝ (b : ℝ → ℝ) y 1‖ ≤ M := by
            calc
              ‖fderiv ℝ (b : ℝ → ℝ) y 1‖
                  ≤ ‖fderiv ℝ (b : ℝ → ℝ) y‖ * ‖(1 : ℝ)‖ := hop
              _ = ‖fderiv ℝ (b : ℝ → ℝ) y‖ := by simp
              _ ≤ M := hbound
          simpa [Real.norm_eq_abs] using hcalc
        have hd_sq : (fderiv ℝ (b : ℝ → ℝ) y 1) ^ 2 ≤ M ^ 2 := by
          exact sq_le_sq.mpr (by
            simpa [abs_of_nonneg hM_nonneg] using hd_abs)
        have hsq_ge_one : 1 ≤ s ^ 2 := by
          nlinarith [sq_nonneg (s - 1)]
        have hs4_ge_s2 : s ^ 2 ≤ s ^ 4 := by
          nlinarith [sq_nonneg (s ^ 2 - 1), hsq_ge_one]
        have hfac_le : 4 * (x a) ^ 2 / s ^ 4 ≤ 12 := by
          rw [div_le_iff₀ (by positivity : 0 < s ^ 4)]
          nlinarith [hcoord_sq, hs4_ge_s2]
        have hfac_nn : 0 ≤ 4 * (x a) ^ 2 / s ^ 4 := by positivity
        have hp := hpderiv_formula n x a
        change pderiv (χ n) x a =
          (2 * x a / s ^ 2) *
            (fderiv ℝ (b : ℝ → ℝ) y 1) at hp
        rw [hp]
        have hsquare_eq :
            ((2 * x a / s ^ 2) *
                (fderiv ℝ (b : ℝ → ℝ) y 1)) ^ 2 =
              (4 * (x a) ^ 2 / s ^ 4) *
                (fderiv ℝ (b : ℝ → ℝ) y 1) ^ 2 := by
          ring
        rw [hsquare_eq]
        calc
          (4 * (x a) ^ 2 / s ^ 4) *
              (fderiv ℝ (b : ℝ → ℝ) y 1) ^ 2
              ≤ (4 * (x a) ^ 2 / s ^ 4) * M ^ 2 :=
                mul_le_mul_of_nonneg_left hd_sq hfac_nn
          _ ≤ 12 * M ^ 2 :=
                mul_le_mul_of_nonneg_right hfac_le (sq_nonneg M)
    unfold gradSq
    calc
      ∑ a : Fin d, (pderiv (χ n) x a) ^ 2
          ≤ ∑ _a : Fin d, (12 * M ^ 2) :=
            Finset.sum_le_sum (fun a _ => hterm_bound a)
      _ = (d : ℝ) * (12 * M ^ 2) := by simp
  refine ⟨χ, (d : ℝ) * (12 * M ^ 2), ?_, ?_⟩
  · positivity
  · intro n
    exact ⟨⟨hχ_smooth n, hχ_compact n⟩,
      hχ_bounds n, hχ_one n, hχ_zero n, hgrad_bound n⟩
  /- @proof-region region.target-node.session.56c975f837f1d66a end -/

end Statlib.Imported

