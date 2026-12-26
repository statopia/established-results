import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
open Topology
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
theorem smooth_radial_cutoff_sequence_d04beb23 : ∀ (d : ℕ),
    ∃ (C : ℝ) (χ : ℕ → DataSpace d → ℝ),
      0 ≤ C ∧
      (∀ n : ℕ, SmoothCompactSupport (χ n)) ∧
      (∀ (n : ℕ) (x : DataSpace d), 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
      (∀ x : DataSpace d, Tendsto (fun n : ℕ => χ n x) atTop (𝓝 (1 : ℝ))) ∧
      (∀ (n : ℕ) (x : DataSpace d),
        gradSq (χ n) x ≤ C / ((n : ℝ) + 1) ^ 2) := by
  /- @proof-region region.target-node.session.853eb489c7065df5 begin -/
  intro d
  let ρ : ℝ → ℝ := Real.smoothTransition
  let M : ℝ := sSup ((fun z : ℝ => ‖fderiv ℝ ρ z‖) '' Set.Icc (0 : ℝ) 1)
  let C : ℝ := 8 * M ^ 2
  let χ : ℕ → DataSpace d → ℝ :=
    fun n x => ρ (2 - euclidNormSq x / ((n : ℝ) + 1) ^ 2)
  refine ⟨C, χ, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro n
    constructor
    · dsimp [χ, ρ]
      have hz : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : DataSpace d =>
          2 - euclidNormSq x / ((n : ℝ) + 1) ^ 2) := by
        unfold euclidNormSq
        fun_prop
      have hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.smoothTransition :=
        Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
      exact hρ.comp hz
    · dsimp [χ, ρ]
      have hsub : Function.support
          (fun x : DataSpace d =>
            Real.smoothTransition (2 - euclidNormSq x / ((n : ℝ) + 1) ^ 2))
          ⊆ Metric.closedBall (0 : DataSpace d) (2 * ((n : ℝ) + 1)) := by
        intro x hx
        have hR : 0 < (n : ℝ) + 1 := by positivity
        have hzpos : 0 < 2 - euclidNormSq x / ((n : ℝ) + 1) ^ 2 := by
          by_contra hle
          push_neg at hle
          exact hx (Real.smoothTransition.zero_of_nonpos hle)
        have hQlt : euclidNormSq x < 2 * ((n : ℝ) + 1) ^ 2 := by
          have hdiv : euclidNormSq x / ((n : ℝ) + 1) ^ 2 < 2 := by linarith
          rw [div_lt_iff₀ (sq_pos_of_pos hR)] at hdiv
          linarith
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro a
        have hsq_le : (x a) ^ 2 ≤ euclidNormSq x := by
          unfold euclidNormSq
          exact Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ a)
        have hsq_lt : (x a) ^ 2 < (2 * ((n : ℝ) + 1)) ^ 2 := by
          have hRnonneg : 0 ≤ (n : ℝ) + 1 := le_of_lt hR
          nlinarith [sq_nonneg ((n : ℝ) + 1)]
        have habs : |x a| < 2 * ((n : ℝ) + 1) := by
          nlinarith [sq_abs (x a), abs_nonneg (x a), hsq_lt]
        simpa [Real.norm_eq_abs, le_of_lt habs]
      exact HasCompactSupport.of_support_subset_isCompact
        (ProperSpace.isCompact_closedBall (0 : DataSpace d) (2 * ((n : ℝ) + 1))) hsub
  · intro n x
    constructor
    · exact Real.smoothTransition.nonneg _
    · exact Real.smoothTransition.le_one _
  · intro x
    have hQ : 0 ≤ euclidNormSq x := by
      unfold euclidNormSq
      exact Finset.sum_nonneg (fun a _ => sq_nonneg (x a))
    obtain ⟨N, hN⟩ := exists_nat_gt (euclidNormSq x)
    have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ 2 - euclidNormSq x / ((n : ℝ) + 1) ^ 2 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have h1 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hNle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hQle : euclidNormSq x ≤ (n : ℝ) + 1 := by linarith
      have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hsq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
        nlinarith [sq_nonneg ((n : ℝ))]
      have hdenpos : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
      have hdiv : euclidNormSq x / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
        rw [div_le_one hdenpos]
        exact le_trans (le_trans hQle hsq) (by ring_nf; norm_num)
      linarith
    have hEq : (fun n : ℕ => χ n x) =ᶠ[atTop] (fun _ : ℕ => (1 : ℝ)) := by
      filter_upwards [hev] with n hn
      dsimp [χ, ρ]
      exact Real.smoothTransition.one_of_one_le hn
    exact tendsto_const_nhds.congr' hEq.symm
  · intro n x
    let R : ℝ := (n : ℝ) + 1
    have hRpos : 0 < R := by dsimp [R]; positivity
    have hR2pos : 0 < R ^ 2 := sq_pos_of_pos hRpos
    let z : DataSpace d → ℝ := fun y => 2 - euclidNormSq y / R ^ 2
    have hρsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ := by
      dsimp [ρ]
      exact Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
    have hρcont : Continuous (fderiv ℝ ρ) :=
      hρsmooth.continuous_fderiv (by simp)
    have hcontOn : ContinuousOn (fun z : ℝ => ‖fderiv ℝ ρ z‖) (Set.Icc (0 : ℝ) 1) :=
      hρcont.norm.continuousOn
    obtain ⟨w, hw, hwmax⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hcontOn
    have hbdAbove : BddAbove ((fun z : ℝ => ‖fderiv ℝ ρ z‖) '' Set.Icc (0 : ℝ) 1) := by
      refine ⟨‖fderiv ℝ ρ w‖, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hwmax hz
    have hMbound : ∀ z ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ ρ z‖ ≤ M := by
      intro z hz
      exact le_csSup hbdAbove ⟨z, hz, rfl⟩
    have hMnonneg : 0 ≤ M := by
      have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      exact le_trans (norm_nonneg _) (hMbound 0 h0mem)
    let LQ : DataSpace d →L[ℝ] ℝ :=
      ∑ i : Fin d, (2 * x i) • ContinuousLinearMap.proj i
    let Lz : DataSpace d →L[ℝ] ℝ := -(((R ^ 2)⁻¹) • LQ)
    have hQderiv : HasFDerivAt euclidNormSq LQ x := by
      have hsum := HasFDerivAt.fun_sum (u := Finset.univ)
        (A := fun (i : Fin d) (y : DataSpace d) => (y i) ^ 2)
        (A' := fun (i : Fin d) => (2 * x i) • ContinuousLinearMap.proj i)
        (fun i _ => by
          have happ := hasFDerivAt_apply (𝕜 := ℝ) i x
          have hmul := happ.mul happ
          simpa [pow_two, ← add_smul, two_mul] using hmul)
      simpa [LQ, euclidNormSq] using hsum
    have hzderiv : HasFDerivAt z Lz x := by
      have hraw := (hasFDerivAt_const (2 : ℝ) x).sub
        (hQderiv.const_smul ((R ^ 2)⁻¹))
      simpa [z, Lz, div_eq_mul_inv, mul_comm] using hraw
    have hρdiff : DifferentiableAt ℝ ρ (z x) :=
      (hρsmooth.differentiable (by simp)).differentiableAt
    have hρderiv : HasFDerivAt ρ (fderiv ℝ ρ (z x)) (z x) :=
      hρdiff.hasFDerivAt
    have hcomp : HasFDerivAt (ρ ∘ z) ((fderiv ℝ ρ (z x)).comp Lz) x :=
      hρderiv.comp x hzderiv
    have hchi_deriv : HasFDerivAt (χ n) ((fderiv ℝ ρ (z x)).comp Lz) x := by
      simpa [χ, z, Function.comp_def] using hcomp
    have hpderiv (a : Fin d) :
        pderiv (χ n) x a = fderiv ℝ ρ (z x) (Lz (Pi.single a (1 : ℝ))) := by
      unfold pderiv
      rw [hchi_deriv.fderiv]
      simp [ContinuousLinearMap.comp_apply]
    have hLQ_eval (a : Fin d) : LQ (Pi.single a (1 : ℝ)) = 2 * x a := by
      dsimp [LQ]
      rw [ContinuousLinearMap.sum_apply]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        simp [Pi.single_apply, hba.symm]
      · intro ha
        exact (ha (Finset.mem_univ a)).elim
    have hLz_eval (a : Fin d) :
        Lz (Pi.single a (1 : ℝ)) = -(2 * x a / R ^ 2) := by
      dsimp [Lz]
      simp [ContinuousLinearMap.smul_apply, hLQ_eval a, div_eq_mul_inv]
      ring
    have hzmem : z x ∈ Set.Icc (0 : ℝ) 1 ∨ z x < 0 ∨ 1 < z x := by
      by_cases h : z x ∈ Set.Icc (0 : ℝ) 1
      · exact Or.inl h
      · right
        by_cases hneg : z x < 0
        · exact Or.inl hneg
        · right
          have hz0 : 0 ≤ z x := le_of_not_gt hneg
          have hnle : ¬ z x ≤ 1 := by
            intro hle
            exact h ⟨hz0, hle⟩
          exact lt_of_not_ge hnle
    rcases hzmem with hzI | hzout
    · have hQle : euclidNormSq x ≤ 2 * R ^ 2 := by
        have hz0 : 0 ≤ z x := hzI.1
        dsimp [z] at hz0
        have hdiv : euclidNormSq x / R ^ 2 ≤ 2 := by linarith
        rw [div_le_iff₀ hR2pos] at hdiv
        linarith
      have hsum_bound :
          gradSq (χ n) x ≤ ∑ a : Fin d, (2 * M * |x a| / R ^ 2) ^ 2 := by
        unfold gradSq
        apply Finset.sum_le_sum
        intro a _
        have hLz_norm : ‖Lz (Pi.single a (1 : ℝ))‖ = 2 * |x a| / R ^ 2 := by
          rw [hLz_eval a, Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_of_pos hR2pos]
          norm_num
        have hLz_nonneg : 0 ≤ ‖Lz (Pi.single a (1 : ℝ))‖ := norm_nonneg _
        have hp_abs : |pderiv (χ n) x a| ≤ M * ‖Lz (Pi.single a (1 : ℝ))‖ := by
          rw [hpderiv a, ← Real.norm_eq_abs]
          calc
            ‖fderiv ℝ ρ (z x) (Lz (Pi.single a (1 : ℝ)))‖
                ≤ ‖fderiv ℝ ρ (z x)‖ * ‖Lz (Pi.single a (1 : ℝ))‖ :=
                  ContinuousLinearMap.le_opNorm _ _
            _ ≤ M * ‖Lz (Pi.single a (1 : ℝ))‖ :=
                  mul_le_mul_of_nonneg_right (hMbound (z x) hzI) hLz_nonneg
        rw [hLz_norm] at hp_abs
        have hB_nonneg : 0 ≤ M * (2 * |x a| / R ^ 2) := by positivity
        have hsq_le : (pderiv (χ n) x a) ^ 2 ≤
            (M * (2 * |x a| / R ^ 2)) ^ 2 := by
          nlinarith [sq_abs (pderiv (χ n) x a), abs_nonneg (pderiv (χ n) x a)]
        calc
          (pderiv (χ n) x a) ^ 2 ≤ (M * (2 * |x a| / R ^ 2)) ^ 2 := hsq_le
          _ = (2 * M * |x a| / R ^ 2) ^ 2 := by ring
          _ = (2 * M * |x a| / R ^ 2) ^ 2 := rfl
      have hsum_eq : (∑ a : Fin d, (2 * M * |x a| / R ^ 2) ^ 2) =
          (4 * M ^ 2 / (R ^ 2) ^ 2) * euclidNormSq x := by
        unfold euclidNormSq
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        simp only [div_pow, mul_pow, sq_abs]
        ring
      have hR4pos : 0 < (R ^ 2) ^ 2 := sq_pos_of_pos hR2pos
      have hmul_le : (4 * M ^ 2 / (R ^ 2) ^ 2) * euclidNormSq x ≤
          8 * M ^ 2 / R ^ 2 := by
        calc
          (4 * M ^ 2 / (R ^ 2) ^ 2) * euclidNormSq x
              ≤ (4 * M ^ 2 / (R ^ 2) ^ 2) * (2 * R ^ 2) := by
                exact mul_le_mul_of_nonneg_left hQle (by positivity)
          _ = 8 * M ^ 2 / R ^ 2 := by
                field_simp [ne_of_gt hR2pos]
                ring
      calc
        gradSq (χ n) x ≤ ∑ a : Fin d, (2 * M * |x a| / R ^ 2) ^ 2 := hsum_bound
        _ = (4 * M ^ 2 / (R ^ 2) ^ 2) * euclidNormSq x := hsum_eq
        _ ≤ 8 * M ^ 2 / R ^ 2 := hmul_le
        _ = C / ((n : ℝ) + 1) ^ 2 := by dsimp [C, R]
    · have houter0 : fderiv ℝ ρ (z x) = 0 := by
        rcases hzout with hneg | hgt
        · have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 (z x)] ρ := by
            filter_upwards [Iio_mem_nhds hneg] with t ht
            exact (Real.smoothTransition.zero_of_nonpos (le_of_lt ht)).symm
          simpa using hev.fderiv_eq.symm
        · have hev : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝 (z x)] ρ := by
            filter_upwards [Ioi_mem_nhds hgt] with t ht
            exact (Real.smoothTransition.one_of_one_le (le_of_lt ht)).symm
          simpa using hev.fderiv_eq.symm
      have hzero_grad : gradSq (χ n) x = 0 := by
        unfold gradSq
        apply Finset.sum_eq_zero
        intro a _
        have hp0 : pderiv (χ n) x a = 0 := by
          rw [hpderiv a]
          simp [houter0]
        rw [hp0]
        ring
      rw [hzero_grad]
      exact div_nonneg (by dsimp [C]; positivity) (le_of_lt hR2pos)
  /- @proof-region region.target-node.session.853eb489c7065df5 end -/

end Statlib.Imported

