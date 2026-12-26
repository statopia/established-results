import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c.Statlib.Imported
open MeasureTheory Filter Topology
open scoped ContDiff

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped ContDiff

set_option autoImplicit false in
theorem smooth_radial_cutoff_family_dataspace_493d0e9a : ∀ (m : ℕ),
    ∃ C : ℝ, 0 ≤ C ∧ ∃ chi : ℝ → DataSpace m → ℝ,
      ∀ R : ℝ, 1 ≤ R →
        SmoothCompactSupport (chi R) ∧
        (∀ x : DataSpace m, 0 ≤ chi R x ∧ chi R x ≤ 1) ∧
        (∀ x : DataSpace m, euclidNormSq x ≤ R ^ 2 → chi R x = 1) ∧
        (Function.support (chi R) ⊆
          {x : DataSpace m | euclidNormSq x ≤ (2 * R) ^ 2}) ∧
        (∀ x : DataSpace m,
          Real.sqrt (euclidNormSq (gradVec (chi R) x)) ≤ C / R) := by
  /- @proof-region region.target-node.session.24f0544f697cd4f3 begin -/
  intro m
  let φ : ContDiffBump (0 : ℝ) :=
    { rIn := 1, rOut := 4, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let χ : ℝ → DataSpace m → ℝ := fun R x => φ (euclidNormSq x / R ^ 2)
  let M : ℝ := sSup ((fun u : ℝ => |deriv φ u|) '' Set.Icc (-4 : ℝ) 4)
  let C : ℝ := 4 * M * (m : ℝ)
  have hnormSq_nonneg : ∀ x : DataSpace m, 0 ≤ euclidNormSq x := by
    intro x
    exact Finset.sum_nonneg fun a _ => sq_nonneg (x a)
  have hnormSq_smooth : ContDiff ℝ ∞ (euclidNormSq : DataSpace m → ℝ) := by
    unfold euclidNormSq
    exact ContDiff.sum fun a _ => (contDiff_apply ℝ ℝ a).pow 2
  have hderiv_cont : Continuous (deriv (φ : ℝ → ℝ)) :=
    (φ.contDiff (n := ⊤)).continuous_deriv (by simp)
  have hM_bdd : BddAbove ((fun u : ℝ => |deriv (φ : ℝ → ℝ) u|) ''
      Set.Icc (-4 : ℝ) 4) :=
    ((CompactIccSpace.isCompact_Icc).image hderiv_cont.abs).bddAbove
  have hM_nonneg : 0 ≤ M := by
    have hmem : |deriv (φ : ℝ → ℝ) 0| ∈
        ((fun u : ℝ => |deriv (φ : ℝ → ℝ) u|) '' Set.Icc (-4 : ℝ) 4) :=
      ⟨0, by norm_num, rfl⟩
    exact le_trans (abs_nonneg _) (le_csSup hM_bdd hmem)
  have hnormSq_fderiv : ∀ (x : DataSpace m) (a : Fin m),
      fderiv ℝ euclidNormSq x (Pi.single a (1 : ℝ)) = 2 * x a := by
    intro x a
    have hterm : ∀ b : Fin m,
        fderiv ℝ (fun y : DataSpace m => (y b) ^ 2) x =
          (2 * x b) • (ContinuousLinearMap.proj b : DataSpace m →L[ℝ] ℝ) := by
      intro b
      have hbase : fderiv ℝ (fun y : DataSpace m => y b) x =
          (ContinuousLinearMap.proj b : DataSpace m →L[ℝ] ℝ) :=
        (hasFDerivAt_apply b x).fderiv
      rw [fderiv_pow 2 (hasFDerivAt_apply b x).differentiableAt, hbase]
      norm_num
    have hsumdiff : ∀ b ∈ (Finset.univ : Finset (Fin m)),
        DifferentiableAt ℝ (fun y : DataSpace m => (y b) ^ 2) x := by
      intro b _
      exact (hasFDerivAt_apply b x).differentiableAt.pow 2
    change fderiv ℝ (fun y : DataSpace m => ∑ b : Fin m, (y b) ^ 2) x
      (Pi.single a (1 : ℝ)) = 2 * x a
    rw [fderiv_fun_sum hsumdiff]
    rw [ContinuousLinearMap.sum_apply]
    rw [Finset.sum_eq_single a]
    · simp [hterm, Pi.single_eq_same]
    · intro b _ hba
      simp [hterm, Pi.single_eq_of_ne hba]
    · intro ha
      simp at ha
  refine ⟨C, ?_, χ, ?_⟩
  · dsimp [C]
    exact mul_nonneg (mul_nonneg (by norm_num) hM_nonneg) (Nat.cast_nonneg m)
  · intro R hR
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hR2pos : 0 < R ^ 2 := sq_pos_of_pos hRpos
    have hpderiv_formula : ∀ (x : DataSpace m) (a : Fin m),
        pderiv (χ R) x a =
          (2 * x a / R ^ 2) * deriv (φ : ℝ → ℝ) (euclidNormSq x / R ^ 2) := by
      intro x a
      let g : DataSpace m → ℝ := fun y => euclidNormSq y / R ^ 2
      let u : ℝ := euclidNormSq x / R ^ 2
      have hndiff : DifferentiableAt ℝ euclidNormSq x :=
        (hnormSq_smooth.differentiable (by simp)) x
      have hgdiff : DifferentiableAt ℝ g x := by
        have hgsmooth : ContDiff ℝ ∞ g := by
          dsimp [g]
          exact hnormSq_smooth.div_const (R ^ 2)
        exact (hgsmooth.differentiable (by simp)) x
      have hφdiff : DifferentiableAt ℝ (φ : ℝ → ℝ) u :=
        (φ.contDiff (n := ⊤)).differentiable (by simp) u
      have hcomp : fderiv ℝ (χ R) x =
          (fderiv ℝ (φ : ℝ → ℝ) u).comp (fderiv ℝ g x) := by
        dsimp [χ, g, u]
        exact fderiv_comp (𝕜 := ℝ) x hφdiff hgdiff
      have hg_fderiv : fderiv ℝ g x =
          (R ^ 2)⁻¹ • fderiv ℝ euclidNormSq x := by
        dsimp [g]
        simpa [div_eq_mul_inv] using
          (fderiv_mul_const (𝕜 := ℝ) (x := x) hndiff ((R ^ 2)⁻¹))
      calc
        pderiv (χ R) x a
            = (fderiv ℝ (χ R) x) (Pi.single a (1 : ℝ)) := rfl
        _ = ((fderiv ℝ (φ : ℝ → ℝ) u).comp (fderiv ℝ g x))
              (Pi.single a (1 : ℝ)) := by rw [hcomp]
        _ = (fderiv ℝ (φ : ℝ → ℝ) u) (fderiv ℝ g x (Pi.single a (1 : ℝ))) := rfl
        _ = (fderiv ℝ (φ : ℝ → ℝ) u)
              ((R ^ 2)⁻¹ * fderiv ℝ euclidNormSq x (Pi.single a (1 : ℝ))) := by
              rw [hg_fderiv]
              simp
        _ = ((R ^ 2)⁻¹ * (2 * x a)) • deriv (φ : ℝ → ℝ) u := by
              rw [hnormSq_fderiv x a]
              exact fderiv_eq_smul_deriv _
        _ = (2 * x a / R ^ 2) * deriv (φ : ℝ → ℝ) (euclidNormSq x / R ^ 2) := by
              dsimp [u]
              rw [div_eq_mul_inv]
              ring
    have hsupport_subset : Function.support (χ R) ⊆
        {x : DataSpace m | euclidNormSq x ≤ (2 * R) ^ 2} := by
      intro x hx
      dsimp [χ] at hx
      have hlt : dist (euclidNormSq x / R ^ 2) 0 < φ.rOut := by
        by_contra hnot
        push_neg at hnot
        exact hx (φ.zero_of_le_dist hnot)
      rw [Real.dist_eq, sub_zero] at hlt
      have hu0 : 0 ≤ euclidNormSq x / R ^ 2 := div_nonneg (hnormSq_nonneg x) (sq_nonneg R)
      rw [abs_of_nonneg hu0] at hlt
      have h4 : euclidNormSq x / R ^ 2 < 4 := by simpa [φ] using hlt
      have hxlt : euclidNormSq x < 4 * R ^ 2 := (div_lt_iff₀ hR2pos).1 h4
      calc
        euclidNormSq x ≤ 4 * R ^ 2 := le_of_lt hxlt
        _ = (2 * R) ^ 2 := by ring
    have hderiv_zero_of_gt_four : ∀ u : ℝ, 4 < u → deriv (φ : ℝ → ℝ) u = 0 := by
      intro u hu
      have hrad : 0 < (u - 4) / 2 := by linarith
      have hev : (φ : ℝ → ℝ) =ᶠ[nhds u] (fun _ : ℝ => 0) := by
        filter_upwards [Metric.ball_mem_nhds u hrad] with y hy
        apply φ.zero_of_le_dist
        have hyu : dist y u < (u - 4) / 2 := Metric.mem_ball.mp hy
        have htri : dist u 0 ≤ dist u y + dist y 0 := dist_triangle u y 0
        have hu0 : dist u 0 = u := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (lt_trans (by norm_num) hu)]
        have huy : dist u y = dist y u := dist_comm u y
        linarith
      simpa using hev.deriv_eq
    have hpderiv_bound : ∀ (x : DataSpace m) (a : Fin m),
        |pderiv (χ R) x a| ≤ 4 * M / R := by
      intro x a
      have hu0 : 0 ≤ euclidNormSq x / R ^ 2 :=
        div_nonneg (hnormSq_nonneg x) (sq_nonneg R)
      by_cases hle : euclidNormSq x / R ^ 2 ≤ 4
      · have hMbound : |deriv (φ : ℝ → ℝ) (euclidNormSq x / R ^ 2)| ≤ M := by
          apply le_csSup hM_bdd
          refine ⟨euclidNormSq x / R ^ 2, ⟨?_, hle⟩, rfl⟩
          linarith
        have hnormSq_le : euclidNormSq x ≤ 4 * R ^ 2 := by
          exact (div_le_iff₀ hR2pos).mp hle
        have hcoord_sq : (x a) ^ 2 ≤ (2 * R) ^ 2 := by
          calc
            (x a) ^ 2 ≤ ∑ b : Fin m, (x b) ^ 2 :=
              Finset.single_le_sum (fun b _ => sq_nonneg (x b)) (Finset.mem_univ a)
            _ = euclidNormSq x := rfl
            _ ≤ 4 * R ^ 2 := hnormSq_le
            _ = (2 * R) ^ 2 := by ring
        have hcoord_abs : |x a| ≤ 2 * R := by
          have h2R : 0 ≤ 2 * R := by positivity
          nlinarith [sq_abs (x a), abs_nonneg (x a)]
        have hfactor : |2 * x a / R ^ 2| ≤ 4 / R := by
          rw [abs_div, abs_mul, abs_of_pos hR2pos]
          norm_num
          rw [div_le_iff₀ hR2pos]
          have hcalc : (4 / R) * R ^ 2 = 4 * R := by
            field_simp [ne_of_gt hRpos]
          rw [hcalc]
          nlinarith
        calc
          |pderiv (χ R) x a|
              = |(2 * x a / R ^ 2) *
                    deriv (φ : ℝ → ℝ) (euclidNormSq x / R ^ 2)| := by
                rw [hpderiv_formula x a]
          _ = |2 * x a / R ^ 2| *
                |deriv (φ : ℝ → ℝ) (euclidNormSq x / R ^ 2)| := abs_mul _ _
          _ ≤ (4 / R) * M :=
                mul_le_mul hfactor hMbound (abs_nonneg _) (by positivity)
          _ = 4 * M / R := by ring
      · have hgt : 4 < euclidNormSq x / R ^ 2 := lt_of_not_ge hle
        have hderiv0 : deriv (φ : ℝ → ℝ) (euclidNormSq x / R ^ 2) = 0 :=
          hderiv_zero_of_gt_four _ hgt
        have hp0 : pderiv (χ R) x a = 0 := by
          rw [hpderiv_formula x a, hderiv0, mul_zero]
        rw [hp0, abs_zero]
        exact div_nonneg (mul_nonneg (by norm_num) hM_nonneg) (le_of_lt hRpos)
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · dsimp [χ]
      exact (φ.contDiff (n := ⊤)).comp
        (hnormSq_smooth.div_const (R ^ 2))
    · change IsCompact (closure (Function.support (χ R)))
      have hSclosed : IsClosed {x : DataSpace m | euclidNormSq x ≤ (2 * R) ^ 2} :=
        isClosed_le hnormSq_smooth.continuous continuous_const
      have hclosureS : closure (Function.support (χ R)) ⊆
          {x : DataSpace m | euclidNormSq x ≤ (2 * R) ^ 2} :=
        hSclosed.closure_subset_iff.mpr hsupport_subset
      have hSball : {x : DataSpace m | euclidNormSq x ≤ (2 * R) ^ 2} ⊆
          Metric.closedBall (0 : DataSpace m) (2 * R) := by
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro a
        rw [Real.norm_eq_abs]
        have hcoord_sq : (x a) ^ 2 ≤ (2 * R) ^ 2 := by
          calc
            (x a) ^ 2 ≤ ∑ b : Fin m, (x b) ^ 2 :=
              Finset.single_le_sum (fun b _ => sq_nonneg (x b)) (Finset.mem_univ a)
            _ = euclidNormSq x := rfl
            _ ≤ (2 * R) ^ 2 := hx
        have h2R : 0 ≤ 2 * R := by positivity
        nlinarith [sq_abs (x a), abs_nonneg (x a)]
      exact (ProperSpace.isCompact_closedBall (0 : DataSpace m) (2 * R)).of_isClosed_subset
        isClosed_closure (hclosureS.trans hSball)
    · intro x
      exact ⟨φ.nonneg, φ.le_one⟩
    · intro x hx
      dsimp [χ]
      apply φ.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      have hu0 : 0 ≤ euclidNormSq x / R ^ 2 := div_nonneg (hnormSq_nonneg x) (sq_nonneg R)
      rw [abs_of_nonneg hu0]
      exact (div_le_one hR2pos).2 hx
    · exact hsupport_subset
    · intro x
      let B : ℝ := 4 * M / R
      have hB_nonneg : 0 ≤ B := by
        dsimp [B]
        exact div_nonneg (mul_nonneg (by norm_num) hM_nonneg) (le_of_lt hRpos)
      have hcoord_sq_bound : ∀ a : Fin m,
          (pderiv (χ R) x a) ^ 2 ≤ B ^ 2 := by
        intro a
        have habs := hpderiv_bound x a
        nlinarith [sq_abs (pderiv (χ R) x a),
          abs_nonneg (pderiv (χ R) x a)]
      have hsum_sq : euclidNormSq (gradVec (χ R) x) ≤ (m : ℝ) * B ^ 2 := by
        dsimp [euclidNormSq, gradVec]
        calc
          (∑ a : Fin m, (pderiv (χ R) x a) ^ 2) ≤ ∑ _a : Fin m, B ^ 2 :=
            Finset.sum_le_sum fun a _ => hcoord_sq_bound a
          _ = (m : ℝ) * B ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      have hsqrt_le_mB :
          Real.sqrt (euclidNormSq (gradVec (χ R) x)) ≤ (m : ℝ) * B := by
        by_cases hm0 : m = 0
        · subst m
          simp [euclidNormSq]
        · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hm0)
          have hm_nonneg : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
          have hle_sq : (m : ℝ) * B ^ 2 ≤ ((m : ℝ) * B) ^ 2 := by
            nlinarith [hB_nonneg, hm1]
          have hsum_le : euclidNormSq (gradVec (χ R) x) ≤ ((m : ℝ) * B) ^ 2 :=
            le_trans hsum_sq hle_sq
          have hmB_nonneg : 0 ≤ (m : ℝ) * B := mul_nonneg hm_nonneg hB_nonneg
          calc
            Real.sqrt (euclidNormSq (gradVec (χ R) x))
                ≤ Real.sqrt (((m : ℝ) * B) ^ 2) := Real.sqrt_le_sqrt hsum_le
            _ = |(m : ℝ) * B| := Real.sqrt_sq_eq_abs _
            _ = (m : ℝ) * B := abs_of_nonneg hmB_nonneg
      calc
        Real.sqrt (euclidNormSq (gradVec (χ R) x)) ≤ (m : ℝ) * B := hsqrt_le_mB
        _ = C / R := by
          dsimp [C, B]
          ring
  /- @proof-region region.target-node.session.24f0544f697cd4f3 end -/

end Statlib.Imported

