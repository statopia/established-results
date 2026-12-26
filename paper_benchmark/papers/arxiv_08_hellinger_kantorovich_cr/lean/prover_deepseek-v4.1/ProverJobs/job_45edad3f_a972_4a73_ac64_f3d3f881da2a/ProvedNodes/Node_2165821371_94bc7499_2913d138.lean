import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_138199086_37edae20_cfdcca5b

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported
open scoped BigOperators

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem smooth_compact_support_finite_tensor_c1_approx_94bc7499 : ∀ (d n : ℕ) (hn : 0 < n)
    (G : (Fin n → DataSpace d) → ℝ)
    (hG_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hG_compact : HasCompactSupport G)
    (ε : ℝ) (hε : 0 < ε),
    ∃ (m : ℕ) (c : Fin m → ℝ) (f : Fin m → Fin n → DataSpace d → ℝ),
      (∀ (k : Fin m) (i : Fin n), SmoothCompactSupport (f k i)) ∧
      (∀ z : Fin n → DataSpace d,
        |G z - (∑ k : Fin m, c k * (∏ i : Fin n, f k i (z i)))| ≤ ε) ∧
      (∀ (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d),
        |pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a -
          pderiv (fun y : DataSpace d =>
            (∑ k : Fin m, c k * (∏ j : Fin n, f k j ((Function.update z i y) j))))
            (z i) a| ≤ ε) := by
  /- @proof-region region.target-node.session.b4d32a5880aa27d5 begin -/
  classical
  intro d n hn G hG_smooth hG_compact ε hε
  by_cases hd : d = 0
  · subst d
    let z0 : Fin n → DataSpace 0 := fun _ => 0
    refine ⟨1, fun _ => G z0, fun _ _ _ => (1 : ℝ), ?_, ?_, ?_⟩
    · intro k i
      exact ⟨contDiff_const, Set.Subsingleton.isCompact (by
        intro x _ y _
        exact Subsingleton.elim x y)⟩
    · intro z
      have hz : z = z0 := by
        funext i a
        exact Fin.elim0 a
      simp [hz, hε.le]
    · intro z i a
      exact Fin.elim0 a
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    obtain ⟨R0, hR0pos, hR0⟩ := hG_compact.exists_pos_le_norm
    let blockProj : Fin n → ((Fin n → DataSpace d) →L[ℝ] DataSpace d) :=
      fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => DataSpace d) i
    let coordProj : Fin d → (DataSpace d →L[ℝ] ℝ) :=
      fun a => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a
    let Kn : ℝ := ∑ i : Fin n, ‖blockProj i‖
    let Kd : ℝ := ∑ a : Fin d, ‖coordProj a‖
    have hKn_nonneg : 0 ≤ Kn := by
      exact Finset.sum_nonneg (fun i _ => norm_nonneg (blockProj i))
    have hKd_nonneg : 0 ≤ Kd := by
      exact Finset.sum_nonneg (fun a _ => norm_nonneg (coordProj a))
    let blockBound : ℝ := Kn + 1
    let coordBound : ℝ := Kd + 1
    have hblockBound_pos : 0 < blockBound := by linarith
    have hcoordBound_pos : 0 < coordBound := by linarith
    let r1 : ℝ := blockBound * R0 + 1
    let r2 : ℝ := r1 + 1
    let Rcube : ℝ := coordBound * r2
    have hr12 : r1 < r2 := by linarith
    have hr1_pos : 0 < r1 := by
      have hmulpos : 0 < blockBound * R0 := mul_pos hblockBound_pos hR0pos
      linarith
    have hr2_pos : 0 < r2 := by linarith
    have hRcube_nonneg : 0 ≤ Rcube :=
      le_of_lt (mul_pos hcoordBound_pos hr2_pos)
    choose ψ hψ_contMD hψ_range hψ_supp hψ_one using fun _i : Fin n =>
      exists_contMDiff_support_eq_eq_one_iff
        (I := modelWithCornersSelf ℝ (DataSpace d))
        (n := (⊤ : ℕ∞))
        (s := Metric.ball (0 : DataSpace d) r2)
        (t := Metric.closedBall (0 : DataSpace d) r1)
        Metric.isOpen_ball Metric.isClosed_closedBall (Metric.closedBall_subset_ball hr12)
    let χ : (Fin n → DataSpace d) → ℝ := fun z => ∏ i : Fin n, ψ i (z i)
    have hψ_smooth : ∀ i : Fin n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ i) := by
      intro i
      exact contMDiff_iff_contDiff.mp (hψ_contMD i)
    have hψ_compact : ∀ i : Fin n, HasCompactSupport (ψ i) := by
      intro i
      simpa [HasCompactSupport, tsupport, hψ_supp i] using
        (ProperSpace.isCompact_closedBall (0 : DataSpace d) r2).of_isClosed_subset
          isClosed_closure
          (closure_minimal
            (fun x hx => Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hx)))
            Metric.isClosed_closedBall)
    have hχ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := by
      exact contDiff_prod (fun i _ =>
        (hψ_smooth i).comp
          (contDiff_apply ℝ (DataSpace d) (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) i))
    have hχ_support_subset :
        Function.support χ ⊆
          {z : Fin n → DataSpace d | ∀ i : Fin n,
            z i ∈ Metric.closedBall (0 : DataSpace d) r2} := by
      intro z hz i
      have hzi : ψ i (z i) ≠ 0 := by
        simpa [χ] using (Finset.prod_ne_zero_iff.mp hz i (Finset.mem_univ i))
      have hmem : z i ∈ Metric.ball (0 : DataSpace d) r2 := by
        rw [← hψ_supp i]
        exact hzi
      exact Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hmem))
    have hQcompact : IsCompact
        {z : Fin n → DataSpace d | ∀ i : Fin n,
          z i ∈ Metric.closedBall (0 : DataSpace d) r2} := by
      convert (isCompact_univ_pi (fun _ : Fin n =>
        ProperSpace.isCompact_closedBall (0 : DataSpace d) r2)) using 1
      ext z
      simp
    have hQclosed : IsClosed
        {z : Fin n → DataSpace d | ∀ i : Fin n,
          z i ∈ Metric.closedBall (0 : DataSpace d) r2} :=
      hQcompact.isClosed
    have hχ_compact : HasCompactSupport χ := by
      simpa [HasCompactSupport, tsupport] using
        hQcompact.of_isClosed_subset isClosed_closure
          (closure_minimal hχ_support_subset hQclosed)
    have hblock_le : ∀ (z : Fin n → DataSpace d) (i : Fin n),
        ‖z i‖ ≤ Kn * ‖z‖ := by
      intro z i
      calc
        ‖z i‖ = ‖blockProj i z‖ := by simp [blockProj]
        _ ≤ ‖blockProj i‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Kn * ‖z‖ := by
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ => norm_nonneg (blockProj j))
              (Finset.mem_univ i)) (norm_nonneg z)
    have hcoord_le : ∀ (x : DataSpace d) (a : Fin d),
        |x a| ≤ Kd * ‖x‖ := by
      intro x a
      calc
        |x a| = ‖coordProj a x‖ := by simp [coordProj]
        _ ≤ ‖coordProj a‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Kd * ‖x‖ := by
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun b _ => norm_nonneg (coordProj b))
              (Finset.mem_univ a)) (norm_nonneg x)
    have hχ_one_of_G_ne : ∀ z : Fin n → DataSpace d, G z ≠ 0 → χ z = 1 := by
      intro z hGz
      have hzlt : ‖z‖ < R0 := by
        by_contra hznot
        exact hGz (hR0 z (le_of_not_gt hznot))
      have hmem : ∀ i : Fin n, z i ∈ Metric.closedBall (0 : DataSpace d) r1 := by
        intro i
        have h1 : ‖z i‖ ≤ Kn * R0 := by
          calc
            ‖z i‖ ≤ Kn * ‖z‖ := hblock_le z i
            _ ≤ Kn * R0 := mul_le_mul_of_nonneg_left (le_of_lt hzlt) hKn_nonneg
        have h2 : Kn * R0 < blockBound * R0 := by
          have hle : Kn * R0 ≤ blockBound * R0 :=
            mul_le_mul_of_nonneg_right (by linarith [show blockBound = Kn + 1 by rfl])
              (le_of_lt hR0pos)
          linarith
        have h3 : ‖z i‖ < r1 := by
          dsimp [r1]
          linarith
        exact Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using le_of_lt h3)
      apply Finset.prod_eq_one
      intro i _
      exact (hψ_one i (z i)).mp (hmem i)
    have hχG : ∀ z : Fin n → DataSpace d, χ z * G z = G z := by
      intro z
      by_cases hz : G z = 0
      · simp [hz]
      · rw [hχ_one_of_G_ne z hz, one_mul]
    have hχ_cube : ∀ z : Fin n → DataSpace d, χ z ≠ 0 →
        ∀ i : Fin n, ∀ a : Fin d, |z i a| ≤ Rcube := by
      intro z hz i a
      have hmem : z i ∈ Metric.closedBall (0 : DataSpace d) r2 := hχ_support_subset hz i
      have hnorm : ‖z i‖ ≤ r2 := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hmem
      calc
        |z i a| ≤ Kd * ‖z i‖ := hcoord_le (z i) a
        _ ≤ Kd * r2 := mul_le_mul_of_nonneg_left hnorm hKd_nonneg
        _ ≤ coordBound * r2 := by
          have hle : Kd ≤ coordBound := by
            dsimp [coordBound]
            linarith
          exact mul_le_mul_of_nonneg_right hle (le_of_lt hr2_pos)
        _ = Rcube := rfl
    have hpderiv_cont : ∀ (i : Fin n) (a : Fin d),
        Continuous (fun x : DataSpace d => pderiv (ψ i) x a) := by
      intro i a
      have hcont_apply := (hψ_smooth i).continuous_fderiv_apply (by simp)
      have hprodcont : Continuous (fun x : DataSpace d =>
          (x, (Pi.single a (1 : ℝ) : DataSpace d))) :=
        continuous_id.prodMk continuous_const
      simpa [pderiv] using hcont_apply.comp hprodcont
    have hpderiv_compact : ∀ (i : Fin n) (a : Fin d),
        HasCompactSupport (fun x : DataSpace d => pderiv (ψ i) x a) := by
      intro i a
      simpa [pderiv] using
        (HasCompactSupport.fderiv_apply ℝ (hψ_compact i)
          (Pi.single a (1 : ℝ) : DataSpace d))
    have hM_exists : ∀ (i : Fin n) (a : Fin d),
        ∃ M : ℝ, 0 ≤ M ∧
          ∀ x : DataSpace d, ‖pderiv (ψ i) x a‖ ≤ M := by
      intro i a
      have hnorm_compact : HasCompactSupport
          (fun x : DataSpace d => ‖pderiv (ψ i) x a‖) :=
        hasCompactSupport_norm_iff.mpr (hpderiv_compact i a)
      obtain ⟨x0, hx0⟩ :=
        Continuous.exists_forall_ge_of_hasCompactSupport
          (hpderiv_cont i a).norm hnorm_compact
      exact ⟨‖pderiv (ψ i) x0 a‖, norm_nonneg _, hx0⟩
    choose M hM_nonneg hM_le using hM_exists
    let Bχ : ℝ := 1 + ∑ i : Fin n, ∑ a : Fin d, M i a
    have hsumM_nonneg : 0 ≤ ∑ i : Fin n, ∑ a : Fin d, M i a := by
      exact Finset.sum_nonneg (fun i _ =>
        Finset.sum_nonneg (fun a _ => hM_nonneg i a))
    have hBχ_ge_one : 1 ≤ Bχ := by
      dsimp [Bχ]
      linarith
    have hBχ_pos : 0 < Bχ := lt_of_lt_of_le zero_lt_one hBχ_ge_one
    let δ : ℝ := ε / Bχ
    have hδpos : 0 < δ := div_pos hε hBχ_pos
    obtain ⟨m, c, q, hq_smooth, hq_est⟩ :=
      c1_separated_polynomial_approx_cube_37edae20 (d := d) (n := n)
        hdpos hn Rcube hRcube_nonneg G hG_smooth δ hδpos
    let P : (Fin n → DataSpace d) → ℝ :=
      fun z => ∑ k : Fin m, c k * (∏ i : Fin n, q k i (z i))
    have hq_est' : ∀ z : Fin n → DataSpace d,
        (∀ i : Fin n, ∀ a : Fin d, |z i a| ≤ Rcube) →
          |G z - P z| ≤ δ ∧
          ∀ (i : Fin n) (a : Fin d),
            |pderiv (fun y : DataSpace d => G (Function.update z i y)) (z i) a -
              pderiv (fun y : DataSpace d => P (Function.update z i y)) (z i) a| ≤ δ := by
      simpa [P] using hq_est
    have hP_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P := by
      dsimp [P]
      apply ContDiff.sum
      intro k _
      exact contDiff_const.mul
        (contDiff_prod (fun i _ =>
          (hq_smooth k i).comp
            (contDiff_apply ℝ (DataSpace d) (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) i)))
    have hχ_abs_le_one : ∀ z : Fin n → DataSpace d, |χ z| ≤ 1 := by
      intro z
      have hbounds : ∀ i : Fin n, 0 ≤ ψ i (z i) ∧ ψ i (z i) ≤ 1 := by
        intro i
        exact hψ_range i ⟨z i, rfl⟩
      have hnonneg : 0 ≤ χ z := by
        dsimp [χ]
        exact Finset.prod_nonneg (fun i _ => (hbounds i).1)
      have hleone : χ z ≤ 1 := by
        dsimp [χ]
        exact Finset.prod_le_one (fun i _ => (hbounds i).1)
          (fun i _ => (hbounds i).2)
      rw [abs_of_nonneg hnonneg]
      exact hleone
    have hderivψ_zero : ∀ (i : Fin n) (a : Fin d) (x : DataSpace d),
        r2 < ‖x‖ → pderiv (ψ i) x a = 0 := by
      intro i a x hx
      have hrad : 0 < ‖x‖ - r2 := by linarith
      have hball : Metric.ball x (‖x‖ - r2) ∈ nhds x :=
        Metric.ball_mem_nhds x hrad
      have hev : (fun y : DataSpace d => ψ i y) =ᶠ[nhds x] (fun _ => 0) := by
        filter_upwards [hball] with y hy
        have hdist : dist x y < ‖x‖ - r2 := by
          simpa [Metric.mem_ball, dist_comm] using hy
        have htri : dist x 0 ≤ dist x y + dist y 0 := dist_triangle x y 0
        have hnorm : r2 < ‖y‖ := by
          have hx0 : dist x 0 = ‖x‖ := by simp
          have hy0 : dist y 0 = ‖y‖ := by simp
          linarith
        have hynot : y ∉ Metric.ball (0 : DataSpace d) r2 := by
          intro hyball
          rw [Metric.mem_ball, dist_eq_norm] at hyball
          simp at hyball
          linarith
        by_contra hne
        exact hynot (by
          rw [← hψ_supp i]
          exact hne)
      have hfd_eq : fderiv ℝ (ψ i) x = 0 := by
        have hfd := (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hev).eq_of_nhds
        simpa using hfd
      unfold pderiv
      rw [hfd_eq]
      simp
    have hpderiv_mul : ∀ (f g : DataSpace d → ℝ) (x : DataSpace d) (a : Fin d),
        DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
          pderiv (fun y => f y * g y) x a =
            pderiv f x a * g x + f x * pderiv g x a := by
      intro f g x a hf hg
      change fderiv ℝ (f * g) x (Pi.single a (1 : ℝ)) =
        fderiv ℝ f x (Pi.single a (1 : ℝ)) * g x +
          f x * fderiv ℝ g x (Pi.single a (1 : ℝ))
      rw [fderiv_mul hf hg]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul]
      ring
    have hδle : δ ≤ ε := by
      dsimp [δ]
      have hinv : Bχ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hBχ_ge_one
      calc
        ε / Bχ = ε * Bχ⁻¹ := div_eq_mul_inv _ _
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hinv hε.le
        _ = ε := mul_one ε
    refine ⟨m, c, fun k i x => ψ i x * q k i x, ?_, ?_, ?_⟩
    · intro k i
      refine ⟨(hψ_smooth i).mul (hq_smooth k i), ?_⟩
      have hsupp : Function.support (fun x : DataSpace d => ψ i x * q k i x) ⊆
          Function.support (ψ i) := by
        intro x hx hzero
        exact hx (by simp [hzero])
      have hψcomp : IsCompact (closure (Function.support (ψ i))) := by
        simpa [HasCompactSupport, tsupport] using hψ_compact i
      simpa [HasCompactSupport, tsupport] using
        hψcomp.of_isClosed_subset isClosed_closure (closure_mono hsupp)
    · intro z
      have hHval :
          (∑ k : Fin m, c k *
            (∏ i : Fin n, (ψ i (z i) * q k i (z i)))) = χ z * P z := by
        simp only [χ, P, Finset.prod_mul_distrib]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hHval]
      by_cases hzχ : χ z = 0
      · have hG0 : G z = 0 := by
          rw [← hχG z, hzχ, zero_mul]
        rw [hzχ, hG0]
        simp only [zero_mul, sub_zero, abs_zero]
        exact hε.le
      · have hcube := hχ_cube z hzχ
        have hval := (hq_est' z hcube).1
        have hψ_bound : ∀ i : Fin n, 0 ≤ ψ i (z i) ∧ ψ i (z i) ≤ 1 := by
          intro i
          exact hψ_range i ⟨z i, rfl⟩
        have hχnonneg : 0 ≤ χ z := by
          dsimp [χ]
          exact Finset.prod_nonneg (fun i _ => (hψ_bound i).1)
        have hχleone : χ z ≤ 1 := by
          dsimp [χ]
          exact Finset.prod_le_one (fun i _ => (hψ_bound i).1)
            (fun i _ => (hψ_bound i).2)
        have hχabs : |χ z| ≤ 1 := by
          rw [abs_of_nonneg hχnonneg]
          exact hχleone
        calc
          |G z - χ z * P z| = |χ z * (G z - P z)| := by
            have heq : G z - χ z * P z = χ z * (G z - P z) := by
              calc
                G z - χ z * P z = χ z * G z - χ z * P z :=
                  congrArg (fun t => t - χ z * P z) (hχG z).symm
                _ = χ z * (G z - P z) := by ring
            rw [heq]
          _ = |χ z| * |G z - P z| := abs_mul _ _
          _ ≤ 1 * δ := mul_le_mul hχabs hval (abs_nonneg _) zero_le_one
          _ = δ := one_mul δ
          _ ≤ ε := hδle
    · intro z i a
      let up : DataSpace d → (Fin n → DataSpace d) := fun y => Function.update z i y
      have hup_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) up := by
        dsimp [up]
        rw [contDiff_pi]
        intro k
        by_cases hki : k = i
        · subst k
          have hid : (fun y : DataSpace d => Function.update z i y i) = id := by
            funext y
            simp
          rw [hid]
          exact (ContinuousLinearMap.id ℝ (DataSpace d)).contDiff
        · have hconst : (fun y : DataSpace d => Function.update z i y k) =
              fun _ => z k := by
            funext y
            simp [Function.update, hki]
          rw [hconst]
          exact contDiff_const
      let Gsec : DataSpace d → ℝ := fun y => G (up y)
      let χsec : DataSpace d → ℝ := fun y => χ (up y)
      let Psec : DataSpace d → ℝ := fun y => P (up y)
      have hGsec_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Gsec :=
        hG_smooth.comp hup_smooth
      have hχsec_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χsec :=
        hχ_smooth.comp hup_smooth
      have hPsec_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Psec :=
        hP_smooth.comp hup_smooth
      have hGsec_d : DifferentiableAt ℝ Gsec (z i) :=
        (hGsec_smooth.differentiable (by simp)) (z i)
      have hχsec_d : DifferentiableAt ℝ χsec (z i) :=
        (hχsec_smooth.differentiable (by simp)) (z i)
      have hPsec_d : DifferentiableAt ℝ Psec (z i) :=
        (hPsec_smooth.differentiable (by simp)) (z i)
      have hGsec_eq : Gsec = fun y => χsec y * Gsec y := by
        funext y
        exact (hχG (up y)).symm
      have hchain :
          pderiv Gsec (z i) a =
            pderiv χsec (z i) a * G z + χ z * pderiv Gsec (z i) a := by
        calc
          pderiv Gsec (z i) a =
              pderiv (fun y => χsec y * Gsec y) (z i) a :=
            congrArg (fun f : DataSpace d → ℝ => pderiv f (z i) a) hGsec_eq
          _ = pderiv χsec (z i) a * Gsec (z i) +
                χsec (z i) * pderiv Gsec (z i) a :=
              hpderiv_mul χsec Gsec (z i) a hχsec_d hGsec_d
          _ = pderiv χsec (z i) a * G z +
                χ z * pderiv Gsec (z i) a := by
              simp [Gsec, χsec, up]
      have hprodP :
          pderiv (fun y => χsec y * Psec y) (z i) a =
            pderiv χsec (z i) a * P z + χ z * pderiv Psec (z i) a := by
        calc
          pderiv (fun y => χsec y * Psec y) (z i) a =
              pderiv χsec (z i) a * Psec (z i) +
                χsec (z i) * pderiv Psec (z i) a :=
              hpderiv_mul χsec Psec (z i) a hχsec_d hPsec_d
          _ = pderiv χsec (z i) a * P z +
                χ z * pderiv Psec (z i) a := by
              simp [Psec, χsec, up]
      have hdiff_eq :
          pderiv Gsec (z i) a - pderiv (fun y => χsec y * Psec y) (z i) a =
            pderiv χsec (z i) a * (G z - P z) +
              χ z * (pderiv Gsec (z i) a - pderiv Psec (z i) a) := by
        calc
          pderiv Gsec (z i) a - pderiv (fun y => χsec y * Psec y) (z i) a =
              (pderiv χsec (z i) a * G z + χ z * pderiv Gsec (z i) a) -
                pderiv (fun y => χsec y * Psec y) (z i) a :=
            congrArg (fun t => t - pderiv (fun y => χsec y * Psec y) (z i) a) hchain
          _ = (pderiv χsec (z i) a * G z + χ z * pderiv Gsec (z i) a) -
                (pderiv χsec (z i) a * P z + χ z * pderiv Psec (z i) a) :=
            congrArg
              (fun t => (pderiv χsec (z i) a * G z + χ z * pderiv Gsec (z i) a) - t)
              hprodP
          _ = pderiv χsec (z i) a * (G z - P z) +
                χ z * (pderiv Gsec (z i) a - pderiv Psec (z i) a) := by ring
      have hsum_fun :
          (fun y : DataSpace d =>
            (∑ k : Fin m, c k *
              (∏ j : Fin n,
                (ψ j ((Function.update z i y) j) * q k j ((Function.update z i y) j)))))
            = fun y => χsec y * Psec y := by
        funext y
        dsimp [χsec, Psec, χ, P, up]
        simp only [Finset.prod_mul_distrib]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      change |pderiv Gsec (z i) a -
          pderiv (fun y : DataSpace d =>
            (∑ k : Fin m, c k *
              (∏ j : Fin n,
                (ψ j ((Function.update z i y) j) * q k j ((Function.update z i y) j)))))
            (z i) a| ≤ ε
      rw [hsum_fun]
      change |pderiv Gsec (z i) a -
          pderiv (fun y => χsec y * Psec y) (z i) a| ≤ ε
      rw [hdiff_eq]
      let cother : ℝ := ∏ j ∈ Finset.univ.erase i, ψ j (z j)
      have hχsec_factor : χsec = fun y : DataSpace d => ψ i y * cother := by
        funext y
        dsimp [χsec, χ, cother, up]
        rw [← Finset.mul_prod_erase Finset.univ
          (fun j => ψ j (Function.update z i y j)) (Finset.mem_univ i)]
        rw [Function.update_self]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [Function.update_of_ne hji]
      have hpχ_factor :
          pderiv χsec (z i) a = pderiv (ψ i) (z i) a * cother := by
        have hψd : DifferentiableAt ℝ (ψ i) (z i) :=
          (hψ_smooth i).differentiable (by simp) (z i)
        have hconst_d : DifferentiableAt ℝ
            (fun _ : DataSpace d => cother) (z i) := differentiableAt_const cother
        have hmul := hpderiv_mul (ψ i) (fun _ : DataSpace d => cother)
          (z i) a hψd hconst_d
        have hpconst : pderiv (fun _ : DataSpace d => cother) (z i) a = 0 := by
          simp [pderiv]
        calc
          pderiv χsec (z i) a =
              pderiv (fun y : DataSpace d => ψ i y * (fun _ => cother) y)
                (z i) a :=
            congrArg (fun f : DataSpace d → ℝ => pderiv f (z i) a) hχsec_factor
          _ = pderiv (ψ i) (z i) a * cother +
                ψ i (z i) * pderiv (fun _ : DataSpace d => cother) (z i) a := hmul
          _ = pderiv (ψ i) (z i) a * cother := by
            rw [hpconst]
            ring
      by_cases hcube : ∀ (j : Fin n) (b : Fin d), |z j b| ≤ Rcube
      · have hcother_abs : |cother| ≤ 1 := by
          dsimp [cother]
          rw [Finset.abs_prod]
          apply Finset.prod_le_one
          · intro j _
            exact abs_nonneg _
          · intro j _
            have hb := hψ_range j ⟨z j, rfl⟩
            rw [abs_of_nonneg hb.1]
            exact hb.2
        have hA_bound :
            |pderiv χsec (z i) a| ≤ ∑ j : Fin n, ∑ b : Fin d, M j b := by
          have hsumM_nonneg' : 0 ≤ ∑ j : Fin n, ∑ b : Fin d, M j b := hsumM_nonneg
          have hM_ia_le :
              M i a ≤ ∑ j : Fin n, ∑ b : Fin d, M j b := by
            have hinner : M i a ≤ ∑ b : Fin d, M i b :=
              Finset.single_le_sum (fun b _ => hM_nonneg i b) (Finset.mem_univ a)
            have houter : ∑ b : Fin d, M i b ≤ ∑ j : Fin n, ∑ b : Fin d, M j b :=
              Finset.single_le_sum
                (fun j _ => Finset.sum_nonneg (fun b _ => hM_nonneg j b))
                (Finset.mem_univ i)
            exact le_trans hinner houter
          calc
            |pderiv χsec (z i) a| =
                |pderiv (ψ i) (z i) a| * |cother| := by
              rw [hpχ_factor, abs_mul]
            _ ≤ M i a * 1 := by
              exact mul_le_mul (by simpa using hM_le i a (z i)) hcother_abs
                (abs_nonneg _) (hM_nonneg i a)
            _ = M i a := mul_one _
            _ ≤ ∑ j : Fin n, ∑ b : Fin d, M j b := hM_ia_le
        have hval := (hq_est' z hcube).1
        have hderiv_est :
            |pderiv Gsec (z i) a - pderiv Psec (z i) a| ≤ δ := by
          simpa [Gsec, Psec, up] using (hq_est' z hcube).2 i a
        have hterm1 :
            |pderiv χsec (z i) a| * |G z - P z| ≤
              (∑ j : Fin n, ∑ b : Fin d, M j b) * δ :=
          mul_le_mul hA_bound hval (abs_nonneg _) hsumM_nonneg
        have hterm2 :
            |χ z| * |pderiv Gsec (z i) a - pderiv Psec (z i) a| ≤ 1 * δ :=
          mul_le_mul (hχ_abs_le_one z) hderiv_est (abs_nonneg _) zero_le_one
        have hBδ : Bχ * δ = ε := by
          dsimp [δ]
          rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hBχ_pos)]
        calc
          |pderiv χsec (z i) a * (G z - P z) +
              χ z * (pderiv Gsec (z i) a - pderiv Psec (z i) a)| ≤
              |pderiv χsec (z i) a * (G z - P z)| +
                |χ z * (pderiv Gsec (z i) a - pderiv Psec (z i) a)| :=
            abs_add_le _ _
          _ = |pderiv χsec (z i) a| * |G z - P z| +
                |χ z| * |pderiv Gsec (z i) a - pderiv Psec (z i) a| := by
            rw [abs_mul, abs_mul]
          _ ≤ (∑ j : Fin n, ∑ b : Fin d, M j b) * δ + 1 * δ :=
            add_le_add hterm1 hterm2
          _ = (1 + ∑ j : Fin n, ∑ b : Fin d, M j b) * δ := by ring
          _ = Bχ * δ := rfl
          _ = ε := hBδ
      · push_neg at hcube
        obtain ⟨j, b, hjb⟩ := hcube
        have hcoord_j : |z j b| ≤ coordBound * ‖z j‖ := by
          have h1 := hcoord_le (z j) b
          have h2 : Kd * ‖z j‖ ≤ coordBound * ‖z j‖ :=
            mul_le_mul_of_nonneg_right (by dsimp [coordBound]; linarith)
              (norm_nonneg (z j))
          exact le_trans h1 h2
        have hr2j : r2 < ‖z j‖ := by
          have hlt : coordBound * r2 < coordBound * ‖z j‖ := by
            dsimp [Rcube] at hjb
            linarith
          nlinarith [hlt, hcoordBound_pos]
        have hψjzero : ψ j (z j) = 0 := by
          by_contra hne
          have hmem : z j ∈ Metric.ball (0 : DataSpace d) r2 := by
            rw [← hψ_supp j]
            exact hne
          have hlt : ‖z j‖ < r2 := by
            simpa [Metric.mem_ball, dist_eq_norm] using hmem
          linarith
        have hχzero : χ z = 0 := by
          dsimp [χ]
          exact Finset.prod_eq_zero (Finset.mem_univ j) hψjzero
        have hpχzero : pderiv χsec (z i) a = 0 := by
          rw [hpχ_factor]
          by_cases hji : j = i
          · subst j
            rw [hderivψ_zero i a (z i) hr2j, zero_mul]
          · have hj_mem : j ∈ Finset.univ.erase i :=
              Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
            have hcother_zero : cother = 0 := by
              dsimp [cother]
              exact Finset.prod_eq_zero hj_mem hψjzero
            rw [hcother_zero, mul_zero]
        have hzero :
            pderiv χsec (z i) a * (G z - P z) +
              χ z * (pderiv Gsec (z i) a - pderiv Psec (z i) a) = 0 := by
          rw [hpχzero, hχzero]
          ring
        rw [hzero, abs_zero]
        exact hε.le
  /- @proof-region region.target-node.session.b4d32a5880aa27d5 end -/

end Statlib.Imported

