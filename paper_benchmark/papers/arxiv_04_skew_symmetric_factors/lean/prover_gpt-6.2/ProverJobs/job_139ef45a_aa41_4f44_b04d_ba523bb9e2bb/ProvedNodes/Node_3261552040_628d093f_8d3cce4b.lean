import Lean
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Vocabulary
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Base
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ExternalNodes.Node_d7613c4983579c33b2c2

namespace PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb

open Filter MeasureTheory ProbabilityTheory Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem uniform_analytic_disk_zero_count_628d093f : ∀ (c : ℂ) (R : ℝ) (hR : 0 < R)
    (D : Set ℂ) (hD : IsOpen D) (hDisk : Metric.closedBall c R ⊆ D)
    (f : ℂ → ℂ) (g : ℕ → ℂ → ℂ)
    (hf : DifferentiableOn ℂ f D)
    (hg : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (g n) D)
    (hUniform : TendstoUniformlyOn g f atTop (Metric.sphere c R))
    (hNonzero : ∀ z : ℂ, z ∈ Metric.sphere c R → f z ≠ 0),
    let N (h : ℂ → ℂ) : ℕ∞ :=
      Set.encard {p : ℂ × ℕ | p.1 ∈ Metric.ball c R ∧ (p.2 : ℕ∞) < analyticOrderAt h p.1}
    ∀ᶠ n : ℕ in atTop, N (g n) = N f := by
  /- @proof-region region.target-node.session.0d66114acf49612e begin -/
  classical
  intro c R hR D hD hDisk f g hf hg hUniform hNonzero
  dsimp only
  have hsD : Metric.sphere c R ⊆ D := Metric.sphere_subset_closedBall.trans hDisk
  have hbD : Metric.ball c R ⊆ D := Metric.ball_subset_closedBall.trans hDisk
  obtain ⟨x, hx, hmin⟩ := (isCompact_sphere c R).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hR.le)
    (hf.continuousOn.norm.mono hsD)
  have hpos : 0 < ‖f x‖ := norm_pos_iff.mpr (hNonzero x hx)
  have hclose := (Metric.tendstoUniformlyOn_iff.mp hUniform) ‖f x‖ hpos
  let gamma : Fin 1 → ℝ → ℂ := fun _ t => circleMap c R ((2 * Real.pi) * t)
  let coeff : Fin 1 → ℤ := fun _ => 1
  let pieces : Fin 1 → ℕ := fun _ => 0
  let cut (i : Fin 1) (j : Fin (pieces i + 2)) : ℝ := (j.val : ℝ)
  let wind (z : ℂ) : ℂ := if z ∈ Metric.ball c R then 1 else 0
  have hCut : ∀ i : Fin 1, StrictMono (cut i) ∧
      cut i 0 = 0 ∧ cut i (Fin.last (pieces i + 1)) = 1 := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      change (a.val : ℝ) < (b.val : ℝ)
      exact_mod_cast (show a.val < b.val from hab)
    · simp [cut]
    · simp [cut, pieces]
  have hClosed : ∀ i : Fin 1, gamma i 0 = gamma i 1 := by
    intro i
    simp [gamma, circleMap, Complex.exp_two_pi_mul_I]
  have hSmooth : ∀ (i : Fin 1) (j : Fin (pieces i + 1)),
      ContDiffOn ℝ 1 (gamma i) (Set.Icc (cut i j.castSucc) (cut i j.succ)) := by
    intro i j
    have hlin : ContDiff ℝ 1 (fun t : ℝ => (2 * Real.pi) * t) :=
      contDiff_const.mul contDiff_id
    exact ((contDiff_circleMap c R).comp hlin).contDiffOn
  have hTrace : Metric.sphere c R = ⋃ i : Fin 1, if coeff i = 0 then ∅ else
      gamma i '' Set.Icc (0 : ℝ) 1 := by
    have hL : 0 < 2 * Real.pi := by positivity
    ext z
    rw [Set.mem_iUnion]
    simp only [coeff, one_ne_zero, if_false]
    constructor
    · intro hz
      have hz' : z ∈ circleMap c R '' Set.Ioc 0 (2 * Real.pi) := by
        rwa [image_circleMap_Ioc, abs_of_pos hR]
      obtain ⟨θ, hθ, rfl⟩ := hz'
      refine ⟨0, θ / (2 * Real.pi), ⟨(div_nonneg hθ.1.le hL.le), ?_⟩, ?_⟩
      · exact (div_le_iff₀ hL).2 (by simpa using hθ.2)
      · change circleMap c R ((2 * Real.pi) * (θ / (2 * Real.pi))) = circleMap c R θ
        congr 1
        field_simp
    · rintro ⟨i, t, _, rfl⟩
      exact circleMap_mem_sphere c hR.le _
  have hWind : ∀ z : ℂ, z ∉ Metric.sphere c R → wind z =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∑ i : Fin 1, (coeff i : ℂ) *
          ∑ j : Fin (pieces i + 1),
            ∫ t in cut i j.castSucc..cut i j.succ, deriv (gamma i) t / (gamma i t - z) := by
    intro z hz
    change wind z = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∑ i : Fin 1, (coeff i : ℂ) *
        ∑ j : Fin 1, ∫ t in cut i j.castSucc..cut i j.succ,
          deriv (gamma i) t / (gamma i t - z)
    simp only [Fin.sum_univ_one, coeff, Int.cast_one, one_mul]
    have ha : cut 0 (Fin.castSucc (0 : Fin 1)) = 0 := by
      change ((Fin.castSucc (0 : Fin 1)).val : ℝ) = 0
      simp [Fin.castSucc_zero]
    have hb' : cut 0 (Fin.succ (0 : Fin 1)) = 1 := by
      change ((Fin.succ (0 : Fin 1)).val : ℝ) = 1
      norm_num [Fin.succ_zero_eq_one]
    rw [ha, hb']
    let L : ℝ := 2 * Real.pi
    have hL : L ≠ 0 := by dsimp [L]; positivity
    let F (s : ℝ) : ℂ := deriv (circleMap c R) s / (circleMap c R s - z)
    have hderiv (t : ℝ) : deriv (gamma 0) t = L • deriv (circleMap c R) (L * t) := by
      have ht : HasDerivAt (fun u : ℝ => L * u) L t := by
        simpa using (hasDerivAt_id t).const_mul L
      rw [(hasDerivAt_circleMap c R (L * t)).deriv]
      exact ((hasDerivAt_circleMap c R (L * t)).scomp t ht).deriv
    have hfun : (fun t => deriv (gamma 0) t / (gamma 0 t - z)) =
        fun t => L • F (L * t) := by
      funext t
      rw [hderiv]
      change (L • deriv (circleMap c R) (L * t)) / (circleMap c R (L * t) - z) =
        L • (deriv (circleMap c R) (L * t) / (circleMap c R (L * t) - z))
      simp only [Complex.real_smul, div_eq_mul_inv, mul_assoc]
    have hInt : (∫ t in (0 : ℝ)..1, deriv (gamma 0) t / (gamma 0 t - z)) =
        circleIntegral (fun w => (w - z)⁻¹) c R := by
      rw [hfun, intervalIntegral.integral_smul,
        intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) F hL]
      simp only [mul_zero, mul_one, smul_smul, mul_inv_cancel₀ hL, one_smul]
      simp only [circleIntegral, smul_eq_mul, F, L, div_eq_mul_inv]
    rw [hInt]
    by_cases hb : z ∈ Metric.ball c R
    · have hw : wind z = 1 := if_pos hb
      rw [hw, circleIntegral.integral_sub_inv_of_mem_ball hb]
      symm
      apply inv_mul_cancel₀
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero
    · have hzo : z ∉ Metric.closedBall c R := by
        intro hc
        have hle : dist z c ≤ R := hc
        have hge : R ≤ dist z c := le_of_not_gt (show ¬ dist z c < R from hb)
        exact hz (hle.antisymm hge)
      have hDiff : DifferentiableOn ℂ (fun w : ℂ => (w - z)⁻¹)
          (closure (Metric.ball c R)) := by
        rw [closure_ball c hR.ne']
        intro w hw
        have hne : w - z ≠ 0 := by
          intro he
          exact hzo ((sub_eq_zero.mp he) ▸ hw)
        have hd : DifferentiableAt ℂ (fun w : ℂ => w - z) w :=
          differentiableAt_id.sub (differentiableAt_const z)
        exact (hd.inv hne).differentiableWithinAt
      have hw : wind z = 0 := if_neg hb
      rw [hw, hDiff.diffContOnCl.circleIntegral_eq_zero hR.le, mul_zero]
  have hHomology : ∀ z : ℂ, z ∉ D → wind z = 0 := by
    intro z hz
    exact if_neg (fun hb => hz (hbD hb))
  have hIndex : ∀ z : ℂ, z ∉ Metric.sphere c R → wind z = 0 ∨ wind z = 1 := by
    intro z _
    by_cases hz : z ∈ Metric.ball c R
    · exact Or.inr (if_pos hz)
    · exact Or.inl (if_neg hz)
  have hV : {z : ℂ | z ∈ D ∧ z ∉ Metric.sphere c R ∧ wind z = 1} = Metric.ball c R := by
    ext z
    change (_ ∧ _ ∧ wind z = 1) ↔ z ∈ Metric.ball c R
    by_cases hz : z ∈ Metric.ball c R
    · have hzs : z ∉ Metric.sphere c R := by
        intro hzs
        have hlt : dist z c < R := hz
        have heq : dist z c = R := hzs
        linarith
      exact ⟨fun _ => hz, fun _ => ⟨hbD hz, hzs, if_pos hz⟩⟩
    · have hw : wind z = 0 := if_neg hz
      rw [hw]
      simp only [zero_ne_one, and_false, false_iff]
      exact hz
  filter_upwards [hg, hclose] with n hgn hcn
  have hBoundary : ∀ z : ℂ, z ∈ Metric.sphere c R → ‖f z - g n z‖ < ‖f z‖ := by
    intro z hz
    rw [← dist_eq_norm]
    exact (hcn z hz).trans_le (hmin hz)
  obtain ⟨k, hkf, hkg⟩ := ext_rouche_s_theorem_d7613c49 D hD 1 coeff gamma pieces cut
    hCut hClosed hSmooth (Metric.sphere c R) hTrace hsD wind hWind hHomology hIndex
    f (g n) hf hgn hBoundary
  rw [hV] at hkf hkg
  exact hkg.trans hkf.symm
  /- @proof-region region.target-node.session.0d66114acf49612e end -/

end Statlib.Imported

