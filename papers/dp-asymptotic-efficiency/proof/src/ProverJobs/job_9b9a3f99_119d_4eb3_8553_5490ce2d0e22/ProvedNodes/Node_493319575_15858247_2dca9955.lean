import Lean
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Vocabulary
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Base

namespace PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41
open Efficiency41

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41

set_option autoImplicit false in
theorem quadratic_kernel_barycenter_15858247 : ∀ {S : Type*} [MeasurableSpace S] {m : ℕ}
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (K : Kernel S (Vec m)) (hK : IsMarkovKernel K),
    ∃ T : S → Vec m, Measurable T ∧
      ∀ (x : S) (y : Vec m),
        Efficiency41.loss W (T x) y ≤ ∫⁻ z, Efficiency41.loss W z y ∂(K x) := by
  /- @proof-region region.target-node.session.bb9efa777b2f4643 begin -/
  intro S _ m W hW K hK
  classical
  let T : S → Vec m := fun x => ∫ z, z ∂(K x)
  refine ⟨T, ?_, ?_⟩
  · exact (stronglyMeasurable_id.integral_kernel (κ := K)).measurable
  intro x y
  by_cases hfin : (∫⁻ z, Efficiency41.loss W z y ∂(K x)) = ⊤
  · rw [hfin]
    exact le_top
  let Q : Vec m → ℝ := fun v => ∑ i : Fin m, v i * ∑ j : Fin m, W i j * v j
  have hQpos (v : Vec m) (hv : v ≠ 0) : 0 < Q v := by
    have hv' : (fun i : Fin m => v i) ≠ 0 := by
      intro he
      apply hv
      ext i
      exact congrFun he i
    simpa [Q, dotProduct, Matrix.mulVec] using hW.dotProduct_mulVec_pos hv'
  have hQzero : Q 0 = 0 := by simp [Q]
  have hQnn (v : Vec m) : 0 ≤ Q v := by
    by_cases hv : v = 0
    · simp [hv, hQzero]
    · exact (hQpos v hv).le
  have hcoord (i : Fin m) : Continuous (fun v : Vec m => v i) :=
    (EuclideanSpace.proj i).continuous
  have hQc : Continuous Q := by
    dsimp [Q]
    fun_prop
  have hQs (a : ℝ) (v : Vec m) : Q (a • v) = a ^ 2 * Q v := by
    simp only [Q, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hNormalize (v : Vec m) (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Vec m) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg v), inv_mul_cancel₀ (by simpa using hv)]
  have hcoercive : ∃ c : ℝ, 0 < c ∧ ∀ v : Vec m, c * ‖v‖ ^ 2 ≤ Q v := by
    by_cases hs : (Metric.sphere (0 : Vec m) 1).Nonempty
    · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Vec m) 1).exists_isMinOn hs hQc.continuousOn
      have hu0 : u ≠ 0 := by
        intro he
        simpa [he] using hu
      refine ⟨Q u, hQpos u hu0, fun v => ?_⟩
      by_cases hv : v = 0
      · simp [hv, hQzero]
      have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hb : Q u ≤ Q (‖v‖⁻¹ • v) := hmin (hNormalize v hv)
      rw [hQs] at hb
      have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖v‖)
      calc
        Q u * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ ^ 2 * Q v) * ‖v‖ ^ 2 := hh
        _ = Q v := by field_simp [hn.ne']
    · refine ⟨1, by norm_num, fun v => ?_⟩
      have hv : v = 0 := by
        by_contra hv
        exact hs ⟨_, hNormalize v hv⟩
      simp [hv, hQzero]
  obtain ⟨c, hc, hcQ⟩ := hcoercive
  letI : IsProbabilityMeasure (K x) := hK.isProbabilityMeasure x
  have hQc' : Continuous (fun z : Vec m => Q (z - y)) := hQc.comp (continuous_id.sub continuous_const)
  have hQint : Integrable (fun z : Vec m => Q (z - y)) (K x) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hQc'.aestronglyMeasurable
      (Eventually.of_forall fun z => hQnn (z - y))).mp
    exact hfin
  have hshift : Integrable (fun z : Vec m => z - y) (K x) := by
    have hb : Integrable (fun z : Vec m => 1 + c⁻¹ * Q (z - y)) (K x) :=
      (integrable_const (1 : ℝ)).add (hQint.const_mul c⁻¹)
    apply hb.mono' (continuous_id.sub continuous_const).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    change ‖z - y‖ ≤ 1 + c⁻¹ * Q (z - y)
    have h1 := mul_le_mul_of_nonneg_left (hcQ (z - y)) (inv_nonneg.mpr hc.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h1
    nlinarith [sq_nonneg (‖z - y‖ - 1)]
  have hid : Integrable (fun z : Vec m => z) (K x) := by
    have hh : Integrable (fun z : Vec m => (z - y) + y) (K x) :=
      hshift.add (integrable_const y)
    simpa only [sub_add_cancel] using hh
  have hshiftmean : (∫ z : Vec m, (z - y) ∂(K x)) = T x - y := by
    rw [integral_sub hid (integrable_const y)]
    simp [T, integral_const]
  have hQconv : ConvexOn ℝ Set.univ Q := by
    refine ⟨convex_univ, ?_⟩
    intro u _ v _ a b ha hb hab
    change Q (a • u + b • v) ≤ a * Q u + b * Q v
    have hidQ : (a + b) * (a * Q u + b * Q v) - Q (a • u + b • v) =
        a * b * Q (u - v) := by
      simp only [Q, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hab, one_mul] at hidQ
    linarith [mul_nonneg (mul_nonneg ha hb) (hQnn (u - v))]
  have hJ : Q (∫ z : Vec m, (z - y) ∂(K x)) ≤ ∫ z : Vec m, Q (z - y) ∂(K x) :=
    hQconv.map_integral_le hQc.continuousOn isClosed_univ
      (Eventually.of_forall fun _ => Set.mem_univ _) hshift hQint
  rw [hshiftmean] at hJ
  change ENNReal.ofReal (Q (T x - y)) ≤ ∫⁻ z, ENNReal.ofReal (Q (z - y)) ∂(K x)
  rw [← ofReal_integral_eq_lintegral_ofReal hQint (Eventually.of_forall fun z => hQnn (z - y))]
  exact ENNReal.ofReal_le_ofReal hJ
  /- @proof-region region.target-node.session.bb9efa777b2f4643 end -/

end Statlib.Imported

