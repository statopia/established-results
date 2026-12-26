import Lean
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Vocabulary
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Base

namespace PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold
open GaussianThreshold

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold

set_option autoImplicit false in
theorem pair_projection_abs_inner_bound_60dd0e85 : ∀ (r : ℕ) (x y : Support r) (hx : ‖x‖ = 1)
    (hy : y ∉ Submodule.span ℝ ({x} : Set (Support r))),
    let proj := (Submodule.span ℝ ({x, y} : Set (Support r))).starProjection
    ∃ v : Fin 2 → Support r,
      (∀ i : Fin 2, ‖v i‖ ≤ 1) ∧
      (∀ g : Support r,
        ‖proj g‖ ≤ |Inner.inner ℝ (v 0) g| + |Inner.inner ℝ (v 1) g|) := by
  /- @proof-region region.target-node.session.7290f4043afee6a1 begin -/
  intro r x y hx hy
  let K := Submodule.span ℝ ({x, y} : Set (Support r))
  let a : ℝ := Inner.inner ℝ x y
  let b : Support r := y - a • x
  let e : Support r := ‖b‖⁻¹ • b
  have hxK : x ∈ K := Submodule.subset_span (by simp)
  have hyK : y ∈ K := Submodule.subset_span (by simp)
  have hbK : b ∈ K := K.sub_mem hyK (K.smul_mem a hxK)
  have heK : e ∈ K := K.smul_mem _ hbK
  have hb : b ≠ 0 := by
    intro hz
    have hyax : y = a • x := sub_eq_zero.mp hz
    exact hy (hyax ▸ (show a • x ∈ Submodule.span ℝ ({x} : Set (Support r)) from
      Submodule.smul_mem _ a (Submodule.subset_span (by simp))))
  have hbn : ‖b‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr hb)
  have he : ‖e‖ = 1 := by
    change ‖‖b‖⁻¹ • b‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg b),
      inv_mul_cancel₀ hbn]
  have hxx : Inner.inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have hxb : Inner.inner ℝ x b = 0 := by
    change Inner.inner ℝ x (y - a • x) = 0
    rw [inner_sub_right, real_inner_smul_right, hxx, mul_one]
    exact sub_self a
  have hxe : Inner.inner ℝ x e = 0 := by
    change Inner.inner ℝ x (‖b‖⁻¹ • b) = 0
    rw [real_inner_smul_right, hxb, mul_zero]
  have hex : Inner.inner ℝ e x = 0 := (real_inner_comm x e).trans hxe
  have hyrep : y = a • x + ‖b‖ • e := by
    have hs : ‖b‖ • e = b := by
      change ‖b‖ • (‖b‖⁻¹ • b) = b
      rw [smul_smul, mul_inv_cancel₀ hbn, one_smul]
    rw [hs]
    dsimp only [b]
    abel
  let v : Fin 2 → Support r := fun i => if i = 0 then x else e
  refine ⟨v, ?_, ?_⟩
  · intro i
    dsimp only [v]
    split <;> simp [hx, he]
  · intro g
    change ‖K.starProjection g‖ ≤ |Inner.inner ℝ x g| + |Inner.inner ℝ e g|
    let p : Support r := Inner.inner ℝ x g • x + Inner.inner ℝ e g • e
    have hpK : p ∈ K := K.add_mem (K.smul_mem _ hxK) (K.smul_mem _ heK)
    have hpx : Inner.inner ℝ x (g - p) = 0 := by
      simp [p, inner_sub_right, inner_add_right, real_inner_smul_right, hx, hxe]
    have hpe : Inner.inner ℝ e (g - p) = 0 := by
      simp [p, inner_sub_right, inner_add_right, real_inner_smul_right, hex, he]
    have hpy : Inner.inner ℝ y (g - p) = 0 := by
      rw [hyrep, inner_add_left, real_inner_smul_left, real_inner_smul_left, hpx, hpe]
      simp
    have horth : g - p ∈ Kᗮ := by
      apply (Submodule.mem_orthogonal _ _).mpr
      intro z hz
      induction hz using Submodule.span_induction with
      | mem u hu =>
        have hu' : u = x ∨ u = y := by
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hu
        rcases hu' with rfl | rfl
        · exact hpx
        · exact hpy
      | zero => simp
      | add u w _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
      | smul c u _ ih => rw [real_inner_smul_left, ih, mul_zero]
    rw [Submodule.eq_starProjection_of_mem_orthogonal hpK horth]
    calc
      ‖p‖ ≤ ‖Inner.inner ℝ x g • x‖ + ‖Inner.inner ℝ e g • e‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hx, he,
                       mul_one, mul_one]
  /- @proof-region region.target-node.session.7290f4043afee6a1 end -/

end

end Statlib.Imported

