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
theorem standard_law_pair_split_f64938da : ∀ (r : ℕ) (hr : 0 < r),
    let mu : Measure (Support r) := standardLaw r
    IsGaussian mu ∧
      (∀ (e1 e2 : Support r) (V : Submodule ℝ (Support r)),
        ‖e1‖ = 1 → ‖e2‖ = 1 → Inner.inner ℝ e1 e2 = 0 →
        V = Submodule.span ℝ ({e1, e2} : Set (Support r)) →
        let Q : Support r →L[ℝ] Support r := (Submodule.orthogonal V).starProjection
        let nu : Measure (Support r) := Measure.map (fun g : Support r => Q g) mu
        let gamma : Measure ℝ := gaussianReal 0 1
        Measure.map (fun g : Support r => ((Inner.inner ℝ e1 g, Inner.inner ℝ e2 g), Q g)) mu =
          (gamma.prod gamma).prod nu) := by
  /- @proof-region region.target-node.session.893b645f63935f61 begin -/
  intro r hr
  dsimp only
  have hproj (v : Support r) :
      Measure.map (fun g : Support r => Inner.inner ℝ v g) (standardLaw r) =
        gaussianReal 0 (∑ j : Fin r, (⟨(v.ofLp j)^2, sq_nonneg _⟩ : NNReal)) := by
    unfold standardLaw
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    convert Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_projection_gaussian
      r hr v.ofLp using 1
    congr 1
    funext z
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hprojNorm (v : Support r) :
      Measure.map (fun g : Support r => Inner.inner ℝ v g) (standardLaw r) =
        gaussianReal 0 (⟨‖v‖ ^ 2, sq_nonneg _⟩ : NNReal) := by
    rw [hproj]
    congr 1
    apply Subtype.ext
    simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  have hGaussian : IsGaussian (standardLaw r) := by
    apply isGaussian_of_map_eq_gaussianReal
    intro L
    obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ (Support r)).surjective L
    exact ⟨0, ⟨‖v‖ ^ 2, sq_nonneg _⟩, by
      simpa only [InnerProductSpace.toDual_apply_apply] using hprojNorm v⟩
  letI : IsGaussian (standardLaw r) := hGaussian
  refine ⟨hGaussian, ?_⟩
  have hchar (v : Support r) :
      charFunDual (standardLaw r) ((InnerProductSpace.toDual ℝ (Support r)) v) =
        Complex.exp (-(↑(‖v‖ ^ 2 : ℝ) : ℂ) / 2) := by
    rw [charFunDual_eq_charFun_map_one]
    change charFun (Measure.map (fun g : Support r => Inner.inner ℝ v g) (standardLaw r)) 1 = _
    rw [hprojNorm, charFun_gaussianReal]
    simp <;> ring_nf
  intro e1 e2 V h1 h2 h12 hV
  let Q := (Submodule.orthogonal V).starProjection
  let T := (((InnerProductSpace.toDual ℝ (Support r)) e1).prod
    ((InnerProductSpace.toDual ℝ (Support r)) e2)).prod Q
  have hT (g : Support r) : T g = ((Inner.inner ℝ e1 g, Inner.inner ℝ e2 g), Q g) := by
    simp only [T, ContinuousLinearMap.prod_apply, InnerProductSpace.toDual_apply_apply]
  change Measure.map (fun g : Support r => ((Inner.inner ℝ e1 g, Inner.inner ℝ e2 g), Q g))
    (standardLaw r) = _
  rw [← funext hT]
  change Measure.map (⇑T) (standardLaw r) =
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (Measure.map (⇑Q) (standardLaw r))
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map, charFunDual_prod, charFunDual_prod, charFunDual_map]
  let L12 := L.comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (Support r))
  let L1 := L12.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
  let L2 := L12.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  let L3 := L.comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Support r))
  change charFunDual (standardLaw r) (L.comp T) =
    charFunDual (gaussianReal 0 1) L1 * charFunDual (gaussianReal 0 1) L2 *
      charFunDual (standardLaw r) (L3.comp Q)
  have hlin (A : ℝ →L[ℝ] ℝ) (x : ℝ) : A x = A 1 * x := by
    calc
      A x = A (x • (1 : ℝ)) := by simp
      _ = A 1 * x := by rw [A.map_smul]; change x * A 1 = _; ring
  have hscalar (A : ℝ →L[ℝ] ℝ) :
      charFunDual (gaussianReal 0 1) A = Complex.exp (-(↑((A 1)^2) : ℂ) / 2) := by
    have heq : charFunDual (gaussianReal 0 1) A = charFun (gaussianReal 0 1) (A 1) := by
      unfold charFunDual charFun
      congr 1
      funext x
      rw [BoundedContinuousFunction.probCharDual_apply, hlin A x, RCLike.inner_apply]
      rfl
    rw [heq, charFun_gaussianReal]
    simp <;> ring_nf
  obtain ⟨w, hw⟩ := (InnerProductSpace.toDual ℝ (Support r)).surjective L3
  let a := L1 1
  let b := L2 1
  let v := Q w
  have hres : L3.comp Q = (InnerProductSpace.toDual ℝ (Support r)) v := by
    apply ContinuousLinearMap.ext
    intro g
    rw [ContinuousLinearMap.comp_apply, ← hw, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply]
    exact (Submodule.inner_starProjection_left_eq_right _ w g).symm
  have hsum : L.comp T = (InnerProductSpace.toDual ℝ (Support r)) (a • e1 + b • e2 + v) := by
    apply ContinuousLinearMap.ext
    intro g
    rw [ContinuousLinearMap.comp_apply, hT, InnerProductSpace.toDual_apply_apply]
    have hp : ((Inner.inner ℝ e1 g, Inner.inner ℝ e2 g), Q g) =
        ((Inner.inner ℝ e1 g, 0), 0) + ((0, Inner.inner ℝ e2 g), 0) + ((0, 0), Q g) := by
      ext <;> simp
    have h3 : L3 (Q g) = Inner.inner ℝ v g := by
      change (L3.comp Q) g = _
      rw [hres, InnerProductSpace.toDual_apply_apply]
    rw [hp, L.map_add, L.map_add, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
    change L1 (Inner.inner ℝ e1 g) + L2 (Inner.inner ℝ e2 g) + L3 (Q g) = _
    rw [hlin L1, hlin L2, h3]
  have he1 : e1 ∈ V := by rw [hV]; exact Submodule.subset_span (by simp)
  have he2 : e2 ∈ V := by rw [hV]; exact Submodule.subset_span (by simp)
  have hv : v ∈ Submodule.orthogonal V := Submodule.starProjection_apply_mem _ _
  have h1v := ((Submodule.mem_orthogonal V v).mp hv) e1 he1
  have h2v := ((Submodule.mem_orthogonal V v).mp hv) e2 he2
  have hn : ‖a • e1 + b • e2 + v‖ ^ 2 = a^2 + b^2 + ‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq v]
    have h21 : Inner.inner ℝ e2 e1 = 0 := (real_inner_comm e1 e2).trans h12
    have hv1 : Inner.inner ℝ v e1 = 0 := (real_inner_comm e1 v).trans h1v
    have hv2 : Inner.inner ℝ v e2 = 0 := (real_inner_comm e2 v).trans h2v
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h12, h21, h1v, h2v, hv1, hv2, real_inner_self_eq_norm_sq]
    simp [norm_smul, h1, h2, Real.norm_eq_abs, sq_abs]
  rw [hsum, hres, hchar, hchar, hscalar, hscalar, hn, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring
  /- @proof-region region.target-node.session.893b645f63935f61 end -/

end

end Statlib.Imported

