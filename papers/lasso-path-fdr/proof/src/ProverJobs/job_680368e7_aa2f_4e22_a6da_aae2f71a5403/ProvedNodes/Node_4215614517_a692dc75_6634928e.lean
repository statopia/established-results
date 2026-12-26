import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem gaussian_residual_response_prod_map_a692dc75 : ∀ (n : ℕ) (hn : 0 < n) (v r : ℝ≥0) (hv : 0 < v) (hr : 0 < r) (b : ℝ),
    let G : ℝ≥0 → Measure (LassoVec n) := fun s =>
      Measure.pi (fun _ : Fin n => gaussianReal 0 s)
    let responseVar : ℝ≥0 := r + Real.toNNReal (b ^ 2) * v
    let residualVar : ℝ≥0 := v * r / responseVar
    let a : ℝ := b * (v : ℝ) / (responseVar : ℝ)
    let transform : LassoVec n × LassoVec n → LassoVec n × LassoVec n :=
      fun xz =>
        let t : LassoVec n := fun i => b * xz.1 i + xz.2 i
        (fun i => xz.1 i - a * t i, t)
    Measure.map transform ((G v).prod (G r)) = (G residualVar).prod (G responseVar) := by
  /- @proof-region region.target-node.session.5f42b64e6d1089b3 begin -/
  intro n hn v r hv hr b G R Q a transform
  let V := LassoVec n
  let P := V × V
  let B : P →L[ℝ] V := b • ContinuousLinearMap.fst ℝ V V + ContinuousLinearMap.snd ℝ V V
  let T : P →L[ℝ] P := (ContinuousLinearMap.fst ℝ V V - a • B).prod B
  have hT : (T : P → P) = transform := by
    funext x
    rfl
  rw [← hT]
  haveI (s : ℝ≥0) : IsProbabilityMeasure (G s) := by
    dsimp [G]
    infer_instance
  haveI : IsProbabilityMeasure (Measure.map (T : P → P) ((G v).prod (G r))) :=
    Measure.isProbabilityMeasure_map T.continuous.measurable.aemeasurable
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map, charFunDual_prod, charFunDual_prod]
  have hscalar (s : ℝ≥0) (D : ℝ →L[ℝ] ℝ) :
      charFunDual (gaussianReal 0 s) D = Complex.exp (-((s : ℝ) : ℂ) * (D 1 : ℂ) ^ 2 / 2) := by
    rw [charFunDual_apply]
    have hD (x : ℝ) : D x = x * D 1 := by
      simpa using D.map_smul x (1 : ℝ)
    calc
      _ = charFun (gaussianReal 0 s) (D 1) := by
        rw [charFun_apply_real]
        congr 1
        funext x
        rw [hD]
        push_cast
        ring_nf
      _ = _ := by rw [charFun_gaussianReal]; push_cast; ring_nf
  have hvec (s : ℝ≥0) (D : V →L[ℝ] ℝ) :
      charFunDual (G s) D = ∏ i : Fin n, Complex.exp
        (-((s : ℝ) : ℂ) * (D (Pi.single i (1 : ℝ)) : ℂ) ^ 2 / 2) := by
    dsimp only [G]
    rw [charFunDual_pi]
    apply Finset.prod_congr rfl
    intro i hi
    rw [hscalar]
    rfl
  simp only [hvec, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [← Complex.exp_add, ContinuousLinearMap.comp_apply]
  let e : V := Pi.single i (1 : ℝ)
  change Complex.exp (-((v : ℝ) : ℂ) * (L (T (e, 0)) : ℂ) ^ 2 / 2 +
      -((r : ℝ) : ℂ) * (L (T (0, e)) : ℂ) ^ 2 / 2) =
    Complex.exp (-((Q : ℝ) : ℂ) * (L (e, 0) : ℂ) ^ 2 / 2 +
      -((R : ℝ) : ℂ) * (L (0, e) : ℂ) ^ 2 / 2)
  have hleft : T (e, 0) = (1 - a * b) • (e, (0 : V)) + b • ((0 : V), e) := by
    apply Prod.ext
    · funext j
      change e j - a * (b * e j + 0) = (1 - a * b) * e j + b * 0
      ring
    · funext j
      change b * e j + 0 = (1 - a * b) * 0 + b * e j
      ring
  have hright : T (0, e) = (-a) • (e, (0 : V)) + ((0 : V), e) := by
    apply Prod.ext
    · funext j
      change 0 - a * (b * 0 + e j) = -a * e j + 0
      ring
    · funext j
      change b * 0 + e j = -a * 0 + e j
      ring
  rw [hleft, hright]
  simp only [map_add, ContinuousLinearMap.map_smul, smul_eq_mul]
  congr 1
  have hR : (R : ℝ) = (r : ℝ) + b ^ 2 * (v : ℝ) := by
    dsimp only [R]
    push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg b)]
  have hQ : (Q : ℝ) = (v : ℝ) * (r : ℝ) / (R : ℝ) := by
    dsimp only [Q]
    push_cast
    rfl
  have hR0 : (R : ℝ) ≠ 0 := by
    have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    rw [hR]
    positivity
  have halg (p s : ℝ) :
      -(v : ℝ) * ((1 - a * b) * p + b * s) ^ 2 / 2 +
        -(r : ℝ) * (-a * p + s) ^ 2 / 2 =
      -(Q : ℝ) * p ^ 2 / 2 + -(R : ℝ) * s ^ 2 / 2 := by
    rw [hQ]
    dsimp only [a]
    field_simp
    rw [hR]
    ring
  exact_mod_cast halg (L (e, 0)) (L (0, e))
  /- @proof-region region.target-node.session.5f42b64e6d1089b3 end -/

end

end Statlib.Imported

