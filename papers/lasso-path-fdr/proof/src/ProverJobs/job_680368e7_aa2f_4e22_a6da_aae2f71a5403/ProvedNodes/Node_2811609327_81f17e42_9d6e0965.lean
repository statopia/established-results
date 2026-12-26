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
theorem lasso_fixed_signal_gaussian_response_map_81f17e42 : ∀ (n p : ℕ) (hnPos : 0 < n) (hpPos : 0 < p) (s : ℝ≥0) (b : LassoVec p),
    let H : Measure (LassoVec p) :=
      Measure.pi (fun _ : Fin p => gaussianReal 0 ((n : ℝ≥0)⁻¹))
    let D : Measure (LassoDesign n p) := Measure.pi (fun _ : Fin n => H)
    let Z : Measure (LassoVec n) := Measure.pi (fun _ : Fin n => gaussianReal 0 (s ^ 2))
    let G : Measure (LassoVec n) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
    let sq : ℝ → ℝ≥0 := fun x => Real.toNNReal (x ^ 2)
    let v : ℝ≥0 := (∑ j : Fin p, sq (b j) * ((n : ℝ≥0)⁻¹)) + s ^ 2
    let R : LassoDesign n p × LassoVec n → LassoVec n :=
      fun data => lassoResponse (n := n) (p := p) (data.1, b, data.2)
    let S : LassoVec n → LassoVec n := fun w i => Real.sqrt (v : ℝ) * w i
    Measure.map R (D.prod Z) = Measure.map S G := by
  /- @proof-region region.target-node.session.382cad87a955956f begin -/
  intro n p hnPos hpPos s b H D Z G sq v R S
  let T : LassoDesign n p × LassoVec n → Fin n → (LassoVec p × ℝ) :=
    fun x i => (x.1 i, x.2 i)
  let F : LassoVec p × ℝ → ℝ := fun x => (∑ j, x.1 j * b j) + x.2
  let N : Measure ℝ := gaussianReal 0 (s ^ 2)
  have hT : Measurable T := by
    dsimp [T]
    fun_prop
  have hF : Measurable F := by
    dsimp [F]
    fun_prop
  have hpair : Measure.map T (D.prod Z) = Measure.pi (fun _ : Fin n => H.prod N) := by
    let e := MeasurableEquiv.arrowProdEquivProdArrow (LassoVec p) ℝ (Fin n)
    have he : MeasurePreserving (⇑e) (Measure.pi (fun _ : Fin n => H.prod N)) (D.prod Z) :=
      measurePreserving_arrowProdEquivProdArrow (LassoVec p) ℝ (Fin n) (fun _ => H) (fun _ => N)
    exact (MeasurePreserving.symm e he).map_eq
  have hrow : Measure.map F (H.prod N) = gaussianReal 0 v := by
    apply Measure.ext_of_charFun
    funext t
    let K : ℝ → ℂ := fun w => Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I)
    have hK : Measurable K := by
      dsimp [K]
      fun_prop
    rw [charFun_apply_real]
    change (∫ w, K w ∂Measure.map F (H.prod N)) = _
    rw [integral_map hF.aemeasurable hK.aestronglyMeasurable]
    let L : LassoVec p → ℂ := fun x => K (∑ j, x j * b j)
    have hfact : (fun x => K (F x)) = fun x : LassoVec p × ℝ => L x.1 * K x.2 := by
      funext x
      dsimp [F, L, K]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hfact, integral_prod_mul]
    have hlin : (∫ x, L x ∂H) = ∏ j : Fin p, charFun (gaussianReal 0 ((n : ℝ≥0)⁻¹)) (t * b j) := by
      let Q : Fin p → ℝ → ℂ := fun j x => Complex.exp (((t * b j : ℝ) : ℂ) * (x : ℂ) * Complex.I)
      have hL : L = fun x => ∏ j, Q j (x j) := by
        funext x
        dsimp [L, K, Q]
        rw [← Complex.exp_sum]
        congr 1
        push_cast
        rw [Finset.mul_sum, Finset.sum_mul]
        congr 1
        funext j
        ring
      simp only [hL, charFun_apply_real]
      exact integral_fintype_prod_eq_prod (μ := fun _ : Fin p => gaussianReal 0 ((n : ℝ≥0)⁻¹)) Q
    have hnoise : (∫ w, K w ∂N) = charFun (gaussianReal 0 (s ^ 2)) t := by
      rw [charFun_apply_real]
    rw [hlin, hnoise]
    simp only [charFun_gaussianReal]
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    have hv : ((v : ℝ) : ℂ) =
        (∑ j : Fin p, (b j : ℂ) ^ 2 * ((((n : ℝ≥0)⁻¹ : ℝ)) : ℂ)) +
          (((s ^ 2 : ℝ≥0) : ℝ) : ℂ) := by
      dsimp [v, sq]
      simp only [NNReal.coe_sum, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _)]
      push_cast
      rfl
    rw [hv, add_mul, add_div, neg_add, Finset.sum_mul]
    simp only [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.ofReal_mul, NNReal.coe_inv]
    ring
  have hscale : Measure.map (fun w : ℝ => Real.sqrt (v : ℝ) * w) (gaussianReal 0 1) =
      gaussianReal 0 v := by
    exact Statlib.StatFoundation.Statistics.Asymptotic.gaussianReal_map_sqrt_mul
      (v : ℝ) (NNReal.coe_nonneg v)
  have hU : Measurable (fun (y : Fin n → LassoVec p × ℝ) i => F (y i)) := by
    fun_prop
  have hleft : Measure.map R (D.prod Z) = Measure.pi (fun _ : Fin n => gaussianReal 0 v) := by
    calc
      Measure.map R (D.prod Z) =
        Measure.map (fun (y : Fin n → LassoVec p × ℝ) i => F (y i)) (Measure.map T (D.prod Z)) :=
          (Measure.map_map hU hT).symm
      _ = Measure.pi (fun _ : Fin n => gaussianReal 0 v) := by
        rw [hpair, Measure.pi_map_pi (fun _ => hF.aemeasurable)]
        simp only [hrow]
  rw [hleft]
  symm
  change Measure.map (fun (w : LassoVec n) i => Real.sqrt (v : ℝ) * w i)
    (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) = _
  rw [Measure.pi_map_pi (fun _ => (show Measurable (fun w : ℝ => Real.sqrt (v : ℝ) * w) by
    fun_prop).aemeasurable)]
  simp only [hscale]
  /- @proof-region region.target-node.session.382cad87a955956f end -/

end

end Statlib.Imported

