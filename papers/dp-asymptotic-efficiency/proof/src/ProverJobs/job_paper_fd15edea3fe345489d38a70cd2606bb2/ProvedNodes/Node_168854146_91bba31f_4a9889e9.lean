import Lean
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Vocabulary
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Base

namespace PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants
open EndpointConstants

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants

set_option autoImplicit false in
theorem standard_gaussian_linear_quadratic_moment_91bba31f : ∀ {p m : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (J : Vec p →L[ℝ] Vec m)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef),
    let M : Matrix (Fin m) (Fin p) ℝ := derivativeMatrix J
    let G : Measure (Fin p → ℝ) := Measure.pi (fun _ : Fin p => gaussianReal 0 1)
    (∫⁻ u : Fin p → ℝ, EndpointConstants.loss W (J (WithLp.toLp 2 (A.mulVec u))) 0 ∂G) =
      ENNReal.ofReal (Matrix.trace (W * M * (A * A.transpose) * M.transpose)) := by
  /- @proof-region region.target-node.session.f74919ec89b4e45d begin -/
  classical
  intro p m A J W hW
  let M := derivativeMatrix J
  let ν := gaussianReal 0 1
  let G : Measure (Fin p → ℝ) := Measure.pi (fun _ : Fin p => ν)
  change (∫⁻ u, loss W (J (WithLp.toLp 2 (A.mulVec u))) 0 ∂G) = _
  have hpres (k : Fin p) : MeasurePreserving (fun u : Fin p → ℝ => u k) G ν :=
    measurePreserving_eval (fun _ : Fin p => ν) k
  have hind : iIndepFun (fun k (u : Fin p → ℝ) => u k) G := by
    exact iIndepFun_pi (X := fun _ : Fin p => (id : ℝ → ℝ))
      (fun _ => measurable_id.aemeasurable)
  have hsq : (∫ x : ℝ, x ^ 2 ∂ν) = 1 := by
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at hv
    simp only [id_eq, integral_id_gaussianReal, sub_zero] at hv
    simpa [ν] using hv
  have hmap (k : Fin p) (f : ℝ → ℝ) (hf : Measurable f) :
      (∫ u, f (u k) ∂G) = ∫ x, f x ∂ν := by
    rw [← (hpres k).map_eq]
    exact (integral_map (hpres k).measurable.aemeasurable hf.aestronglyMeasurable).symm
  have hlp (k : Fin p) : MemLp (fun u => u k) 2 G := by
    have h : MemLp id 2 ν := by
      exact_mod_cast (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    exact h.comp_measurePreserving (hpres k)
  have hprod (k l : Fin p) : Integrable (fun u => u k * u l) G := by
    by_cases h : k = l
    · subst l
      simpa only [pow_two] using (hlp k).integrable_sq
    · exact (hind.indepFun h).integrable_mul
        ((hlp k).integrable (by norm_num)) ((hlp l).integrable (by norm_num))
  have hmoment (k l : Fin p) : (∫ u, u k * u l ∂G) = if k = l then 1 else 0 := by
    by_cases h : k = l
    · subst l
      simpa only [if_pos (show k = k from rfl), pow_two] using
        (hmap k (fun x => x ^ 2) (by fun_prop)).trans hsq
    · rw [if_neg h]
      have hk (a : Fin p) : (∫ u, u a ∂G) = 0 :=
        (hmap a id measurable_id).trans integral_id_gaussianReal
      calc
        (∫ u, u k * u l ∂G) = (∫ u, u k ∂G) * ∫ u, u l ∂G :=
          (hind.indepFun h).integral_mul_eq_mul_integral
            (hlp k).aestronglyMeasurable (hlp l).aestronglyMeasurable
        _ = 0 := by rw [hk k, zero_mul]
  let L := M * A
  have hJ (v : Vec p) (i : Fin m) : J v i = M.mulVec v.ofLp i := by
    have hv : (∑ k : Fin p, v k • EuclideanSpace.single k (1 : ℝ)) = v := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin p) ℝ).sum_repr v
    conv_lhs => rw [← hv]
    change (J (∑ k : Fin p, v k • EuclideanSpace.single k (1 : ℝ))).ofLp i = _
    simp only [map_sum, ContinuousLinearMap.map_smul, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, M, derivativeMatrix, mul_comm]
  have hcoord (u : Fin p → ℝ) (i : Fin m) :
      J (WithLp.toLp 2 (A.mulVec u)) i = ∑ k, L i k * u k := by
    rw [hJ]
    change M.mulVec (A.mulVec u) i = _
    rw [Matrix.mulVec_mulVec]
    rfl
  let z (u : Fin p → ℝ) : Vec m := J (WithLp.toLp 2 (A.mulVec u))
  let Q (u : Fin p → ℝ) := ∑ i : Fin m, z u i * ∑ j : Fin m, W i j * z u j
  have hQnonneg (u : Fin p → ℝ) : 0 ≤ Q u := by
    simpa [Q, Matrix.mulVec, dotProduct] using hW.posSemidef.dotProduct_mulVec_nonneg (z u).ofLp
  have hloss (u : Fin p → ℝ) : loss W (z u) 0 = ENNReal.ofReal (Q u) := by
    simp [loss, Q, PiLp.zero_apply]
  let P (a b : Fin p → ℝ) (u : Fin p → ℝ) :=
    (∑ k, a k * u k) * (∑ l, b l * u l)
  let T (a b : Fin p → ℝ) (k l : Fin p) (u : Fin p → ℝ) :=
    (a k * b l) * (u k * u l)
  have hT (a b : Fin p → ℝ) (k l : Fin p) : Integrable (T a b k l) G :=
    (hprod k l).const_mul (a k * b l)
  have hTsum (a b : Fin p → ℝ) (k : Fin p) :
      Integrable (fun u => ∑ l, T a b k l u) G :=
    integrable_finset_sum _ (fun l _ => hT a b k l)
  have hP (a b : Fin p → ℝ) : P a b = fun u => ∑ k, ∑ l, T a b k l u := by
    funext u
    dsimp only [P, T]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hPint (a b : Fin p → ℝ) : Integrable (P a b) G := by
    rw [hP]
    exact integrable_finset_sum _ (fun k _ => hTsum a b k)
  have hPmoment (a b : Fin p → ℝ) : (∫ u, P a b u ∂G) = ∑ k, a k * b k := by
    rw [hP, integral_finset_sum _ (fun k _ => hTsum a b k)]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_finset_sum _ (fun l _ => hT a b k l)]
    simp only [T, integral_const_mul, hmoment, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hQ (u : Fin p → ℝ) : Q u = ∑ i : Fin m, ∑ j : Fin m, W i j * P (L i) (L j) u := by
    simp only [Q, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change (J (WithLp.toLp 2 (A.mulVec u))) i * (W i j * (J (WithLp.toLp 2 (A.mulVec u))) j) = _
    simp only [hcoord, P]
    ring
  have hB (i j : Fin m) : Integrable (fun u => W i j * P (L i) (L j) u) G :=
    (hPint (L i) (L j)).const_mul (W i j)
  have hBsum (i : Fin m) : Integrable (fun u => ∑ j, W i j * P (L i) (L j) u) G :=
    integrable_finset_sum _ (fun j _ => hB i j)
  have hQint : Integrable Q G := by
    simp only [show Q = (fun u => ∑ i : Fin m, ∑ j : Fin m, W i j * P (L i) (L j) u) from funext hQ]
    exact integrable_finset_sum _ (fun i _ => hBsum i)
  have hQmoment : (∫ u, Q u ∂G) = (W * (L * L.transpose)).trace := by
    simp only [hQ]
    rw [integral_finset_sum _ (fun i _ => hBsum i)]
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => hB i j)]
    change _ = (W * (L * L.transpose)) i i
    simp only [integral_const_mul, hPmoment, Matrix.mul_apply, Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _
  have hmatrix : W * (L * L.transpose) = W * M * (A * A.transpose) * M.transpose := by
    simp only [L, Matrix.transpose_mul, Matrix.mul_assoc]
  calc
    (∫⁻ u, loss W (z u) 0 ∂G) = ∫⁻ u, ENNReal.ofReal (Q u) ∂G := lintegral_congr hloss
    _ = ENNReal.ofReal (∫ u, Q u ∂G) :=
      (ofReal_integral_eq_lintegral_ofReal hQint (Eventually.of_forall hQnonneg)).symm
    _ = ENNReal.ofReal (Matrix.trace (W * M * (A * A.transpose) * M.transpose)) := by
      rw [hQmoment, hmatrix]
  /- @proof-region region.target-node.session.f74919ec89b4e45d end -/

end Statlib.Imported

