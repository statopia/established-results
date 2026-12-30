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
theorem matrix_gaussian_quadratic_moment_8d7c2a47 : ∀ (m : ℕ) (C W : Matrix (Fin m) (Fin m) ℝ)
    (hC : C.PosSemidef) (hW : W.PosDef),
    ∃ G : ProbabilityMeasure (Vec m),
      (∀ u : Vec m,
        Measure.map (fun z : Vec m => ∑ i : Fin m, u i * z i) (G : Measure (Vec m)) =
          gaussianReal 0 (Real.toNNReal (∑ i : Fin m, ∑ j : Fin m, u i * C i j * u j))) ∧
      (∫⁻ z, Efficiency41.loss W z (0 : Vec m) ∂(G : Measure (Vec m))) =
        ENNReal.ofReal (Matrix.trace (W * C)) := by
  /- @proof-region region.target-node.session.a34dd5a9826c5bdf begin -/
  classical
  intro m C W hC hW
  let Q : Vec m → ℝ := fun z => ∑ i : Fin m, ∑ j : Fin m, W i j * (z i * z j)
  have hLoss (z : Vec m) : Efficiency41.loss W z 0 = ENNReal.ofReal (Q z) := by
    simp only [Efficiency41.loss, PiLp.zero_apply, sub_zero, Q, Finset.mul_sum]
    apply congrArg ENNReal.ofReal
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hTrace : Matrix.trace (W * C) = ∑ i : Fin m, ∑ j : Fin m, W i j * C j i := by
    rfl
  have hG : ∃ G : ProbabilityMeasure (Vec m), ∀ u : Vec m,
      Measure.map (fun z : Vec m => ∑ i : Fin m, u i * z i) (G : Measure (Vec m)) =
        gaussianReal 0 (Real.toNNReal (∑ i : Fin m, ∑ j : Fin m, u i * C i j * u j)) := by
    obtain ⟨B, hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hC
    let μ : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => gaussianReal 0 1)
    let F : (Fin m → ℝ) → Vec m := fun x => WithLp.toLp 2 (fun i => ∑ k, B k i * x k)
    have hF : Measurable F := by
      dsimp [F]
      fun_prop
    haveI : IsProbabilityMeasure μ := by
      dsimp [μ]
      infer_instance
    haveI : IsProbabilityMeasure (Measure.map F μ) := by
      exact Measure.isProbabilityMeasure_map hF.aemeasurable
    refine ⟨⟨Measure.map F μ, inferInstance⟩, ?_⟩
    intro u
    let a : Fin m → ℝ := fun k => ∑ i : Fin m, u i * B k i
    have hproj (x : Fin m → ℝ) : (∑ i : Fin m, u i * F x i) = ∑ k, a k * x k := by
      change (∑ i : Fin m, u i * ∑ k : Fin m, B k i * x k) = _
      simp only [a, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    change Measure.map (fun z : Vec m => ∑ i, u i * z i) (Measure.map F μ) = _
    have hu : Measurable (fun z : Vec m => ∑ i, u i * z i) := by fun_prop
    rw [Measure.map_map hu hF]
    change Measure.map (fun x => ∑ i, u i * F x i) μ = _
    simp only [hproj]
    have hEntry (i j : Fin m) : C i j = ∑ k, B k i * B k j := by
      rw [hB]
      rfl
    have hVar : (∑ i : Fin m, ∑ j : Fin m, u i * C i j * u j) = ∑ k, a k ^ 2 := by
      simp only [hEntry, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc
        (∑ j : Fin m, ∑ i : Fin m, ∑ k : Fin m, u i * (B k i * B k j) * u j) =
            ∑ j : Fin m, ∑ k : Fin m, ∑ i : Fin m, u i * (B k i * B k j) * u j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_comm]
        _ = ∑ k : Fin m, ∑ j : Fin m, ∑ i : Fin m, u i * (B k i * B k j) * u j :=
          Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro k _
          simp only [a, pow_two, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro i _
          ring
    have hnonneg : 0 ≤ ∑ k : Fin m, a k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hVar]
    have ha : Measurable (fun x : Fin m → ℝ => ∑ k, a k * x k) := by fun_prop
    haveI : IsProbabilityMeasure (Measure.map (fun x : Fin m → ℝ => ∑ k, a k * x k) μ) :=
      Measure.isProbabilityMeasure_map ha.aemeasurable
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply_real, charFun_gaussianReal]
    have hf : Continuous (fun y : ℝ => Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) := by
      fun_prop
    rw [integral_map ha.aemeasurable hf.measurable.aestronglyMeasurable]
    have hprod (x : Fin m → ℝ) :
        Complex.exp ((t : ℂ) * ((∑ k, a k * x k : ℝ) : ℂ) * Complex.I) =
          ∏ k, Complex.exp (((t * a k : ℝ) : ℂ) * (x k : ℂ) * Complex.I) := by
      rw [← Complex.exp_sum]
      congr 1
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    simp only [hprod]
    rw [show μ = Measure.pi (fun _ : Fin m => gaussianReal 0 1) from rfl]
    rw [integral_fintype_prod_eq_prod (E := fun _ : Fin m => ℝ)
      (fun k y => Complex.exp (((t * a k : ℝ) : ℂ) * (y : ℂ) * Complex.I))]
    simp only [← charFun_apply_real, charFun_gaussianReal, Complex.ofReal_zero,
      Complex.ofReal_one, NNReal.coe_one, mul_zero, zero_mul, zero_sub, one_mul,
      Real.coe_toNNReal _ hnonneg]
    rw [← Complex.exp_sum]
    congr 1
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, div_eq_mul_inv, Finset.sum_mul]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring
  obtain ⟨G, hG⟩ := hG
  refine ⟨G, hG, ?_⟩
  simp only [hLoss]
  let g : Measure (Vec m) := G
  let L : Vec m → Vec m → ℝ := fun u z => ∑ i : Fin m, u i * z i
  let S : Vec m → ℝ := fun u => ∑ i : Fin m, ∑ j : Fin m, u i * C i j * u j
  have hmap (u : Vec m) : Measure.map (L u) g = gaussianReal 0 (Real.toNNReal (S u)) := hG u
  have hL (u : Vec m) : Measurable (L u) := by
    dsimp [L]
    fun_prop
  have hS (u : Vec m) : 0 ≤ S u := by
    calc
      0 ≤ ∑ i : Fin m, u i * ∑ j : Fin m, C i j * u j :=
        hC.dotProduct_mulVec_nonneg u.ofLp
      _ = S u := by
        simp only [S, Finset.mul_sum, mul_assoc]
  have hsqMeas : Measurable (fun y : ℝ => y ^ 2) := by fun_prop
  have hIntSq (u : Vec m) : Integrable (fun z => L u z ^ 2) g := by
    apply (integrable_map_measure hsqMeas.aestronglyMeasurable (hL u).aemeasurable).mp
    rw [hmap u]
    exact (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  have hSq (u : Vec m) : (∫ z, L u z ^ 2 ∂g) = S u := by
    calc
      _ = ∫ y : ℝ, y ^ 2 ∂Measure.map (L u) g :=
        (integral_map (hL u).aemeasurable hsqMeas.aestronglyMeasurable).symm
      _ = S u := by
        rw [hmap u]
        have hv := variance_fun_id_gaussianReal (μ := 0) (v := Real.toNNReal (S u))
        rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at hv
        simpa only [sub_zero, Real.coe_toNNReal _ (hS u)] using hv
  let e : Fin m → Vec m := fun i => WithLp.toLp 2 (fun k => if k = i then 1 else 0)
  have he (i k : Fin m) : e i k = if k = i then 1 else 0 := rfl
  have hLe (i : Fin m) (z : Vec m) : L (e i) z = z i := by
    simp [L, he, ite_mul]
  have hLadd (u v z : Vec m) : L (u + v) z = L u z + L v z := by
    simp only [L, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
  have hBasis (i j : Fin m) :
      (∑ k : Fin m, ∑ l : Fin m, e i k * C k l * e j l) = C i j := by
    simp [he, ite_mul, mul_ite]
  have hDiag (i : Fin m) : S (e i) = C i i := hBasis i i
  have hSym (i j : Fin m) : C j i = C i j := hC.isHermitian.apply i j
  have hPair (i j : Fin m) : S (e i + e j) = C i i + C j j + 2 * C i j := by
    simp only [S, PiLp.add_apply, add_mul, mul_add, Finset.sum_add_distrib, hBasis]
    rw [hSym i j]
    ring
  have hCross (i j : Fin m) : Integrable (fun z : Vec m => z i * z j) g ∧
      (∫ z : Vec m, z i * z j ∂g) = C i j := by
    let R : Vec m → ℝ := fun z => (L (e i + e j) z ^ 2 - L (e i) z ^ 2 - L (e j) z ^ 2)
    have hRI : Integrable R g := ((hIntSq (e i + e j)).sub (hIntSq (e i))).sub (hIntSq (e j))
    have hR (z : Vec m) : (1 / 2 : ℝ) * R z = z i * z j := by
      simp only [R, hLadd, hLe]
      ring
    constructor
    · exact (hRI.const_mul (1 / 2)).congr (Eventually.of_forall hR)
    · calc
        _ = ∫ z, (1 / 2 : ℝ) * R z ∂g := by simp only [hR]
        _ = C i j := by
          rw [integral_const_mul]
          change (1 / 2 : ℝ) * (∫ z, L (e i + e j) z ^ 2 - L (e i) z ^ 2 - L (e j) z ^ 2 ∂g) = _
          have hab : (∫ z, L (e i + e j) z ^ 2 - L (e i) z ^ 2 ∂g) =
              S (e i + e j) - S (e i) := by
            calc
              _ = (∫ z, L (e i + e j) z ^ 2 ∂g) - (∫ z, L (e i) z ^ 2 ∂g) :=
                integral_sub (hIntSq (e i + e j)) (hIntSq (e i))
              _ = _ := by rw [hSq, hSq]
          have habc : (∫ z, L (e i + e j) z ^ 2 - L (e i) z ^ 2 - L (e j) z ^ 2 ∂g) =
              (∫ z, L (e i + e j) z ^ 2 - L (e i) z ^ 2 ∂g) - (∫ z, L (e j) z ^ 2 ∂g) :=
            integral_sub ((hIntSq (e i + e j)).sub (hIntSq (e i))) (hIntSq (e j))
          rw [habc, hab, hSq, hPair, hDiag, hDiag]
          ring
  have hTerm (i j : Fin m) : Integrable (fun z : Vec m => W i j * (z i * z j)) g :=
    (hCross i j).1.const_mul (W i j)
  have hRow (i : Fin m) : Integrable (fun z : Vec m => ∑ j : Fin m, W i j * (z i * z j)) g :=
    integrable_finset_sum _ fun j _ => hTerm i j
  have hQI : Integrable Q g := integrable_finset_sum _ fun i _ => hRow i
  have hQnonneg (z : Vec m) : 0 ≤ Q z := by
    calc
      0 ≤ ∑ i : Fin m, z i * ∑ j : Fin m, W i j * z j :=
        hW.posSemidef.dotProduct_mulVec_nonneg z.ofLp
      _ = Q z := by
        simp only [Q, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  change (∫⁻ z, ENNReal.ofReal (Q z) ∂g) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hQI (Eventually.of_forall hQnonneg)]
  apply congrArg ENNReal.ofReal
  dsimp only [Q]
  rw [integral_finset_sum _ (fun i _ => hRow i), hTrace]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hTerm i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, (hCross i j).2, hSym i j]
  /- @proof-region region.target-node.session.a34dd5a9826c5bdf end -/

end Statlib.Imported

