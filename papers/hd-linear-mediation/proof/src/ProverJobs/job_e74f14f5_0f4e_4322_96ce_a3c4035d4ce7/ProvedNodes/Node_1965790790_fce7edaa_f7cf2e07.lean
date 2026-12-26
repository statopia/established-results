import Statlib.HighDim.MatrixCompletion.TangentRankoneVectorization
import Lean
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Vocabulary
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Base

namespace PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Mediation31 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Mediation31))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Mediation31
open Mediation31

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Mediation31 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Mediation31))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Mediation31

set_option autoImplicit false in
theorem gaussian_linear_kernel_fce7edaa : ∀ {Ω ZSpace : Type*} [MeasurableSpace Ω] [MeasurableSpace ZSpace]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (i j : ℕ)
    (Z : Ω → ZSpace) (X : Ω → (Fin j → ℝ))
    (A : ZSpace → Matrix (Fin i) (Fin j) ℝ)
    (hZ : Measurable Z) (hX : Measurable X) (hA : Measurable A)
    (hIndep : IndepFun X Z μ)
    (hCoords : iIndepFun (fun (b : Fin j) (ω : Ω) => X ω b) μ)
    (hGaussian : ∀ b : Fin j, Measure.map (fun ω : Ω => X ω b) μ = gaussianReal 0 1),
    let nu : Measure (Fin j → ℝ) := Measure.pi (fun _ : Fin j => gaussianReal 0 1)
    ∃ K : Kernel ZSpace (Fin i → ℝ),
      IsMarkovKernel K ∧
      (∀ z : ZSpace, K z = Measure.map (fun x : Fin j → ℝ => A z *ᵥ x) nu) ∧
      (∀ (z : ZSpace) (a : Fin i),
        Integrable (fun y : Fin i → ℝ => y a) (K z) ∧
          (∫ y : Fin i → ℝ, y a ∂(K z)) = 0) ∧
      (∀ (z : ZSpace) (a b : Fin i),
        Integrable (fun y : Fin i → ℝ => y a * y b) (K z) ∧
          ProbabilityTheory.covariance (fun y : Fin i → ℝ => y a)
            (fun y : Fin i → ℝ => y b) (K z) = (A z * (A z)ᵀ) a b) ∧
      (∀ (z : ZSpace) (t : Fin i → ℝ),
        let v := (A z)ᵀ *ᵥ t
        (∫ y : Fin i → ℝ, Complex.exp (Complex.I * Complex.ofReal (dotProduct t y)) ∂(K z)) =
          Complex.ofReal (Real.exp (-(dotProduct v v) / 2))) ∧
      (∀ (f : ZSpace → ℝ) (h : (Fin i → ℝ) → ℝ),
        Measurable f → Measurable h →
        (∃ C : ℝ, ∀ z : ZSpace, |f z| ≤ C) →
        (∃ D : ℝ, ∀ y : Fin i → ℝ, |h y| ≤ D) →
        (∫ ω : Ω, f (Z ω) * h (A (Z ω) *ᵥ X ω) ∂μ) =
          ∫ z : ZSpace, f z * (∫ y : Fin i → ℝ, h y ∂(K z)) ∂(Measure.map Z μ)) := by
  /- @proof-region region.target-node.session.7507bc95c75fa309 begin -/
  intro Ω ZSpace mΩ mZ μ hμ i j Z X A hZ hX hA hIndep hCoords hGaussian
  let nu : Measure (Fin j → ℝ) := Measure.pi (fun _ : Fin j => gaussianReal 0 1)
  change ∃ K : Kernel ZSpace (Fin i → ℝ), _
  have hLawX : Measure.map X μ = nu := by
    have he (b : Fin j) : AEMeasurable (fun ω => X ω b) μ := by fun_prop
    have hl := (iIndepFun_iff_map_fun_eq_pi_map he).mp hCoords
    simpa only [hGaussian, nu] using hl
  let F : ZSpace × (Fin j → ℝ) → (Fin i → ℝ) := fun p => A p.1 *ᵥ p.2
  have hF : Measurable F := by
    dsimp [F, Matrix.mulVec, dotProduct]
    fun_prop
  have hM (z : ZSpace) : Measurable (fun x : Fin j → ℝ => A z *ᵥ x) :=
    hF.comp measurable_prodMk_left
  letI : IsProbabilityMeasure nu := by dsimp [nu]; infer_instance
  let L := Kernel.const ZSpace nu
  let K := (Kernel.deterministic id measurable_id ×ₖ L).map F
  have hK (z : ZSpace) : K z = Measure.map (fun x : Fin j → ℝ => A z *ᵥ x) nu := by
    change ((Kernel.deterministic id measurable_id ×ₖ L).map F) z = _
    rw [Kernel.map_apply _ hF]
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply hF hs, Measure.map_apply (hM z) hs,
      Kernel.deterministic_prod_apply' measurable_id L z (hF hs)]
    rfl
  have hMarkov : IsMarkovKernel K := by
    constructor
    intro z
    rw [hK z]
    exact Measure.isProbabilityMeasure_map (hM z).aemeasurable
  have hMarg (k : Fin j) : Measure.map (fun x : Fin j → ℝ => x k) nu = gaussianReal 0 1 := by
    simpa [nu, Function.eval] using
      Measure.pi_map_eval (fun _ : Fin j => gaussianReal (0 : ℝ) 1) k
  have hStd : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  have hEval (k : Fin j) : MemLp (fun x : Fin j → ℝ => x k) 2 nu := by
    have h : MemLp (fun x : ℝ => x) 2 (Measure.map (fun x : Fin j → ℝ => x k) nu) := by
      rw [hMarg]
      exact hStd
    exact h.comp_of_map (measurable_pi_apply k).aemeasurable
  have hInputMean (k : Fin j) : (∫ x : Fin j → ℝ, x k ∂nu) = 0 := by
    calc
      _ = ∫ x : ℝ, x ∂(Measure.map (fun x : Fin j → ℝ => x k) nu) :=
        (integral_map (μ := nu) (f := fun x : ℝ => x)
          (measurable_pi_apply k).aemeasurable
          (measurable_id : Measurable (fun x : ℝ => x)).aestronglyMeasurable).symm
      _ = _ := by rw [hMarg, integral_id_gaussianReal]
  have hLin (c : Fin j → ℝ) : MemLp (fun x : Fin j → ℝ => ∑ k, c k * x k) 2 nu := by
    apply memLp_finset_sum
    intro k _
    exact (hEval k).const_mul (c k)
  have hRow (z : ZSpace) (a : Fin i) : MemLp (fun y : Fin i → ℝ => y a) 2 (K z) := by
    rw [hK z]
    exact (memLp_map_measure_iff (measurable_pi_apply a).aestronglyMeasurable
      (hM z).aemeasurable).2 (hLin (A z a))
  have hMean (z : ZSpace) (a : Fin i) : (∫ y : Fin i → ℝ, y a ∂(K z)) = 0 := by
    rw [hK z, integral_map (hM z).aemeasurable (measurable_pi_apply a).aestronglyMeasurable]
    change (∫ x : Fin j → ℝ, ∑ k, A z a k * x k ∂nu) = 0
    rw [integral_finset_sum]
    · simp_rw [integral_const_mul, hInputMean, mul_zero, Finset.sum_const_zero]
    · intro k _
      exact ((hEval k).const_mul (A z a k)).integrable (by norm_num)
  have hPair (k l : Fin j) : (∫ x : Fin j → ℝ, x k * x l ∂nu) = if k = l then 1 else 0 := by
    by_cases he : k = l
    · subst l
      rw [if_pos rfl]
      have hStdSq : (∫ x : ℝ, x * x ∂(gaussianReal 0 1)) = 1 := by
        have hv := variance_def' (X := id) hStd
        rw [variance_id_gaussianReal] at hv
        simpa [pow_two, integral_id_gaussianReal] using hv.symm
      calc
        _ = ∫ x : ℝ, x * x ∂(Measure.map (fun x : Fin j → ℝ => x k) nu) :=
          (integral_map (measurable_pi_apply k).aemeasurable
            (by fun_prop : Measurable (fun x : ℝ => x * x)).aestronglyMeasurable).symm
        _ = _ := by rw [hMarg, hStdSq]
    · rw [if_neg he]
      have hpi : iIndepFun (fun (k : Fin j) (x : Fin j → ℝ) => x k) nu :=
        iIndepFun_pi (μ := fun _ : Fin j => gaussianReal 0 1) (X := fun _ => id)
          (fun _ => measurable_id.aemeasurable)
      have hprod := (hpi.indepFun he).integral_mul_eq_mul_integral
        (measurable_pi_apply k).aestronglyMeasurable (measurable_pi_apply l).aestronglyMeasurable
      simpa [hInputMean, Pi.mul_apply] using hprod
  refine ⟨K, hMarkov, hK, ?_, ?_, ?_, ?_⟩
  · intro z a
    letI : IsProbabilityMeasure (K z) := by
      rw [hK z]
      exact Measure.isProbabilityMeasure_map (hM z).aemeasurable
    exact ⟨(hRow z a).integrable (by norm_num), hMean z a⟩
  · intro z a b
    letI : IsProbabilityMeasure (K z) := by
      rw [hK z]
      exact Measure.isProbabilityMeasure_map (hM z).aemeasurable
    refine ⟨(hRow z a).integrable_mul (hRow z b), ?_⟩
    rw [covariance_eq_sub (hRow z a) (hRow z b), hMean z a, hMean z b, mul_zero, sub_zero]
    have hab : Measurable (fun y : Fin i → ℝ => y a * y b) := by fun_prop
    change (∫ y : Fin i → ℝ, y a * y b ∂(K z)) = _
    rw [hK z, integral_map (hM z).aemeasurable hab.aestronglyMeasurable, Matrix.mul_apply]
    let c : Fin j → ℝ := A z a
    let d : Fin j → ℝ := A z b
    change (∫ x : Fin j → ℝ, (∑ k, c k * x k) * (∑ l, d l * x l) ∂nu) = ∑ k, c k * d k
    have hterm (k l : Fin j) : Integrable (fun x : Fin j → ℝ => (c k * d l) * (x k * x l)) nu :=
      ((hEval k).integrable_mul (hEval l)).const_mul (c k * d l)
    have hinner (k : Fin j) :
        (∫ x : Fin j → ℝ, ∑ l, (c k * d l) * (x k * x l) ∂nu) = c k * d k := by
      rw [integral_finset_sum _ (fun l _ => hterm k l)]
      simp_rw [integral_const_mul, hPair]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hne
        simp [Ne.symm hne]
      · simp
    calc
      _ = ∫ x : Fin j → ℝ, ∑ k, ∑ l, (c k * d l) * (x k * x l) ∂nu := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = _ := by
        rw [integral_finset_sum]
        · simp_rw [hinner]
        · intro k _
          exact integrable_finset_sum _ (fun l _ => hterm k l)
  · intro z t
    let v := (A z)ᵀ *ᵥ t
    change (∫ y, Complex.exp (Complex.I * Complex.ofReal (dotProduct t y)) ∂(K z)) =
      Complex.ofReal (Real.exp (-(dotProduct v v) / 2))
    have ht : Measurable (fun y : Fin i → ℝ =>
        Complex.exp (Complex.I * Complex.ofReal (dotProduct t y))) := by
      unfold dotProduct
      fun_prop
    have hdot (x : Fin j → ℝ) : dotProduct t (A z *ᵥ x) = dotProduct v x := by
      rw [Matrix.dotProduct_mulVec]
      have hv := Matrix.vecMul_transpose ((A z)ᵀ) t
      simpa [v] using congrArg (fun w => dotProduct w x) hv
    have hprod (x : Fin j → ℝ) :
        Complex.exp (Complex.I * Complex.ofReal (dotProduct v x)) =
          ∏ k, Complex.exp (Complex.I * Complex.ofReal (v k * x k)) := by
      rw [dotProduct, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    have hchar (k : Fin j) :
        (∫ x : ℝ, Complex.exp (Complex.I * Complex.ofReal (v k * x))
          ∂(gaussianReal 0 1)) = Complex.exp (Complex.ofReal (-(v k * v k) / 2)) := by
      calc
        _ = charFun (gaussianReal 0 1) (v k) := by
          rw [charFun_apply_real]
          congr 1
          funext x
          rw [Complex.ofReal_mul]
          ring
        _ = _ := by
          rw [charFun_gaussianReal]
          push_cast
          ring_nf
    rw [hK z, integral_map (hM z).aemeasurable ht.aestronglyMeasurable]
    simp_rw [hdot, hprod]
    change (∫ x, ∏ k, Complex.exp (Complex.I * Complex.ofReal (v k * x k))
      ∂(Measure.pi fun _ : Fin j => gaussianReal 0 1)) = _
    rw [integral_fintype_prod_eq_prod (fun k x => Complex.exp (Complex.I * Complex.ofReal (v k * x)))]
    simp_rw [hchar]
    rw [← Complex.exp_sum, ← Complex.ofReal_sum, Complex.ofReal_exp, dotProduct,
      ← Finset.sum_div, Finset.sum_neg_distrib]
  · intro f h hf hh hb hd
    obtain ⟨C, hC⟩ := hb
    obtain ⟨D, hD⟩ := hd
    let G : ZSpace × (Fin j → ℝ) → ℝ := fun p => f p.1 * h (F p)
    have hG : Measurable G := by dsimp [G]; fun_prop
    have hLaw : Measure.map (fun ω => (Z ω, X ω)) μ = (Measure.map Z μ).prod nu := by
      rw [← hLawX]
      exact (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hX.aemeasurable).mp
        hIndep.symm
    letI : IsProbabilityMeasure (Measure.map Z μ) :=
      Measure.isProbabilityMeasure_map hZ.aemeasurable
    have hGI : Integrable G ((Measure.map Z μ).prod nu) := by
      apply Integrable.of_bound hG.aestronglyMeasurable (C * D)
      filter_upwards [] with p
      simpa only [G, Real.norm_eq_abs, abs_mul] using
        mul_le_mul (hC p.1) (hD (F p)) (abs_nonneg _) ((abs_nonneg _).trans (hC p.1))
    calc
      _ = ∫ p, G p ∂(Measure.map (fun ω => (Z ω, X ω)) μ) :=
        (integral_map (hZ.prodMk hX).aemeasurable hG.aestronglyMeasurable).symm
      _ = ∫ z, (∫ x, G (z, x) ∂nu) ∂(Measure.map Z μ) := by
        rw [hLaw, integral_prod G hGI]
      _ = _ := by
        congr 1
        funext z
        rw [hK z, integral_map (hM z).aemeasurable hh.aestronglyMeasurable]
        exact integral_const_mul (f z) (fun x => h (A z *ᵥ x))
  /- @proof-region region.target-node.session.7507bc95c75fa309 end -/

end Statlib.Imported

