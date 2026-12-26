import Lean
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Vocabulary
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Base
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.ProvedNodes.Node_1328900879_9db3404a_e2b279d7
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.ProvedNodes.Node_1965790790_fce7edaa_f7cf2e07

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
theorem projected_wishart_localization_79a90396 : ∀ {Ω ZSpace : Type*} [MeasurableSpace Ω] [MeasurableSpace ZSpace]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n)
    (Z : Ω → ZSpace) (A : Set ZSpace)
    (P : ZSpace → Matrix (Fin n) (Fin n) ℝ)
    (hZ : Measurable Z) (hA : MeasurableSet A) (hP : Measurable P)
    (hProjector : ∀ z : ZSpace, z ∈ A →
      (P z)ᵀ = P z ∧ P z * P z = P z ∧ (P z).rank = r)
    (E : Ω → Matrix (Fin n) (Fin p) ℝ) (hE : Measurable E)
    (hIndep : IndepFun E Z μ)
    (hCoords : iIndepFun (fun (ij : Fin n × Fin p) (ω : Ω) => E ω ij.1 ij.2) μ)
    (hGaussian : ∀ (i : Fin n) (j : Fin p),
      Measure.map (fun ω : Ω => E ω i j) μ = gaussianReal 0 1),
    let S : Ω → Matrix (Fin p) (Fin p) ℝ := fun ω =>
      let projected := P (Z ω) * E ω
      (r : ℝ)⁻¹ • (projectedᵀ * projected)
    let nu : Measure (Matrix (Fin p) (Fin p) ℝ) :=
      Measure.map
        (fun x : Fin r × Fin p → ℝ =>
          let L : Matrix (Fin r) (Fin p) ℝ := fun i j => x (i, j)
          (r : ℝ)⁻¹ • (Lᵀ * L))
        (Measure.pi (fun _ : Fin r × Fin p => gaussianReal 0 1))
    ∀ (J : Set ZSpace) (C : Set (Matrix (Fin p) (Fin p) ℝ)),
      MeasurableSet J → MeasurableSet C →
      μ {ω : Ω | S ω ∈ C ∧ Z ω ∈ J ∩ A} =
        μ {ω : Ω | Z ω ∈ J ∩ A} * nu C := by
  /- @proof-region region.target-node.session.6b77c5ef2aac74fb begin -/
  classical
  intro Ω ZSpace mΩ mZ μ hμ n p r hr hrn Z A P hZ hA hP hProjector E hE hIndep hCoords hGaussian S nu J C hJ hC
  let G : Matrix (Fin r) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ :=
    fun L => (r : ℝ)⁻¹ • (Lᵀ * L)
  let T : Matrix (Fin n) (Fin p) ℝ × ZSpace → Matrix (Fin p) (Fin p) ℝ :=
    fun q => (r : ℝ)⁻¹ • (((P q.2) * q.1)ᵀ * ((P q.2) * q.1))
  let D : Set (Matrix (Fin n) (Fin p) ℝ × ZSpace) := T ⁻¹' C ∩ Prod.snd ⁻¹' (J ∩ A)
  have hT : Measurable T := by
    have mp : Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × ZSpace => P q.2) :=
      hP.comp measurable_snd
    have me : Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × ZSpace => q.1) := measurable_fst
    have mq : ∀ i j, Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × ZSpace => (P q.2 * q.1) i j) := by
      intro i j
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ (fun k _ =>
        ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp mp)).mul
        ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp me)))
    refine measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun j => ?_))
    simp only [T, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
    exact (Finset.measurable_sum _ (fun k _ => (mq k i).mul (mq k j))).const_mul _
  have hD : MeasurableSet D := (hT hC).inter (measurable_snd (hJ.inter hA))
  let X : Ω → (Fin n × Fin p → ℝ) := fun ω ij => E ω ij.1 ij.2
  let Lₙ : (Fin n × Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ := fun x i j => x (i,j)
  have hxcoord (ij : Fin n × Fin p) : Measurable (fun ω => E ω ij.1 ij.2) :=
    (measurable_pi_apply ij.2).comp ((measurable_pi_apply ij.1).comp hE)
  have hX : Measurable X := measurable_pi_iff.mpr hxcoord
  have hLₙ : Measurable Lₙ :=
    measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun j => measurable_pi_apply (i,j)))
  have hLawX : Measure.map X μ = Measure.pi (fun _ : Fin n × Fin p => gaussianReal 0 1) := by
    have hh := (iIndepFun_iff_map_fun_eq_pi_map (fun ij => (hxcoord ij).aemeasurable)).mp hCoords
    have hg (ij : Fin n × Fin p) := hGaussian ij.1 ij.2
    simpa only [X, hg] using hh
  let Lᵣ : (Fin r × Fin p → ℝ) → Matrix (Fin r) (Fin p) ℝ := fun x i j => x (i,j)
  have hLᵣ : Measurable Lᵣ :=
    measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun j => measurable_pi_apply (i,j)))
  have hG : Measurable G := by
    refine measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun j => ?_))
    simp only [G, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
    have he (k : Fin r) (l : Fin p) : Measurable (fun x : Matrix (Fin r) (Fin p) ℝ => x k l) :=
      (measurable_pi_apply l).comp (measurable_pi_apply k)
    exact (Finset.measurable_sum _ (fun k _ => (he k i).mul (he k j))).const_mul _
  have hSlice : ∀ z ∈ A, (Measure.map E μ) ((T ∘ (fun x => (x,z))) ⁻¹' C) = nu C := by
    intro z hz
    obtain ⟨hs, hi, hrank⟩ := hProjector z hz
    obtain ⟨U, hUU, hUQ⟩ := symmetric_idempotent_orthonormal_factor_9db3404a n r (P z) hs hi hrank
    let B : Matrix (Fin r × Fin p) (Fin n × Fin p) ℝ :=
      fun a b => if a.2 = b.2 then U b.1 a.1 else 0
    have hB (x : Fin n × Fin p → ℝ) : Lᵣ (B *ᵥ x) = Uᵀ * Lₙ x := by
      ext i j
      change (∑ b : Fin n × Fin p, (if j = b.2 then U b.1 i else 0) * x b) = _
      rw [Fintype.sum_prod_type, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rfl
    have hBB : B * Bᵀ = 1 := by
      ext a b
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hinner (k : Fin n) :
          (∑ j : Fin p, B a (k,j) * Bᵀ (k,j) b) =
          if a.2 = b.2 then U k a.1 * U k b.1 else 0 := by
        simp only [B, Matrix.transpose_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, if_true]
        by_cases h : a.2 = b.2 <;> simp [h, eq_comm]
      simp_rw [hinner]
      by_cases h : a.2 = b.2
      · simp only [h, if_true]
        have hh := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => M a.1 b.1) hUU
        change (Uᵀ * U) a.1 b.1 = (1 : Matrix (Fin r) (Fin r) ℝ) a.1 b.1 at hh
        rw [Matrix.mul_apply] at hh
        simpa [Matrix.one_apply, Prod.ext_iff, h] using hh
      · simp [h, Matrix.one_apply, Prod.ext_iff]
    have hGram (x : Matrix (Fin n) (Fin p) ℝ) : T (x,z) = G (Uᵀ * x) := by
      change (r : ℝ)⁻¹ • ((P z * x)ᵀ * (P z * x)) =
        (r : ℝ)⁻¹ • ((Uᵀ * x)ᵀ * (Uᵀ * x))
      congr 1
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hs]
      calc
        (xᵀ * P z) * (P z * x) = xᵀ * (P z * P z) * x := by simp only [Matrix.mul_assoc]
        _ = xᵀ * (U * Uᵀ) * x := by rw [hi, hUQ]
        _ = (xᵀ * U) * (Uᵀ * x) := by simp only [Matrix.mul_assoc]
    let F : (Fin n × Fin p → ℝ) → (Fin r × Fin p → ℝ) := fun x => B *ᵥ x
    have hF : Measurable F := by
      refine measurable_pi_iff.mpr (fun a => ?_)
      change Measurable (fun x : Fin n × Fin p → ℝ => ∑ b, B a b * x b)
      exact Finset.measurable_sum _ (fun b _ =>
        (show Measurable (fun x : Fin n × Fin p → ℝ => x b) from measurable_pi_apply b).const_mul (B a b))
    have hOut : Measure.map F (Measure.pi (fun _ : Fin n × Fin p => gaussianReal 0 1)) =
        Measure.pi (fun _ : Fin r × Fin p => gaussianReal 0 1) := by
      have hCF {ι : Type} [Fintype ι] (t : ι → ℝ) :
          (∫ x : ι → ℝ, Complex.exp (Complex.ofReal (dotProduct t x) * Complex.I)
            ∂(Measure.pi (fun _ : ι => gaussianReal 0 1))) =
          Complex.ofReal (Real.exp (-(dotProduct t t) / 2)) := by
        have hexp (x : ι → ℝ) : Complex.exp (Complex.ofReal (dotProduct t x) * Complex.I) =
            ∏ k, Complex.exp (Complex.ofReal (t k * x k) * Complex.I) := by
          rw [dotProduct, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
        have hc (k : ι) :
            (∫ x : ℝ, Complex.exp (Complex.ofReal (t k * x) * Complex.I) ∂(gaussianReal 0 1)) =
            Complex.exp (Complex.ofReal (-(t k * t k) / 2)) := by
          calc
            _ = charFun (gaussianReal 0 1) (t k) := by
              rw [charFun_apply_real]
              simp only [Complex.ofReal_mul]
            _ = _ := by
              rw [charFun_gaussianReal]
              push_cast
              ring_nf
        simp_rw [hexp]
        rw [integral_fintype_prod_eq_prod (fun k x => Complex.exp (Complex.ofReal (t k * x) * Complex.I))]
        simp_rw [hc]
        rw [← Complex.exp_sum, ← Complex.ofReal_sum, Complex.ofReal_exp, dotProduct,
          ← Finset.sum_div, Finset.sum_neg_distrib]
      letI : IsProbabilityMeasure (Measure.map F (Measure.pi (fun _ : Fin n × Fin p => gaussianReal 0 1))) :=
        Measure.isProbabilityMeasure_map hF.aemeasurable
      apply Measure.ext_of_charFunDual
      funext L
      let t : Fin r × Fin p → ℝ := fun a => L ((Pi.basisFun ℝ (Fin r × Fin p)) a)
      have ht (y : Fin r × Fin p → ℝ) : L y = dotProduct t y := by
        have hh := congrArg (fun x : Fin r × Fin p → ℝ => L x)
          ((Pi.basisFun ℝ (Fin r × Fin p)).sum_repr y)
        dsimp only at hh
        simpa only [Pi.basisFun_repr, map_sum, ContinuousLinearMap.map_smul,
          smul_eq_mul, mul_comm, dotProduct, t] using hh.symm
      let v := Bᵀ *ᵥ t
      have hd (x : Fin n × Fin p → ℝ) : dotProduct t (F x) = dotProduct v x := by
        change dotProduct t (B *ᵥ x) = dotProduct (Bᵀ *ᵥ t) x
        have hb := Matrix.vecMul_transpose Bᵀ t
        rw [Matrix.transpose_transpose] at hb
        rw [Matrix.dotProduct_mulVec, hb]
      have hn : dotProduct v v = dotProduct t t := by
        change dotProduct v (Bᵀ *ᵥ t) = dotProduct t t
        have hb : B *ᵥ v = t := by
          dsimp [v]
          rw [Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hb]
      have hm : Measurable (fun y : Fin r × Fin p → ℝ =>
          Complex.exp (Complex.ofReal (L y) * Complex.I)) :=
        Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp L.measurable).mul measurable_const)
      rw [charFunDual_apply, charFunDual_apply, integral_map hF.aemeasurable hm.aestronglyMeasurable]
      simp only [Function.comp_apply, ht, hd, hCF, hn]
    have hIn : Measure.map Lₙ (Measure.pi (fun _ : Fin n × Fin p => gaussianReal 0 1)) =
        Measure.map E μ := by
      rw [← hLawX, Measure.map_map hLₙ hX]
      rfl
    have hsec : Measurable (T ∘ (fun x : Matrix (Fin n) (Fin p) ℝ => (x,z))) :=
      hT.comp (measurable_id.prodMk measurable_const)
    have hfEq : (T ∘ (fun x => (x,z))) ∘ Lₙ = (G ∘ Lᵣ) ∘ F := by
      funext x
      exact (hGram (Lₙ x)).trans (congrArg G (hB x).symm)
    rw [← hIn, ← Measure.map_apply hsec hC, Measure.map_map hsec hLₙ, hfEq,
      ← Measure.map_map (hG.comp hLᵣ) hF, hOut]
    rfl
  have hJoint := (indepFun_iff_map_prod_eq_prod_map_map hE.aemeasurable hZ.aemeasurable).mp hIndep
  have hmEZ : Measurable (fun ω => (E ω, Z ω)) := hE.prodMk hZ
  haveI : IsProbabilityMeasure (Measure.map E μ) := Measure.isProbabilityMeasure_map hE.aemeasurable
  haveI : IsProbabilityMeasure (Measure.map Z μ) := Measure.isProbabilityMeasure_map hZ.aemeasurable
  calc
    _ = (Measure.map (fun ω => (E ω, Z ω)) μ) D := (Measure.map_apply hmEZ hD).symm
    _ = ∫⁻ z, (Measure.map E μ) ((fun x => (x, z)) ⁻¹' D) ∂(Measure.map Z μ) := by
      rw [hJoint, Measure.prod_apply_symm hD]
    _ = ∫⁻ z, (J ∩ A).indicator (fun _ => nu C) z ∂(Measure.map Z μ) := by
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ J ∩ A
      · rw [Set.indicator_of_mem hz, ← hSlice z hz.2]
        congr 1
        ext x
        change (T (x, z) ∈ C ∧ z ∈ J ∩ A) ↔ T (x,z) ∈ C
        simp [hz]
      · simp only [Set.indicator, hz, if_false]
        have he : (fun x : Matrix (Fin n) (Fin p) ℝ => (x, z)) ⁻¹' D = ∅ := by
          ext x
          change (T (x, z) ∈ C ∧ z ∈ J ∩ A) ↔ False
          simp [hz]
        rw [he, measure_empty]
    _ = _ := by
      rw [lintegral_indicator (hJ.inter hA), setLIntegral_const,
        Measure.map_apply hZ (hJ.inter hA), mul_comm]
      rfl
  /- @proof-region region.target-node.session.6b77c5ef2aac74fb end -/

end Statlib.Imported

