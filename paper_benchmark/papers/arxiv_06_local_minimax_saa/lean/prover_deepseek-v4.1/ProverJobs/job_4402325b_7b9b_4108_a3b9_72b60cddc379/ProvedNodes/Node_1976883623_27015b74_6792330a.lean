import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem gaussian_vector_measure_coord_second_moments_27015b74 : ∀ (d : ℕ) (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_pd : Sigma.PosDef),
    IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma) ∧
      (∀ i : Fin d,
        MemLp (fun z : Vec d => z i) 2
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) Sigma)) ∧
      (∀ i j : Fin d,
        ∫ z : Vec d, z i * z j
          ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (0 : Vec d) Sigma) = Sigma i j) := by
  /- @proof-region region.target-node.session.9a83464b53299389 begin -/
  intro d Sigma hSigma_symm hSigma_pd
  have hcond : (((1 / 2 : ℝ)) • (Sigma + Sigma.transpose)).PosSemidef := by
    have hmat : (((1 / 2 : ℝ)) • (Sigma + Sigma.transpose)) = Sigma := by
      rw [hSigma_symm]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    rw [hmat]
    exact hSigma_pd.posSemidef
  have hpm : IsProbabilityMeasure
      (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
        (0 : Vec d) Sigma) := by
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [dif_pos hcond]
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  have hmem : ∀ i : Fin d,
      MemLp (fun z : Vec d => z i) 2
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma) := by
    intro i
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [dif_pos hcond]
    let A : Matrix (Fin d) (Fin d) ℝ := hcond.sqrt
    let μ0 : Measure (Vec d) :=
      Measure.pi (fun _ : Fin d => gaussianReal (0 : ℝ) (1 : NNReal))
    have hcoord : ∀ j : Fin d, MemLp (fun y : Vec d => y j) 2 μ0 := by
      intro j
      have hmap_eval : Measure.map (Function.eval j) μ0 = gaussianReal (0 : ℝ) (1 : NNReal) := by
        dsimp [μ0]
        rw [Measure.pi_map_eval]
        simp
      have hmem_id : MemLp (id : ℝ → ℝ) 2 (Measure.map (Function.eval j) μ0) := by
        rw [hmap_eval]
        exact ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)
      exact (MeasureTheory.memLp_map_measure_iff
        (f := Function.eval j) (g := id) (μ := μ0) (p := 2)
        measurable_id.aestronglyMeasurable (measurable_pi_apply j).aemeasurable).mp hmem_id
    have hsum : ∀ s : Finset (Fin d),
        MemLp (fun y : Vec d => ∑ j ∈ s, A i j * y j) 2 μ0 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simpa using (MeasureTheory.MemLp.zero (α := Vec d) (μ := μ0) (p := 2))
      | insert a s ha ih =>
          have h1 : MemLp (fun y : Vec d => A i a * y a) 2 μ0 :=
            (hcoord a).const_mul (A i a)
          have h2 : MemLp (fun y : Vec d => ∑ j ∈ s, A i j * y j) 2 μ0 := ih
          have h3 : MemLp
              (fun y : Vec d => A i a * y a + ∑ j ∈ s, A i j * y j) 2 μ0 :=
            h1.add h2
          simpa [Finset.sum_insert ha] using h3
    have hlin : MemLp (fun y : Vec d => (0 + A *ᵥ y) i) 2 μ0 := by
      have htot : MemLp (fun y : Vec d => ∑ j, A i j * y j) 2 μ0 := by
        simpa using hsum Finset.univ
      simpa [Matrix.mulVec, dotProduct] using htot
    exact (MeasureTheory.memLp_map_measure_iff
      (f := fun y : Vec d => 0 + A *ᵥ y)
      (g := fun z : Vec d => z i)
      (μ := μ0) (p := 2)
      (measurable_pi_apply i).aestronglyMeasurable
      (by fun_prop : AEMeasurable (fun y : Vec d => 0 + A *ᵥ y) μ0)).mpr (by
        simpa [Function.comp_def] using hlin)
  have hsec : ∀ i j : Fin d,
      ∫ z : Vec d, z i * z j
        ∂(Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma) = Sigma i j := by
    intro i j
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [dif_pos hcond]
    have hdpos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    let A : Matrix (Fin d) (Fin d) ℝ := hcond.sqrt
    let μ0 : Measure (Vec d) :=
      Measure.pi (fun _ : Fin d => gaussianReal (0 : ℝ) (1 : NNReal))
    have hCGid : Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
        (id : Vec d → Vec d) (1 : Matrix (Fin d) (Fin d) ℝ) := by
      have h1 :=
        Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector_isCenteredGaussianVector
          hdpos (1 : Matrix (Fin d) (Fin d) ℝ) Matrix.PosSemidef.one
      have hcanon :=
        Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.identity_canonicalGaussianVector d
      simpa [hcanon] using h1
    have hCGid' : Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector
        μ0 (id : Vec d → Vec d) (1 : Matrix (Fin d) (Fin d) ℝ) := by
      simpa [μ0, Statlib.StatFoundation.RandomVariable.Gaussian.standardPi] using hCGid
    have hsq_gaussian : ∀ v : NNReal,
        ∫ t : ℝ, t ^ 2 ∂gaussianReal (0 : ℝ) v = (v : ℝ) := by
      intro v
      have hmean : ∫ t : ℝ, id t ∂gaussianReal (0 : ℝ) v = 0 := by
        simpa using ProbabilityTheory.integral_id_gaussianReal (μ := (0 : ℝ)) (v := v)
      have hv := ProbabilityTheory.variance_of_integral_eq_zero
        (X := id) (μ := gaussianReal (0 : ℝ) v) measurable_id.aemeasurable hmean
      calc
        ∫ t : ℝ, t ^ 2 ∂gaussianReal (0 : ℝ) v
            = ∫ t : ℝ, (id t) ^ 2 ∂gaussianReal (0 : ℝ) v := by simp
        _ = Var[id; gaussianReal (0 : ℝ) v] := hv.symm
        _ = (v : ℝ) := by
          simpa using ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ)) (v := v)
    have second_linear : ∀ u : Fin d → ℝ,
        ∫ y : Vec d, (∑ k, u k * y k) ^ 2 ∂μ0 = ∑ k, (u k) ^ 2 := by
      intro u
      let L : Vec d → ℝ := fun y => ∑ k, u k * y k
      have hmap_u :=
        Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector.map_linearCombination
          μ0 id (1 : Matrix (Fin d) (Fin d) ℝ) hCGid' Matrix.PosSemidef.one u
      have hchange :
          ∫ y : Vec d, (L y) ^ 2 ∂μ0 =
            ∫ t : ℝ, t ^ 2 ∂(Measure.map L μ0) := by
        symm
        exact MeasureTheory.integral_map
          (by fun_prop : AEMeasurable L μ0)
          (by fun_prop : Measurable (fun t : ℝ => t ^ 2)).aestronglyMeasurable
      dsimp [L] at hchange
      dsimp at hmap_u
      rw [hmap_u, hsq_gaussian] at hchange
      have hR :
          (∑ k, ∑ l, u k * (1 : Matrix (Fin d) (Fin d) ℝ) k l * u l) =
            ∑ k, (u k) ^ 2 := by
        simp [Matrix.one_apply, sq]
      simpa [L, hR] using hchange
    have hmap_measure :
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
          (0 : Vec d) Sigma = Measure.map (fun y : Vec d => 0 + A *ᵥ y) μ0 := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [dif_pos hcond]
    have hφ_ae : AEMeasurable (fun y : Vec d => 0 + A *ᵥ y) μ0 := by fun_prop
    have hφ_coord_mem : ∀ k : Fin d,
        MemLp (fun y : Vec d => (0 + A *ᵥ y) k) 2 μ0 := by
      intro k
      have hg := hmem k
      rw [hmap_measure] at hg
      exact (MeasureTheory.memLp_map_measure_iff
        (f := fun y : Vec d => 0 + A *ᵥ y) (g := fun z : Vec d => z k)
        (μ := μ0) (p := 2)
        (measurable_pi_apply k).aestronglyMeasurable hφ_ae).mp hg
    change ∫ z : Vec d, z i * z j
      ∂(Measure.map (fun y : Vec d => 0 + A *ᵥ y) μ0) = Sigma i j
    rw [MeasureTheory.integral_map hφ_ae
      ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable]
    change ∫ y : Vec d, (0 + A *ᵥ y) i * (0 + A *ᵥ y) j ∂μ0 = Sigma i j
    let ui : Fin d → ℝ := fun k => A i k
    let uj : Fin d → ℝ := fun k => A j k
    let Li : Vec d → ℝ := fun y => ∑ k, ui k * y k
    let Lj : Vec d → ℝ := fun y => ∑ k, uj k * y k
    have hLi_eq_phi : (fun y : Vec d => (0 + A *ᵥ y) i) = Li := by
      funext y
      simp [Li, ui, Matrix.mulVec, dotProduct]
    have hLj_eq_phi : (fun y : Vec d => (0 + A *ᵥ y) j) = Lj := by
      funext y
      simp [Lj, uj, Matrix.mulVec, dotProduct]
    have hprod_eq :
        (fun y : Vec d => (0 + A *ᵥ y) i * (0 + A *ᵥ y) j) =
          (fun y : Vec d => Li y * Lj y) := by
      funext y
      simp [Li, Lj, ui, uj, Matrix.mulVec, dotProduct]
    rw [hprod_eq]
    have hLi_mem : MemLp Li 2 μ0 := by
      rw [← hLi_eq_phi]
      exact hφ_coord_mem i
    have hLj_mem : MemLp Lj 2 μ0 := by
      rw [← hLj_eq_phi]
      exact hφ_coord_mem j
    have hLadd :
        (fun y : Vec d => ∑ k, (ui k + uj k) * y k) =
          (fun y : Vec d => Li y + Lj y) := by
      funext y
      simp [Li, Lj, add_mul, Finset.sum_add_distrib]
    have h2i : ∫ y : Vec d, Li y ^ 2 ∂μ0 = ∑ k, (ui k) ^ 2 := by
      simpa [Li] using second_linear ui
    have h2j : ∫ y : Vec d, Lj y ^ 2 ∂μ0 = ∑ k, (uj k) ^ 2 := by
      simpa [Lj] using second_linear uj
    have h2s : ∫ y : Vec d, (Li y + Lj y) ^ 2 ∂μ0 =
        ∑ k, (ui k + uj k) ^ 2 := by
      have hLadd_sq :
          (fun y : Vec d => (∑ k, (ui k + uj k) * y k) ^ 2) =
            (fun y : Vec d => (Li y + Lj y) ^ 2) := by
        funext y
        rw [show (∑ k, (ui k + uj k) * y k) = Li y + Lj y from congrFun hLadd y]
      simpa only [hLadd_sq] using second_linear (fun k => ui k + uj k)
    have hS_mem : MemLp (fun y : Vec d => Li y + Lj y) 2 μ0 :=
      hLi_mem.add hLj_mem
    have hsumsq : Integrable (fun y : Vec d => (Li y + Lj y) ^ 2) μ0 :=
      hS_mem.integrable_sq
    have hLisq : Integrable (fun y : Vec d => Li y ^ 2) μ0 :=
      hLi_mem.integrable_sq
    have hLjsq : Integrable (fun y : Vec d => Lj y ^ 2) μ0 :=
      hLj_mem.integrable_sq
    have hcross_pointwise :
        (fun y : Vec d => Li y * Lj y) =
          (fun y : Vec d => (2 : ℝ)⁻¹ *
            ((Li y + Lj y) ^ 2 - Li y ^ 2 - Lj y ^ 2)) := by
      funext y
      ring
    have hcross : ∫ y : Vec d, Li y * Lj y ∂μ0 = ∑ k, ui k * uj k := by
      calc
        ∫ y : Vec d, Li y * Lj y ∂μ0
            = ∫ y : Vec d, (2 : ℝ)⁻¹ *
                ((Li y + Lj y) ^ 2 - Li y ^ 2 - Lj y ^ 2) ∂μ0 := by
              rw [hcross_pointwise]
        _ = (2 : ℝ)⁻¹ * ∫ y : Vec d,
                ((Li y + Lj y) ^ 2 - Li y ^ 2 - Lj y ^ 2) ∂μ0 := by
              rw [MeasureTheory.integral_const_mul]
        _ = (2 : ℝ)⁻¹ * (∫ y : Vec d, (Li y + Lj y) ^ 2 ∂μ0
              - ∫ y : Vec d, Li y ^ 2 ∂μ0 - ∫ y : Vec d, Lj y ^ 2 ∂μ0) := by
              have hsub_inner :
                  ∫ y : Vec d, ((Li y + Lj y) ^ 2 - Li y ^ 2) ∂μ0 =
                    ∫ y : Vec d, (Li y + Lj y) ^ 2 ∂μ0
                      - ∫ y : Vec d, Li y ^ 2 ∂μ0 :=
                MeasureTheory.integral_sub (f := fun y => (Li y + Lj y) ^ 2)
                  (g := fun y => Li y ^ 2) hsumsq hLisq
              have hsub_outer :
                  ∫ y : Vec d, ((Li y + Lj y) ^ 2 - Li y ^ 2 - Lj y ^ 2) ∂μ0 =
                    ∫ y : Vec d, ((Li y + Lj y) ^ 2 - Li y ^ 2) ∂μ0
                      - ∫ y : Vec d, Lj y ^ 2 ∂μ0 :=
                MeasureTheory.integral_sub
                  (f := fun y => (Li y + Lj y) ^ 2 - Li y ^ 2)
                  (g := fun y => Lj y ^ 2) (hsumsq.sub hLisq) hLjsq
              rw [hsub_outer, hsub_inner]
        _ = ∑ k, ui k * uj k := by
              rw [h2s, h2i, h2j]
              have hdiff_sum :
                  (∑ k, (ui k + uj k) ^ 2) - ∑ k, (ui k) ^ 2 - ∑ k, (uj k) ^ 2 =
                    (2 : ℝ) * ∑ k, ui k * uj k := by
                rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
                calc
                  ∑ k, ((ui k + uj k) ^ 2 - (ui k) ^ 2 - (uj k) ^ 2)
                      = ∑ k, (2 : ℝ) * (ui k * uj k) := by
                        exact Finset.sum_congr rfl (fun k _ => by ring)
                  _ = (2 : ℝ) * ∑ k, ui k * uj k := by
                        rw [Finset.mul_sum]
              rw [hdiff_sum]
              ring
    rw [hcross]
    let U : Matrix (Fin d) (Fin d) ℝ :=
      ↑(hcond.isHermitian.eigenvectorUnitary)
    let D : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.diagonal ((fun x : ℝ => Real.sqrt x) ∘ hcond.isHermitian.eigenvalues)
    have hAformula : A = U * D * star U := by
      simp [A, U, D, Matrix.PosSemidef.sqrt]
    have hM_decomp :
        ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) =
          U * Matrix.diagonal (hcond.isHermitian.eigenvalues) * star U := by
      have hs := hcond.isHermitian.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut, Function.comp_def] using hs
    have hAsq : A * A.transpose = Sigma := by
      have hUright : U * star U = 1 := by
        simp [U]
      have hUleft : star U * U = 1 := by
        simp [U]
      have hDstar : star D = D := by
        change D.conjTranspose = D
        rw [Matrix.conjTranspose_eq_transpose_of_trivial]
        simp [D]
      have hDmul : D * D =
          Matrix.diagonal (hcond.isHermitian.eigenvalues) := by
        ext k l
        by_cases hkl : k = l
        · subst l
          simp [D, Matrix.mul_apply, Matrix.diagonal]
          simpa [pow_two] using Real.sq_sqrt (hcond.eigenvalues_nonneg k)
        · simp [D, Matrix.mul_apply, Matrix.diagonal, hkl]
      have hstarA : star A = A := by
        calc
          star A = star (U * D * star U) := by rw [hAformula]
          _ = U * D * star U := by simp [hDstar, Matrix.mul_assoc]
          _ = A := hAformula.symm
      have hAT : A.transpose = A := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hstarA
      have hA2 : A * A =
          U * Matrix.diagonal (hcond.isHermitian.eigenvalues) * star U := by
        rw [hAformula]
        calc
          (U * D * star U) * (U * D * star U)
              = U * (D * (star U * (U * (D * star U)))) := by
                  simp only [Matrix.mul_assoc]
          _ = U * (D * ((star U * U) * (D * star U))) := by
                  rw [← Matrix.mul_assoc (star U) U]
          _ = U * (D * (1 * (D * star U))) := by rw [hUleft]
          _ = U * (D * (D * star U)) := by simp
          _ = U * ((D * D) * star U) := by
                  rw [← Matrix.mul_assoc D D (star U)]
          _ = U * (Matrix.diagonal (hcond.isHermitian.eigenvalues) * star U) := by
                  rw [hDmul]
          _ = U * Matrix.diagonal (hcond.isHermitian.eigenvalues) * star U := by
                  rw [Matrix.mul_assoc]
      have hmat' : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) = Sigma := by
        rw [hSigma_symm]
        ext k l
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        ring
      calc
        A * A.transpose = A * A := by rw [hAT]
        _ = U * Matrix.diagonal (hcond.isHermitian.eigenvalues) * star U := hA2
        _ = ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) := hM_decomp.symm
        _ = Sigma := hmat'
    have hrow : (∑ k, ui k * uj k) = (A * A.transpose) i j := by
      simp [ui, uj, Matrix.mul_apply]
    rw [hrow, hAsq]
  exact ⟨hpm, hmem, hsec⟩
  /- @proof-region region.target-node.session.9a83464b53299389 end -/

end Statlib.Imported

