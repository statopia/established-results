import Lean
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Vocabulary
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Base
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.ProvedNodes.Node_1946988433_def9f3ba_d34a4350
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.ProvedNodes.Node_2437510390_00d546a9_e5ee4328
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.ProvedNodes.Node_3453663821_a75825c1_77e10ac4
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.ExternalNodes.Node_3c4c1ddc444c40938c9e

namespace PaperProofTasks.job_5f172dc9_269f_4568_a810_1a6f1ff3928b




run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem finite_fourth_truncation_positive_limits_d0dc4ba8 : ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (σ : ℝ) (hσ : 0 < σ)
    (ε : ℕ → ℕ → Ω → ℝ)
    (hε_meas : ∀ p : UpperTriIndex, Measurable (upperTriX ε p))
    (hε_indep : ProbabilityTheory.iIndepFun
      (fun p : UpperTriIndex => upperTriX ε p) μ)
    (hε_ident : ∀ p : UpperTriIndex,
      ProbabilityTheory.IdentDistrib (upperTriX ε p)
        (upperTriX ε ⟨(0, 1), by norm_num⟩) μ μ)
    (hε_memLp : ∀ p : UpperTriIndex,
      MeasureTheory.MemLp (upperTriX ε p) (4 : ENNReal) μ)
    (hε_mean : ∀ p : UpperTriIndex, ∫ ω, upperTriX ε p ω ∂μ = 0)
    (hε_second : ∀ p : UpperTriIndex, ∫ ω, (upperTriX ε p ω) ^ 2 ∂μ = σ ^ 2)
    (r : ℕ) (θ : Fin r → ℝ)
    (hθ_pos : ∀ j : Fin r, 0 < θ j)
    (hθ_anti : Antitone θ)
    (u v : (n : ℕ) → Fin r → Fin n → ℝ)
    (h_ortho : ∀ n : ℕ, 2 * r ≤ n → IsOrthonormalPair (u n) (v n)),
    ∀ᵐ ω ∂μ,
      (∀ j : ℕ, 1 ≤ j → j ≤ supercriticalCount σ θ →
        Tendsto (fun n => matrixEigenvalueProcess θ u v ε n j ω) atTop
          (𝓝 (thetaAt θ j + σ ^ 2 / thetaAt θ j))) ∧
      (∀ k : ℕ, 1 ≤ k →
        Tendsto
          (fun n => matrixEigenvalueProcess θ u v ε n (supercriticalCount σ θ + k) ω)
          atTop (𝓝 (2 * σ))) := by
  /- @proof-region region.target-node.session.899624dba5ef5b5f begin -/
  intro Ω _ μ _ σ hσ ε hε_meas hε_indep hε_ident hε_memLp hε_mean hε_second r θ hθ_pos hθ_anti u v h_ortho
  obtain ⟨L0, hL0_s, hL0_props, htau, hnoise⟩ :=
    PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.paper_60816a0e092e4629ad52d77e8fde58da
      σ hσ ε hε_meas hε_indep hε_ident hε_memLp hε_mean hε_second
  let η : ℕ → ℕ → ℕ → Ω → ℝ := fun L i j ω =>
    (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L i j ω) / σ
  have htr_meas : ∀ (L : ℕ) (p : UpperTriIndex), Measurable (upperTriX (η L) p) := by
    intro L p
    have hεp : Measurable (fun ω => ε p.1.1 p.1.2 ω) := hε_meas p
    simp only [upperTriX, η]
    unfold PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray
    unfold PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.epsScaled
    unfold PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.epsHat
    unfold PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncBasis
    have hif : Measurable (fun ω =>
        if |ε p.1.1 p.1.2 ω| ≤ (L : ℝ) then ε p.1.1 p.1.2 ω else 0) := by
      refine Measurable.ite ?_ hεp measurable_const
      exact measurableSet_le hεp.abs measurable_const
    have hmain : Measurable (fun ω =>
        σ / PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.sL μ ε L *
          ((if |ε p.1.1 p.1.2 ω| ≤ (L : ℝ) then ε p.1.1 p.1.2 ω else 0) -
            PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncMean μ ε L) / σ) := by
      exact ((measurable_const.mul (hif.sub measurable_const)).div_const σ)
    exact hmain
  have hnorm_props : ∀ L : ℕ, L0 ≤ L →
      iIndepFun (fun p : UpperTriIndex => upperTriX (η L) p) μ ∧
      (∀ p : UpperTriIndex,
        IdentDistrib (upperTriX (η L) p)
          (upperTriX (η L) ⟨(0, 1), by norm_num⟩) μ μ) ∧
      (∀ (p : UpperTriIndex) (m : ℕ), 1 ≤ m →
        MemLp (upperTriX (η L) p) (m : ENNReal) μ) ∧
      (∀ p : UpperTriIndex, ∫ ω, upperTriX (η L) p ω ∂μ = 0) ∧
      (∀ p : UpperTriIndex, ∫ ω, (upperTriX (η L) p ω) ^ 2 ∂μ = (1 : ℝ)) := by
    intro L hL
    rcases hL0_props L hL with ⟨hind, hident, ⟨B, hB0, hbound⟩, hmean, hsecond⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hcomp := hind.comp (fun _ : UpperTriIndex => fun x : ℝ => x / σ)
        (fun _ => measurable_id.div_const σ)
      simpa only [Function.comp_def, upperTriX, η] using hcomp
    · intro p
      have hcomp := hident p |>.comp (show Measurable (fun x : ℝ => x / σ) from measurable_id.div_const σ)
      simpa only [Function.comp_def, upperTriX, η] using hcomp
    · intro p m hm
      refine MeasureTheory.MemLp.of_bound (htr_meas L p).aestronglyMeasurable (B / σ) ?_
      refine Filter.Eventually.of_forall fun ω => ?_
      change ‖upperTriX (η L) p ω‖ ≤ B / σ
      simp only [upperTriX, η]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hσ]
      exact div_le_div_of_nonneg_right (hbound p ω) (le_of_lt hσ)
    · intro p
      simp only [upperTriX, η]
      have hm : ∫ ω, PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L p.1.1 p.1.2 ω ∂μ = 0 := hmean p
      rw [MeasureTheory.integral_div, hm, zero_div]
    · intro p
      simp only [upperTriX, η]
      have h1 : (fun ω => (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L p.1.1 p.1.2 ω / σ) ^ 2) =
          fun ω => (σ ^ 2)⁻¹ * (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L p.1.1 p.1.2 ω) ^ 2 := by
        funext ω
        ring
      have hs : ∫ ω, (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L p.1.1 p.1.2 ω) ^ 2 ∂μ = σ ^ 2 := hsecond p
      rw [h1, MeasureTheory.integral_const_mul, hs]
      field_simp [hσ.ne']
  let τ : Fin r → ℝ := fun j => θ j / σ
  have hτ_pos : ∀ j : Fin r, 0 < τ j := by
    intro j
    exact div_pos (hθ_pos j) hσ
  have hτ_anti : Antitone τ := by
    intro a b hab
    exact div_le_div_of_nonneg_right (hθ_anti hab) (le_of_lt hσ)
  have hcount : supercriticalCount (1 : ℝ) τ = supercriticalCount σ θ := by
    classical
    unfold supercriticalCount
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, τ]
    rw [lt_div_iff₀ hσ]
    norm_num
  have hout : ∀ L : ℕ, L0 ≤ L → ∀ᵐ ω ∂μ,
      (∀ j : ℕ, 1 ≤ j → j ≤ supercriticalCount (1 : ℝ) τ →
        Tendsto (fun n => matrixEigenvalueProcess τ u v (η L) n j ω) atTop
          (𝓝 (thetaAt τ j + (thetaAt τ j)⁻¹))) ∧
      (∀ ε' : ℝ, 0 < ε' →
        ∀ᶠ n in Filter.atTop,
          supercriticalCount (1 : ℝ) τ + 1 ≤ n ∧
            matrixEigenvalueProcess τ u v (η L) n
              (supercriticalCount (1 : ℝ) τ + 1) ω ≤ 2 + ε') := by
    intro L hL
    rcases hnorm_props L hL with ⟨hind, hident, hmem, hmean, hsecond⟩
    exact all_moments_outliers_and_bulk_bound_00d546a9 (η L) (htr_meas L)
      hind hident hmem hmean hsecond r τ hτ_pos hτ_anti u v h_ortho
  have hbulk : ∀ L : ℕ, L0 ≤ L → ∀ᵐ ω ∂μ,
      ∀ k : ℕ, 1 ≤ k →
        Tendsto
          (fun n => matrixEigenvalueProcess τ u v (η L) n
            (supercriticalCount (1 : ℝ) τ + k) ω)
          atTop (𝓝 (2 : ℝ)) := by
    intro L hL
    rcases hnorm_props L hL with ⟨hind, hident, hmem, hmean, hsecond⟩
    exact all_moments_bulk_edge_def9f3ba (η L) (htr_meas L)
      hind hident hmem hmean hsecond r τ hτ_pos hτ_anti u v h_ortho
  have hbridge : ∀ (L n : ℕ) (ω : Ω),
      PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.matrixSpectralNorm
          (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.hermitianNoiseMatrix ε n ω -
            PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.hermitianNoiseMatrix
              (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L) n ω)
        = ‖observedHermitianMatrix θ u v ε n ω -
            observedHermitianMatrix θ u v
              (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L) n ω‖ := by
    intro L n ω
    unfold PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.matrixSpectralNorm
    unfold PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.hermitianNoiseMatrix
    unfold PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.skewNoiseMatrix
    unfold observedHermitianMatrix
    have hmat : (realObservationMatrix θ u v ε n ω).map (fun x => Complex.I * (x : ℂ)) -
          (realObservationMatrix θ u v
            (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L)
            n ω).map (fun x => Complex.I * (x : ℂ))
        = (Matrix.of fun i j =>
              Complex.I * ((Statlib.Imported.skewNoiseMatrix ε n ω i j : ℝ) : ℂ) / (Real.sqrt n : ℂ)) -
          (Matrix.of fun i j =>
              Complex.I * ((Statlib.Imported.skewNoiseMatrix
                (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L)
                n ω i j : ℝ) : ℂ) / (Real.sqrt n : ℂ)) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.map_apply, realObservationMatrix, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply]
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv, smul_eq_mul]
      ring
    rw [hmat]
    unfold Statlib.Imported.skewNoiseMatrix
    rfl
  have hchar : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (c : ℂ), c ≠ 0 →
      (c • A).charpoly = A.charpoly.scaleRoots c := by
    intro n A c hc
    have hdeg : A.charpoly.natDegree = n := by
      simpa using Matrix.charpoly_natDegree_eq_dim A
    apply Polynomial.funext
    intro t
    have ht : c * (t / c) = t := by
      field_simp [hc]
    conv_rhs => rw [show t = c * (t / c) from ht.symm]
    have hsc := Polynomial.scaleRoots_eval₂_mul (RingHom.id ℂ) (t / c) c
      (p := A.charpoly)
    simp only [RingHom.id_apply] at hsc
    have hsc' : Polynomial.eval (c * (t / c)) (A.charpoly.scaleRoots c) =
        c ^ A.charpoly.natDegree * Polynomial.eval (t / c) A.charpoly := by
      simpa only [Polynomial.eval₂_id] using hsc
    rw [hsc', Matrix.eval_charpoly, Matrix.eval_charpoly]
    have hmat : Matrix.scalar (Fin n) t - c • A =
        c • (Matrix.scalar (Fin n) (t / c) - A) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp
        field_simp [hc]
      · simp [hij]
    rw [hmat, Matrix.det_smul, hdeg]
    simp_all
  have hscale_desc : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
      (c : ℝ) (hc : 0 < c)
      (hAc : ((c : ℂ) • A).IsHermitian) (i : Fin (Fintype.card (Fin n))),
      hAc.eigenvalues₀ i = c * hA.eigenvalues₀ i := by
    intro n A hA c hc hAc i
    have hcC : (c : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hc)
    have hrootsC :
        Multiset.map (fun j : Fin (Fintype.card (Fin n)) => (hAc.eigenvalues₀ j : ℂ))
            Finset.univ.val =
          Multiset.map (fun j => (c : ℂ) * (hA.eigenvalues₀ j : ℂ))
            Finset.univ.val := by
      calc
        Multiset.map (fun j : Fin (Fintype.card (Fin n)) => (hAc.eigenvalues₀ j : ℂ))
            Finset.univ.val
            = ((c : ℂ) • A).charpoly.roots := by
              simpa only [Function.comp_def] using
                (Matrix.IsHermitian.roots_charpoly_eq_eigenvalues₀ hAc).symm
        _ = (A.charpoly.scaleRoots (c : ℂ)).roots := by
              rw [hchar n A (c : ℂ) hcC]
        _ = Multiset.map (fun z : ℂ => (c : ℂ) * z) A.charpoly.roots := by
              simpa using Polynomial.roots_scaleRoots A.charpoly (r := (c : ℂ))
                (isUnit_iff_ne_zero.mpr hcC)
        _ = Multiset.map (fun j : Fin (Fintype.card (Fin n)) => (c : ℂ) * (hA.eigenvalues₀ j : ℂ))
            Finset.univ.val := by
              rw [Matrix.IsHermitian.roots_charpoly_eq_eigenvalues₀ hA]
              simp [Multiset.map_map, Function.comp_def]
    have hrootsR :
        Multiset.map hAc.eigenvalues₀ Finset.univ.val =
          Multiset.map (fun j => c * hA.eigenvalues₀ j) Finset.univ.val := by
      have h := congrArg (Multiset.map (fun z : ℂ => z.re)) hrootsC
      simpa only [Multiset.map_map, Function.comp_def, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, mul_zero, sub_zero] using h
    have hperm : (List.ofFn hAc.eigenvalues₀).Perm
        (List.ofFn (fun j : Fin (Fintype.card (Fin n)) => c * hA.eigenvalues₀ j)) := by
      rw [← Multiset.coe_eq_coe]
      rw [show (List.ofFn hAc.eigenvalues₀ : Multiset ℝ) =
          Multiset.map hAc.eigenvalues₀ Finset.univ.val by
        simp [List.ofFn_eq_map]]
      rw [show (List.ofFn (fun j : Fin (Fintype.card (Fin n)) => c * hA.eigenvalues₀ j) : Multiset ℝ) =
          Multiset.map (fun j => c * hA.eigenvalues₀ j) Finset.univ.val by
        simp [List.ofFn_eq_map]]
      exact hrootsR
    have hsort1 : (List.ofFn hAc.eigenvalues₀).SortedGE :=
      List.sortedGE_ofFn_iff.mpr (Matrix.IsHermitian.eigenvalues₀_antitone hAc)
    have hsort2 : (List.ofFn (fun j : Fin (Fintype.card (Fin n)) => c * hA.eigenvalues₀ j)).SortedGE :=
      List.sortedGE_ofFn_iff.mpr (by
        intro j k hjk
        exact mul_le_mul_of_nonneg_left (Matrix.IsHermitian.eigenvalues₀_antitone hA hjk)
          (le_of_lt hc))
    have hlist := hperm.eq_of_sortedGE hsort1 hsort2
    have hi : i.val < n := by simpa using i.isLt
    have hget := congrArg (fun l : List ℝ => l[i.val]?) hlist
    simpa [List.getElem?_ofFn, hi] using hget
  have hsignal_scale : ∀ n : ℕ,
      signalMatrix τ (u n) (v n) = (σ⁻¹ : ℝ) • signalMatrix θ (u n) (v n) := by
    intro n
    ext i j
    simp only [signalMatrix, Matrix.of_apply, Matrix.smul_apply, τ, div_eq_mul_inv]
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro t _
    ring
  have hnoise_scale : ∀ (L n : ℕ) (ω : Ω),
      skewNoiseMatrix (η L) n ω =
        (σ⁻¹ : ℝ) • skewNoiseMatrix
          (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L) n ω := by
    intro L n ω
    ext i j
    simp only [skewNoiseMatrix, Matrix.of_apply, Matrix.smul_apply, η, div_eq_mul_inv, smul_eq_mul]
    split_ifs <;> ring
  have hreal_scale : ∀ (L n : ℕ) (ω : Ω),
      realObservationMatrix τ u v (η L) n ω =
        (σ⁻¹ : ℝ) • realObservationMatrix θ u v
          (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L) n ω := by
    intro L n ω
    unfold realObservationMatrix
    rw [hsignal_scale n, hnoise_scale L n ω]
    simp only [smul_add]
    congr 1
    rw [smul_smul, smul_smul, mul_comm]
  have hobs_scale : ∀ (L n : ℕ) (ω : Ω),
      observedHermitianMatrix τ u v (η L) n ω =
        ((((σ⁻¹ : ℝ) : ℂ)) • observedHermitianMatrix θ u v
          (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L) n ω) := by
    intro L n ω
    calc
      observedHermitianMatrix τ u v (η L) n ω
        = (realObservationMatrix τ u v (η L) n ω).map (fun x : ℝ => Complex.I * (x : ℂ)) := rfl
      _ = (((σ⁻¹ : ℝ) • realObservationMatrix θ u v
            (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L) n ω).map
              (fun x : ℝ => Complex.I * (x : ℂ))) := by rw [hreal_scale]
      _ = ((((σ⁻¹ : ℝ) : ℂ)) • observedHermitianMatrix θ u v
            (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L) n ω) := by
            ext i j
            simp only [Matrix.map_apply, Matrix.smul_apply, observedHermitianMatrix, smul_eq_mul,
              Complex.ofReal_mul]
            ring
  have hjth_scale : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
      (c : ℝ) (hc : 0 < c)
      (hAc : ((c : ℂ) • A).IsHermitian) (j : ℕ),
      jthEigenvalue hAc j = c * jthEigenvalue hA j := by
    intro n A hA c hc hAc j
    by_cases hj : 1 ≤ j ∧ j ≤ n
    · simp only [jthEigenvalue, hj, dif_pos, descendingEigenvalues]
      exact hscale_desc n A hA c hc hAc _
    · simp [jthEigenvalue, hj]
  have hjth_congr : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ)
      (hA : A.IsHermitian) (hB : B.IsHermitian), A = B → ∀ j : ℕ,
      jthEigenvalue hA j = jthEigenvalue hB j := by
    intro n A B hA hB hAB j
    by_cases hj : 1 ≤ j ∧ j ≤ n
    · simp only [jthEigenvalue, hj, dif_pos, descendingEigenvalues]
      exact Matrix.IsHermitian.eigenvalues₀.congr_simp hAB hA _ _ rfl
    · simp [jthEigenvalue, hj]
  have hprocess_norm_scale : ∀ (L n j : ℕ) (ω : Ω),
      matrixEigenvalueProcess τ u v (η L) n j ω =
        σ⁻¹ * matrixEigenvalueProcess θ u v
          (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L) n j ω := by
    intro L n j ω
    let A : Matrix (Fin n) (Fin n) ℂ := observedHermitianMatrix θ u v
      (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L) n ω
    let hA : A.IsHermitian := observedHermitian_isHermitian θ u v
      (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L) n ω
    have hAc : (((σ⁻¹ : ℝ) : ℂ) • A).IsHermitian := by
      rw [← hobs_scale L n ω]
      exact observedHermitian_isHermitian τ u v (η L) n ω
    have h := hjth_scale n A hA σ⁻¹ (inv_pos.mpr hσ) hAc j
    dsimp only [matrixEigenvalueProcess]
    have hleft : jthEigenvalue (observedHermitian_isHermitian τ u v (η L) n ω) j =
        jthEigenvalue hAc j :=
      hjth_congr n (observedHermitianMatrix τ u v (η L) n ω) (((σ⁻¹ : ℝ) : ℂ) • A)
        (observedHermitian_isHermitian τ u v (η L) n ω) hAc (hobs_scale L n ω) j
    exact hleft.trans h
  have hprocess_scale : ∀ (L n j : ℕ) (ω : Ω),
      matrixEigenvalueProcess θ u v
          (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L) n j ω =
        σ * matrixEigenvalueProcess τ u v (η L) n j ω := by
    intro L n j ω
    rw [hprocess_norm_scale L n j ω]
    field_simp [hσ.ne']
  have hweyl : ∀ (L n j : ℕ) (ω : Ω), 1 ≤ j → j ≤ n →
      |matrixEigenvalueProcess θ u v ε n j ω -
          matrixEigenvalueProcess θ u v
            (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L) n j ω|
        ≤ PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.matrixSpectralNorm
          (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.hermitianNoiseMatrix ε n ω -
            PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.hermitianNoiseMatrix
              (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L) n ω) := by
    intro L n j ω hj1 hj2
    have hj : 1 ≤ j ∧ j ≤ n := ⟨hj1, hj2⟩
    have hw := statopia_math_node_3453663821_a75825c1
      (observedHermitianMatrix θ u v ε n ω)
      (observedHermitianMatrix θ u v
        (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L) n ω)
      (observedHermitian_isHermitian θ u v ε n ω)
      (observedHermitian_isHermitian θ u v
        (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L) n ω)
      ⟨j - 1, by omega⟩
    simp only [matrixEigenvalueProcess, jthEigenvalue, hj, dif_pos] at hw ⊢
    simpa [hbridge L n ω] using hw
  have hcount_le : supercriticalCount σ θ ≤ r := by
    classical
    unfold supercriticalCount
    simpa using (Finset.card_filter_le (s := (Finset.univ : Finset (Fin r)))
      (p := fun j : Fin r => σ < θ j))
  let εT : ℕ → ℕ → ℕ → Ω → ℝ := fun L =>
    PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ L
  have hQ : ∀ L : ℕ, L0 ≤ L → ∀ᵐ ω ∂μ,
      (∀ j : ℕ, 1 ≤ j → j ≤ supercriticalCount σ θ →
        Tendsto (fun n => matrixEigenvalueProcess θ u v (εT L) n j ω) atTop
          (𝓝 (thetaAt θ j + σ ^ 2 / thetaAt θ j))) ∧
      (∀ k : ℕ, 1 ≤ k →
        Tendsto
          (fun n => matrixEigenvalueProcess θ u v (εT L) n (supercriticalCount σ θ + k) ω)
          atTop (𝓝 (2 * σ))) := by
    intro L hL
    filter_upwards [hout L hL, hbulk L hL] with ω ho hb
    refine ⟨?_, ?_⟩
    · intro j hj1 hjm
      have hjr : j ≤ r := le_trans hjm hcount_le
      have hjm' : j ≤ supercriticalCount (1 : ℝ) τ := by simpa [hcount] using hjm
      have hlim := (ho.1 j hj1 hjm').const_mul σ
      have hθτ : thetaAt τ j = thetaAt θ j / σ := by
        unfold thetaAt τ
        have hcond : 1 ≤ j ∧ j ≤ r := ⟨hj1, hjr⟩
        simp [hcond]
      have hθpos : 0 < thetaAt θ j := by
        unfold thetaAt
        have hcond : 1 ≤ j ∧ j ≤ r := ⟨hj1, hjr⟩
        simp [hcond, hθ_pos ⟨j - 1, by omega⟩]
      have hθne : thetaAt θ j ≠ 0 := ne_of_gt hθpos
      have htarget : σ * (thetaAt τ j + (thetaAt τ j)⁻¹) =
          thetaAt θ j + σ ^ 2 / thetaAt θ j := by
        rw [hθτ]
        field_simp [hσ.ne', hθne]
      simpa [εT, hprocess_scale, htarget, mul_comm] using hlim
    · intro k hk
      have hlim : Tendsto
          (fun n => matrixEigenvalueProcess τ u v (η L) n (supercriticalCount σ θ + k) ω)
          atTop (𝓝 (2 : ℝ)) := by
        simpa [hcount] using hb k hk
      have hlim := hlim.const_mul σ
      simpa [εT, hprocess_scale, mul_comm] using hlim
  have htrunc_all : ∀ᵐ ω ∂μ, ∀ L : ℕ, L0 ≤ L →
      (∀ j : ℕ, 1 ≤ j → j ≤ supercriticalCount σ θ →
        Tendsto (fun n => matrixEigenvalueProcess θ u v (εT L) n j ω) atTop
          (𝓝 (thetaAt θ j + σ ^ 2 / thetaAt θ j))) ∧
      (∀ k : ℕ, 1 ≤ k →
        Tendsto
          (fun n => matrixEigenvalueProcess θ u v (εT L) n (supercriticalCount σ θ + k) ω)
          atTop (𝓝 (2 * σ))) := by
    rw [MeasureTheory.ae_all_iff]
    intro L
    by_cases hL : L0 ≤ L
    · filter_upwards [hQ L hL] with ω hω
      exact fun _ => hω
    · filter_upwards with ω h
      exact (hL h).elim
  filter_upwards [hnoise, htrunc_all] with ω hnoiseω htruncω
  have key : ∀ (q : ℕ) (ℓ : ℝ), 1 ≤ q →
      (∀ L : ℕ, L0 ≤ L →
        Tendsto (fun n => matrixEigenvalueProcess θ u v (εT L) n q ω) atTop (𝓝 ℓ)) →
      Tendsto (fun n => matrixEigenvalueProcess θ u v ε n q ω) atTop (𝓝 ℓ) := by
    intro q ℓ hq htruncL
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have h2tau : Tendsto (fun L => 2 * PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.tauL μ ε σ L)
        atTop (𝓝 0) := by
      simpa [mul_comm] using htau.const_mul 2
    rcases (Metric.tendsto_atTop.mp h2tau) (δ / 3) (by linarith) with ⟨N1, hN1⟩
    let Ls : ℕ := max L0 N1
    have hLs0 : L0 ≤ Ls := le_max_left _ _
    have hLs1 : N1 ≤ Ls := le_max_right _ _
    have h2tauS_abs : |2 * PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.tauL μ ε σ Ls| < δ / 3 := by
      have hd := hN1 Ls hLs1
      simpa [Real.dist_eq] using hd
    rcases (Metric.tendsto_atTop.mp (htruncL Ls hLs0) (δ / 3) (by linarith)) with ⟨N2, hN2⟩
    rcases (Metric.tendsto_atTop.mp (hnoiseω Ls hLs0) (δ / 3) (by linarith)) with ⟨N3, hN3⟩
    refine ⟨max (max N2 N3) q, ?_⟩
    intro n hn
    have hmax23 : max N2 N3 ≤ n := (le_max_left (max N2 N3) q).trans hn
    have hn2 : N2 ≤ n := (le_max_left N2 N3).trans hmax23
    have hn3 : N3 ≤ n := (le_max_right N2 N3).trans hmax23
    have hnq : q ≤ n := (le_max_right (max N2 N3) q).trans hn
    let s : ℝ := PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.matrixSpectralNorm
      (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.hermitianNoiseMatrix ε n ω -
        PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.hermitianNoiseMatrix
          (PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.truncatedArray μ ε σ Ls) n ω)
    have hs_dist : |s - 2 * PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.tauL μ ε σ Ls| < δ / 3 := by
      have hd := hN3 n hn3
      simpa [s, Real.dist_eq] using hd
    have ht_abs : |matrixEigenvalueProcess θ u v (εT Ls) n q ω - ℓ| < δ / 3 := by
      have hd := hN2 n hn2
      simpa [Real.dist_eq] using hd
    have hweyl_n := hweyl Ls n q ω hq hnq
    have htri : |matrixEigenvalueProcess θ u v ε n q ω - ℓ| ≤
        |matrixEigenvalueProcess θ u v ε n q ω -
            matrixEigenvalueProcess θ u v (εT Ls) n q ω| +
          |matrixEigenvalueProcess θ u v (εT Ls) n q ω - ℓ| := abs_sub_le _ _ _
    have hs_bound : s < |2 * PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.tauL μ ε σ Ls| + δ / 3 := by
      have h1 := le_abs_self (s - 2 * PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.tauL μ ε σ Ls)
      have h2 := le_abs_self (2 * PaperProofTasks.job_paper_60816a0e092e4629ad52d77e8fde58da.Statlib.Imported.tauL μ ε σ Ls)
      linarith
    have hfinal_abs : |matrixEigenvalueProcess θ u v ε n q ω - ℓ| < δ := by
      linarith
    simpa [Real.dist_eq] using hfinal_abs
  constructor
  · intro j hj1 hjm
    exact key j (thetaAt θ j + σ ^ 2 / thetaAt θ j) hj1
      (fun L hL => (htruncω L hL).1 j hj1 hjm)
  · intro k hk
    exact key (supercriticalCount σ θ + k) (2 * σ) (by omega)
      (fun L hL => (htruncω L hL).2 k hk)
  /- @proof-region region.target-node.session.899624dba5ef5b5f end -/

end Statlib.Imported

