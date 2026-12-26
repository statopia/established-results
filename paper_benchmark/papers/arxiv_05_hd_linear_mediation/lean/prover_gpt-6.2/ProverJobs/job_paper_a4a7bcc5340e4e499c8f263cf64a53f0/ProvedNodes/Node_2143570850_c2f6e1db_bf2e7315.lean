import Lean
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Vocabulary
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Base
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.ProvedNodes.Node_1021375161_48c382e9_08b74775
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.ProvedNodes.Node_1300721747_f82c7787_348a515a

namespace PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0
open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.WishartD5 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.WishartD5))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5
open WishartD5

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.WishartD5 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.WishartD5))
open _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5
open Statlib.RandomMatrix.Vocabulary (mpMeasure)

set_option autoImplicit false in
theorem gaussian_haar_spectral_law_c2f6e1db : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (L : Ω → Matrix (Fin n) (Fin p) ℝ) (hLmeas : Measurable L)
    (hL : iIndepFun (fun (ij : Fin n × Fin p) (ω : Ω) => L ω ij.1 ij.2) μ ∧
      ∀ (i : Fin n) (j : Fin p),
        Measure.map (fun ω : Ω => L ω i j) μ = gaussianReal 0 1),
    let S := fun ω : Ω => sampleCovariance (L ω)
    let diagonalEigenvalues := fun ω : Ω =>
      let hS : (S ω).IsHermitian := by
        have hPos : (S ω).PosSemidef := by
          simpa only [S, sampleCovariance, Matrix.conjTranspose_eq_transpose_of_trivial] using
            (Matrix.posSemidef_conjTranspose_mul_self (L ω)).smul
              (a := (n : ℝ)⁻¹) (inv_nonneg.mpr (Nat.cast_nonneg n))
        exact hPos.isHermitian
      Matrix.diagonal (fun i : Fin p => hS.eigenvalues₀ (Fin.cast (Fintype.card_fin p).symm i.rev))
    letI : CompactSpace (Matrix.orthogonalGroup (Fin p) ℝ) := by
      apply isCompact_iff_compactSpace.mp
      let box : Set (Matrix (Fin p) (Fin p) ℝ) :=
        Set.univ.pi (fun _ => Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1))
      have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
      apply hbox.of_isClosed_subset
      · have hc : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ => A * Aᵀ) := by
          fun_prop
        suffices (↑(Matrix.orthogonalGroup (Fin p) ℝ) : Set (Matrix (Fin p) (Fin p) ℝ)) =
            {A | A * Aᵀ = 1} by rw [this]; exact isClosed_eq hc continuous_const
        ext A
        exact Matrix.mem_orthogonalGroup_iff (Fin p) ℝ
      · intro A hA
        have horth : A * Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hA
        intro i _ j _
        have hnorm : (∑ k : Fin p, (A i k)^2) = 1 := by
          simpa [Matrix.mul_apply, pow_two] using congrFun (congrFun horth i) i
        have hj := Finset.single_le_sum (f := fun k : Fin p => (A i k)^2)
          (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)
        rw [hnorm] at hj
        exact ⟨by nlinarith [sq_nonneg (A i j + 1)],
          by nlinarith [sq_nonneg (A i j - 1)]⟩
    let haar : Measure (Matrix.orthogonalGroup (Fin p) ℝ) := Measure.haar
    let mp := (haar Set.univ)⁻¹ • haar
    Measure.map (fun z : Ω × Matrix.orthogonalGroup (Fin p) ℝ =>
      let Q : Matrix (Fin p) (Fin p) ℝ := z.2.val
      Q * diagonalEigenvalues z.1 * Qᵀ) (μ.prod mp) = Measure.map S μ := by
  /- @proof-region region.target-node.session.0302e72fb7684733 begin -/
  intro Ω _ μ _ n p hn hp L hLmeas hL S diagonalEigenvalues haar mp
  let G := Matrix.orthogonalGroup (Fin p) ℝ
  have hcov : Measurable (sampleCovariance (n := n) (p := p)) := by
    have hc : Continuous (fun A : Matrix (Fin n) (Fin p) ℝ =>
        (n : ℝ)⁻¹ • (Aᵀ * A)) :=
      (continuous_id.matrix_transpose.matrix_mul continuous_id).const_smul _
    exact hc.measurable
  have hSmeas : Measurable S := hcov.comp hLmeas
  let act : G → Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ :=
    fun Q A => Q.val * A * Q.valᵀ
  have hact : Continuous (fun z : G × Matrix (Fin p) (Fin p) ℝ => act z.1 z.2) := by
    have hc : Continuous (fun z : G × Matrix (Fin p) (Fin p) ℝ => z.1.val) :=
      continuous_fst.subtype_val
    exact (hc.matrix_mul continuous_snd).matrix_mul hc.matrix_transpose
  have hHerm (ω : Ω) : (S ω).IsHermitian := by
    have hPos : (S ω).PosSemidef := by
      simpa only [S, sampleCovariance, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.posSemidef_conjTranspose_mul_self (L ω)).smul
          (a := (n : ℝ)⁻¹) (inv_nonneg.mpr (Nat.cast_nonneg n))
    exact hPos.isHermitian
  have hdiag : Measurable diagonalEigenvalues := by
    let SH : Ω → {A : Matrix (Fin p) (Fin p) ℝ // A.IsHermitian} :=
      fun ω => ⟨S ω, hHerm ω⟩
    have hh : Measurable SH := hSmeas.subtype_mk (h := hHerm)
    have hd := (measurable_ordered_hermitian_diagonal_f82c7787 p).comp hh
    exact hd
  have hfixed (Q : G) : Measure.map (fun ω => act Q (S ω)) μ = Measure.map S μ := by
    let R : Ω → Matrix (Fin n) (Fin p) ℝ := fun ω => L ω * Q.valᵀ
    have hc : Continuous (fun A : Matrix (Fin n) (Fin p) ℝ => A * Q.valᵀ) :=
      continuous_id.matrix_mul continuous_const
    have hR : Measurable R := hc.measurable.comp hLmeas
    have hlaw : Measure.map R μ = Measure.map L μ :=
      iid_standard_gaussian_matrix_right_orthogonal_48c382e9 μ L hLmeas hL.1 hL.2 Q
    have heq : sampleCovariance ∘ R = fun ω => act Q (S ω) := by
      funext ω
      simp only [Function.comp_apply, R, act, S, sampleCovariance, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [← heq, ← Measure.map_map hcov hR, hlaw, Measure.map_map hcov hLmeas]
    rfl
  have horbit (ω : Ω) : ∃ V : G, S ω = act V (diagonalEigenvalues ω) := by
    let U := (hHerm ω).eigenvectorUnitary
    let B : Matrix (Fin p) (Fin p) ℝ := U.val
    let ef : Fin p ≃ Fin (Fintype.card (Fin p)) :=
      Fin.revPerm.trans (Fin.castOrderIso (Fintype.card_fin p).symm).toEquiv
    let ep : Fin (Fintype.card (Fin p)) ≃ Fin p := Fintype.equivOfCardEq (by simp)
    let e : Fin p ≃ Fin p := ef.trans ep
    let D := Matrix.diagonal (hHerm ω).eigenvalues
    let V := B.submatrix id e
    have hB : B * Bᵀ = 1 := by
      have hb := Unitary.mul_star_self_of_mem U.property
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hb
    have hV : V * Vᵀ = 1 := by
      change B.submatrix id e * (B.submatrix id e)ᵀ = 1
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hB, Matrix.submatrix_id_id]
    refine ⟨⟨V, (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mpr hV⟩, ?_⟩
    have hD : D.submatrix e e = diagonalEigenvalues ω := by
      rw [show D = Matrix.diagonal (hHerm ω).eigenvalues by rfl,
        Matrix.submatrix_diagonal_equiv]
      congr 1
      funext i
      change (hHerm ω).eigenvalues₀ (ep.symm (ep (ef i))) =
        (hHerm ω).eigenvalues₀ (Fin.cast (Fintype.card_fin p).symm i.rev)
      rw [Equiv.symm_apply_apply]
      rfl
    have hspec : S ω = B * D * Bᵀ := by
      have hs := (hHerm ω).spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] at hs
      exact hs
    change S ω = B.submatrix id e * diagonalEigenvalues ω * (B.submatrix id e)ᵀ
    rw [← hD, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, ← hspec]
  letI : CompactSpace G := by
    apply isCompact_iff_compactSpace.mp
    let box : Set (Matrix (Fin p) (Fin p) ℝ) :=
      Set.univ.pi (fun _ => Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1))
    have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    apply hbox.of_isClosed_subset
    · have hc : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ => A * Aᵀ) :=
        continuous_id.matrix_mul continuous_id.matrix_transpose
      suffices (↑G : Set (Matrix (Fin p) (Fin p) ℝ)) = {A | A * Aᵀ = 1} by
        rw [this]; exact isClosed_eq hc continuous_const
      ext A
      exact Matrix.mem_orthogonalGroup_iff (Fin p) ℝ
    · intro A hA
      have horth : A * Aᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hA
      intro i _ j _
      have hnorm : (∑ k : Fin p, (A i k)^2) = 1 := by
        simpa [Matrix.mul_apply, pow_two] using congrFun (congrFun horth i) i
      have hj := Finset.single_le_sum (f := fun k : Fin p => (A i k)^2)
        (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)
      rw [hnorm] at hj
      exact ⟨by nlinarith [sq_nonneg (A i j + 1)], by nlinarith [sq_nonneg (A i j - 1)]⟩
  have hhaar0 : haar Set.univ ≠ 0 :=
    (isOpen_univ.measure_pos haar ⟨1, Set.mem_univ _⟩).ne'
  have hhaarT : haar Set.univ ≠ ⊤ := (isCompact_univ.measure_lt_top (μ := haar)).ne
  letI : IsProbabilityMeasure mp := ⟨by
    change ((haar Set.univ)⁻¹ • haar) Set.univ = 1
    rw [Measure.smul_apply]
    exact ENNReal.inv_mul_cancel hhaar0 hhaarT⟩
  have hmul (Q V : G) (A : Matrix (Fin p) (Fin p) ℝ) :
      act Q (act V A) = act (Q * V) A := by
    change Q.val * (V.val * A * V.valᵀ) * Q.valᵀ =
      (Q.val * V.val) * A * (Q.val * V.val)ᵀ
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  let F : (Ω × G) → Matrix (Fin p) (Fin p) ℝ := fun z => act z.2 (diagonalEigenvalues z.1)
  let H : (Ω × G) → Matrix (Fin p) (Fin p) ℝ := fun z => act z.2 (S z.1)
  have hF : Measurable F := hact.measurable.comp (measurable_snd.prodMk (hdiag.comp measurable_fst))
  have hH : Measurable H := hact.measurable.comp (measurable_snd.prodMk (hSmeas.comp measurable_fst))
  have hright (V : G) : MeasurePreserving (fun Q : G => Q * V) mp mp := by
    let R : G → G := fun Q => Q * V
    have hR : Measurable R := measurable_id.mul_const V
    let ν := Measure.map R haar
    haveI : ν.IsHaarMeasure := Measure.isHaarMeasure_map_mul_right haar V
    have he : ν = ν.haarScalarFactor haar • haar :=
      Measure.isMulInvariant_eq_smul_of_compactSpace ν haar
    have hu : ν Set.univ = haar Set.univ := by
      change Measure.map R haar Set.univ = haar Set.univ
      rw [Measure.map_apply hR MeasurableSet.univ]
      rfl
    have hc : ν.haarScalarFactor haar = 1 := by
      have ht : ν Set.univ = (ν.haarScalarFactor haar • haar) Set.univ :=
        congrArg (fun m : Measure G => m Set.univ) he
      rw [hu, Measure.smul_apply] at ht
      change haar Set.univ = (↑(ν.haarScalarFactor haar) : ENNReal) * haar Set.univ at ht
      apply ENNReal.coe_eq_one.mp
      apply (ENNReal.mul_right_inj hhaar0 hhaarT).mp
      calc
        haar Set.univ * (↑(ν.haarScalarFactor haar) : ENNReal) = haar Set.univ := by
          rw [mul_comm, ← ht]
        _ = haar Set.univ * 1 := (mul_one _).symm
    have hv : ν = haar := by simpa only [hc, one_smul] using he
    refine ⟨hR, ?_⟩
    change Measure.map R ((haar Set.univ)⁻¹ • haar) = (haar Set.univ)⁻¹ • haar
    rw [Measure.map_smul]
    exact congrArg (fun m : Measure G => (haar Set.univ)⁻¹ • m) hv
  have hfubini (f : Matrix (Fin p) (Fin p) ℝ → ENNReal) (hf : Measurable f) :
      ∫⁻ z, f (F z) ∂(μ.prod mp) = ∫⁻ ω, f (S ω) ∂μ := by
    calc
      ∫⁻ z, f (F z) ∂(μ.prod mp) = ∫⁻ ω, ∫⁻ Q, f (F (ω, Q)) ∂mp ∂μ :=
        lintegral_prod _ (hf.comp hF).aemeasurable
      _ = ∫⁻ ω, ∫⁻ Q, f (H (ω, Q)) ∂mp ∂μ := by
        have hi (ω : Ω) : (∫⁻ Q, f (F (ω, Q)) ∂mp) = ∫⁻ Q, f (H (ω, Q)) ∂mp := by
          obtain ⟨V, hV⟩ := horbit ω
          let g : G → ENNReal := fun Q => f (F (ω, Q))
          have hpair : Measurable (fun Q : G => (ω, Q)) := measurable_const.prodMk measurable_id
          have hg : Measurable g := (hf.comp hF).comp hpair
          have hpoint (Q : G) : f (H (ω, Q)) = g (Q * V) := by
            change f (act Q (S ω)) = f (act (Q * V) (diagonalEigenvalues ω))
            rw [hV, hmul]
          simp only [hpoint]
          calc
            (∫⁻ Q, g Q ∂mp) = ∫⁻ Q, g Q ∂(Measure.map (fun Q : G => Q * V) mp) := by
              rw [(hright V).map_eq]
            _ = _ := lintegral_map hg (hright V).measurable
        exact congrArg (fun g : Ω → ENNReal => ∫⁻ ω, g ω ∂μ) (funext hi)
      _ = ∫⁻ z, f (H z) ∂(μ.prod mp) :=
        (lintegral_prod _ (hf.comp hH).aemeasurable).symm
      _ = ∫⁻ Q, ∫⁻ ω, f (H (ω, Q)) ∂μ ∂mp :=
        lintegral_prod_symm _ (hf.comp hH).aemeasurable
      _ = ∫⁻ ω, f (S ω) ∂μ := by
        have hh (Q : G) : Measurable (fun ω => act Q (S ω)) := by
          have hpair : Measurable (fun ω : Ω => (Q, S ω)) := measurable_const.prodMk hSmeas
          exact hact.measurable.comp hpair
        have he (Q : G) : (∫⁻ ω, f (H (ω, Q)) ∂μ) = ∫⁻ ω, f (S ω) ∂μ := by
          change (∫⁻ ω, f (act Q (S ω)) ∂μ) = ∫⁻ ω, f (S ω) ∂μ
          rw [← lintegral_map hf (hh Q), hfixed Q, lintegral_map hf hSmeas]
        simp only [he, lintegral_const, measure_univ, mul_one]
  change Measure.map F (μ.prod mp) = Measure.map S μ
  apply Measure.ext
  intro s hs
  let f : Matrix (Fin p) (Fin p) ℝ → ENNReal := s.indicator 1
  have hf : Measurable f := measurable_const.indicator hs
  calc
    Measure.map F (μ.prod mp) s = ∫⁻ x, f x ∂(Measure.map F (μ.prod mp)) :=
      (lintegral_indicator_one hs).symm
    _ = ∫⁻ z, f (F z) ∂(μ.prod mp) := lintegral_map hf hF
    _ = ∫⁻ ω, f (S ω) ∂μ := hfubini f hf
    _ = ∫⁻ x, f x ∂(Measure.map S μ) := (lintegral_map hf hSmeas).symm
    _ = Measure.map S μ s := lintegral_indicator_one hs
  /- @proof-region region.target-node.session.0302e72fb7684733 end -/

end Statlib.Imported

