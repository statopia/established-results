import Lean
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Vocabulary
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Base
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.ProvedNodes.Node_1402462837_55a0a022_2cdff9d3
import ProverJobs.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.ProvedNodes.Node_2143570850_c2f6e1db_bf2e7315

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
theorem wishart_centered_quadratic_tail_96e45275 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (L : Ω → Matrix (Fin n) (Fin p) ℝ) (hLmeas : Measurable L)
    (hL : iIndepFun (fun (ij : Fin n × Fin p) (ω : Ω) => L ω ij.1 ij.2) μ ∧
      ∀ (i : Fin n) (j : Fin p),
        Measure.map (fun ω : Ω => L ω i j) μ = gaussianReal 0 1)
    (phi : BoundedContinuousFunction NNReal ℝ) (w : Fin p → ℝ)
    (ε : ℝ) (hε : 0 < ε),
    let A := fun ω : Ω => spectralFunction phi (L ω)
    let M : ℝ := ⨆ x : NNReal, |phi x|
    μ.real {ω : Ω | ε ≤ |dotProduct w (A ω *ᵥ w) -
        (Matrix.trace (A ω) / (p : ℝ)) * dotProduct w w|} ≤
      2 * (dotProduct w w) ^ (2 : ℕ) * M ^ (2 : ℕ) /
        (((p : ℝ) + 2) * ε ^ (2 : ℕ)) := by
  /- @proof-region region.target-node.session.3d4ebaae1fa25a8a begin -/
  classical
  intro Ω _ μ _ n p hn hp L hLmeas hL phi w ε hε A M
  let S := fun ω => sampleCovariance (L ω)
  have hSpos (ω : Ω) : (S ω).PosSemidef := by
    simpa only [S, sampleCovariance, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self (L ω)).smul
        (a := (n : ℝ)⁻¹) (inv_nonneg.mpr (Nat.cast_nonneg n))
  let eigen := fun (ω : Ω) (i : Fin p) =>
    (hSpos ω).isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin p).symm i.rev)
  let G := Matrix.orthogonalGroup (Fin p) ℝ
  letI : CompactSpace G := by
    apply isCompact_iff_compactSpace.mp
    let box : Set (Matrix (Fin p) (Fin p) ℝ) :=
      Set.univ.pi (fun _ => Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1))
    have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    apply hbox.of_isClosed_subset
    · have hc : Continuous (fun B : Matrix (Fin p) (Fin p) ℝ => B * Bᵀ) := by
        fun_prop
      suffices (↑G : Set (Matrix (Fin p) (Fin p) ℝ)) = {B | B * Bᵀ = 1} by
        rw [this]
        exact isClosed_eq hc continuous_const
      ext B
      exact Matrix.mem_orthogonalGroup_iff (Fin p) ℝ
    · intro B hB
      have horth := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hB
      intro i _ j _
      have hnorm : (∑ k : Fin p, (B i k)^2) = 1 := by
        simpa [Matrix.mul_apply, pow_two] using congrFun (congrFun horth i) i
      have hj := Finset.single_le_sum (f := fun k : Fin p => (B i k)^2)
        (fun k _ => sq_nonneg (B i k)) (Finset.mem_univ j)
      rw [hnorm] at hj
      exact ⟨by nlinarith [sq_nonneg (B i j + 1)],
        by nlinarith [sq_nonneg (B i j - 1)]⟩
  let haar : Measure G := Measure.haar
  let m : Measure G := (haar Set.univ)⁻¹ • haar
  let T := fun z : Ω × G => z.2.val * Matrix.diagonal (eigen z.1) * z.2.valᵀ
  have hLaw : Measure.map T (μ.prod m) = Measure.map S μ :=
    gaussian_haar_spectral_law_c2f6e1db μ n p hn hp L hLmeas hL
  have hSmeas : Measurable S := by
    have hc : Continuous (fun B : Matrix (Fin n) (Fin p) ℝ => sampleCovariance B) := by
      unfold sampleCovariance
      fun_prop
    exact hc.measurable.comp hLmeas
  have hphi : Continuous (extendNonneg phi) := by
    exact phi.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)
  have hTmeas : AEMeasurable T (μ.prod m) := by
    by_contra h
    have hz := Measure.map_of_not_aemeasurable h
    rw [hLaw] at hz
    have he := congrArg (fun ρ : Measure (Matrix (Fin p) (Fin p) ℝ) => ρ Set.univ) hz
    change (Measure.map S μ) Set.univ = (0 : Measure (Matrix (Fin p) (Fin p) ℝ)) Set.univ at he
    rw [Measure.map_apply hSmeas MeasurableSet.univ] at he
    simpa using he
  let F := fun B : Matrix (Fin p) (Fin p) ℝ => cfc (extendNonneg phi) B
  have hFA (ω : Ω) : F (S ω) = A ω :=
    (hSpos ω).isHermitian.cfc_eq (extendNonneg phi)
  let D := fun ω : Ω => Matrix.diagonal (fun i => extendNonneg phi (eigen ω i))
  have hdiag (ω : Ω) : (D ω).IsDiag := by
    intro i j hij
    simp [D, Matrix.diagonal, hij]
  let K := fun B : Matrix (Fin p) (Fin p) ℝ =>
    dotProduct w (B *ᵥ w) - Matrix.trace B / (p : ℝ) * dotProduct w w
  have hK : Continuous K := by
    unfold K dotProduct Matrix.mulVec Matrix.trace
    fun_prop
  let H := {B : Matrix (Fin p) (Fin p) ℝ | B.IsHermitian}
  have hH : IsClosed H := by
    change IsClosed {B : Matrix (Fin p) (Fin p) ℝ | Bᴴ = B}
    exact isClosed_eq (by fun_prop) continuous_id
  have hSH (ω : Ω) : S ω ∈ H := (hSpos ω).isHermitian
  have hTH (z : Ω × G) : T z ∈ H := by
    change (z.2.val * Matrix.diagonal (eigen z.1) * z.2.valᵀ).IsHermitian
    change (z.2.val * Matrix.diagonal (eigen z.1) * z.2.valᵀ)ᴴ = _
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
  letI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hFcontinuous : ContinuousOn F H := open scoped ComplexOrder in by
    letI : PartialOrder ℂ := RCLike.toPartialOrder
    letI : StarOrderedRing ℂ := RCLike.toStarOrderedRing
    let E : Matrix (Fin p) (Fin p) ℝ → CStarMatrix (Fin p) (Fin p) ℂ :=
      Statlib.HighDim.Vocabulary.realToCStarMatrix
    have hE : Continuous E := Statlib.HighDim.MatrixAnalysis.realToCStarMatrix_continuous
    have hEsa (B : Matrix (Fin p) (Fin p) ℝ) (hB : B ∈ H) : IsSelfAdjoint (E B) := by
      let f : Matrix (Fin p) (Fin p) ℝ →⋆ₐ[ℝ] CStarMatrix (Fin p) (Fin p) ℂ :=
        Statlib.HighDim.Vocabulary.realToCStarMatrixStarAlgHom
      change star (f B) = f B
      rw [← map_star, (Matrix.isHermitian_iff_isSelfAdjoint.mp hB).star_eq]
    have hCF : ContinuousOn (fun B => cfc (extendNonneg phi) (E B)) H := by
      refine ContinuousOn.cfc (a := E) (p := IsSelfAdjoint)
        (s := fun B => Metric.closedBall (0 : ℝ) (‖E B‖ + 1)) (extendNonneg phi)
        (fun _ _ => isCompact_closedBall _ _) hE.continuousOn ?_ hEsa ?_
      · intro B hB
        have hnrm : Continuous (fun B => ‖E B‖) := hE.norm
        have hev : ∀ᶠ C in 𝓝[H] B, ‖E C‖ < ‖E B‖ + 1 :=
          hnrm.continuousWithinAt.eventually (gt_mem_nhds (by linarith))
        filter_upwards [hev] with C hC x hx
        exact Metric.mem_closedBall.mpr (by
          simpa only [dist_zero_right] using (spectrum.norm_le_norm_of_mem hx).trans hC.le)
      · intro B hB
        exact hphi.continuousOn
    have hcomm (B : Matrix (Fin p) (Fin p) ℝ) (hB : B ∈ H) :
        E (F B) = cfc (extendNonneg phi) (E B) :=
      Statlib.HighDim.MatrixAnalysis.realToCStarMatrix_cfc (extendNonneg phi) B hB hphi.continuousOn
    let R := fun X : CStarMatrix (Fin p) (Fin p) ℂ =>
      fun i j => ((CStarMatrix.ofMatrixL.symm X : Matrix (Fin p) (Fin p) ℂ) i j).re
    have hR : Continuous R := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact Complex.continuous_re.comp ((continuous_apply j).comp
        ((continuous_apply i).comp CStarMatrix.ofMatrixL.symm.continuous))
    apply (hR.comp_continuousOn hCF).congr
    intro B hB
    change F B = R (cfc (extendNonneg phi) (E B))
    rw [← hcomm B hB]
    rfl
  have horth (Q : G) : Q.val * Q.valᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp Q.property
  have horth' (Q : G) : Q.valᵀ * Q.val = 1 := Matrix.mul_eq_one_comm.mp (horth Q)
  have htrace (Q : G) (B : Matrix (Fin p) (Fin p) ℝ) :
      Matrix.trace (Q.val * B * Q.valᵀ) = Matrix.trace B := by
    rw [Matrix.trace_mul_comm (Q.val * B) Q.valᵀ, ← Matrix.mul_assoc, horth', one_mul]
  let U := fun Q : G => (⟨Q.val, by
    change Q.val ∈ Matrix.unitaryGroup (Fin p) ℝ
    apply Matrix.mem_unitaryGroup_iff.mpr
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using horth Q⟩ :
      unitary (Matrix (Fin p) (Fin p) ℝ))
  let diagHom : (Fin p → ℝ) →⋆ₐ[ℝ] Matrix (Fin p) (Fin p) ℝ :=
    { Matrix.diagonalAlgHom ℝ with
      map_star' := by
        intro d
        change Matrix.diagonal d = (Matrix.diagonal d)ᴴ
        simp [Matrix.conjTranspose_eq_transpose_of_trivial] }
  have hdiagCont : Continuous diagHom := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun d : Fin p → ℝ => Matrix.diagonal d i j)
    by_cases hij : i = j
    · subst j
      simpa [Matrix.diagonal] using (continuous_apply i : Continuous (fun d : Fin p → ℝ => d i))
    · simpa [Matrix.diagonal, hij] using (continuous_const : Continuous (fun _ : Fin p → ℝ => (0 : ℝ)))
  have hcfcDiag (d : Fin p → ℝ) : F (Matrix.diagonal d) =
      Matrix.diagonal (fun i => extendNonneg phi (d i)) := by
    have hs : IsSelfAdjoint (Matrix.diagonal d) := by
      change (Matrix.diagonal d)ᴴ = Matrix.diagonal d
      simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    let s : Finset ℝ := Finset.univ.image d
    let q := Lagrange.interpolate s id (extendNonneg phi)
    have hq (x : ℝ) (hx : x ∈ s) : q.eval x = extendNonneg phi x :=
      Lagrange.eval_interpolate_at_node (extendNonneg phi) (fun _ _ _ _ h => h) hx
    have hspec : spectrum ℝ (Matrix.diagonal d) ⊆ (↑s : Set ℝ) := by
      rw [spectrum_diagonal]
      rintro x ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    change cfc (extendNonneg phi) (Matrix.diagonal d) = _
    rw [cfc_congr (fun x hx => (hq x (hspec hx)).symm), cfc_polynomial q _ hs]
    change Polynomial.aeval (diagHom d) q = _
    rw [Polynomial.aeval_algHom_apply diagHom]
    change Matrix.diagonal (Polynomial.aeval d q) = _
    congr 1
    funext i
    have hv := Polynomial.aeval_algHom_apply (Pi.evalStarAlgHom ℝ (fun _ : Fin p => ℝ) i) d q
    have he : (Polynomial.aeval d q) i = q.eval (d i) := by
      simpa [Polynomial.aeval_def] using hv.symm
    rw [he]
    exact hq _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hcfcConj (Q : G) (B : Matrix (Fin p) (Fin p) ℝ) (hB : B.IsHermitian) :
      F (Q.val * B * Q.valᵀ) = Q.val * F B * Q.valᵀ := by
    let e := Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) (U Q)
    have he (C : Matrix (Fin p) (Fin p) ℝ) : e C = Q.val * C * Q.valᵀ := by
      rw [Unitary.conjStarAlgAut_apply]
      simp only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hecont : Continuous e := by
      change Continuous (fun C : Matrix (Fin p) (Fin p) ℝ => e C)
      simp only [he]
      fun_prop
    have hsa : IsSelfAdjoint B := Matrix.isHermitian_iff_isSelfAdjoint.mp hB
    have hesa : IsSelfAdjoint (e B) := by
      change star (e B) = e B
      rw [← map_star, hsa.star_eq]
    have hmap := StarAlgHomClass.map_cfc e (extendNonneg phi) B hphi.continuousOn hecont hsa hesa
    change e (F B) = F (e B) at hmap
    simpa only [he] using hmap.symm
  let Fext := H.piecewise F (fun _ => 0)
  have hFext : Measurable Fext :=
    hFcontinuous.measurable_piecewise continuous_const.continuousOn hH.measurableSet
  have hFextS (ω : Ω) : Fext (S ω) = A ω :=
    (Set.piecewise_eq_of_mem H _ _ (hSH ω)).trans (hFA ω)
  have hFextT (z : Ω × G) : Fext (T z) = z.2.val * D z.1 * z.2.valᵀ := by
    rw [show Fext (T z) = F (T z) from Set.piecewise_eq_of_mem H _ _ (hTH z)]
    change F (z.2.val * Matrix.diagonal (eigen z.1) * z.2.valᵀ) = _
    rw [hcfcConj, hcfcDiag]
    change (Matrix.diagonal (eigen z.1))ᴴ = Matrix.diagonal (eigen z.1)
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hhaar0 : haar Set.univ ≠ 0 :=
    (IsOpen.measure_pos haar isOpen_univ ⟨1, Set.mem_univ _⟩).ne'
  have hhaarTop : haar Set.univ ≠ ⊤ := (isCompact_univ.measure_lt_top (μ := haar)).ne
  letI : IsProbabilityMeasure m := ⟨by
    rw [show m = (haar Set.univ)⁻¹ • haar from rfl, Measure.smul_apply]
    exact ENNReal.inv_mul_cancel hhaar0 hhaarTop⟩
  letI : m.IsHaarMeasure :=
    Measure.IsHaarMeasure.smul haar (ENNReal.inv_ne_zero.mpr hhaarTop) (ENNReal.inv_ne_top.mpr hhaar0)
  let P := fun B : Matrix (Fin p) (Fin p) ℝ => ENNReal.ofReal (K (Fext B) ^ 2)
  have hP : Measurable P := by
    have hc : Continuous (fun B : Matrix (Fin p) (Fin p) ℝ => K B ^ 2) := by fun_prop
    exact (hc.measurable.comp hFext).ennreal_ofReal
  have hTransfer : (∫⁻ ω, P (S ω) ∂μ) = ∫⁻ z, P (T z) ∂(μ.prod m) := by
    rw [← lintegral_map' (hP.aemeasurable) hSmeas.aemeasurable,
      ← lintegral_map' (hP.aemeasurable) hTmeas, hLaw]
  let C : ℝ := 2 * (dotProduct w w)^2 * M^2 / ((p : ℝ) + 2)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hp2 : 0 < (p : ℝ) + 2 := by positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hphiBdd : BddAbove (Set.range (fun x : NNReal => |phi x|)) := by
    refine ⟨‖phi‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    simpa only [Real.norm_eq_abs] using phi.norm_coe_le_norm x
  have habs (t : ℝ) : |extendNonneg phi t| ≤ M := by
    exact le_ciSup hphiBdd (⟨max t 0, le_max_right t 0⟩ : NNReal)
  have hM : 0 ≤ M := (abs_nonneg _).trans (habs 0)
  have htraceD (ω : Ω) : Matrix.trace (D ω ^ 2) ≤ (p : ℝ) * M^2 := by
    unfold D
    rw [pow_two, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    calc
      _ ≤ ∑ _ : Fin p, M^2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← pow_two, ← sq_abs (extendNonneg phi (eigen ω i))]
        exact (sq_le_sq₀ (abs_nonneg _) hM).mpr (habs _)
      _ = _ := by simp
  have hInner (ω : Ω) : (∫⁻ Q : G, P (T (ω, Q)) ∂m) ≤ ENNReal.ofReal C := by
    let g := fun Q : G => (dotProduct w ((Q.val * D ω * Q.valᵀ) *ᵥ w) -
      dotProduct w w * Matrix.trace (D ω) / (p : ℝ)) ^ 2
    have hgcont : Continuous g := by
      unfold g dotProduct Matrix.mulVec
      fun_prop
    have hgint : Integrable g m := by
      apply hgcont.integrable_of_hasCompactSupport
      change IsCompact (closure _)
      exact isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)
    have hnonneg : 0 ≤ᶠ[ae m] g := Filter.Eventually.of_forall (fun _ => sq_nonneg _)
    have hg (Q : G) : P (T (ω, Q)) = ENNReal.ofReal (g Q) := by
      dsimp only [P]
      rw [hFextT]
      dsimp only [K, g]
      rw [htrace Q]
      congr 2
      ring
    calc
      _ = ∫⁻ Q : G, ENNReal.ofReal (g Q) ∂m := by simp only [hg]
      _ = ENNReal.ofReal (∫ Q : G, g Q ∂m) :=
        (ofReal_integral_eq_lintegral_ofReal hgint hnonneg).symm
      _ ≤ ENNReal.ofReal C := by
        apply ENNReal.ofReal_le_ofReal
        dsimp only [g]
        rw [haar_diagonal_quadratic_variance_55a0a022 p hp m (D ω) (hdiag ω) w]
        calc
          _ ≤ (2 * dotProduct w w ^ 2 / ((p : ℝ) * ((p : ℝ) + 2))) * ((p : ℝ) * M^2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact (sub_le_self _ (by positivity)).trans (htraceD ω)
          _ = C := by
            dsimp [C]
            field_simp
  have hMoment : (∫⁻ ω, P (S ω) ∂μ) ≤ ENNReal.ofReal C := by
    rw [hTransfer, lintegral_prod (fun z => P (T z)) (hP.comp_aemeasurable hTmeas)]
    calc
      _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal C ∂μ := lintegral_mono hInner
      _ = _ := by simp [lintegral_const]
  have hset : {ω : Ω | ENNReal.ofReal (ε^2) ≤ P (S ω)} =
      {ω : Ω | ε ≤ |K (A ω)|} := by
    ext ω
    change (ENNReal.ofReal (ε^2) ≤ ENNReal.ofReal (K (Fext (S ω))^2)) ↔ ε ≤ |K (A ω)|
    rw [hFextS, ← sq_abs (K (A ω))]
    have hpows : (ε^2 ≤ |K (A ω)|^2) ↔ ε ≤ |K (A ω)| :=
      sq_le_sq₀ hε.le (abs_nonneg _)
    constructor
    · intro h
      apply hpows.mp
      have he := ENNReal.toReal_mono (by simp) h
      rwa [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at he
    · exact fun h => ENNReal.ofReal_le_ofReal (hpows.mpr h)
  have hMarkov : ENNReal.ofReal (ε^2) * μ {ω : Ω | ENNReal.ofReal (ε^2) ≤ P (S ω)} ≤
      ENNReal.ofReal C :=
    (mul_meas_ge_le_lintegral (f := fun ω => P (S ω)) (hP.comp hSmeas)
      (ENNReal.ofReal (ε^2))).trans hMoment
  rw [hset] at hMarkov
  have hReal := ENNReal.toReal_mono (by simp) hMarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hC] at hReal
  change ε^2 * μ.real {ω : Ω | ε ≤ |K (A ω)|} ≤ C at hReal
  have hepsSq : 0 < ε^2 := by positivity
  change μ.real {ω : Ω | ε ≤ |K (A ω)|} ≤ _
  calc
    _ ≤ C / ε^2 := (le_div_iff₀ hepsSq).mpr (by nlinarith only [hReal])
    _ = _ := by
      dsimp only [C]
      field_simp [ne_of_gt hp2, ne_of_gt hepsSq]
  /- @proof-region region.target-node.session.3d4ebaae1fa25a8a end -/

end Statlib.Imported

