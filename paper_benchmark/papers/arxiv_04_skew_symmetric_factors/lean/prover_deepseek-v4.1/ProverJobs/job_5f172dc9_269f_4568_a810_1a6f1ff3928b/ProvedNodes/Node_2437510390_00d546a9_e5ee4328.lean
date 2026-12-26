import Lean
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Vocabulary
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Base
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.ProvedNodes.Node_2060660963_4b3b0d53_ccdbf0c2
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.ProvedNodes.Node_2812839380_140b01b9_8f4663da
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.ProvedNodes.Node_4100436823_ed90eca0_36e1e85d
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.ExternalNodes.Node_9286fec30d0548c29675
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.ExternalNodes.Node_ac646c891e3149308e20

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
theorem all_moments_outliers_and_bulk_bound_00d546a9 : ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ε : ℕ → ℕ → Ω → ℝ)
    (hε_meas : ∀ p : UpperTriIndex, Measurable (upperTriX ε p))
    (hε_indep : ProbabilityTheory.iIndepFun
      (fun p : UpperTriIndex => upperTriX ε p) μ)
    (hε_ident : ∀ p : UpperTriIndex,
      ProbabilityTheory.IdentDistrib (upperTriX ε p)
        (upperTriX ε ⟨(0, 1), by norm_num⟩) μ μ)
    (hε_mem : ∀ (p : UpperTriIndex) (m : ℕ), 1 ≤ m →
      MeasureTheory.MemLp (upperTriX ε p) (m : ENNReal) μ)
    (hε_mean : ∀ p : UpperTriIndex, ∫ ω, upperTriX ε p ω ∂μ = 0)
    (hε_second : ∀ p : UpperTriIndex, ∫ ω, (upperTriX ε p ω) ^ 2 ∂μ = (1 : ℝ))
    (r : ℕ) (τ : Fin r → ℝ)
    (hτ_pos : ∀ q : Fin r, 0 < τ q)
    (hτ_anti : Antitone τ)
    (u v : (n : ℕ) → Fin r → Fin n → ℝ)
    (h_ortho : ∀ n : ℕ, 2 * r ≤ n → IsOrthonormalPair (u n) (v n)),
    ∀ᵐ ω ∂μ,
      (∀ j : ℕ, 1 ≤ j → j ≤ supercriticalCount (1 : ℝ) τ →
        Tendsto (fun n => matrixEigenvalueProcess τ u v ε n j ω) atTop
          (𝓝 (thetaAt τ j + (thetaAt τ j)⁻¹))) ∧
      (∀ ε' : ℝ, 0 < ε' →
        ∀ᶠ n in Filter.atTop,
          supercriticalCount (1 : ℝ) τ + 1 ≤ n ∧
            matrixEigenvalueProcess τ u v ε n
              (supercriticalCount (1 : ℝ) τ + 1) ω ≤ 2 + ε') := by
  /- @proof-region region.target-node.session.cbb5ba6128923dd5 begin -/
  classical
  intro Ω _ μ _ ε hε_meas hε_indep hε_ident hε_mem hε_mean hε_second
    r τ hτ_pos hτ_anti u v h_ortho
  let p0 : UpperTriIndex := ⟨(0, 1), by norm_num⟩
  let ν : Measure ℝ := Measure.map (upperTriX ε p0) μ
  haveI : IsProbabilityMeasure ν :=
    MeasureTheory.Measure.isProbabilityMeasure_map (μ := μ)
      (f := upperTriX ε p0) (hε_meas p0).aemeasurable
  have hνmean : ∫ x : ℝ, x ∂ν = 0 := by
    rw [MeasureTheory.integral_map]
    · simpa [p0] using hε_mean p0
    · exact (hε_meas p0).aemeasurable
    · exact measurable_id.aestronglyMeasurable
  have hνsecond : ∫ x : ℝ, x ^ 2 ∂ν = (1 : ℝ) := by
    rw [MeasureTheory.integral_map]
    · simpa [p0] using hε_second p0
    · exact (hε_meas p0).aemeasurable
    · exact (measurable_id.pow_const 2).aestronglyMeasurable
  have hνint : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) ν := by
    intro k
    rcases eq_or_ne k 0 with hk0 | hk0
    · subst k
      simpa using (integrable_const (1 : ℝ) (μ := ν))
    · have hmem : MemLp (fun ω => upperTriX ε p0 ω) (k : ENNReal) μ :=
        hε_mem p0 k (Nat.one_le_iff_ne_zero.mpr hk0)
      have hint : Integrable (fun ω => |upperTriX ε p0 ω| ^ k) μ := by
        simpa [Real.norm_eq_abs] using hmem.integrable_norm_pow hk0
      refine (MeasureTheory.integrable_map_measure ?_ ?_).mpr ?_
      · exact (continuous_abs.pow k).aestronglyMeasurable
      · exact (hε_meas p0).aemeasurable
      · dsimp [ν]
        exact hint
  have hmap : ∀ p : UpperTriIndex, Measure.map (upperTriX ε p) μ = ν := by
    intro p
    simpa [ν, p0, upperTriX] using (hε_ident p).map_eq
  have hA7 :=
    PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.paper_50cb5d4118fe442f8b084f6b51bd5c0b
      (Ω := Ω) (μ := μ) ν hνmean hνsecond hνint
      ε hε_meas hε_indep hmap
  rcases hA7 with ⟨-, hA7_eig1, hA7_eign, -, -⟩
  let S : Finset ℝ :=
    (Finset.univ.filter (fun q : Fin r => (1 : ℝ) < τ q)).image τ
  let s : ℕ := S.card
  let e : Fin s ≃o {x // x ∈ S} := S.orderIsoOfFin rfl
  let ϑ : Fin s → ℝ := fun l => ((e (Fin.rev l) : {x // x ∈ S}) : ℝ)
  let k : Fin s → ℕ :=
    fun l => (Finset.univ.filter (fun q : Fin r => τ q = ϑ l)).card
  have hϑ_gt : ∀ l : Fin s, (1 : ℝ) < ϑ l := by
    intro l
    have hmem : ϑ l ∈ S := (e (Fin.rev l)).property
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hmem
    rcases hmem with ⟨q, hq, hqe⟩
    rw [← hqe]
    exact hq
  have hϑ_anti : StrictAnti ϑ := by
    intro a b hab
    have hrev : (Fin.rev b) < (Fin.rev a) := Fin.rev_strictAnti hab
    exact e.strictMono hrev
  have hϑ_occurs : ∀ l : Fin s, ∃ q : Fin r, τ q = ϑ l := by
    intro l
    have hmem : ϑ l ∈ S := (e (Fin.rev l)).property
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hmem
    rcases hmem with ⟨q, -, hq⟩
    exact ⟨q, hq⟩
  have hϑ_complete : ∀ q : Fin r, (1 : ℝ) < τ q → ∃ l : Fin s, τ q = ϑ l := by
    intro q hq
    have hmem : τ q ∈ S := by
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨q, hq, rfl⟩
    let x : Fin s := e.symm ⟨τ q, hmem⟩
    refine ⟨Fin.rev x, ?_⟩
    have hx : (e x : {x // x ∈ S}) = ⟨τ q, hmem⟩ := e.apply_symm_apply _
    calc
      τ q = (e x : {x // x ∈ S}) := by rw [hx]
      _ = (e (Fin.rev (Fin.rev x)) : {x // x ∈ S}) := by rw [Fin.rev_rev]
      _ = ϑ (Fin.rev x) := rfl
  have hk_mult : ∀ l : Fin s,
      k l = (Finset.univ.filter (fun q : Fin r => τ q = ϑ l)).card := by
    intro l
    rfl
  let rho : Fin s → ℝ := fun l => ϑ l + (ϑ l)⁻¹
  let Tsum : ℝ := ∑ q : Fin r, τ q
  let Lbar : ℝ := 4 + 2 * Tsum
  have hρ_gt_two : ∀ l : Fin s, (2 : ℝ) < rho l := by
    intro l
    have hx1 : 1 < ϑ l := hϑ_gt l
    have hx0 : ϑ l ≠ 0 := by linarith
    have hsqpos : 0 < (ϑ l - 1) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr (by linarith))
    dsimp [rho]
    field_simp [hx0]
    nlinarith
  have hρ_lt_L : ∀ l : Fin s, rho l < Lbar := by
    intro l
    rcases hϑ_occurs l with ⟨q, hq⟩
    have hTge : τ q ≤ Tsum := by
      dsimp [Tsum]
      exact Finset.single_le_sum (fun x _ => le_of_lt (hτ_pos x))
        (Finset.mem_univ q)
    have hinvlt : (ϑ l)⁻¹ < (1 : ℝ) :=
      inv_lt_one_of_one_lt₀ (hϑ_gt l)
    have hrhoeq : rho l = τ q + (ϑ l)⁻¹ := by
      dsimp [rho]
      rw [hq]
    dsimp [Lbar]
    linarith [hTge, hτ_pos q]
  let diagTheta : Fin (2 * r) → ℝ := fun i =>
    if h : (i : ℕ) < r then τ ⟨(i : ℕ), h⟩
    else -τ ⟨(i : ℕ) - r, by omega⟩
  let Θ : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ := Matrix.diagonal diagTheta
  have hΘdiag : Θ.IsDiag := Matrix.isDiag_diagonal diagTheta
  let msc : ℂ → ℂ := fun z =>
    ∫ x : ℝ, (((x : ℂ) - z)⁻¹) ∂
      Statlib.RandomMatrix.Vocabulary.semicircleMeasure
  let F : ℂ → ℂ := fun z =>
    ∏ q : Fin r,
      (1 + (τ q : ℂ) * msc z) * (1 - (τ q : ℂ) * msc z)
  have hdet_eq : ∀ a : ℝ,
      PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.limitingDeterminant Θ a =
        F (a : ℂ) := by
    intro a
    let z : ℂ := (a : ℂ)
    have hM :
        (1 + msc z • (Matrix.diagonal diagTheta).map (fun x : ℝ => (x : ℂ))) =
          Matrix.diagonal (fun i : Fin (2 * r) => 1 + msc z * (diagTheta i : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.smul_apply, Matrix.diagonal, Matrix.map_apply]
      · simp [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal,
          Matrix.map_apply, hij]
    have hdet_unfold :
        PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.limitingDeterminant Θ a =
          (1 + msc z • (Matrix.diagonal diagTheta).map (fun x : ℝ => (x : ℂ))).det := by
      simp only [PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.limitingDeterminant,
        Θ, z]
      rfl
    rw [hdet_unfold, hM, Matrix.det_diagonal]
    dsimp [F]
    let h2 : r + r = 2 * r := by omega
    let eqv : Fin r ⊕ Fin r ≃ Fin (2 * r) :=
      finSumFinEquiv.trans (finCongr h2)
    have hprod_reindex :
        (∏ i : Fin (2 * r), (1 + msc z * (diagTheta i : ℂ))) =
          ∏ x : Fin r ⊕ Fin r, (1 + msc z * (diagTheta (eqv x) : ℂ)) := by
      symm
      exact Fintype.prod_equiv eqv
        (fun x => 1 + msc z * (diagTheta (eqv x) : ℂ))
        (fun i => 1 + msc z * (diagTheta i : ℂ)) (fun _ => rfl)
    rw [hprod_reindex, Fintype.prod_sum_type]
    have hfirst :
        (∏ i : Fin r, (1 + msc z * (diagTheta (eqv (Sum.inl i)) : ℂ))) =
          ∏ q : Fin r, (1 + (τ q : ℂ) * msc z) := by
      apply Finset.prod_congr rfl
      intro q _
      have hval : (diagTheta (eqv (Sum.inl q)) : ℝ) = τ q := by
        dsimp [diagTheta, eqv]
        simp [finSumFinEquiv, finCongr]
      rw [hval]
      ring
    have hsecond :
        (∏ i : Fin r, (1 + msc z * (diagTheta (eqv (Sum.inr i)) : ℂ))) =
          ∏ q : Fin r, (1 - (τ q : ℂ) * msc z) := by
      apply Finset.prod_congr rfl
      intro q _
      have hval : diagTheta (eqv (Sum.inr q)) = -τ q := by
        dsimp [diagTheta, eqv]
        simp [finSumFinEquiv, finCongr]
      rw [hval]
      norm_num
      ring
    rw [hfirst, hsecond]
    rw [← Finset.prod_mul_distrib]
  have hpert : ∀ (n : ℕ) (ω : Ω),
      PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.perturbedHermitianMatrix
          ε u v Θ n ω =
        observedHermitianMatrix τ u v ε n ω := by
    intro n ω
    have hnoise :
        ((Real.sqrt (n : ℝ))⁻¹ •
            (PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.skewNoiseMatrix
              ε n ω).map (fun x : ℝ => Complex.I * (x : ℂ))) =
          ((Real.sqrt (n : ℝ))⁻¹ • skewNoiseMatrix ε n ω).map
            (fun x : ℝ => Complex.I * (x : ℂ)) := by
      ext a b
      simp only [Matrix.smul_apply, Matrix.map_apply, Complex.real_smul,
        smul_eq_mul, Complex.ofReal_mul,
        PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.skewNoiseMatrix,
        skewNoiseMatrix]
      ring
    have hsignal :
        (PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.signalSubspaceMatrix
            (u n) (v n) *
          Θ.map (fun x : ℝ => (x : ℂ)) *
            (PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.signalSubspaceMatrix
              (u n) (v n)).conjTranspose) =
          (signalMatrix τ (u n) (v n)).map (fun x : ℝ => Complex.I * (x : ℂ)) := by
      have hDmap :
          Θ.map (fun x : ℝ => (x : ℂ)) =
            Matrix.diagonal (fun k : Fin (2 * r) => (diagTheta k : ℂ)) := by
        ext a b
        by_cases hab : a = b
        · subst hab
          simp [Θ, Matrix.map_apply, Matrix.diagonal]
        · simp [Θ, Matrix.map_apply, Matrix.diagonal, hab]
      rw [hDmap]
      ext i j
      simp only [PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.signalSubspaceMatrix,
        PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.wPlus,
        PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.wMinus,
        diagTheta, Matrix.mul_apply, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.map_apply, signalMatrix]
      let h2 : r + r = 2 * r := by omega
      let eqv : Fin r ⊕ Fin r ≃ Fin (2 * r) :=
        finSumFinEquiv.trans (finCongr h2)
      rw [← Equiv.sum_comp eqv, Fintype.sum_sum_type]
      simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q _
      have hlin : ((eqv (Sum.inl q) : Fin (2 * r)) : ℕ) = q.val := by
        simp [eqv]
      have hrin : ((eqv (Sum.inr q) : Fin (2 * r)) : ℕ) = r + q.val := by
        simp [eqv]
        omega
      have hql : q.val < r := q.isLt
      have hnr : ¬ (r + q.val < r) := by omega
      have hsub : r + q.val - r = q.val := by omega
      have hsqrt2_sq : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = (2 : ℂ) := by
        norm_cast
        rw [Real.sq_sqrt]
        norm_num
      have hsqrt2_ne : (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := by
        intro hh
        rw [hh] at hsqrt2_sq
        norm_num at hsqrt2_sq
      simp only [hlin, hrin]
      simp [hql, hnr, hsub, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      field_simp [hsqrt2_ne]
      ring_nf
      rw [hsqrt2_sq]
    have hhermitian :
        PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.hermitianNoiseMatrix
            ε n ω =
          (Real.sqrt (n : ℝ))⁻¹ •
            (PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.skewNoiseMatrix
              ε n ω).map (fun x : ℝ => Complex.I * (x : ℂ)) := by
      ext a b
      simp only [PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.hermitianNoiseMatrix,
        Matrix.smul_apply, Matrix.map_apply, Complex.real_smul, Complex.ofReal_inv,
        smul_eq_mul]
    calc
      PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.perturbedHermitianMatrix
          ε u v Θ n ω =
        PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.hermitianNoiseMatrix
            ε n ω +
          (PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.signalSubspaceMatrix
              (u n) (v n) *
            Θ.map (fun x : ℝ => (x : ℂ)) *
              (PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.signalSubspaceMatrix
                (u n) (v n)).conjTranspose) := rfl
      _ = ((Real.sqrt (n : ℝ))⁻¹ •
              (PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.skewNoiseMatrix
                ε n ω).map (fun x : ℝ => Complex.I * (x : ℂ))) +
            (PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.signalSubspaceMatrix
              (u n) (v n) *
            Θ.map (fun x : ℝ => (x : ℂ)) *
              (PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.signalSubspaceMatrix
                (u n) (v n)).conjTranspose) := by rw [hhermitian]
      _ = ((Real.sqrt (n : ℝ))⁻¹ • skewNoiseMatrix ε n ω).map
              (fun x : ℝ => Complex.I * (x : ℂ)) +
            (signalMatrix τ (u n) (v n)).map
              (fun x : ℝ => Complex.I * (x : ℂ)) := by
            rw [hnoise, hsignal]
      _ = (signalMatrix τ (u n) (v n) +
              (Real.sqrt (n : ℝ))⁻¹ • skewNoiseMatrix ε n ω).map
                (fun x : ℝ => Complex.I * (x : ℂ)) := by
            ext a b
            simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
              smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
            ring
      _ = observedHermitianMatrix τ u v ε n ω := by
            simp only [observedHermitianMatrix, realObservationMatrix]
  let m : ℕ := supercriticalCount (1 : ℝ) τ
  let p : Fin s → ℕ := fun l =>
    (Finset.univ.filter (fun q : Fin r => ϑ l < τ q)).card
  have hm_le_r : m ≤ r := by
    dsimp [m, supercriticalCount]
    simpa using (Finset.card_filter_le (s := Finset.univ)
      (p := fun j : Fin r => (1 : ℝ) < τ j))
  have hρ_strict : StrictAnti rho := by
    intro l l' hll
    have hx : 1 < ϑ l := hϑ_gt l
    have hy : 1 < ϑ l' := hϑ_gt l'
    have hxy : ϑ l' < ϑ l := hϑ_anti hll
    have hxpos : 0 < ϑ l := by linarith
    have hypos : 0 < ϑ l' := by linarith
    have hprodpos : 0 < ϑ l * ϑ l' := mul_pos hxpos hypos
    have hprodgt : 1 < ϑ l * ϑ l' := by
      have h1 : 0 < (ϑ l - 1) * (ϑ l' - 1) :=
        mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)
      nlinarith
    have hdiff :
        rho l - rho l' =
          (ϑ l - ϑ l') * (ϑ l * ϑ l' - 1) / (ϑ l * ϑ l') := by
      dsimp [rho]
      field_simp [ne_of_gt hxpos, ne_of_gt hypos]
      ring
    have hnumpos : 0 < (ϑ l - ϑ l') * (ϑ l * ϑ l' - 1) :=
      mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hprodgt)
    have hpos : 0 < rho l - rho l' := by
      rw [hdiff]
      exact div_pos hnumpos hprodpos
    linarith
  have hgap_exists : ∃ g : ℝ, 0 < g ∧ ∀ l : Fin s, (2 : ℝ) + g < rho l := by
    by_cases hs : s = 0
    · refine ⟨1, by norm_num, ?_⟩
      intro l
      have hfin0 : Fin 0 := hs ▸ l
      nomatch hfin0
    · have hpos : 0 < s := Nat.pos_of_ne_zero hs
      let l0 : Fin s := ⟨0, hpos⟩
      obtain ⟨lmin, -, hmin⟩ :=
        Finset.exists_min_image (Finset.univ : Finset (Fin s))
          (fun l => rho l - 2) ⟨l0, Finset.mem_univ _⟩
      refine ⟨(rho lmin - 2) / 2, ?_, ?_⟩
      · have hpos2 : 0 < rho lmin - 2 := sub_pos.mpr (hρ_gt_two lmin)
        positivity
      · intro l
        have hle : rho lmin - 2 ≤ rho l - 2 := hmin l (Finset.mem_univ _)
        have hpos2 : 0 < rho lmin - 2 := sub_pos.mpr (hρ_gt_two lmin)
        linarith
  have hF_real_zero : ∀ z : ℝ, 2 < z →
      (F (z : ℂ) = 0 ↔
        ∃ q : Fin r, (1 : ℝ) < τ q ∧ z = τ q + (τ q)⁻¹) := by
    intro z hz
    have hzs := semicircular_det_zero_structure_4b3b0d53 r τ hτ_pos hτ_anti
    simpa [F, msc] using (hzs.1 z hz)
  have hA10_fixed :
      ∀ (δ0 : ℝ), 0 < δ0 → ∀ (η : Fin s → ℝ), (∀ l : Fin s, 0 < η l) →
        ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
          ∀ a : ℝ,
            a ∈ (Set.Icc (2 + δ0) Lbar \
              ⋃ l : Fin s, Set.Ioo (rho l - η l) (rho l + η l)) →
            a ∉ spectrum ℝ (observedHermitianMatrix τ u v ε n ω) := by
    intro δ0 hδ0 η hηpos
    let K : Set ℝ := Set.Icc (2 + δ0) Lbar \
      ⋃ l : Fin s, Set.Ioo (rho l - η l) (rho l + η l)
    have hopen : IsOpen (⋃ l : Fin s, Set.Ioo (rho l - η l) (rho l + η l)) :=
      isOpen_iUnion (fun l => isOpen_Ioo)
    have hKclosed : IsClosed K := by
      dsimp [K]
      exact isClosed_Icc.inter hopen.isClosed_compl
    have hKcompact : IsCompact K := by
      dsimp [K]
      exact isCompact_Icc.of_isClosed_subset hKclosed (fun a ha => ha.1)
    have hKsubset : K ⊆ (Set.Icc (-2 : ℝ) 2)ᶜ := by
      intro a ha
      simp only [Set.mem_compl_iff, Set.mem_Icc]
      intro h
      linarith [ha.1.1, hδ0]
    have hKnonzero : ∀ a : ℝ, a ∈ K →
        PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.limitingDeterminant
            Θ a ≠ 0 := by
      intro a ha hzero
      rw [hdet_eq a] at hzero
      have ha_gt2 : 2 < a := by linarith [ha.1.1, hδ0]
      rcases (hF_real_zero a ha_gt2).mp hzero with ⟨q, hq, haeq⟩
      rcases hϑ_complete q hq with ⟨l, hql⟩
      have harho : a = rho l := by
        dsimp [rho]
        rw [haeq, ← hql]
      have hopenmem :
          a ∈ (⋃ l : Fin s, Set.Ioo (rho l - η l) (rho l + η l)) := by
        refine Set.mem_iUnion.mpr ⟨l, ?_⟩
        rw [harho]
        have hηl := hηpos l
        constructor <;> linarith
      exact ha.2 hopenmem
    have hE :=
      PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.paper_38771a0d44e94aa0ad984b8b46b4ea3c
        (Ω := Ω) (μ := μ) ε hε_meas hε_indep hε_ident hε_mem hε_mean hε_second
        r τ hτ_pos hτ_anti u v h_ortho Θ hΘdiag K hKcompact hKsubset hKnonzero
    filter_upwards [hE] with ω hω
    filter_upwards [hω] with n hn a ha
    have hspec := hn a ha
    rw [hpert n ω] at hspec
    exact hspec
  have hW_isHerm : ∀ (n : ℕ) (ω : Ω),
      (PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.hermitianNoiseMatrix
        ε n ω).IsHermitian := by
    intro n ω
    apply Matrix.IsHermitian.ext
    intro i j
    have hskew_ext :
        PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.skewNoiseMatrix
            ε n ω j i =
          - PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.skewNoiseMatrix
              ε n ω i j := by
      simpa [PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.skewNoiseMatrix,
        skewNoiseMatrix] using skewNoiseMatrix_skew ε n ω i j
    simp only [PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.hermitianNoiseMatrix,
      Matrix.map_apply, Matrix.smul_apply]
    rw [hskew_ext]
    simp [Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  have hW_eq : ∀ (n : ℕ) (ω : Ω),
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix
          ε n ω =
        PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.hermitianNoiseMatrix
          ε n ω := by
    intro n ω
    simp only [PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix,
      PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.hermitianNoiseMatrix,
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.skewNoiseMatrix,
      PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.skewNoiseMatrix,
      skewNoiseMatrix]
    ext a b
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul,
      Complex.ofReal_inv]
    ring
  have hW_isHerm_50 : ∀ (n : ℕ) (ω : Ω),
      (PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix
        ε n ω).IsHermitian := by
    intro n ω
    rw [hW_eq n ω]
    exact hW_isHerm n ω
  have hNoise_top : ∀ (n : ℕ) (ω : Ω), (hn : 1 ≤ n) →
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess
          ε n 1 ω =
        descendingEigenvalues (hW_isHerm_50 n ω) ⟨0, by omega⟩ := by
    intro n ω hn
    simp only [PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess,
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.jthEigenvalue,
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.descendingEigenvalues,
      descendingEigenvalues]
    rw [dif_pos (show 1 ≤ 1 ∧ 1 ≤ n by omega)]
  have hNoise_bot : ∀ (n : ℕ) (ω : Ω), (hn : 1 ≤ n) →
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess
          ε n n ω =
        descendingEigenvalues (hW_isHerm_50 n ω) ⟨n - 1, by omega⟩ := by
    intro n ω hn
    simp only [PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess,
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.jthEigenvalue,
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.descendingEigenvalues,
      descendingEigenvalues]
    rw [dif_pos (show 1 ≤ n ∧ n ≤ n by omega)]
  have hRouche_fixed : ∀ (η : Fin s → ℝ),
      (∀ l : Fin s, 0 < η l) →
      (∀ l l' : Fin s, l ≠ l' → ∀ z : ℂ,
        ¬ (‖z - ((rho l : ℝ) : ℂ)‖ ≤ η l ∧
           ‖z - ((rho l' : ℝ) : ℂ)‖ ≤ η l')) →
      (∀ l : Fin s, ∀ z : ℂ,
        ‖z - ((rho l : ℝ) : ℂ)‖ ≤ η l → 2 < z.re) →
      (∀ l : Fin s,
        (∀ z : ℂ,
          ‖z - ((rho l : ℝ) : ℂ)‖ = η l → F z ≠ 0) ∧
        (∀ z : ℂ,
          ‖z - ((rho l : ℝ) : ℂ)‖ ≤ η l →
          z ≠ ((rho l : ℝ) : ℂ) → F z ≠ 0)) →
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ l : Fin s,
        (Finset.univ.filter (fun j : Fin n =>
          (rho l - η l) <
              descendingEigenvalues
                (observedHermitian_isHermitian τ u v ε n ω) j ∧
            descendingEigenvalues
                (observedHermitian_isHermitian τ u v ε n ω) j <
              (rho l + η l))).card = k l := by
    intro η hηpos hdisj hre hFne
    exact rouche_disk_count_140b01b9
      (Ω := Ω) (μ := μ) ε hε_meas hε_indep hε_ident hε_mem hε_mean hε_second
      r τ hτ_pos hτ_anti u v h_ortho s ϑ k hϑ_gt hϑ_anti hϑ_occurs
      hϑ_complete hk_mult η ⟨hηpos, hdisj, hre, hFne⟩
  have hWeyl : ∀ (n : ℕ) (ω : Ω), (hn1 : 1 ≤ n) → (hnr : 2 * r ≤ n) →
      ∀ i : Fin n,
        descendingEigenvalues (observedHermitian_isHermitian τ u v ε n ω) i ≤
          descendingEigenvalues (hW_isHerm_50 n ω) ⟨0, by omega⟩ + Tsum := by
    have hQuadW : ∀ (n : ℕ) (ω : Ω), (hn : 1 ≤ n) → ∀ (x : Fin n → ℂ),
        (hW_isHerm_50 n ω).eigenvalues₀ ⟨0, by
          rw [Fintype.card_fin]; omega⟩ * (∑ k : Fin n, Complex.normSq (x k)) ≥
          Complex.re (star x ⬝ᵥ
            (PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix
              ε n ω).mulVec x) := by
      intro n ω hn x
      let A : Matrix (Fin n) (Fin n) ℂ :=
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix
          ε n ω
      let hA : A.IsHermitian := hW_isHerm_50 n ω
      have hmul : (Finset.univ.val.map hA.eigenvalues : Multiset ℝ) =
          Finset.univ.val.map hA.eigenvalues₀ := by
        apply Multiset.map_injective (f := fun y : ℝ => (y : ℂ))
          Complex.ofReal_injective
        rw [Multiset.map_map, Multiset.map_map]
        change Multiset.map (RCLike.ofReal ∘ hA.eigenvalues) Finset.univ.val =
          Multiset.map (RCLike.ofReal ∘ hA.eigenvalues₀) Finset.univ.val
        rw [← hA.roots_charpoly_eq_eigenvalues,
          hA.roots_charpoly_eq_eigenvalues₀]
      have hEig_le_top : ∀ j : Fin n,
          hA.eigenvalues j ≤ hA.eigenvalues₀ ⟨0, by
            rw [Fintype.card_fin]; omega⟩ := by
        intro j
        have hmem : hA.eigenvalues j ∈ Finset.univ.val.map hA.eigenvalues := by
          simp
        rw [hmul] at hmem
        rcases Multiset.mem_map.mp hmem with ⟨a, -, ha⟩
        have htop_le :
            (⟨0, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin n))) ≤ a := by
          show (0 : ℕ) ≤ a.val
          omega
        have hle := hA.eigenvalues₀_antitone htop_le
        linarith
      let xE : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 x
      let b := hA.eigenvectorBasis
      let c : Fin n → ℂ := fun j => (b.repr xE).ofLp j
      have hc : ∀ j : Fin n, c j = inner ℂ (b j) xE := by
        intro j
        simpa [c] using (b.repr_apply_apply xE j)
      have hx : x = ∑ j : Fin n, c j • (b j).ofLp := by
        have h := congrArg (fun y : EuclideanSpace ℂ (Fin n) => y.ofLp)
          (b.sum_repr xE)
        simpa [xE, c] using h.symm
      have hmulvec : A.mulVec x =
          ∑ j : Fin n, (c j * (hA.eigenvalues j : ℂ)) • (b j).ofLp := by
        rw [hx]
        simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
        apply Finset.sum_congr rfl
        intro j _
        rw [hA.mulVec_eigenvectorBasis j]
        ext i
        simp [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
        ring
      have hb_ortho : ∀ j k : Fin n,
          star (b j).ofLp ⬝ᵥ (b k).ofLp = if j = k then (1 : ℂ) else 0 := by
        intro j k
        have h := b.inner_eq_ite j k
        simpa [dotProduct, EuclideanSpace, PiLp.inner_apply, mul_comm] using h
      have hdot : star x ⬝ᵥ A.mulVec x =
          ∑ j : Fin n, (Complex.normSq (c j) : ℂ) * (hA.eigenvalues j : ℂ) := by
        rw [hmulvec, hx]
        calc
          star (∑ j : Fin n, c j • (b j).ofLp) ⬝ᵥ
              (∑ k : Fin n,
                (c k * (hA.eigenvalues k : ℂ)) • (b k).ofLp) =
            ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
              (star (c j) * (c k * (hA.eigenvalues k : ℂ))) *
                (star ((b j).ofLp i) * (b k).ofLp i) := by
            simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              star_sum, Pi.star_apply, star_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k _
            ring
          _ = ∑ j : Fin n, ∑ k : Fin n,
              (star (c j) * (c k * (hA.eigenvalues k : ℂ))) *
                (star (b j).ofLp ⬝ᵥ (b k).ofLp) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro k _
            rw [← Finset.mul_sum]
            rfl
          _ = ∑ j : Fin n,
              (Complex.normSq (c j) : ℂ) * (hA.eigenvalues j : ℂ) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.sum_eq_single j]
            · simp only [hb_ortho j j, if_true, mul_one]
              have hcc : star (c j) * c j =
                  (Complex.normSq (c j) : ℂ) := by
                rw [Complex.star_def, mul_comm, Complex.mul_conj]
              rw [← mul_assoc, hcc]
            · intro k _ hkj
              simp [hb_ortho j k, show j ≠ k from fun h => hkj h.symm]
            · intro hj
              exfalso
              exact hj (Finset.mem_univ j)
      have hQuadEq : Complex.re (star x ⬝ᵥ A.mulVec x) =
          ∑ j : Fin n, Complex.normSq (c j) * hA.eigenvalues j := by
        rw [hdot, Complex.re_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Complex.mul_re]
        simp
      have hParseval : (∑ j : Fin n, Complex.normSq (c j)) =
          ∑ k : Fin n, Complex.normSq (x k) := by
        calc
          (∑ j : Fin n, Complex.normSq (c j)) =
              ∑ j : Fin n, ‖inner ℂ (b j) xE‖ ^ 2 := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hc j, Complex.normSq_eq_norm_sq]
          _ = ‖xE‖ ^ 2 := b.sum_sq_norm_inner_right xE
          _ = ∑ k : Fin n, Complex.normSq (x k) := by
            rw [EuclideanSpace.norm_sq_eq]
            apply Finset.sum_congr rfl
            intro k _
            dsimp [xE]
            rw [Complex.normSq_eq_norm_sq]
      rw [hQuadEq]
      calc
        (∑ j : Fin n, Complex.normSq ((hA.eigenvectorBasis.repr
              (WithLp.toLp 2 x)).ofLp j) * hA.eigenvalues j) ≤
            ∑ j : Fin n, Complex.normSq ((hA.eigenvectorBasis.repr
              (WithLp.toLp 2 x)).ofLp j) *
                hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
          apply Finset.sum_le_sum
          intro j _
          have hnn : 0 ≤ Complex.normSq ((hA.eigenvectorBasis.repr
              (WithLp.toLp 2 x)).ofLp j) := Complex.normSq_nonneg _
          exact mul_le_mul_of_nonneg_left (hEig_le_top j) hnn
        _ = hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ *
            (∑ j : Fin n, Complex.normSq ((hA.eigenvectorBasis.repr
              (WithLp.toLp 2 x)).ofLp j)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ *
            (∑ k : Fin n, Complex.normSq (x k)) := by rw [hParseval]
    have hBessel : ∀ (n : ℕ), 2 * r ≤ n → ∀ (a : Fin n → ℝ),
        (∑ q : Fin r,
          ((∑ i : Fin n, a i * u n q i) ^ 2 +
            (∑ i : Fin n, a i * v n q i) ^ 2)) ≤
          (∑ i : Fin n, a i ^ 2) := by
      intro n hn a
      let w : Fin r ⊕ Fin r → Fin n → ℝ := Sum.elim (u n) (v n)
      let c : Fin r ⊕ Fin r → ℝ := fun p => ∑ i : Fin n, a i * w p i
      let R : Fin n → ℝ := fun i => ∑ p : Fin r ⊕ Fin r, c p * w p i
      have hortho : ∀ p q : Fin r ⊕ Fin r,
          (∑ i : Fin n, w p i * w q i) = if p = q then (1 : ℝ) else 0 :=
        h_ortho n hn
      have hcross : (∑ i : Fin n, a i * R i) = ∑ p : Fin r ⊕ Fin r, c p ^ 2 := by
        dsimp [R, c]
        calc
          (∑ i : Fin n, a i * ∑ p : Fin r ⊕ Fin r,
              (∑ j : Fin n, a j * w p j) * w p i) =
            ∑ i : Fin n, ∑ p : Fin r ⊕ Fin r,
              (∑ j : Fin n, a j * w p j) * (a i * w p i) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p _
            ring
          _ = ∑ p : Fin r ⊕ Fin r, ∑ i : Fin n,
              (∑ j : Fin n, a j * w p j) * (a i * w p i) := by
            rw [Finset.sum_comm]
          _ = ∑ p : Fin r ⊕ Fin r,
              (∑ i : Fin n, a i * w p i) * (∑ i : Fin n, a i * w p i) := by
            apply Finset.sum_congr rfl
            intro p _
            rw [Finset.mul_sum]
          _ = ∑ p : Fin r ⊕ Fin r, (∑ i : Fin n, a i * w p i) ^ 2 := by
            apply Finset.sum_congr rfl
            intro p _
            rw [sq]
      have hRnorm : (∑ i : Fin n, R i ^ 2) = ∑ p : Fin r ⊕ Fin r, c p ^ 2 := by
        dsimp [R]
        calc
          (∑ i : Fin n, (∑ p : Fin r ⊕ Fin r, c p * w p i) ^ 2) =
            ∑ i : Fin n, ∑ p : Fin r ⊕ Fin r, ∑ q : Fin r ⊕ Fin r,
              (c p * w p i) * (c q * w q i) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [sq, Finset.sum_mul_sum]
          _ = ∑ p : Fin r ⊕ Fin r, ∑ i : Fin n, ∑ q : Fin r ⊕ Fin r,
              (c p * w p i) * (c q * w q i) := by
            rw [Finset.sum_comm]
          _ = ∑ p : Fin r ⊕ Fin r, ∑ q : Fin r ⊕ Fin r, ∑ i : Fin n,
              (c p * w p i) * (c q * w q i) := by
            apply Finset.sum_congr rfl
            intro p _
            rw [Finset.sum_comm]
          _ = ∑ p : Fin r ⊕ Fin r, ∑ q : Fin r ⊕ Fin r,
              c p * c q * (∑ i : Fin n, w p i * w q i) := by
            apply Finset.sum_congr rfl
            intro p _
            apply Finset.sum_congr rfl
            intro q _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
          _ = ∑ p : Fin r ⊕ Fin r, c p ^ 2 := by
            apply Finset.sum_congr rfl
            intro p _
            simp only [hortho]
            rw [Finset.sum_eq_single p]
            · simp only [if_true, mul_one]
              ring
            · intro b _ hbp
              simp [show p ≠ b from fun h => hbp h.symm]
            · intro hp
              exfalso
              exact hp (Finset.mem_univ p)
      have hexp : (∑ i : Fin n, (a i - R i) ^ 2) =
          (∑ i : Fin n, a i ^ 2) - 2 * (∑ i : Fin n, a i * R i) +
            (∑ i : Fin n, R i ^ 2) := by
        calc
          (∑ i : Fin n, (a i - R i) ^ 2) =
            ∑ i : Fin n, (a i ^ 2 - 2 * (a i * R i) + R i ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
          _ = (∑ i : Fin n, a i ^ 2) - (∑ i : Fin n, 2 * (a i * R i)) +
              (∑ i : Fin n, R i ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = (∑ i : Fin n, a i ^ 2) - 2 * (∑ i : Fin n, a i * R i) +
              (∑ i : Fin n, R i ^ 2) := by
            rw [← Finset.mul_sum]
      have hnonneg : 0 ≤ ∑ i : Fin n, (a i - R i) ^ 2 :=
        Finset.sum_nonneg (fun i _ => sq_nonneg (a i - R i))
      have hsumle : (∑ p : Fin r ⊕ Fin r, c p ^ 2) ≤ ∑ i : Fin n, a i ^ 2 := by
        rw [← hRnorm] at hcross
        rw [← hcross] at hexp
        linarith
      have hfin : (∑ p : Fin r ⊕ Fin r, c p ^ 2) =
          ∑ q : Fin r,
            ((∑ i : Fin n, a i * u n q i) ^ 2 +
              (∑ i : Fin n, a i * v n q i) ^ 2) := by
        rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
        simp [c, w]
      rw [← hfin]
      exact hsumle
    have hSignalBound : ∀ (n : ℕ), 2 * r ≤ n → ∀ (ω : Ω) (x : Fin n → ℂ),
        Complex.re (star x ⬝ᵥ
          ((observedHermitianMatrix τ u v ε n ω -
            PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix
              ε n ω).mulVec x)) ≤ Tsum * (∑ k : Fin n, Complex.normSq (x k)) := by
      intro n hn ω x
      let S : Matrix (Fin n) (Fin n) ℝ := signalMatrix τ (u n) (v n)
      let C : Matrix (Fin n) (Fin n) ℂ := S.map (fun y : ℝ => Complex.I * (y : ℂ))
      have hobs : observedHermitianMatrix τ u v ε n ω -
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix
            ε n ω = C := by
        rw [hW_eq n ω]
        ext i j
        simp only [Matrix.sub_apply, observedHermitianMatrix, realObservationMatrix,
          PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.hermitianNoiseMatrix,
          PaperProofTasks.job_paper_38771a0d44e94aa0ad984b8b46b4ea3c.Statlib.Imported.skewNoiseMatrix,
          skewNoiseMatrix,
          Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Complex.real_smul,
          smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv,
          C, S, signalMatrix, Matrix.of_apply]
        ring
      have hSskew : ∀ i j : Fin n, S j i = - S i j := by
        intro i j
        dsimp [S, signalMatrix, Matrix.of_apply]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro t _
        ring
      let a : Fin n → ℝ := fun i => (x i).re
      let b : Fin n → ℝ := fun i => (x i).im
      have hterm : ∀ (z w : ℂ) (r : ℝ),
          (star z * (Complex.I * (r : ℂ) * w)).re =
            r * (w.re * z.im - z.re * w.im) := by
        intro z w r
        simp only [Complex.star_def, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hQ1 : Complex.re (star x ⬝ᵥ (C.mulVec x)) =
          ∑ i : Fin n, ∑ j : Fin n,
            S i j * (a j * b i - a i * b j) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, C, Matrix.map_apply,
          Finset.mul_sum]
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl
        intro j _
        have ht := hterm (x i) (x j) (S i j)
        simpa [a, b, mul_assoc] using ht
      have hQ2 : (∑ i : Fin n, ∑ j : Fin n,
            S i j * (a j * b i - a i * b j)) =
          -2 * (∑ i : Fin n, ∑ j : Fin n, S i j * (a i * b j)) := by
        have hA : (∑ i : Fin n, ∑ j : Fin n, S i j * (a j * b i)) =
            - (∑ i : Fin n, ∑ j : Fin n, S i j * (a i * b j)) := by
          calc
            (∑ i : Fin n, ∑ j : Fin n, S i j * (a j * b i)) =
              ∑ j : Fin n, ∑ i : Fin n, S i j * (a j * b i) := by
                rw [Finset.sum_comm]
            _ = ∑ i : Fin n, ∑ j : Fin n, - (S i j * (a i * b j)) := by
                apply Finset.sum_congr rfl
                intro i _
                apply Finset.sum_congr rfl
                intro j _
                have hs : S j i = -S i j := hSskew i j
                rw [hs]
                ring
            _ = - (∑ i : Fin n, ∑ j : Fin n, S i j * (a i * b j)) := by
                simp_rw [Finset.sum_neg_distrib]
        calc
          (∑ i : Fin n, ∑ j : Fin n, S i j * (a j * b i - a i * b j)) =
            ∑ i : Fin n, ∑ j : Fin n,
              (S i j * (a j * b i) - S i j * (a i * b j)) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              ring
          _ = (∑ i : Fin n, ∑ j : Fin n, S i j * (a j * b i)) -
              (∑ i : Fin n, ∑ j : Fin n, S i j * (a i * b j)) := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro i _
              rw [← Finset.sum_sub_distrib]
          _ = -2 * (∑ i : Fin n, ∑ j : Fin n, S i j * (a i * b j)) := by
              rw [hA]
              ring
      have hQ3 : (∑ i : Fin n, ∑ j : Fin n, S i j * (a i * b j)) =
          ∑ t : Fin r, τ t *
            ((∑ i : Fin n, a i * u n t i) *
                (∑ j : Fin n, b j * v n t j) -
              (∑ i : Fin n, a i * v n t i) *
                (∑ j : Fin n, b j * u n t j)) := by
        calc
          (∑ i : Fin n, ∑ j : Fin n, S i j * (a i * b j)) =
            ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin r,
              τ t * ((u n t i * v n t j - v n t i * u n t j) * (a i * b j)) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              dsimp [S, signalMatrix, Matrix.of_apply]
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro t _
              ring
          _ = ∑ i : Fin n, ∑ t : Fin r, ∑ j : Fin n,
              τ t * ((u n t i * v n t j - v n t i * u n t j) * (a i * b j)) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_comm]
          _ = ∑ t : Fin r, ∑ i : Fin n, ∑ j : Fin n,
              τ t * ((u n t i * v n t j - v n t i * u n t j) * (a i * b j)) := by
              rw [Finset.sum_comm]
          _ = ∑ t : Fin r, τ t *
            ((∑ i : Fin n, a i * u n t i) *
                (∑ j : Fin n, b j * v n t j) -
              (∑ i : Fin n, a i * v n t i) *
                (∑ j : Fin n, b j * u n t j)) := by
              apply Finset.sum_congr rfl
              intro t _
              have hpull : (∑ i : Fin n, ∑ j : Fin n,
                  τ t * ((u n t i * v n t j - v n t i * u n t j) * (a i * b j))) =
                  τ t * (∑ i : Fin n, ∑ j : Fin n,
                    (u n t i * v n t j - v n t i * u n t j) * (a i * b j)) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i _
                rw [Finset.mul_sum]
              rw [hpull]
              have hsplit : (∑ i : Fin n, ∑ j : Fin n,
                  (u n t i * v n t j - v n t i * u n t j) * (a i * b j)) =
                  (∑ i : Fin n, ∑ j : Fin n, (a i * u n t i) * (b j * v n t j)) -
                  (∑ i : Fin n, ∑ j : Fin n, (a i * v n t i) * (b j * u n t j)) := by
                rw [← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro i _
                rw [← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro j _
                ring
              rw [hsplit]
              simp only [Finset.sum_mul_sum]
      let Au : Fin r → ℝ := fun t => ∑ i : Fin n, a i * u n t i
      let Av : Fin r → ℝ := fun t => ∑ i : Fin n, a i * v n t i
      let Bu : Fin r → ℝ := fun t => ∑ i : Fin n, b i * u n t i
      let Bv : Fin r → ℝ := fun t => ∑ i : Fin n, b i * v n t i
      have hnorm : (∑ k : Fin n, Complex.normSq (x k)) =
          (∑ i : Fin n, a i ^ 2) + (∑ i : Fin n, b i ^ 2) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [a, b]
        rw [Complex.normSq_apply]
        ring
      have hper : ∀ t : Fin r,
          -2 * (Au t * Bv t - Av t * Bu t) ≤
            Au t ^ 2 + Bv t ^ 2 + Av t ^ 2 + Bu t ^ 2 := by
        intro t
        nlinarith [sq_nonneg (Au t + Bv t), sq_nonneg (Av t - Bu t)]
      have hτle : ∀ t : Fin r, τ t ≤ Tsum := by
        intro t
        dsimp [Tsum]
        exact Finset.single_le_sum (fun q _ => le_of_lt (hτ_pos q))
          (Finset.mem_univ t)
      have hbound1 :
          -2 * (∑ t : Fin r, τ t * (Au t * Bv t - Av t * Bu t)) ≤
            ∑ t : Fin r, τ t * (Au t ^ 2 + Bv t ^ 2 + Av t ^ 2 + Bu t ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro t _
        have ht := mul_le_mul_of_nonneg_left (hper t) (le_of_lt (hτ_pos t))
        nlinarith
      have hQnonneg : ∀ t : Fin r,
          0 ≤ Au t ^ 2 + Bv t ^ 2 + Av t ^ 2 + Bu t ^ 2 := by
        intro t
        nlinarith [sq_nonneg (Au t), sq_nonneg (Bv t),
          sq_nonneg (Av t), sq_nonneg (Bu t)]
      have hbound2 :
          (∑ t : Fin r, τ t * (Au t ^ 2 + Bv t ^ 2 + Av t ^ 2 + Bu t ^ 2)) ≤
            Tsum * (∑ t : Fin r,
              (Au t ^ 2 + Bv t ^ 2 + Av t ^ 2 + Bu t ^ 2)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro t _
        exact mul_le_mul_of_nonneg_right (hτle t) (hQnonneg t)
      have hsum_sep :
          (∑ t : Fin r, (Au t ^ 2 + Bv t ^ 2 + Av t ^ 2 + Bu t ^ 2)) =
            (∑ t : Fin r, (Au t ^ 2 + Av t ^ 2)) +
              (∑ t : Fin r, (Bu t ^ 2 + Bv t ^ 2)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t _
        ring
      have hAbes : (∑ t : Fin r, (Au t ^ 2 + Av t ^ 2)) ≤ ∑ i : Fin n, a i ^ 2 := by
        simpa [Au, Av] using hBessel n hn a
      have hBbes : (∑ t : Fin r, (Bu t ^ 2 + Bv t ^ 2)) ≤ ∑ i : Fin n, b i ^ 2 := by
        simpa [Bu, Bv, add_comm] using hBessel n hn b
      rw [hobs, hQ1, hQ2, hQ3]
      change -2 * (∑ t : Fin r, τ t * (Au t * Bv t - Av t * Bu t)) ≤
        Tsum * (∑ k : Fin n, Complex.normSq (x k))
      rw [hnorm]
      calc
        -2 * (∑ t : Fin r, τ t * (Au t * Bv t - Av t * Bu t)) ≤
            ∑ t : Fin r, τ t * (Au t ^ 2 + Bv t ^ 2 + Av t ^ 2 + Bu t ^ 2) := hbound1
        _ ≤ Tsum * (∑ t : Fin r,
              (Au t ^ 2 + Bv t ^ 2 + Av t ^ 2 + Bu t ^ 2)) := hbound2
        _ = Tsum * ((∑ t : Fin r, (Au t ^ 2 + Av t ^ 2)) +
              (∑ t : Fin r, (Bu t ^ 2 + Bv t ^ 2))) := by rw [hsum_sep]
        _ ≤ Tsum * ((∑ i : Fin n, a i ^ 2) + (∑ i : Fin n, b i ^ 2)) := by
              exact mul_le_mul_of_nonneg_left (add_le_add hAbes hBbes) (by
                dsimp [Tsum]
                exact Finset.sum_nonneg (fun q _ => le_of_lt (hτ_pos q)))
    intro n ω hn1 hnr i
    let H : Matrix (Fin n) (Fin n) ℂ := observedHermitianMatrix τ u v ε n ω
    let hH : H.IsHermitian := observedHermitian_isHermitian τ u v ε n ω
    let W : Matrix (Fin n) (Fin n) ℂ :=
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix
        ε n ω
    have hHmul : (Finset.univ.val.map hH.eigenvalues : Multiset ℝ) =
        Finset.univ.val.map hH.eigenvalues₀ := by
      apply Multiset.map_injective (f := fun y : ℝ => (y : ℂ))
        Complex.ofReal_injective
      rw [Multiset.map_map, Multiset.map_map]
      change Multiset.map (RCLike.ofReal ∘ hH.eigenvalues) Finset.univ.val =
        Multiset.map (RCLike.ofReal ∘ hH.eigenvalues₀) Finset.univ.val
      rw [← hH.roots_charpoly_eq_eigenvalues,
        hH.roots_charpoly_eq_eigenvalues₀]
    have hmem : descendingEigenvalues hH i ∈
        Finset.univ.val.map hH.eigenvalues₀ := by
      dsimp [descendingEigenvalues]
      simp
    rw [← hHmul] at hmem
    rcases Multiset.mem_map.mp hmem with ⟨k, -, hk⟩
    let xH : Fin n → ℂ := (hH.eigenvectorBasis k).ofLp
    have hbH_ortho : ∀ j k : Fin n,
        star (hH.eigenvectorBasis j).ofLp ⬝ᵥ (hH.eigenvectorBasis k).ofLp =
          if j = k then (1 : ℂ) else 0 := by
      intro j k
      have h := hH.eigenvectorBasis.inner_eq_ite j k
      simpa [dotProduct, EuclideanSpace, PiLp.inner_apply, mul_comm] using h
    have hdot1 : star xH ⬝ᵥ xH = (1 : ℂ) := by
      dsimp [xH]
      rw [hbH_ortho k k]
      simp
    have hunit : (∑ m : Fin n, Complex.normSq (xH m)) = (1 : ℝ) := by
      have hre : Complex.re (star xH ⬝ᵥ xH) = (1 : ℝ) := by
        rw [hdot1]
        simp
      rw [dotProduct, Complex.re_sum] at hre
      rw [← hre]
      apply Finset.sum_congr rfl
      intro m _
      have hcc : (star xH) m * xH m = (Complex.normSq (xH m) : ℂ) := by
        rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
      rw [hcc]
      simp
    have hHval : hH.eigenvalues k =
        Complex.re (star xH ⬝ᵥ H.mulVec xH) := by
      simpa [xH, H] using hH.eigenvalues_eq k
    have hlin : star xH ⬝ᵥ H.mulVec xH =
        star xH ⬝ᵥ W.mulVec xH +
          star xH ⬝ᵥ (H - W).mulVec xH := by
      rw [show H = W + (H - W) by abel, Matrix.add_mulVec]
      have hminus : W + (H - W) - W = H - W := by abel
      rw [hminus]
      simp [dotProduct, mul_add, Finset.sum_add_distrib]
    have hWq := hQuadW n ω hn1 xH
    have hSq := hSignalBound n hnr ω xH
    have hWq' : Complex.re (star xH ⬝ᵥ W.mulVec xH) ≤
        descendingEigenvalues (hW_isHerm_50 n ω) ⟨0, by omega⟩ := by
      have hxy : descendingEigenvalues (hW_isHerm_50 n ω) ⟨0, by omega⟩ =
          (hW_isHerm_50 n ω).eigenvalues₀ ⟨0, by
            rw [Fintype.card_fin]; omega⟩ := by
        simp [descendingEigenvalues]
      have htop : (hW_isHerm_50 n ω).eigenvalues₀ ⟨0, by
            rw [Fintype.card_fin]; omega⟩ =
          (hW_isHerm_50 n ω).eigenvalues₀ ⟨0, by
            rw [Fintype.card_fin]; omega⟩ * (∑ m : Fin n, Complex.normSq (xH m)) := by
        rw [hunit, mul_one]
      rw [hxy, htop]
      simpa [W] using hWq
    have hSq' : Complex.re (star xH ⬝ᵥ (H - W).mulVec xH) ≤ Tsum := by
      have hTs : Tsum = Tsum * (∑ m : Fin n, Complex.normSq (xH m)) := by
        rw [hunit, mul_one]
      rw [hTs]
      simpa [H, W] using hSq
    have hhH : descendingEigenvalues hH i = hH.eigenvalues k := hk.symm
    rw [hhH, hHval, hlin, Complex.add_re]
    exact add_le_add hWq' hSq'
  have hUpper : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      ∀ i : Fin n,
        descendingEigenvalues (observedHermitian_isHermitian τ u v ε n ω) i ≤ Lbar := by
    have hTnn : 0 ≤ Tsum := by
      dsimp [Tsum]
      exact Finset.sum_nonneg (fun q _ => le_of_lt (hτ_pos q))
    filter_upwards [hA7_eig1] with ω hω
    have h3 : ∀ᶠ n in atTop,
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess
          ε n 1 ω < (3 : ℝ) :=
      hω.eventually (Iio_mem_nhds (by norm_num : (2 : ℝ) < 3))
    filter_upwards [h3, Filter.eventually_ge_atTop (max 1 (2 * r))] with n hn3 hnge
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hnge
    have hnr : 2 * r ≤ n := le_trans (le_max_right _ _) hnge
    intro i
    have htop_lt : descendingEigenvalues (hW_isHerm_50 n ω) ⟨0, by omega⟩ < 3 := by
      rw [← hNoise_top n ω hn1]
      exact hn3
    have hw := hWeyl n ω hn1 hnr i
    dsimp [Lbar]
    linarith
  have hPrefix : ∀ {n : ℕ} (f : Fin n → ℝ), Antitone f → ∀ (a : ℝ),
      ∀ q : Fin n,
        (a < f q ↔ q.val < (Finset.univ.filter (fun j : Fin n => a < f j)).card) := by
    intro n f hf a q
    constructor
    · intro hq
      have hsub : Finset.Iic q ⊆ Finset.univ.filter (fun j : Fin n => a < f j) := by
        intro x hx
        simp only [Finset.mem_Iic] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_lt_of_le hq (hf hx)
      have hc := Finset.card_le_card hsub
      have hIic : (Finset.Iic q).card = q.val + 1 := by simp
      omega
    · intro hq
      by_contra hnot
      have hle : f q ≤ a := le_of_not_gt hnot
      have hsub : Finset.univ.filter (fun j : Fin n => a < f j) ⊆ Finset.Iio q := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_Iio]
        by_contra hxq
        have hqx : q ≤ x := le_of_not_gt hxq
        have hfx : f x ≤ f q := hf hqx
        linarith
      have hc := Finset.card_le_card hsub
      have hIio : (Finset.Iio q).card = q.val := by simp
      omega
  have hm_sum : (∑ l : Fin s, k l) = m := by
    dsimp [m, supercriticalCount, k]
    let b : Fin s → Finset (Fin r) := fun l =>
      Finset.univ.filter (fun q : Fin r => τ q = ϑ l)
    have hset : (Finset.univ.filter (fun q : Fin r => (1 : ℝ) < τ q)) =
        Finset.biUnion (Finset.univ : Finset (Fin s)) b := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, b]
      constructor
      · intro hq
        obtain ⟨l, hl⟩ := hϑ_complete q hq
        exact ⟨l, hl⟩
      · rintro ⟨l, hl⟩
        rw [hl]
        exact hϑ_gt l
    rw [hset, Finset.card_biUnion]
    intro l₁ _ l₂ _ hne
    exact Finset.disjoint_left.mpr (by
      intro q hq1 hq2
      simp only [b, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
      exact hne (hϑ_anti.injective (hq1.symm.trans hq2)))
  have hp_sum : ∀ l : Fin s, p l =
      ∑ h : Fin s, if h < l then k h else 0 := by
    intro l
    dsimp [p]
    let b : Fin s → Finset (Fin r) := fun h =>
      Finset.univ.filter (fun q : Fin r => τ q = ϑ h)
    have hset : (Finset.univ.filter (fun q : Fin r => ϑ l < τ q)) =
        Finset.biUnion (Finset.univ.filter (fun h : Fin s => h < l)) b := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, b]
      constructor
      · intro hq
        have h1 : (1 : ℝ) < τ q := lt_trans (hϑ_gt l) hq
        obtain ⟨h, hqh⟩ := hϑ_complete q h1
        have hsl : ϑ l < ϑ h := by rw [← hqh]; exact hq
        have hhl : h < l := by
          by_contra hnot
          have hle : l ≤ h := le_of_not_gt hnot
          have := hϑ_anti.antitone hle
          linarith
        exact ⟨h, hhl, hqh⟩
      · rintro ⟨h, hhl, hqh⟩
        rw [hqh]
        exact hϑ_anti hhl
    rw [hset, Finset.card_biUnion]
    · rw [Finset.sum_filter]
    · intro h₁ _ h₂ _ hne
      exact Finset.disjoint_left.mpr (by
        intro q hq1 hq2
        simp only [b, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
        exact hne (hϑ_anti.injective (hq1.symm.trans hq2)))
  have hDescAnti : ∀ (n : ℕ) (ω : Ω),
      Antitone (descendingEigenvalues (observedHermitian_isHermitian τ u v ε n ω)) := by
    intro n ω i j hij
    simpa [descendingEigenvalues] using
      (observedHermitian_isHermitian τ u v ε n ω).eigenvalues₀_antitone hij
  have hEigMemSpectrum : ∀ (n : ℕ) (ω : Ω) (i : Fin n),
      descendingEigenvalues (observedHermitian_isHermitian τ u v ε n ω) i ∈
        spectrum ℝ (observedHermitianMatrix τ u v ε n ω) := by
    intro n ω i
    let H : Matrix (Fin n) (Fin n) ℂ := observedHermitianMatrix τ u v ε n ω
    let hH : H.IsHermitian := observedHermitian_isHermitian τ u v ε n ω
    have hHmul : (Finset.univ.val.map hH.eigenvalues : Multiset ℝ) =
        Finset.univ.val.map hH.eigenvalues₀ := by
      apply Multiset.map_injective (f := fun y : ℝ => (y : ℂ))
        Complex.ofReal_injective
      rw [Multiset.map_map, Multiset.map_map]
      change Multiset.map (RCLike.ofReal ∘ hH.eigenvalues) Finset.univ.val =
        Multiset.map (RCLike.ofReal ∘ hH.eigenvalues₀) Finset.univ.val
      rw [← hH.roots_charpoly_eq_eigenvalues,
        hH.roots_charpoly_eq_eigenvalues₀]
    have hmem : descendingEigenvalues hH i ∈
        Finset.univ.val.map hH.eigenvalues₀ := by
      dsimp [descendingEigenvalues]
      simp
    rw [← hHmul] at hmem
    rcases Multiset.mem_map.mp hmem with ⟨k, -, hk⟩
    rw [← hk]
    exact hH.eigenvalues_mem_spectrum_real k
  have hFixed : ∀ (δ0 δ : ℝ), 0 < δ0 → δ0 ≤ δ →
      (∀ l : Fin s, 2 + δ0 < rho l) → 0 < δ →
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
        (m + 1 ≤ n ∧ 2 * r ≤ n ∧
          (∀ (l : Fin s) (q : Fin n), p l ≤ q.val → q.val < p l + k l →
            rho l - δ < descendingEigenvalues
              (observedHermitian_isHermitian τ u v ε n ω) q ∧
            descendingEigenvalues
              (observedHermitian_isHermitian τ u v ε n ω) q < rho l + δ) ∧
          (∀ (hm : m < n),
            descendingEigenvalues
              (observedHermitian_isHermitian τ u v ε n ω) ⟨m, hm⟩ ≤ 2 + δ)) := by
    intro δ0 δ hδ0 hδ0δ hstripδ hδ
    have hLstrip : ∀ l : Fin s, 2 + δ0 < rho l ∧ rho l < Lbar :=
      fun l => ⟨hstripδ l, hρ_lt_L l⟩
    have htau_occurs : ∀ q : Fin r, 1 < τ q → ∃ l : Fin s, ϑ l = τ q := by
      intro q hq
      obtain ⟨l, hl⟩ := hϑ_complete q hq
      exact ⟨l, hl.symm⟩
    obtain ⟨eta, heta_pos, heta_disj, heta_strip, heta_nonzero⟩ :=
      admissible_rouche_radii_exist_ed90eca0 r τ hτ_pos hτ_anti s ϑ k
        hϑ_gt hϑ_anti hϑ_occurs htau_occurs hk_mult δ0 hδ0 Lbar hLstrip δ hδ
    have heta_pos' : ∀ l : Fin s, 0 < eta l := fun l => (heta_pos l).1
    have hR : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ l : Fin s,
        (Finset.univ.filter (fun j : Fin n =>
          (ϑ l + (ϑ l)⁻¹ - eta l) <
              descendingEigenvalues
                (observedHermitian_isHermitian τ u v ε n ω) j ∧
            descendingEigenvalues
                (observedHermitian_isHermitian τ u v ε n ω) j <
              (ϑ l + (ϑ l)⁻¹ + eta l))).card = k l := by
      apply hRouche_fixed eta heta_pos'
      · intro l l' hne z hz
        exact heta_disj l l' hne z hz
      · intro l z hz
        linarith [(heta_strip l z hz).1]
      · intro l
        constructor
        · intro z hz
          simpa [F, msc] using heta_nonzero l z (by rw [hz]; exact heta_pos' l)
            (le_of_eq hz)
        · intro z hz hne
          simpa [F, msc] using heta_nonzero l z
            (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hz
    have hA := hA10_fixed δ0 hδ0 eta heta_pos'
    have hOrder : ∀ h l : Fin s, h < l →
        rho l + eta l < rho h - eta h := by
      intro h l hhl
      have hcenter : rho l < rho h := hρ_strict hhl
      by_contra hnot
      have hle : rho h - eta h ≤ rho l + eta l := le_of_not_gt hnot
      let x : ℝ := max (rho h - eta h) (rho l - eta l)
      have hx_left_h : rho h - eta h ≤ x := le_max_left _ _
      have hx_left_l : rho l - eta l ≤ x := le_max_right _ _
      have hx_right_h : x ≤ rho h + eta h := by
        dsimp [x]
        exact max_le (by linarith [heta_pos' h])
          (by linarith [hcenter, heta_pos' h, heta_pos' l])
      have hx_right_l : x ≤ rho l + eta l := by
        dsimp [x]
        exact max_le (by linarith [hle])
          (by linarith [heta_pos' l])
      have hxh : |x - rho h| ≤ eta h := by
        rw [abs_le]
        constructor <;> linarith
      have hxl : |x - rho l| ≤ eta l := by
        rw [abs_le]
        constructor <;> linarith
      have hzh : ‖(x : ℂ) - (rho h : ℂ)‖ ≤ eta h := by
        rw [← Complex.ofReal_sub, Complex.norm_real]
        exact hxh
      have hzl : ‖(x : ℂ) - (rho l : ℂ)‖ ≤ eta l := by
        rw [← Complex.ofReal_sub, Complex.norm_real]
        exact hxl
      exact heta_disj h l (ne_of_lt hhl) (x : ℂ) ⟨hzh, hzl⟩
    have hRealStrip : ∀ (l : Fin s) (x : ℝ), |x - rho l| ≤ eta l →
        2 + δ0 < x ∧ x < Lbar := by
      intro l x hx
      have hnorm : ‖(x : ℂ) - (rho l : ℂ)‖ ≤ eta l := by
        rw [← Complex.ofReal_sub, Complex.norm_real]
        exact hx
      exact heta_strip l (x : ℂ) hnorm
    have hdu : ∀ l : Fin s, rho l - eta l < rho l + eta l := by
      intro l
      linarith [heta_pos' l]
    filter_upwards [hR, hA, hUpper] with ω hRω hAω hUω
    filter_upwards [hRω, hAω, hUω,
      Filter.eventually_ge_atTop (max (m + 1) (2 * r))] with n hnR hnA hnU hnge
    let f : Fin n → ℝ :=
      descendingEigenvalues (observedHermitian_isHermitian τ u v ε n ω)
    have hfanti : Antitone f := by
      simpa [f] using hDescAnti n ω
    have hfmem : ∀ j : Fin n, f j ∈
        spectrum ℝ (observedHermitianMatrix τ u v ε n ω) := by
      intro j
      simpa [f] using hEigMemSpectrum n ω j
    let d : Fin s → ℝ := fun l => rho l - eta l
    let u : Fin s → ℝ := fun l => rho l + eta l
    have hdu' : ∀ l : Fin s, d l < u l := fun l => hdu l
    have hdGt : ∀ l : Fin s, 2 + δ0 < d l := by
      intro l
      have hx : |d l - rho l| ≤ eta l := by
        have hpos := heta_pos' l
        rw [show d l - rho l = -eta l by dsimp [d]; ring, abs_neg, abs_of_pos hpos]
      exact (hRealStrip l (d l) hx).1
    have huL : ∀ l : Fin s, u l < Lbar := by
      intro l
      have hx : |u l - rho l| ≤ eta l := by
        have hpos := heta_pos' l
        rw [show u l - rho l = eta l by dsimp [u]; ring, abs_of_pos hpos]
      exact (hRealStrip l (u l) hx).2
    let as : Fin s → Finset (Fin n) := fun h =>
      Finset.univ.filter (fun j : Fin n => d h < f j ∧ f j < u h)
    have hCards : ∀ h : Fin s, (as h).card = k h := by
      intro h
      simpa [as, d, u, f, rho] using hnR h
    have hAboveU : ∀ (l : Fin s) (j : Fin n),
        (u l < f j ↔ ∃ h : Fin s, h < l ∧ j ∈ as h) := by
      intro l j
      constructor
      · intro huj
        have hex : ∃ h : Fin s, j ∈ as h := by
          by_contra hno
          have hnotU : f j ∉ ⋃ h : Fin s, Set.Ioo (d h) (u h) := by
            intro hmem
            simp only [Set.mem_iUnion] at hmem
            rcases hmem with ⟨h, hh⟩
            have hj : j ∈ as h := by
              simp only [as, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hh
            exact hno ⟨h, hj⟩
          have hfj_ge : 2 + δ0 < f j := by
            exact lt_trans (lt_trans (hdGt l) (hdu' l)) huj
          have hfj_le : f j ≤ Lbar := by
            simpa [f] using hnU j
          have hK : f j ∈ Set.Icc (2 + δ0) Lbar \
              ⋃ h : Fin s, Set.Ioo (d h) (u h) := by
            exact ⟨⟨le_of_lt hfj_ge, hfj_le⟩, hnotU⟩
          exact (hnA (f j) hK) (hfmem j)
        rcases hex with ⟨h, hj⟩
        have hj' : d h < f j ∧ f j < u h := by
          simpa [as] using hj
        have hhl : h < l := by
          by_contra hnot
          have hle : l ≤ h := le_of_not_gt hnot
          rcases lt_or_eq_of_le hle with hlh | heq
          · have hord := hOrder l h hlh
            linarith [hord, hj'.2, hdu' l, huj]
          · subst heq
            linarith [hj'.2, huj]
        exact ⟨h, hhl, hj⟩
      · rintro ⟨h, hhl, hj⟩
        have hord : u l < d h := hOrder h l hhl
        have hj' : d h < f j ∧ f j < u h := by
          simpa [as] using hj
        exact lt_trans hord hj'.1
    have hAboveD : ∀ (l : Fin s) (j : Fin n),
        (d l < f j ↔ ∃ h : Fin s, h ≤ l ∧ j ∈ as h) := by
      intro l j
      constructor
      · intro hdlj
        have hex : ∃ h : Fin s, j ∈ as h := by
          by_contra hno
          have hnotU : f j ∉ ⋃ h : Fin s, Set.Ioo (d h) (u h) := by
            intro hmem
            simp only [Set.mem_iUnion] at hmem
            rcases hmem with ⟨h, hh⟩
            have hj : j ∈ as h := by
              simp only [as, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hh
            exact hno ⟨h, hj⟩
          have hfj_ge : 2 + δ0 < f j := lt_trans (hdGt l) hdlj
          have hfj_le : f j ≤ Lbar := by
            simpa [f] using hnU j
          have hK : f j ∈ Set.Icc (2 + δ0) Lbar \
              ⋃ h : Fin s, Set.Ioo (d h) (u h) := by
            exact ⟨⟨le_of_lt hfj_ge, hfj_le⟩, hnotU⟩
          exact (hnA (f j) hK) (hfmem j)
        rcases hex with ⟨h, hj⟩
        have hj' : d h < f j ∧ f j < u h := by
          simpa [as] using hj
        have hhle : h ≤ l := by
          by_contra hnot
          have hlh : l < h := lt_of_not_ge hnot
          have hord := hOrder l h hlh
          linarith [hord, hj'.2, hdu' l, hdlj]
        exact ⟨h, hhle, hj⟩
      · rintro ⟨h, hhl, hj⟩
        have hj' : d h < f j ∧ f j < u h := by
          simpa [as] using hj
        rcases lt_or_eq_of_le hhl with hlt | heq
        · have hord : u l < d h := hOrder h l hlt
          exact lt_trans (lt_trans (hdu' l) hord) hj'.1
        · subst heq
          exact hj'.1
    have hCardU : ∀ l : Fin s,
        (Finset.univ.filter (fun j : Fin n => u l < f j)).card =
          ∑ h : Fin s, if h < l then k h else 0 := by
      intro l
      have hset : Finset.univ.filter (fun j : Fin n => u l < f j) =
          Finset.biUnion (Finset.univ.filter (fun h : Fin s => h < l)) as := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion]
        exact hAboveU l j
      rw [hset, Finset.card_biUnion]
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro h _
        split_ifs <;> simp [hCards h]
      · intro h₁ _ h₂ _ hne
        exact Finset.disjoint_left.mpr (by
          intro j hj1 hj2
          have hj1' : d h₁ < f j ∧ f j < u h₁ := by simpa [as] using hj1
          have hj2' : d h₂ < f j ∧ f j < u h₂ := by simpa [as] using hj2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have ho := hOrder h₁ h₂ hlt
            linarith [hj1'.1, hj2'.2, ho]
          · have ho := hOrder h₂ h₁ hgt
            linarith [hj2'.1, hj1'.2, ho])
    have hCardD : ∀ l : Fin s,
        (Finset.univ.filter (fun j : Fin n => d l < f j)).card = p l + k l := by
      intro l
      have hset : Finset.univ.filter (fun j : Fin n => d l < f j) =
          Finset.biUnion (Finset.univ.filter (fun h : Fin s => h ≤ l)) as := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion]
        exact hAboveD l j
      have hsum : (Finset.univ.filter (fun j : Fin n => d l < f j)).card =
          ∑ h : Fin s, if h ≤ l then k h else 0 := by
        rw [hset, Finset.card_biUnion]
        · rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro h _
          split_ifs <;> simp [hCards h]
        · intro h₁ _ h₂ _ hne
          exact Finset.disjoint_left.mpr (by
            intro j hj1 hj2
            have hj1' : d h₁ < f j ∧ f j < u h₁ := by simpa [as] using hj1
            have hj2' : d h₂ < f j ∧ f j < u h₂ := by simpa [as] using hj2
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have ho := hOrder h₁ h₂ hlt
              linarith [hj1'.1, hj2'.2, ho]
            · have ho := hOrder h₂ h₁ hgt
              linarith [hj2'.1, hj1'.2, ho])
      have hfilter_split : (Finset.univ.filter (fun h : Fin s => h ≤ l)) =
          insert l (Finset.univ.filter (fun h : Fin s => h < l)) := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hle
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inr hlt
          · exact Or.inl heq
        · rintro (rfl | hlt)
          · exact le_rfl
          · exact le_of_lt hlt
      have hsum_le : (∑ h : Fin s, if h ≤ l then k h else 0) =
          (∑ h : Fin s, if h < l then k h else 0) + k l := by
        have h1 : (∑ h : Fin s, if h ≤ l then k h else 0) =
            ∑ h ∈ Finset.univ.filter (fun h : Fin s => h ≤ l), k h :=
          (Finset.sum_filter (s := Finset.univ)
            (p := fun h : Fin s => h ≤ l) (f := fun h => k h)).symm
        have h2 : (∑ h : Fin s, if h < l then k h else 0) =
            ∑ h ∈ Finset.univ.filter (fun h : Fin s => h < l), k h :=
          (Finset.sum_filter (s := Finset.univ)
            (p := fun h : Fin s => h < l) (f := fun h => k h)).symm
        rw [h1, h2, hfilter_split, Finset.sum_insert (by simp)]
        ring
      rw [hsum, hsum_le, ← hp_sum l]
    have hCardGap :
        (Finset.univ.filter (fun j : Fin n => 2 + δ0 < f j)).card = m := by
      have hset : Finset.univ.filter (fun j : Fin n => 2 + δ0 < f j) =
          Finset.biUnion (Finset.univ : Finset (Fin s)) as := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion]
        constructor
        · intro hgap
          by_contra hno
          have hnotU : f j ∉ ⋃ h : Fin s, Set.Ioo (d h) (u h) := by
            intro hmem
            simp only [Set.mem_iUnion] at hmem
            rcases hmem with ⟨h, hh⟩
            have hj : j ∈ as h := by
              simp only [as, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hh
            exact hno ⟨h, hj⟩
          have hfj_le : f j ≤ Lbar := by
            simpa [f] using hnU j
          have hK : f j ∈ Set.Icc (2 + δ0) Lbar \
              ⋃ h : Fin s, Set.Ioo (d h) (u h) := by
            exact ⟨⟨le_of_lt hgap, hfj_le⟩, hnotU⟩
          exact (hnA (f j) hK) (hfmem j)
        · rintro ⟨h, hj⟩
          have hj' : d h < f j ∧ f j < u h := by
            simpa [as] using hj
          exact lt_trans (hdGt h) hj'.1
      rw [hset, Finset.card_biUnion]
      · simpa [hCards] using hm_sum
      · intro h₁ _ h₂ _ hne
        exact Finset.disjoint_left.mpr (by
          intro j hj1 hj2
          have hj1' : d h₁ < f j ∧ f j < u h₁ := by simpa [as] using hj1
          have hj2' : d h₂ < f j ∧ f j < u h₂ := by simpa [as] using hj2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have ho := hOrder h₁ h₂ hlt
            linarith [hj1'.1, hj2'.2, ho]
          · have ho := hOrder h₂ h₁ hgt
            linarith [hj2'.1, hj1'.2, ho])
    have hUinK : ∀ l : Fin s,
        u l ∈ Set.Icc (2 + δ0) Lbar \
          ⋃ h : Fin s, Set.Ioo (d h) (u h) := by
      intro l
      refine ⟨⟨le_of_lt (lt_trans (hdGt l) (hdu' l)), le_of_lt (huL l)⟩, ?_⟩
      intro hmem
      simp only [Set.mem_iUnion] at hmem
      rcases hmem with ⟨h, hh⟩
      rcases lt_trichotomy h l with hlt | heq | hgt
      · have ho := hOrder h l hlt
        linarith [ho, hh.1]
      · subst heq
        linarith [hh.2]
      · have ho := hOrder l h hgt
        linarith [hh.2, ho, hdu' l]
    have hPlace : ∀ (l : Fin s) (q : Fin n), p l ≤ q.val → q.val < p l + k l →
        d l < f q ∧ f q < u l := by
      intro l q hpq hq
      have hdlt : d l < f q := by
        have hq' : q.val <
            (Finset.univ.filter (fun j : Fin n => d l < f j)).card := by
          rw [hCardD l]
          exact hq
        exact (hPrefix f hfanti (d l) q).mpr hq'
      have hleu : f q ≤ u l := by
        by_contra hnot
        have hult : u l < f q := lt_of_not_ge hnot
        have hcu := (hPrefix f hfanti (u l) q).mp hult
        rw [hCardU l, ← hp_sum l] at hcu
        exact (not_lt_of_ge hpq) hcu
      have hneu : f q ≠ u l := by
        intro heqU
        have hspec := hfmem q
        rw [heqU] at hspec
        exact (hnA (u l) (hUinK l)) hspec
      exact ⟨hdlt, lt_of_le_of_ne hleu hneu⟩
    have hPlaceDelta : ∀ (l : Fin s) (q : Fin n),
        p l ≤ q.val → q.val < p l + k l →
          rho l - δ < f q ∧ f q < rho l + δ := by
      intro l q hpq hq
      have hp := hPlace l q hpq hq
      have hdlδ : rho l - δ < d l := by
        dsimp [d]
        linarith [(heta_pos l).2]
      have hduδ : u l < rho l + δ := by
        dsimp [u]
        linarith [(heta_pos l).2]
      exact ⟨lt_trans hdlδ hp.1, lt_trans hp.2 hduδ⟩
    have hEdgeGap : ∀ hm : m < n, f ⟨m, hm⟩ ≤ 2 + δ0 := by
      intro hm
      let q : Fin n := ⟨m, hm⟩
      have hnot : ¬ 2 + δ0 < f q := by
        intro hlt
        have hqlt := (hPrefix f hfanti (2 + δ0) q).mp hlt
        dsimp [q] at hqlt
        rw [hCardGap] at hqlt
        exact lt_irrefl m hqlt
      exact le_of_not_gt hnot
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hge : max (m + 1) (2 * r) ≤ n := hnge
      omega
    · have hge : max (m + 1) (2 * r) ≤ n := hnge
      omega
    · intro l q hp hq
      simpa [f] using hPlaceDelta l q hp hq
    · intro hm
      have hb := hEdgeGap hm
      have hdd : 2 + δ0 ≤ 2 + δ := by linarith
      simpa [f] using le_trans hb hdd
  have hPrefixGe : ∀ {N : ℕ} (f : Fin N → ℝ), Antitone f → ∀ (a : ℝ),
      ∀ q : Fin N,
        (a ≤ f q ↔ q.val <
          (Finset.univ.filter (fun j : Fin N => a ≤ f j)).card) := by
    intro N f hf a q
    constructor
    · intro hq
      have hsub : Finset.Iic q ⊆ Finset.univ.filter (fun j : Fin N => a ≤ f j) := by
        intro x hx
        simp only [Finset.mem_Iic] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact le_trans hq (hf hx)
      have hc := Finset.card_le_card hsub
      have hIic : (Finset.Iic q).card = q.val + 1 := by simp
      omega
    · intro hq
      by_contra hnot
      have hlt : f q < a := lt_of_not_ge hnot
      have hsub : Finset.univ.filter (fun j : Fin N => a ≤ f j) ⊆ Finset.Iio q := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_Iio]
        by_contra hxq
        have hqx : q ≤ x := le_of_not_gt hxq
        have hfx : f x ≤ f q := hf hqx
        linarith
      have hc := Finset.card_le_card hsub
      have hIio : (Finset.Iio q).card = q.val := by simp
      omega
  have hTauGe : ∀ l : Fin s,
      (Finset.univ.filter (fun q : Fin r => ϑ l ≤ τ q)).card = p l + k l := by
    intro l
    have hset : (Finset.univ.filter (fun q : Fin r => ϑ l ≤ τ q)) =
        (Finset.univ.filter (fun q : Fin r => ϑ l < τ q)) ∪
          (Finset.univ.filter (fun q : Fin r => τ q = ϑ l)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr heq.symm
      · rintro (hlt | heq)
        · exact le_of_lt hlt
        · rw [heq]
    have hdisj : Disjoint
        (Finset.univ.filter (fun q : Fin r => ϑ l < τ q))
        (Finset.univ.filter (fun q : Fin r => τ q = ϑ l)) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      linarith
    rw [hset, Finset.card_union_of_disjoint hdisj]
  have hTauBlock : ∀ (q : Fin r), 1 < τ q →
      ∃ l : Fin s, τ q = ϑ l ∧ p l ≤ q.val ∧ q.val < p l + k l := by
    intro q hq
    obtain ⟨l, hl⟩ := hϑ_complete q hq
    refine ⟨l, hl, ?_, ?_⟩
    · have hnot : ¬ q.val < p l := by
        intro hlt
        have hiff := (hPrefix τ hτ_anti (ϑ l) q).mpr hlt
        rw [hl] at hiff
        exact lt_irrefl (ϑ l) hiff
      exact le_of_not_gt hnot
    · have hle : ϑ l ≤ τ q := by rw [hl]
      have hiff := (hPrefixGe τ hτ_anti (ϑ l) q).mp hle
      rw [hTauGe l] at hiff
      exact hiff
  have hChoose : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) < ε := by
    intro ε hε
    have hpos : 0 < 1 / ε := one_div_pos.mpr hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, ?_⟩
    have hNpos : 0 < (N : ℝ) := by linarith
    have hden : 0 < (N : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hden]
    have hmul : (1 : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    linarith
  obtain ⟨g, hgpos, hg_lt⟩ := hgap_exists
  have hAll : ∀ᵐ ω ∂μ, ∀ kk : ℕ, ∀ᶠ n in atTop,
      m + 1 ≤ n ∧ 2 * r ≤ n ∧
        (∀ (l : Fin s) (q : Fin n), p l ≤ q.val → q.val < p l + k l →
          rho l - (1 : ℝ) / ((kk : ℝ) + 1) <
            descendingEigenvalues
              (observedHermitian_isHermitian τ u v ε n ω) q ∧
          descendingEigenvalues
              (observedHermitian_isHermitian τ u v ε n ω) q <
            rho l + (1 : ℝ) / ((kk : ℝ) + 1)) ∧
        (∀ (hm : m < n),
          descendingEigenvalues
            (observedHermitian_isHermitian τ u v ε n ω) ⟨m, hm⟩ ≤
            2 + (1 : ℝ) / ((kk : ℝ) + 1)) := by
    apply MeasureTheory.ae_all_iff.mpr
    intro kk
    let δ : ℝ := (1 : ℝ) / ((kk : ℝ) + 1)
    have hδpos : 0 < δ := by
      dsimp [δ]
      positivity
    let δ0 : ℝ := min (g / 2) (δ / 2)
    have hδ0pos : 0 < δ0 := by
      dsimp [δ0]
      apply lt_min
      · linarith [hgpos]
      · linarith [hδpos]
    have hδ0δ : δ0 ≤ δ := by
      exact le_trans (min_le_right _ _) (by linarith [hδpos])
    have hstrip : ∀ l : Fin s, 2 + δ0 < rho l := by
      intro l
      have hδ0g : δ0 < g := by
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hgpos])
      linarith [hg_lt l]
    simpa [δ] using hFixed δ0 δ hδ0pos hδ0δ hstrip hδpos
  filter_upwards [hAll] with ω hω
  refine ⟨?_, ?_⟩
  · intro j hj1 hjm
    have hjmr : j ≤ r := le_trans hjm hm_le_r
    let q : Fin r := ⟨j - 1, by omega⟩
    have hqval : q.val < m := by dsimp [q]; omega
    have hcnt1 : (Finset.univ.filter (fun i : Fin r => (1 : ℝ) < τ i)).card = m := by
      simpa [m, supercriticalCount]
    have hqpos : 1 < τ q :=
      (hPrefix τ hτ_anti (1 : ℝ) q).mpr (by rw [hcnt1]; exact hqval)
    obtain ⟨l, hqeq, hpq, hqlt⟩ := hTauBlock q hqpos
    have hthetaVal : thetaAt τ j = τ q := by
      simp only [thetaAt]
      rw [dif_pos ⟨hj1, hjmr⟩]
    have htheta : thetaAt τ j + (thetaAt τ j)⁻¹ = rho l := by
      rw [hthetaVal, hqeq]
    rw [htheta]
    rw [Metric.tendsto_atTop]
    intro eps heps
    obtain ⟨kk, hkk⟩ := hChoose eps heps
    have hEv := hω kk
    rw [Filter.eventually_atTop] at hEv
    rcases hEv with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hnN
    have hn := hN n hnN
    have hn1 : m + 1 ≤ n := hn.1
    let qn : Fin n := ⟨j - 1, by omega⟩
    have hp' : p l ≤ qn.val := by dsimp [qn]; exact hpq
    have hq' : qn.val < p l + k l := by dsimp [qn]; exact hqlt
    have hb := hn.2.2.1 l qn hp' hq'
    have hproc : matrixEigenvalueProcess τ u v ε n j ω =
        descendingEigenvalues (observedHermitian_isHermitian τ u v ε n ω) qn := by
      have hjn : j ≤ n := by omega
      dsimp [matrixEigenvalueProcess, jthEigenvalue]
      rw [dif_pos ⟨hj1, hjn⟩]
    rw [hproc]
    have hdistδ : |descendingEigenvalues
        (observedHermitian_isHermitian τ u v ε n ω) qn - rho l| <
        (1 : ℝ) / ((kk : ℝ) + 1) := by
      rw [abs_lt]
      constructor
      · linarith [hb.1]
      · linarith [hb.2]
    have hdistε := lt_trans hdistδ hkk
    simpa [Real.dist_eq] using hdistε
  · intro ε' hε'
    obtain ⟨kk, hkk⟩ := hChoose ε' hε'
    filter_upwards [hω kk] with n hn
    refine ⟨hn.1, ?_⟩
    have hm1 : 1 ≤ m + 1 := by omega
    have hmn : m + 1 ≤ n := hn.1
    have hproc : matrixEigenvalueProcess τ u v ε n (m + 1) ω =
        descendingEigenvalues
          (observedHermitian_isHermitian τ u v ε n ω) ⟨m, by omega⟩ := by
      dsimp [matrixEigenvalueProcess, jthEigenvalue]
      rw [dif_pos ⟨hm1, hmn⟩]
    rw [hproc]
    have hb := hn.2.2.2 (by omega : m < n)
    exact le_trans hb (by linarith)
  /- @proof-region region.target-node.session.cbb5ba6128923dd5 end -/

end Statlib.Imported

