import Lean
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Vocabulary
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Base
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.ProvedNodes.Node_181579085_261082ab_ee194219
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.ProvedNodes.Node_2060660963_4b3b0d53_ccdbf0c2
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.ExternalNodes.Node_9286fec30d0548c29675
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.ExternalNodes.Node_4e1c598652974f6f9598
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.ExternalNodes.Node_f9016d0889b0c03e9436

namespace PaperProofTasks.job_5f172dc9_269f_4568_a810_1a6f1ff3928b




run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open Classical

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem rouche_disk_count_140b01b9 : ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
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
    (h_ortho : ∀ n : ℕ, 2 * r ≤ n → IsOrthonormalPair (u n) (v n))
    (s : ℕ) (ϑ : Fin s → ℝ) (k : Fin s → ℕ)
    (hϑ_gt : ∀ l : Fin s, 1 < ϑ l)
    (hϑ_anti : StrictAnti ϑ)
    (hϑ_occurs : ∀ l : Fin s, ∃ q : Fin r, τ q = ϑ l)
    (hϑ_complete : ∀ q : Fin r, 1 < τ q → ∃ l : Fin s, τ q = ϑ l)
    (hk_mult : ∀ l : Fin s,
      k l = (Finset.univ.filter (fun q : Fin r => τ q = ϑ l)).card)
    (η : Fin s → ℝ),
    let msc : ℂ → ℂ := fun z =>
      ∫ x : ℝ, (((x : ℂ) - z)⁻¹) ∂
        Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    let F : ℂ → ℂ := fun z =>
      ∏ q : Fin r,
        (1 + (τ q : ℂ) * msc z) * (1 - (τ q : ℂ) * msc z)
    ((∀ l : Fin s, 0 < η l) ∧
     (∀ l l' : Fin s, l ≠ l' → ∀ z : ℂ,
       ¬ (‖z - ((ϑ l + (ϑ l)⁻¹ : ℝ) : ℂ)‖ ≤ η l ∧
          ‖z - ((ϑ l' + (ϑ l')⁻¹ : ℝ) : ℂ)‖ ≤ η l')) ∧
     (∀ l : Fin s, ∀ z : ℂ,
       ‖z - ((ϑ l + (ϑ l)⁻¹ : ℝ) : ℂ)‖ ≤ η l → 2 < z.re) ∧
     (∀ l : Fin s,
       (∀ z : ℂ,
         ‖z - ((ϑ l + (ϑ l)⁻¹ : ℝ) : ℂ)‖ = η l → F z ≠ 0) ∧
       (∀ z : ℂ,
         ‖z - ((ϑ l + (ϑ l)⁻¹ : ℝ) : ℂ)‖ ≤ η l →
         z ≠ ((ϑ l + (ϑ l)⁻¹ : ℝ) : ℂ) → F z ≠ 0))) →
    ∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop, ∀ l : Fin s,
      (Finset.univ.filter (fun j : Fin n =>
        (ϑ l + (ϑ l)⁻¹ - η l) <
            descendingEigenvalues
              (observedHermitian_isHermitian τ u v ε n ω) j ∧
          descendingEigenvalues
              (observedHermitian_isHermitian τ u v ε n ω) j <
            (ϑ l + (ϑ l)⁻¹ + η l))).card = k l := by
  /- @proof-region region.target-node.session.042e6e02372d8766 begin -/
  intro Ω _ μ _ ε hε_meas hε_indep hε_ident hε_mem hε_mean hε_second
    r τ hτ_pos hτ_anti u v h_ortho s ϑ k hϑ_gt hϑ_anti hϑ_occurs hϑ_complete hk_mult η
  dsimp only
  intro h_adm
  rcases h_adm with ⟨hη_pos, h_adm₂⟩
  rcases h_adm₂ with ⟨hη_disj, h_adm₃⟩
  rcases h_adm₃ with ⟨hη_re, hF_disk⟩
  let msc : ℂ → ℂ := fun z =>
    ∫ x : ℝ, (((x : ℂ) - z)⁻¹) ∂
      Statlib.RandomMatrix.Vocabulary.semicircleMeasure
  let F : ℂ → ℂ := fun z =>
    ∏ q : Fin r,
      (1 + (τ q : ℂ) * msc z) * (1 - (τ q : ℂ) * msc z)
  let c : Fin s → ℂ := fun l => ((ϑ l + (ϑ l)⁻¹ : ℝ) : ℂ)
  let K : Set ℂ := ⋃ l : Fin s, Metric.sphere (c l) (η l)
  let thetaAlt : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ :=
    Matrix.diagonal (Sum.elim (fun q : Fin r => (τ q : ℂ))
      (fun q : Fin r => -(τ q : ℂ)))
  let Wmat (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ :=
    (skewNoiseMatrix ε n ω).map (fun x : ℝ =>
      Complex.I * (x : ℂ) * ((Real.sqrt (n : ℝ) : ℂ)⁻¹))
  let Ualt (n : ℕ) : Matrix (Fin n) (Fin r ⊕ Fin r) ℂ :=
    Matrix.of fun i p =>
      match p with
      | Sum.inl q => ((u n q i : ℂ) - Complex.I * (v n q i : ℂ)) /
          (Real.sqrt 2 : ℂ)
      | Sum.inr q => ((u n q i : ℂ) + Complex.I * (v n q i : ℂ)) /
          (Real.sqrt 2 : ℂ)
  let theta : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ :=
    Matrix.diagonal fun k : Fin (2 * r) =>
      if h : (k : ℕ) < r then (τ ⟨k, h⟩ : ℂ)
      else -(τ ⟨(k : ℕ) - r, by omega⟩ : ℂ)
  let Umat (n : ℕ) : Matrix (Fin n) (Fin (2 * r)) ℂ :=
    Matrix.of fun i k =>
      if h : (k : ℕ) < r then
        ((u n ⟨k, h⟩ i : ℂ) - Complex.I * (v n ⟨k, h⟩ i : ℂ)) /
          (Real.sqrt 2 : ℂ)
      else
        ((u n ⟨(k : ℕ) - r, by omega⟩ i : ℂ) +
          Complex.I * (v n ⟨(k : ℕ) - r, by omega⟩ i : ℂ)) /
          (Real.sqrt 2 : ℂ)
  let e : Fin r ⊕ Fin r ≃ Fin (2 * r) :=
    finSumFinEquiv.trans (finCongr (by omega : r + r = 2 * r))
  have h_signal_alt : ∀ (n : ℕ),
      Ualt n * thetaAlt * (Ualt n).conjTranspose =
        (signalMatrix τ (u n) (v n)).map (fun x : ℝ => Complex.I * (x : ℂ)) := by
    intro n
    ext i j
    have h_Ut : ∀ (p : Fin r ⊕ Fin r),
        (Ualt n * thetaAlt) i p =
          Ualt n i p *
            (Sum.elim (fun q : Fin r => (τ q : ℂ)) (fun q : Fin r => -(τ q : ℂ)) p) := by
      intro p
      rw [Matrix.mul_apply]
      simp [thetaAlt, Matrix.diagonal_apply]
    rw [Matrix.mul_apply]
    simp_rw [h_Ut]
    rw [Fintype.sum_sum_type]
    have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      norm_cast
      exact Real.sq_sqrt (by norm_num)
    have hsqrt2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      norm_cast
      positivity
    rw [← Finset.sum_add_distrib]
    simp only [Ualt, Matrix.of_apply, Matrix.conjTranspose_apply, Sum.elim_inl, Sum.elim_inr,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, map_neg, map_add, map_sub,
      map_mul, map_div₀, map_sum, Matrix.map_apply, signalMatrix]
    rw [Complex.ofReal_sum]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    field_simp [hsqrt2ne]
    ring_nf
    rw [hsqrt2]
    push_cast
    ring
  have he_inl : ∀ q : Fin r, e (Sum.inl q) = ⟨(q : ℕ), by omega⟩ := by
    intro q
    apply Fin.ext
    simp [e, finSumFinEquiv]
  have he_inr : ∀ q : Fin r, e (Sum.inr q) = ⟨r + (q : ℕ), by omega⟩ := by
    intro q
    apply Fin.ext
    simp [e, finSumFinEquiv]
    omega
  have h_Ueval : ∀ (n : ℕ) (i : Fin n) (p : Fin r ⊕ Fin r),
      Umat n i (e p) = Ualt n i p := by
    intro n i p
    cases p with
    | inl q =>
      rw [he_inl q]
      simp [Umat, Ualt]
    | inr q =>
      rw [he_inr q]
      have hnot : ¬ (r + (q : ℕ)) < r := by omega
      have hsub : r + (q : ℕ) - r = (q : ℕ) := by omega
      simp [Umat, Ualt, hnot, hsub]
  have h_theta_eval : ∀ p : Fin r ⊕ Fin r,
      theta (e p) (e p) = thetaAlt p p := by
    intro p
    cases p with
    | inl q =>
      rw [he_inl q]
      simp [theta, thetaAlt, Matrix.diagonal_apply]
    | inr q =>
      rw [he_inr q]
      have hnot : ¬ (r + (q : ℕ)) < r := by omega
      have hsub : r + (q : ℕ) - r = (q : ℕ) := by omega
      simp [theta, thetaAlt, Matrix.diagonal_apply, hnot, hsub]
  have h_signal : ∀ (n : ℕ),
      Umat n * theta * (Umat n).conjTranspose =
        (signalMatrix τ (u n) (v n)).map (fun x : ℝ => Complex.I * (x : ℂ)) := by
    intro n
    ext i j
    have h_Ut : ∀ k : Fin (2 * r),
        (Umat n * theta) i k = Umat n i k * theta k k := by
      intro k
      rw [Matrix.mul_apply]
      simp [theta, Matrix.diagonal_apply]
    have h_Ut_alt : ∀ p : Fin r ⊕ Fin r,
        (Ualt n * thetaAlt) i p = Ualt n i p * thetaAlt p p := by
      intro p
      rw [Matrix.mul_apply]
      simp [thetaAlt, Matrix.diagonal_apply]
    rw [Matrix.mul_apply]
    simp_rw [h_Ut, Matrix.conjTranspose_apply]
    rw [← Equiv.sum_comp e]
    simp only [h_Ueval n i, h_Ueval n j, h_theta_eval]
    have h_old := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j)
      (h_signal_alt n)
    dsimp only at h_old
    rw [Matrix.mul_apply] at h_old
    simp_rw [h_Ut_alt, Matrix.conjTranspose_apply] at h_old
    exact h_old
  have h_H_form : ∀ (n : ℕ) (ω : Ω),
      observedHermitianMatrix τ u v ε n ω =
        Wmat n ω + Umat n * theta * (Umat n).conjTranspose := by
    intro n ω
    rw [h_signal n]
    ext i j
    simp only [observedHermitianMatrix, realObservationMatrix, Wmat, Matrix.map_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have h_det_factor : ∀ (n : ℕ) (ω : Ω) (z : ℂ),
      (Wmat n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 →
        (observedHermitianMatrix τ u v ε n ω -
            z • (1 : Matrix (Fin n) (Fin n) ℂ)).det =
          (Wmat n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det *
            (1 + theta *
              ((Umat n).conjTranspose *
                (Wmat n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ *
                Umat n)).det := by
    intro n ω z hdet
    have hsub : observedHermitianMatrix τ u v ε n ω -
          z • (1 : Matrix (Fin n) (Fin n) ℂ) =
        (Wmat n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)) +
          Umat n * (theta * (Umat n).conjTranspose) := by
      rw [h_H_form n ω]
      simp only [sub_eq_add_neg, Matrix.mul_assoc, add_assoc, add_comm, add_left_comm]
    rw [hsub]
    rw [Matrix.det_add_mul (Umat n) (theta * (Umat n).conjTranspose)
      (isUnit_iff_ne_zero.mpr hdet)]
    simp only [Matrix.mul_assoc]
  let p0 : UpperTriIndex := ⟨(0, 1), by norm_num⟩
  let ν : Measure ℝ := Measure.map (upperTriX ε p0) μ
  haveI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (hε_meas p0).aemeasurable
  have hνmean : ∫ x : ℝ, x ∂ν = (0 : ℝ) := by
    dsimp [ν]
    rw [MeasureTheory.integral_map (μ := μ) (φ := upperTriX ε p0)
      (f := fun x : ℝ => x) (hε_meas p0).aemeasurable
      (measurable_id.aestronglyMeasurable)]
    simpa [p0] using hε_mean p0
  have hνsecond : ∫ x : ℝ, x ^ 2 ∂ν = (1 : ℝ) := by
    dsimp [ν]
    rw [MeasureTheory.integral_map (μ := μ) (φ := upperTriX ε p0)
      (f := fun x : ℝ => x ^ 2) (hε_meas p0).aemeasurable (by measurability)]
    simpa [p0] using hε_second p0
  have hνmom : ∀ k : ℕ, Integrable (fun x : ℝ => |x| ^ k) ν := by
    intro k
    by_cases hk : k = 0
    · subst k
      simpa using (MeasureTheory.integrable_const (μ := ν) (c := (1 : ℝ)))
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hX : Integrable (fun ω : Ω => |upperTriX ε p0 ω| ^ k) μ := by
        have h := (hε_mem p0 k hk1).integrable_norm_pow hk
        simpa [Real.norm_eq_abs] using h
      dsimp [ν]
      rw [MeasureTheory.integrable_map_measure (by measurability)
        (hε_meas p0).aemeasurable]
      simpa [p0, Function.comp] using hX
  have hνmap : ∀ p : UpperTriIndex, Measure.map (upperTriX ε p) μ = ν := by
    intro p
    have h := (hε_ident p).map_eq
    simpa [ν, p0] using h
  have hA :=
    PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.paper_50cb5d4118fe442f8b084f6b51bd5c0b
      (ν := ν) hνmean hνsecond hνmom ε hε_meas hε_indep hνmap
  obtain ⟨_, hA₁⟩ := hA
  obtain ⟨hWmax, _⟩ := hA₁
  have hK_compact : IsCompact K := by
    dsimp [K]
    exact isCompact_iUnion (fun l : Fin s => isCompact_sphere (c l) (η l))
  have hK_subset : K ⊆
      (Set.image (fun x : ℝ => (x : ℂ)) (Set.Icc (-2 : ℝ) 2))ᶜ := by
    intro z hz
    simp only [K, Set.mem_iUnion] at hz
    obtain ⟨l, hl⟩ := hz
    have hdist : dist z (c l) = η l := Metric.mem_sphere.mp hl
    have hnorm : ‖z - c l‖ = η l := by
      simpa [dist_eq_norm] using hdist
    have hre : 2 < z.re := hη_re l z (le_of_eq hnorm)
    rintro ⟨x, hx, rfl⟩
    simp only [Complex.ofReal_re] at hre
    linarith [hx.2]
  have hB :=
    PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.paper_8aa42d8541a7477b89232792edfb13c6
      (μ := μ) ε hε_meas hε_indep hε_ident hε_mem hε_mean hε_second
      r τ hτ_pos hτ_anti u v h_ortho K hK_compact hK_subset
  have h_comp_eq : ∀ (n : ℕ) (ω : Ω) (z : ℂ),
      (1 + PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.thetaDiagonal τ *
          PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
            u v ε n ω z).det =
        (1 + theta *
          ((Umat n).conjTranspose *
            (Wmat n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ *
            Umat n)).det := by
    intro n ω z
    dsimp only [
      PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.thetaDiagonal,
      PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent,
      PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.complexSignalBasis,
      PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.hermitianNoiseMatrix]
    rfl
  have h_limit_eq : ∀ z : ℂ,
      (1 + PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.semicircleStieltjes z •
          PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.thetaDiagonal τ).det =
        F z := by
    intro z
    have hm : PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.semicircleStieltjes z =
        msc z := by
      dsimp [msc,
        PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.semicircleStieltjes]
    have hmat :
        (1 + PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.semicircleStieltjes z •
          PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.thetaDiagonal τ) =
        Matrix.diagonal (fun k : Fin (2 * r) =>
          1 + PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.semicircleStieltjes z *
            (if h : (k : ℕ) < r then (τ ⟨k, h⟩ : ℂ)
             else -(τ ⟨(k : ℕ) - r, by omega⟩ : ℂ))) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.thetaDiagonal,
          Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply]
      · simp [PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.thetaDiagonal,
          Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, hij]
    rw [hmat, Matrix.det_diagonal]
    rw [← Equiv.prod_comp e]
    rw [Fintype.prod_sum_type]
    rw [hm]
    have hpos : ∀ q : Fin r, ((q : ℕ) < r) := fun q => q.isLt
    have hnot : ∀ q : Fin r, ¬ (r + (q : ℕ)) < r := by intro q; omega
    have hsub : ∀ q : Fin r, r + (q : ℕ) - r = (q : ℕ) := by intro q; omega
    simp only [he_inl, he_inr, Fin.val_mk, hpos, hnot, hsub, dif_pos, dif_neg]
    rw [← Finset.prod_mul_distrib]
    dsimp [F]
    apply Finset.prod_congr rfl
    intro q _
    ring_nf
  haveI : IsProbabilityMeasure
      Statlib.RandomMatrix.Vocabulary.semicircleMeasure :=
    Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure
  have hsupp : ∀ᵐ x : ℝ ∂
      Statlib.RandomMatrix.Vocabulary.semicircleMeasure,
      x ∈ Set.Icc (-2 : ℝ) 2 := by
    dsimp [Statlib.RandomMatrix.Vocabulary.semicircleMeasure,
      Statlib.RandomMatrix.Vocabulary.semicircleDensity]
    have hmeas : Measurable fun x : ℝ =>
        ENNReal.ofReal (if -2 ≤ x ∧ x ≤ 2 then
          Real.sqrt (4 - x ^ 2) / (2 * Real.pi) else 0) := by
      apply ENNReal.measurable_ofReal.comp
      apply Measurable.ite measurableSet_Icc
      · exact (by fun_prop : Measurable fun x : ℝ =>
          Real.sqrt (4 - x ^ 2) / (2 * Real.pi))
      · exact measurable_const
    rw [MeasureTheory.ae_withDensity_iff hmeas]
    filter_upwards with x hx
    by_contra hmem
    apply hx
    have hnot : ¬(-2 ≤ x ∧ x ≤ 2) := by simpa [Set.mem_Icc] using hmem
    simp [hnot]
  have hmsc_diff : ∀ w : ℂ, 2 < w.re → DifferentiableAt ℂ msc w := by
    intro w hw
    let rad : ℝ := (w.re - 2) / 2
    have hrpos : 0 < rad := by dsimp [rad]; linarith
    have hwr : w.re - rad = 2 + rad := by dsimp [rad]; ring
    have hnorm_ge : ∀ z : ℂ, dist z w < rad → ∀ x : ℝ,
        x ∈ Set.Icc (-2 : ℝ) 2 → rad ≤ ‖(x : ℂ) - z‖ := by
      intro z hz x hx
      have hdist : ‖z - w‖ < rad := by simpa [dist_eq_norm] using hz
      have hreal_abs : |z.re - w.re| < rad := by
        have hle := Complex.abs_re_le_norm (z - w)
        have hsu : (z - w).re = z.re - w.re := by simp
        rw [hsu] at hle
        exact lt_of_le_of_lt hle hdist
      have hzre : w.re - rad < z.re := by
        have := (abs_lt.mp hreal_abs).1
        linarith
      have hdiffpos : rad < z.re - x := by
        have hxle : x ≤ 2 := hx.2
        linarith
      have hre_eq : ((x : ℂ) - z).re = x - z.re := by simp
      have hnorm_lower : |((x : ℂ) - z).re| ≤ ‖(x : ℂ) - z‖ :=
        Complex.abs_re_le_norm ((x : ℂ) - z)
      have hneg : x - z.re < 0 := by linarith
      rw [hre_eq, abs_of_neg hneg] at hnorm_lower
      linarith
    have hmeas_of : ∀ z : ℂ, AEStronglyMeasurable
        (fun x : ℝ => ((x : ℂ) - z)⁻¹)
        Statlib.RandomMatrix.Vocabulary.semicircleMeasure := by
      intro z
      apply Measurable.aestronglyMeasurable
      measurability
    have hev_meas : ∀ᶠ z : ℂ in nhds w, AEStronglyMeasurable
        (fun x : ℝ => ((x : ℂ) - z)⁻¹)
        Statlib.RandomMatrix.Vocabulary.semicircleMeasure :=
      Filter.Eventually.of_forall hmeas_of
    have hint_w : Integrable
        (fun x : ℝ => ((x : ℂ) - w)⁻¹)
        Statlib.RandomMatrix.Vocabulary.semicircleMeasure := by
      refine MeasureTheory.Integrable.of_bound (hmeas_of w) rad⁻¹ ?_
      filter_upwards [hsupp] with x hx
      have hnorm : rad ≤ ‖(x : ℂ) - w‖ := by
        apply hnorm_ge w
        · simpa using hrpos
        · exact hx
      rw [norm_inv]
      exact inv_anti₀ hrpos hnorm
    have hF'_meas : AEStronglyMeasurable
        (fun x : ℝ => (((x : ℂ) - w) ^ 2)⁻¹)
        Statlib.RandomMatrix.Vocabulary.semicircleMeasure := by
      apply Measurable.aestronglyMeasurable
      have hcx : Measurable fun x : ℝ => (x : ℂ) := Complex.continuous_ofReal.measurable
      have hbase : Measurable fun x : ℝ => (x : ℂ) - w := hcx.sub measurable_const
      simpa [pow_two] using (hbase.mul hbase).inv
    have hbound : Integrable (fun _ : ℝ => (rad * rad)⁻¹)
        Statlib.RandomMatrix.Vocabulary.semicircleMeasure :=
      MeasureTheory.integrable_const _
    have hKco :
        ((Real.nnabs ((rad * rad)⁻¹) : NNReal) : ℝ) = (rad * rad)⁻¹ := by
      rw [Real.coe_nnabs,
        abs_of_nonneg (inv_nonneg.mpr (mul_nonneg hrpos.le hrpos.le))]
    have hlip : ∀ᵐ x : ℝ ∂
        Statlib.RandomMatrix.Vocabulary.semicircleMeasure,
        LipschitzOnWith (Real.nnabs ((rad * rad)⁻¹))
          (fun z : ℂ => ((x : ℂ) - z)⁻¹) (Metric.ball w rad) := by
      filter_upwards [hsupp] with x hx
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w₂ hw₂
      rw [Metric.mem_ball] at hz hw₂
      have hnormz : rad ≤ ‖(x : ℂ) - z‖ := hnorm_ge z hz x hx
      have hnormw₂ : rad ≤ ‖(x : ℂ) - w₂‖ := hnorm_ge w₂ hw₂ x hx
      have hnz : (x : ℂ) - z ≠ 0 := by
        intro hzero
        rw [hzero, norm_zero] at hnormz
        linarith
      have hnw₂ : (x : ℂ) - w₂ ≠ 0 := by
        intro hzero
        rw [hzero, norm_zero] at hnormw₂
        linarith
      have hdiff : ((x : ℂ) - z)⁻¹ - ((x : ℂ) - w₂)⁻¹ =
          (z - w₂) * ((((x : ℂ) - z) * ((x : ℂ) - w₂))⁻¹) := by
        field_simp [hnz, hnw₂]
        ring
      have hprod_ge : rad * rad ≤ ‖(x : ℂ) - z‖ * ‖(x : ℂ) - w₂‖ := by
        exact mul_le_mul hnormz hnormw₂ hrpos.le
          (le_trans hrpos.le hnormz)
      have hprod_pos : 0 < ‖(x : ℂ) - z‖ * ‖(x : ℂ) - w₂‖ :=
        lt_of_lt_of_le (mul_pos hrpos hrpos) hprod_ge
      have hinv_le : (‖(x : ℂ) - z‖ * ‖(x : ℂ) - w₂‖)⁻¹ ≤
          (rad * rad)⁻¹ := inv_anti₀ (mul_pos hrpos hrpos) hprod_ge
      calc
        dist (((x : ℂ) - z)⁻¹) (((x : ℂ) - w₂)⁻¹)
            = ‖((x : ℂ) - z)⁻¹ - ((x : ℂ) - w₂)⁻¹‖ := by
              rw [dist_eq_norm]
        _ = ‖(z - w₂) * ((((x : ℂ) - z) * ((x : ℂ) - w₂))⁻¹)‖ := by
              rw [hdiff]
        _ = ‖z - w₂‖ * ‖((((x : ℂ) - z) * ((x : ℂ) - w₂))⁻¹)‖ := by
              rw [norm_mul]
        _ = ‖z - w₂‖ * (‖(x : ℂ) - z‖ * ‖(x : ℂ) - w₂‖)⁻¹ := by
              rw [norm_inv, norm_mul]
        _ ≤ ‖z - w₂‖ * (rad * rad)⁻¹ := by
              exact mul_le_mul_of_nonneg_left hinv_le (norm_nonneg _)
        _ = (rad * rad)⁻¹ * dist z w₂ := by
              rw [dist_eq_norm]
              ring
        _ = ((Real.nnabs ((rad * rad)⁻¹) : NNReal) : ℝ) * dist z w₂ := by
              rw [hKco]
    have hderiv_ae : ∀ᵐ x : ℝ ∂
        Statlib.RandomMatrix.Vocabulary.semicircleMeasure,
        HasDerivAt (fun z : ℂ => ((x : ℂ) - z)⁻¹)
          ((((x : ℂ) - w) ^ 2)⁻¹) w := by
      filter_upwards [hsupp] with x hx
      have hne : (x : ℂ) - w ≠ 0 := by
        have hnorm : rad ≤ ‖(x : ℂ) - w‖ := by
          apply hnorm_ge w
          · simpa using hrpos
          · exact hx
        intro hzero
        rw [hzero, norm_zero] at hnorm
        linarith
      have hlin : HasDerivAt (fun z : ℂ => (x : ℂ) - z) (-1) w := by
        simpa using (hasDerivAt_const w (x : ℂ)).sub (hasDerivAt_id w)
      simpa using hlin.inv hne
    have hmain := hasDerivAt_integral_of_dominated_loc_of_lip
      (μ := Statlib.RandomMatrix.Vocabulary.semicircleMeasure)
      (𝕜 := ℂ) (E := ℂ)
      (bound := fun _ : ℝ => (rad * rad)⁻¹)
      (F := fun z x => ((x : ℂ) - z)⁻¹)
      (x₀ := w)
      (s := Metric.ball w rad)
      (F' := fun x : ℝ => (((x : ℂ) - w) ^ 2)⁻¹)
      (Metric.ball_mem_nhds w hrpos) hev_meas hint_w hF'_meas hlip hbound hderiv_ae
    exact hmain.2.differentiableAt
  have hmsc_analytic : ∀ z : ℂ, 2 < z.re → AnalyticAt ℂ msc z := by
    intro z hz
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
    exact hmsc_diff w hw
  have hF_analytic : ∀ z : ℂ, 2 < z.re → AnalyticAt ℂ F z := by
    intro z hz
    have hm_an : AnalyticAt ℂ msc z := hmsc_analytic z hz
    classical
    have hiter : ∀ s : Finset (Fin r),
        AnalyticAt ℂ (fun w : ℂ =>
          ∏ q ∈ s, (1 + (τ q : ℂ) * msc w) * (1 - (τ q : ℂ) * msc w)) z := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z)
      | insert q s hq ih =>
          have hqan : AnalyticAt ℂ
              (fun w : ℂ => (1 + (τ q : ℂ) * msc w) * (1 - (τ q : ℂ) * msc w)) z := by
            exact (analyticAt_const.add (analyticAt_const.mul hm_an)).mul
              (analyticAt_const.sub (analyticAt_const.mul hm_an))
          have hmul := hqan.mul ih
          simpa [Finset.prod_insert hq] using hmul
    dsimp [F]
    simpa using hiter Finset.univ
  have hWherm : ∀ (n : ℕ) (ω : Ω), (Wmat n ω).IsHermitian := by
    intro n ω
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [Wmat, Matrix.map_apply]
    have hsk := skewNoiseMatrix_skew ε n ω j i
    rw [hsk]
    simp [Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  have hwigner : ∀ (n : ℕ) (ω : Ω),
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix
          ε n ω = Wmat n ω := by
    intro n ω
    ext i j
    simp only [Wmat, Matrix.map_apply, Matrix.of_apply, div_eq_mul_inv,
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix,
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.skewNoiseMatrix,
      skewNoiseMatrix]
    split_ifs <;> simp_all <;> ring_nf
  have h_noise_eval : ∀ (n : ℕ) (ω : Ω),
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess
          ε n 1 ω =
        jthEigenvalue (hWherm n ω) 1 := by
    intro n ω
    dsimp only [
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess,
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.jthEigenvalue,
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.descendingEigenvalues,
      jthEigenvalue, descendingEigenvalues]
    simp only [hwigner n ω]
  have hC := semicircular_det_zero_structure_4b3b0d53 r τ hτ_pos hτ_anti
  obtain ⟨_, hCorder⟩ := hC
  have hF_order_l : ∀ l : Fin s, analyticOrderAt F (c l) = (k l : ℕ∞) := by
    intro l
    obtain ⟨q, hq⟩ := hϑ_occurs l
    have hgt : 1 < τ q := by rw [hq]; exact hϑ_gt l
    have h := hCorder q hgt
    rw [hq, ← hk_mult l] at h
    simpa [c] using h
  filter_upwards [hWmax, hB] with ω hWmaxω hBω
  rcases hBω with ⟨_, hdetconvω⟩
  by_cases hs : s = 0
  · subst s
    exact Filter.Eventually.of_forall (fun n l => Fin.elim0 l)
  · have hl0 : Fin s := ⟨0, Nat.pos_of_ne_zero hs⟩
    have hKne : K.Nonempty := by
      refine ⟨c hl0 + (η hl0 : ℂ), ?_⟩
      simp only [K, Set.mem_iUnion]
      refine ⟨hl0, ?_⟩
      rw [Metric.mem_sphere, dist_eq_norm]
      simp [abs_of_pos (hη_pos hl0)]
    have hKcontF : ContinuousOn (fun z : ℂ => ‖F z‖) K := by
      intro z hz
      simp only [K, Set.mem_iUnion] at hz
      obtain ⟨l, hzl⟩ := hz
      have hnorm : ‖z - c l‖ = η l := by
        simpa [dist_eq_norm] using Metric.mem_sphere.mp hzl
      exact ((hF_analytic z (hη_re l z (le_of_eq hnorm))).continuousAt.norm).continuousWithinAt
    obtain ⟨z₀, hz₀K, hz₀min⟩ := hK_compact.exists_isMinOn hKne hKcontF
    simp only [K, Set.mem_iUnion] at hz₀K
    obtain ⟨l0, hz₀sp⟩ := hz₀K
    have hz₀norm : ‖z₀ - c l0‖ = η l0 := by
      simpa [dist_eq_norm] using Metric.mem_sphere.mp hz₀sp
    have hmpos : 0 < ‖F z₀‖ := norm_pos_iff.mpr ((hF_disk l0).1 z₀ hz₀norm)
    have hsup_event : ∀ᶠ n in atTop,
        (⨆ a : K, ‖(1 +
            PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.thetaDiagonal τ *
            PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
              u v ε n ω (a : ℂ)).det -
          (1 +
            PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.semicircleStieltjes
              (a : ℂ) •
            PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.thetaDiagonal τ).det‖) <
          ‖F z₀‖ := by
      have := hdetconvω.eventually (Iio_mem_nhds hmpos)
      simpa using this
    rw [Filter.eventually_all]
    intro l
    have hd_gt : ∀ l' : Fin s, 2 < (c l').re - η l' := by
      intro l'
      let z0 : ℂ := (((c l').re - η l' : ℝ) : ℂ)
      have hz0 : ‖z0 - c l'‖ = η l' := by
        have hc : c l' = (((c l').re : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [c]
        dsimp [z0]
        rw [hc]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
          sub_zero, Complex.norm_eq_sqrt_sq_add_sq]
        have hsq : (((c l').re - η l') - (c l').re) ^ 2 + (0 : ℝ) ^ 2 = (η l') ^ 2 := by ring
        rw [hsq, Real.sqrt_sq_eq_abs, abs_of_pos (hη_pos l')]
      have h := hη_re l' z0 (le_of_eq hz0)
      simpa [z0] using h
    let Hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨hl0, Finset.mem_univ _⟩
    let δ : ℝ := Finset.univ.inf' Hne (fun l' : Fin s => (c l').re - η l')
    have hδ_gt : 2 < δ := by
      dsimp [δ]
      exact (Finset.lt_inf'_iff Hne).mpr (fun l' _ => hd_gt l')
    have hδ_le : ∀ l' : Fin s, δ ≤ (c l').re - η l' := by
      intro l'
      dsimp [δ]
      exact Finset.inf'_le (s := Finset.univ) (f := fun l' : Fin s => (c l').re - η l')
        (b := l') (Finset.mem_univ l')
    have hevmax : ∀ᶠ n : ℕ in atTop,
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess
          ε n 1 ω < δ :=
      hWmaxω.eventually (Iio_mem_nhds hδ_gt)
    filter_upwards [hevmax, hsup_event, eventually_ge_atTop (1 : ℕ)] with n hnmax hsup hn1
    have hWdet_ge : ∀ z : ℂ, δ ≤ z.re →
        (Wmat n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 := by
      intro z hzreδ hzero
      have hzdet : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Wmat n ω).det = 0 := by
        have hneg : Wmat n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ) =
            (-1 : ℂ) • (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Wmat n ω) := by
          ext i j
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply]
          split_ifs <;> simp_all <;> ring_nf
        rw [hneg, Matrix.det_smul] at hzero
        have hpow : ((-1 : ℂ) ^ Fintype.card (Fin n)) ≠ 0 := pow_ne_zero _ (by norm_num)
        exact (mul_eq_zero.mp hzero).resolve_left hpow
      have hroot : Polynomial.eval z (Wmat n ω).charpoly = 0 := by
        rw [Matrix.eval_charpoly]
        have hsc : (Matrix.scalar (Fin n) z - Wmat n ω) =
            (z • (1 : Matrix (Fin n) (Fin n) ℂ) - Wmat n ω) := by
          ext i j
          simp only [Matrix.scalar, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
          split_ifs <;> simp_all <;> ring_nf
        rw [hsc, hzdet]
      have hzmem : z ∈ (Wmat n ω).charpoly.roots := by
        have hpne : (Wmat n ω).charpoly ≠ 0 := (Matrix.charpoly_monic (Wmat n ω)).ne_zero
        exact (Polynomial.mem_roots hpne).mpr hroot
      rw [Matrix.IsHermitian.roots_charpoly_eq_eigenvalues₀ (hWherm n ω)] at hzmem
      rw [Multiset.mem_map] at hzmem
      obtain ⟨a, _, ha⟩ := hzmem
      let i : Fin n := Fin.cast (Fintype.card_fin n) a
      have hi : descendingEigenvalues (hWherm n ω) i = (hWherm n ω).eigenvalues₀ a := by
        simp [descendingEigenvalues, i]
      have hzrele : z.re ≤ descendingEigenvalues (hWherm n ω) i := by
        have hreal : (hWherm n ω).eigenvalues₀ a = z.re := by
          have := congrArg Complex.re ha
          simpa using this
        rw [hi, hreal]
      have hmaxeq : PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess
          ε n 1 ω = descendingEigenvalues (hWherm n ω) ⟨0, hn1⟩ := by
        rw [h_noise_eval n ω]
        simp [jthEigenvalue, hn1, descendingEigenvalues]
      have hlemax : descendingEigenvalues (hWherm n ω) i ≤
          descendingEigenvalues (hWherm n ω) ⟨0, hn1⟩ := by
        let a0 : Fin (Fintype.card (Fin n)) :=
          Fin.cast (Fintype.card_fin n).symm (⟨0, hn1⟩ : Fin n)
        have h0a : a0 ≤ a := by
          rw [Fin.le_def]
          simp [a0]
        have hanti : Antitone (hWherm n ω).eigenvalues₀ :=
          (hWherm n ω).eigenvalues₀_antitone
        have h := hanti (a := a0) (b := a) h0a
        simpa [descendingEigenvalues, i, a0] using h
      rw [hmaxeq] at hnmax
      linarith
    have hWdet : ∀ z : ℂ, ‖z - c l‖ ≤ η l →
        (Wmat n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 := by
      intro z hz
      apply hWdet_ge z
      have hge : (c l).re - η l ≤ z.re := by
        have hle := Complex.abs_re_le_norm (z - c l)
        have hre : (z - c l).re = z.re - (c l).re := by simp
        rw [hre] at hle
        have h1 : |z.re - (c l).re| ≤ η l := le_trans hle hz
        have := (abs_le.mp h1).1
        linarith
      exact le_trans (hδ_le l) hge
    have hWdetK : ∀ z ∈ K,
        (Wmat n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 := by
      intro z hzK
      simp only [K, Set.mem_iUnion] at hzK
      obtain ⟨l', hl'⟩ := hzK
      have hnorm : ‖z - c l'‖ = η l' := by
        simpa [dist_eq_norm] using Metric.mem_sphere.mp hl'
      apply hWdet_ge z
      have hle := Complex.abs_re_le_norm (z - c l')
      have hre : (z - c l').re = z.re - (c l').re := by simp
      rw [hre] at hle
      have h1 : |z.re - (c l').re| ≤ η l' := le_trans hle (le_of_eq hnorm)
      have := (abs_le.mp h1).1
      have hge' : (c l').re - η l' ≤ z.re := by linarith
      exact le_trans (hδ_le l') hge'
    let L : ℂ → ℂ := fun z =>
      (1 + theta * ((Umat n).conjTranspose *
        (Wmat n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ * Umat n)).det
    let G : ℂ → ℝ := fun z => ‖L z - F z‖
    have hGcont : ContinuousOn G K := by
      intro z hzK
      simp only [K, Set.mem_iUnion] at hzK
      obtain ⟨l', hl'⟩ := hzK
      have hnorm : ‖z - c l'‖ = η l' := by
        simpa [dist_eq_norm] using Metric.mem_sphere.mp hl'
      have hzre : 2 < z.re := hη_re l' z (le_of_eq hnorm)
      have hAcont : ContinuousAt (fun w : ℂ =>
          Wmat n ω - w • (1 : Matrix (Fin n) (Fin n) ℂ)) z := by
        fun_prop
      have hdetne := hWdetK z (by
        simp only [K, Set.mem_iUnion]
        exact ⟨l', hl'⟩)
      have hring : ContinuousAt Ring.inverse
          ((Wmat n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det) := by
        have hunit : ((Wmat n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det) ≠ 0 := hdetne
        simpa using NormedRing.inverse_continuousAt (Units.mk0 _ hunit)
      let A : ℂ → Matrix (Fin n) (Fin n) ℂ := fun w =>
        Wmat n ω - w • (1 : Matrix (Fin n) (Fin n) ℂ)
      have hAcont : ContinuousAt A z := by
        dsimp [A]
        fun_prop
      have hinvcont : ContinuousAt (fun w : ℂ => (A w)⁻¹) z := by
        refine (continuousAt_matrix_inv (A z) hring).comp (f := A) ?_
        exact hAcont
      have hmulL : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ =>
          (Umat n).conjTranspose * M) :=
        Continuous.matrix_mul continuous_const continuous_id
      have hleft : ContinuousAt (fun w : ℂ =>
          (Umat n).conjTranspose * (A w)⁻¹) z :=
        hmulL.continuousAt.comp (f := fun w : ℂ => (A w)⁻¹) hinvcont
      have hmulR : Continuous (fun M : Matrix (Fin (2 * r)) (Fin n) ℂ =>
          M * Umat n) :=
        Continuous.matrix_mul continuous_id continuous_const
      have hMcont : ContinuousAt (fun w : ℂ =>
          (Umat n).conjTranspose * (A w)⁻¹ * Umat n) z :=
        hmulR.continuousAt.comp (f := fun w : ℂ =>
          (Umat n).conjTranspose * (A w)⁻¹) hleft
      have hmulTheta : Continuous (fun M : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ =>
          theta * M) :=
        Continuous.matrix_mul continuous_const continuous_id
      have htheta : ContinuousAt (fun w : ℂ =>
          theta * ((Umat n).conjTranspose * (A w)⁻¹ * Umat n)) z :=
        hmulTheta.continuousAt.comp (f := fun w : ℂ =>
          (Umat n).conjTranspose * (A w)⁻¹ * Umat n) hMcont
      have hmat : ContinuousAt (fun w : ℂ =>
          1 + theta * ((Umat n).conjTranspose * (A w)⁻¹ * Umat n)) z :=
        continuousAt_const.add htheta
      have hdetMap : Continuous (fun M : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ =>
          M.det) :=
        Continuous.matrix_det continuous_id
      have hdetcont : ContinuousAt (fun w : ℂ =>
          (1 + theta * ((Umat n).conjTranspose * (A w)⁻¹ * Umat n)).det) z :=
        hdetMap.continuousAt.comp (f := fun w : ℂ =>
          1 + theta * ((Umat n).conjTranspose * (A w)⁻¹ * Umat n)) hmat
      have hLcont : ContinuousAt L z := by
        dsimp [L]
        simpa [A] using hdetcont
      have hFcont : ContinuousAt F z := (hF_analytic z hzre).continuousAt
      exact ((hLcont.sub hFcont).norm).continuousWithinAt
    let fK : K → ℝ := fun a =>
      ‖(1 +
          PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.thetaDiagonal τ *
          PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
            u v ε n ω (a : ℂ)).det -
        (1 +
          PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.semicircleStieltjes
            (a : ℂ) •
          PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.thetaDiagonal τ).det‖
    have hdbdd_img : BddAbove (G '' K) := hK_compact.bddAbove_image hGcont
    have hBdd : BddAbove (Set.range fK) := by
      refine hdbdd_img.mono ?_
      rintro y ⟨a, rfl⟩
      refine ⟨(a : ℂ), a.2, ?_⟩
      dsimp [G, L, fK]
      simp only [h_comp_eq n ω (a : ℂ), h_limit_eq (a : ℂ)]
    have hboundary : ∀ z : ℂ, ‖z - ((ϑ l + (ϑ l)⁻¹ : ℝ) : ℂ)‖ = η l →
        ‖(observedHermitianMatrix τ u v ε n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det /
            (Wmat n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det - F z‖ < ‖F z‖ := by
      intro z hz
      have hden := hWdet z (le_of_eq hz)
      have hzK : z ∈ K := by
        simp only [K, Set.mem_iUnion]
        refine ⟨l, ?_⟩
        simpa [c, dist_eq_norm] using hz
      have hterm : ‖(1 +
            PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.thetaDiagonal τ *
            PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
              u v ε n ω z).det -
          (1 +
            PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.semicircleStieltjes z •
            PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.thetaDiagonal τ).det‖ < ‖F z‖ := by
        have hle : ‖(1 +
              PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.thetaDiagonal τ *
              PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
                u v ε n ω z).det -
            (1 +
              PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.semicircleStieltjes z •
              PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.thetaDiagonal τ).det‖ ≤
            ⨆ a : K, ‖(1 +
              PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.thetaDiagonal τ *
              PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.compressedResolvent
                u v ε n ω (a : ℂ)).det -
              (1 +
                PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.semicircleStieltjes (a : ℂ) •
                PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6.Statlib.Imported.thetaDiagonal τ).det‖ := by
          simpa [fK] using le_ciSup (f := fK) hBdd ⟨z, hzK⟩
        calc _ ≤ _ := hle
          _ < ‖F z₀‖ := hsup
          _ ≤ ‖F z‖ := hz₀min hzK
      have hratio : (observedHermitianMatrix τ u v ε n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det /
          (Wmat n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det =
          (1 + theta * ((Umat n).conjTranspose *
            (Wmat n ω - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ * Umat n)).det := by
        rw [h_det_factor n ω z hden]
        field_simp [hden]
      rw [hratio, ← h_comp_eq n ω z]
      conv_lhs => rw [← h_limit_eq z]
      exact hterm
    have hchild := det_ratio_rouche_hermitian_disk_count_261082ab
      n (observedHermitianMatrix τ u v ε n ω) (Wmat n ω)
      (observedHermitian_isHermitian τ u v ε n ω)
      (ϑ l + (ϑ l)⁻¹) (η l) (hη_pos l) (k l) F
      (fun z hz => hF_analytic z (hη_re l z hz))
      (fun z hz => hWdet z (by simpa [c] using hz))
      (by simpa [c] using hboundary)
      (by simpa [c] using (hF_disk l).2)
      (by simpa [c] using hF_order_l l)
    have hrootcard := hchild
    have hconv : (Finset.univ.filter (fun j : Fin n =>
        (ϑ l + (ϑ l)⁻¹ - η l) <
            descendingEigenvalues (observedHermitian_isHermitian τ u v ε n ω) j ∧
          descendingEigenvalues (observedHermitian_isHermitian τ u v ε n ω) j <
            (ϑ l + (ϑ l)⁻¹ + η l))).card = (k l) := by
      rw [← hrootcard]
      rw [Matrix.IsHermitian.roots_charpoly_eq_eigenvalues₀
        (observedHermitian_isHermitian τ u v ε n ω)]
      rw [Multiset.filter_map, Multiset.card_map]
      rw [← Finset.filter_val]
      rw [← Finset.card_val]
      refine Finset.card_bij
        (fun j _ => Fin.cast (Fintype.card_fin n).symm j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa [descendingEigenvalues, Complex.ofReal_im, Complex.ofReal_re] using hj
      · intro j₁ _ j₂ _ heq
        exact Fin.cast_injective _ heq
      · intro a ha
        refine ⟨Fin.cast (Fintype.card_fin n) a, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          simpa [descendingEigenvalues, Complex.ofReal_im, Complex.ofReal_re] using ha
        · simp
    exact hconv

  /- @proof-region region.target-node.session.042e6e02372d8766 end -/

end Statlib.Imported

