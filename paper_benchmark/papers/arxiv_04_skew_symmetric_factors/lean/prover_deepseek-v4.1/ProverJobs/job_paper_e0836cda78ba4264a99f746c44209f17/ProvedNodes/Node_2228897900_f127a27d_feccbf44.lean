import Lean
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Vocabulary
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Base
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ProvedNodes.Node_1589924602_bacc96e2_cce36335
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ProvedNodes.Node_2999192460_81e46246_1691ddc6
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ProvedNodes.Node_3330171336_f2584469_77c06594
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ExternalNodes.Node_1387dd035df18a2fa812

namespace PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17




run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported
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
theorem standardized_entrywise_resolvent_bound_f127a27d : ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ε : ℕ → ℕ → Ω → ℝ)
    (hε_meas : ∀ p : UpperTriIndex, Measurable (upperTriX ε p))
    (hε_indep : ProbabilityTheory.iIndepFun
      (fun p : UpperTriIndex => upperTriX ε p) μ)
    (hε_ident : ∀ p : UpperTriIndex,
      ProbabilityTheory.IdentDistrib (upperTriX ε p)
        (upperTriX ε upperTriIndex01) μ μ)
    (hε_memLp : ∀ p : UpperTriIndex, ∀ k : ℕ, 1 ≤ k →
      MeasureTheory.MemLp (upperTriX ε p) (k : ENNReal) μ)
    (hε_mean : ∀ p : UpperTriIndex, ∫ ω, upperTriX ε p ω ∂μ = 0)
    (hε_second : ∀ p : UpperTriIndex, ∫ ω, (upperTriX ε p ω) ^ 2 ∂μ = 1),
    ∀ (eps : ℝ), 0 < eps → ∀ (D : ℝ), 0 < D →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z : ℂ,
        |z.re| ≤ (19 : ℝ) / 2 →
        (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ z.im →
        z.im ≤ (19 : ℝ) / 2 →
        let m : ℂ :=
          ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂ Statlib.RandomMatrix.Vocabulary.semicircleMeasure
        μ {ω : Ω |
            let Hω : Matrix (Fin N) (Fin N) ℂ :=
              (((Real.sqrt ((N : ℝ) - 1))⁻¹ : ℝ) : ℂ) •
                ((skewNoiseMatrix ε N ω).map (fun t : ℝ => Complex.I * (t : ℂ)));
            (N : ℝ) ^ eps *
                (Real.sqrt (m.im / (((N : ℝ) - 1) * z.im)) +
                  1 / (((N : ℝ) - 1) * z.im)) <
              ⨆ i : Fin N, ⨆ j : Fin N,
                ‖((Hω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) i j -
                  (if i = j then m else 0)‖} ≤
          ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
  /- @proof-region region.target-node.session.ab2ca95dd9f28d10 begin -/
  intro Ω _ μ _ ε hε_meas hε_indep hε_ident hε_memLp
    hε_mean hε_second eps h_eps D h_D
  classical
  let Ω0 := UpperTriIndex → ℝ
  letI : MeasurableSpace Ω0 := MeasurableSpace.pi
  let F : Ω → Ω0 := fun ω p => upperTriX ε p ω
  have hF_meas : Measurable F := by
    exact measurable_pi_iff.mpr (fun p => hε_meas p)
  let μ0 : Measure Ω0 := Measure.map F μ
  letI : MeasureSpace Ω0 := ⟨μ0⟩
  haveI : IsProbabilityMeasure μ0 := by
    constructor
    rw [show μ0 = Measure.map F μ from rfl, Measure.map_apply hF_meas MeasurableSet.univ]
    simp
  have hcoord_mean : ∀ p : UpperTriIndex,
      ∫ x : Ω0, (x p : ℂ) ∂μ0 = 0 := by
    intro p
    have hAE : AEStronglyMeasurable (fun x : Ω0 => (x p : ℂ)) μ0 :=
      (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply p)).aestronglyMeasurable
    calc
      ∫ x : Ω0, (x p : ℂ) ∂μ0
          = ∫ ω : Ω, ((F ω p : ℝ) : ℂ) ∂μ := by
              dsimp [μ0]
              exact MeasureTheory.integral_map hF_meas.aemeasurable hAE
      _ = ∫ ω : Ω, (upperTriX ε p ω : ℂ) ∂μ := by rfl
      _ = Complex.ofRealCLM (∫ ω : Ω, upperTriX ε p ω ∂μ) := by
            exact ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
              ((hε_memLp p 1 (by norm_num)).integrable (by norm_num))
      _ = 0 := by simp [hε_mean p]
  have hcoord_sq : ∀ p : UpperTriIndex,
      ∫ x : Ω0, (x p : ℝ) ^ 2 ∂μ0 = 1 := by
    intro p
    have hAE : AEStronglyMeasurable (fun x : Ω0 => (x p : ℝ) ^ 2) μ0 :=
      ((measurable_pi_apply p).pow_const 2).aestronglyMeasurable
    calc
      ∫ x : Ω0, (x p : ℝ) ^ 2 ∂μ0
          = ∫ ω : Ω, (F ω p) ^ 2 ∂μ := by
              dsimp [μ0]
              exact MeasureTheory.integral_map hF_meas.aemeasurable hAE
      _ = ∫ ω : Ω, (upperTriX ε p ω) ^ 2 ∂μ := by rfl
      _ = 1 := hε_second p
  have hnorm_sq_point : ∀ (c x : ℝ),
      ‖(c : ℂ) * (Complex.I * (x : ℂ))‖ ^ 2 = c ^ 2 * x ^ 2 := by
    intro c x
    rw [norm_mul, norm_mul]
    simp [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_pow, sq_abs, sq_abs]
  let γ : ℝ := (1 : ℝ) / 10
  let δ : ℝ := (1 : ℝ) / 2
  let Nseq : ℕ → ℕ := fun n => if n = 0 then 1 else n
  have hNseq_ge : ∀ n, 1 ≤ Nseq n := by
    intro n
    dsimp [Nseq]
    split_ifs <;> omega
  have hNseq_self : ∀ n, 1 ≤ n → Nseq n = n := by
    intro n hn
    dsimp [Nseq]
    split_ifs with h
    · omega
    · rfl
  let h : ∀ n : ℕ, Fin (Nseq n) → Fin (Nseq n) → Ω0 → ℂ :=
    fun n i j x =>
      if hij : (i : ℕ) < (j : ℕ) then
        (((Real.sqrt ((Nseq n : ℝ) - 1))⁻¹ : ℝ) : ℂ) *
          (Complex.I * (x ⟨((i : ℕ), (j : ℕ)), hij⟩ : ℂ))
      else if hji : (j : ℕ) < (i : ℕ) then
        -((((Real.sqrt ((Nseq n : ℝ) - 1))⁻¹ : ℝ) : ℂ) *
          (Complex.I * (x ⟨((j : ℕ), (i : ℕ)), hji⟩ : ℂ)))
      else 0
  let S : ∀ n : ℕ, Matrix (Fin (Nseq n)) (Fin (Nseq n)) ℝ :=
    fun n => Matrix.of fun i j =>
      if i = j then 0 else ((Nseq n : ℝ) - 1)⁻¹
  let M : ℕ → ℝ := fun n => (Nseq n : ℝ) - 1
  let G : ∀ n : ℕ, Ω0 → ℂ → Matrix (Fin (Nseq n)) (Fin (Nseq n)) ℂ :=
    fun n ω z =>
      (Matrix.of (fun i j : Fin (Nseq n) => h n i j ω) -
        z • (1 : Matrix (Fin (Nseq n)) (Fin (Nseq n)) ℂ))⁻¹
  let m_sc : ℂ → ℂ := fun z =>
    ∫ t : ℝ, (((t : ℂ) - z)⁻¹)
      ∂ Statlib.RandomMatrix.Vocabulary.semicircleMeasure
  let GammaT : ∀ n : ℕ, ℂ → ℝ := fun n z =>
    ⨆ (u : Fin (Nseq n) → ℂ),
      ⨆ (_ : (∀ k : Fin (Nseq n), ‖u k‖ ≤ 1) ∧
          ∑ k : Fin (Nseq n), u k = 0),
        ⨆ (i : Fin (Nseq n)),
          ‖(((1 : Matrix (Fin (Nseq n)) (Fin (Nseq n)) ℂ) -
              (m_sc z) ^ 2 • (S n).map (fun t : ℝ => (t : ℂ)))⁻¹).mulVec u i‖
  let Adm : ∀ n : ℕ, ℝ → Set ℝ := fun n E =>
    {t : ℝ | t = 0 ∨ (0 < t ∧
      (∀ τ : ℝ, t ≤ τ → τ ≤ 10 →
        (M n * τ)⁻¹ ≤ (M n) ^ (-γ) / (GammaT n ((E : ℂ) + (τ : ℂ) * Complex.I)) ^ 3 ∧
        (M n * τ)⁻¹ ≤ (M n) ^ (2 * γ)⁻¹ /
          ((GammaT n ((E : ℂ) + (τ : ℂ) * Complex.I)) ^ 4 *
            (m_sc ((E : ℂ) + (τ : ℂ) * Complex.I)).im)))}
  have hscp_all : ∀ z : ℂ, 0 < z.im → 0 ≤ z.re →
      m_sc z = (-z + Complex.sqrt (z ^ 2 - 4)) / 2 := by
    intro z hz hre
    set m : ℂ := m_sc z
    have hroot : m + m⁻¹ + z = 0 := by
      simpa [m] using (semicircle_stieltjes_properties_bacc96e2.1 z hz).1
    have him : 0 < m.im := by
      simpa [m] using (semicircle_stieltjes_properties_bacc96e2.1 z hz).2
    have hne : m ≠ 0 := by
      intro h0
      rw [h0] at him
      simp at him
    have hmul : m ^ 2 + z * m + 1 = 0 := by
      have h2 := congrArg (fun t : ℂ => t * m) hroot
      simp only [mul_add, add_mul] at h2
      rw [inv_mul_cancel₀ hne] at h2
      simpa [pow_two, mul_comm, add_comm, add_left_comm, add_assoc] using h2
    have hsq : (2 * m + z) ^ 2 = z ^ 2 - 4 := by
      linear_combination 4 * hmul
    let q : ℂ := z ^ 2 - 4
    let s : ℂ := Complex.sqrt q
    have hq_im : 0 ≤ q.im := by
      dsimp [q]
      simp [pow_two, Complex.mul_im]
      nlinarith [hre, hz]
    have hs_im : 0 ≤ s.im := by
      dsimp [s]
      rw [Complex.sqrt_eq_real_add_ite]
      simp [hq_im]
      positivity
    let u : ℝ := Real.sqrt ((‖q‖ + q.re) / 2)
    let v : ℝ := Real.sqrt ((‖q‖ - q.re) / 2)
    have hre_abs := abs_le.mp (Complex.abs_re_le_norm q)
    have hA : 0 ≤ (‖q‖ + q.re) / 2 := by linarith
    have hB : 0 ≤ (‖q‖ - q.re) / 2 := by linarith
    have hu2 : u ^ 2 = (‖q‖ + q.re) / 2 := Real.sq_sqrt hA
    have hv2 : v ^ 2 = (‖q‖ - q.re) / 2 := Real.sq_sqrt hB
    have hnorm2 : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]
    have hprod_sq : (2 * u * v) ^ 2 = q.im ^ 2 := by
      rw [show (2 * u * v) ^ 2 = 4 * (u ^ 2) * (v ^ 2) by ring, hu2, hv2]
      nlinarith [hnorm2]
    have hprod_eq : 2 * u * v = q.im := by
      calc
        2 * u * v = Real.sqrt ((2 * u * v) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
        _ = Real.sqrt (q.im ^ 2) := by rw [hprod_sq]
        _ = q.im := Real.sqrt_sq hq_im
    have hs_sq : s ^ 2 = q := by
      have hsform : s = (u : ℂ) + (v : ℂ) * Complex.I := by
        dsimp [s]
        rw [Complex.sqrt_eq_real_add_ite]
        simp [hq_im, u, v]
      rw [hsform]
      apply Complex.ext
      · simp [pow_two, Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
          hu2, hv2]
        nlinarith [hu2, hv2]
      · simp [pow_two, Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
          hu2, hv2]
        nlinarith [hprod_eq]
    have hfac : (2 * m + z - s) * (2 * m + z + s) = 0 := by
      have h1 : (2 * m + z - s) * (2 * m + z + s) = (2 * m + z) ^ 2 - s ^ 2 := by ring
      rw [h1, hsq, hs_sq]
      ring
    rcases mul_eq_zero.mp hfac with hcase | hcase
    · have hmval : m = (-z + s) / 2 := by
        linear_combination (1 / 2 : ℂ) * hcase
      simpa [m, s, q] using hmval
    · have hmval : m = (-z - s) / 2 := by
        linear_combination (1 / 2 : ℂ) * hcase
      have hneg : m.im < 0 := by
        rw [hmval]
        simp
        linarith [hs_im, hz]
      linarith
  let eta_tilde : ∀ n : ℕ, ℝ → ℝ := fun _ _ => 0
  let μp : ℕ → ℝ := fun p =>
    max 1 (max (Real.Gamma ((p : ℝ) / 2 + 1))
      ((∫ ω, ‖(upperTriX ε upperTriIndex01 ω : ℂ)‖ ^ p ∂μ) + 1))
  have hExt : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 ≤ Nseq n →
      ∀ (E : ℝ), |E| ≤ 10 → ∀ (η : ℝ), 0 < η → η ≤ 10 →
        eta_tilde n E ≤ η →
        μ0.real {ω : Ω0 |
          ((Nseq n : ℝ) ^ (eps / 2)) *
            ((Real.sqrt ((m_sc ((E : ℂ) + (η : ℂ) * Complex.I)).im / (M n * η))) +
              (M n * η)⁻¹) <
          (⨆ (i : Fin (Nseq n)), ⨆ (j : Fin (Nseq n)),
            ‖G n ω ((E : ℂ) + (η : ℂ) * Complex.I) i j -
              (if i = j then m_sc ((E : ℂ) + (η : ℂ) * Complex.I) else 0)‖)} ≤
          (n : ℝ) ^ (-D) := by
    refine ExternalRevision_100fe81223c4e612ae86664916f89b162082e28e43162a051acc5dc1ebc77ab7.citation
      (N := Nseq) (hN := hNseq_ge) (γ := γ) (hγ := by norm_num [γ])
      (hγ2 := by norm_num [γ]) (δ := δ) (hδ := by norm_num [δ])
      (μp := μp) (hμp := by intro p; dsimp [μp]; positivity)
      (Ω := Ω0) (P := μ0) (h := h)
      (h_meas := by
        intro n hn i j
        dsimp [h]
        split_ifs
        · exact measurable_const.mul (measurable_const.mul
            (Complex.measurable_ofReal.comp (measurable_pi_apply _)))
        · exact (measurable_const.mul (measurable_const.mul
            (Complex.measurable_ofReal.comp (measurable_pi_apply _)))).neg
        · exact measurable_const)
      (h_indep := by
        intro n hn
        have hcoord_indep : ProbabilityTheory.iIndepFun
            (fun p : UpperTriIndex => fun x : Ω0 => x p) μ0 := by
          rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
          intro S sets hsets
          have hmeas0 : MeasurableSet (⋂ p ∈ S, (fun x : Ω0 => x p) ⁻¹' sets p) := by
            refine MeasurableSet.biInter (S.countable_toSet) ?_
            intro p hp
            exact (measurable_pi_apply p) (hsets p hp)
          have hmap : μ0 (⋂ p ∈ S, (fun x : Ω0 => x p) ⁻¹' sets p) =
              μ (⋂ p ∈ S, (upperTriX ε p) ⁻¹' sets p) := by
            dsimp [μ0]
            rw [Measure.map_apply hF_meas hmeas0]
            congr 1
            ext ω
            simp [F]
          rw [hmap]
          have hε := (ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp
            hε_indep) S hsets
          rw [hε]
          apply Finset.prod_congr rfl
          intro p hp
          dsimp [μ0]
          rw [Measure.map_apply hF_meas ((measurable_pi_apply p) (hsets p hp))]
          rfl
        let ind : {p : Fin (Nseq n) × Fin (Nseq n) // (p.1 : ℕ) ≤ (p.2 : ℕ)} →
            UpperTriIndex := fun p =>
          if hp : (p.1.1 : ℕ) < (p.1.2 : ℕ) then
            ⟨((p.1.1 : ℕ), (p.1.2 : ℕ)), hp⟩
          else
            ⟨((p.1.1 : ℕ), Nseq n + (p.1.1 : ℕ) + 1), by omega⟩
        have hind_inj : Function.Injective ind := by
          intro p q hpq
          have hp1 : (p.1.1 : ℕ) < Nseq n := p.1.1.isLt
          have hp2 : (p.1.2 : ℕ) < Nseq n := p.1.2.isLt
          have hq1 : (q.1.1 : ℕ) < Nseq n := q.1.1.isLt
          have hq2 : (q.1.2 : ℕ) < Nseq n := q.1.2.isLt
          have hp_le : (p.1.1 : ℕ) ≤ (p.1.2 : ℕ) := p.2
          have hq_le : (q.1.1 : ℕ) ≤ (q.1.2 : ℕ) := q.2
          dsimp [ind] at hpq
          split_ifs at hpq with hp hq
          all_goals
            have h1 := congrArg (fun r : UpperTriIndex => (r.1.1 : ℕ)) hpq
            have h2 := congrArg (fun r : UpperTriIndex => (r.1.2 : ℕ)) hpq
            dsimp only at h1 h2
            apply Subtype.ext
            apply Prod.ext
            · exact Fin.ext (by omega)
            · exact Fin.ext (by omega)
        have hindep_ind : ProbabilityTheory.iIndepFun
            (fun p : {p : Fin (Nseq n) × Fin (Nseq n) // (p.1 : ℕ) ≤ (p.2 : ℕ)} =>
              fun x : Ω0 => x (ind p)) μ0 := by
          rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
          intro S sets hsets
          haveI : Nonempty {p : Fin (Nseq n) × Fin (Nseq n) // (p.1 : ℕ) ≤ (p.2 : ℕ)} :=
            ⟨⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_rfl⟩⟩
          let inv := Function.invFun ind
          have hinv : ∀ p, inv (ind p) = p := fun p =>
            Function.leftInverse_invFun hind_inj p
          let sets' : UpperTriIndex → Set ℝ := fun q => sets (inv q)
          have hsets' : ∀ q ∈ S.image ind, MeasurableSet (sets' q) := by
            intro q hq
            rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
            simpa [sets', hinv p] using hsets p hp
          have hT := (ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp
            hcoord_indep) (S.image ind) hsets'
          have hI : (⋂ q ∈ S.image ind,
                (fun x : Ω0 => x q) ⁻¹' sets (inv q)) =
              ⋂ p ∈ S, (fun x : Ω0 => x (ind p)) ⁻¹' sets p := by
            ext x
            simp only [Set.mem_iInter, Set.mem_preimage, Finset.mem_image]
            constructor
            · intro h p hp
              have := h (ind p) ⟨p, hp, rfl⟩
              simpa [hinv p] using this
            · intro h q hq
              rcases hq with ⟨p, hp, rfl⟩
              simpa [hinv p] using h p hp
          have hP : (∏ q ∈ S.image ind,
                μ0 ((fun x : Ω0 => x q) ⁻¹' sets (inv q))) =
              ∏ p ∈ S, μ0 ((fun x : Ω0 => x (ind p)) ⁻¹' sets p) := by
            rw [Finset.prod_image]
            · apply Finset.prod_congr rfl
              intro p hp
              rw [hinv p]
            · intro a ha b hb hab
              exact hind_inj hab
          rw [hI, hP] at hT
          exact hT
        let g : {p : Fin (Nseq n) × Fin (Nseq n) // (p.1 : ℕ) ≤ (p.2 : ℕ)} →
            ℝ → ℂ := fun p r =>
          if (p.1.1 : ℕ) < (p.1.2 : ℕ) then
            (((Real.sqrt ((Nseq n : ℝ) - 1))⁻¹ : ℝ) : ℂ) *
              (Complex.I * (r : ℂ))
          else 0
        have hg : ∀ p, Measurable (g p) := by
          intro p
          dsimp [g]
          split_ifs <;> measurability
        have hcomp := hindep_ind.comp g hg
        have hfun : (fun (ij : {p : Fin (Nseq n) × Fin (Nseq n) // (p.1 : ℕ) ≤ (p.2 : ℕ)}) =>
              h n ij.1.1 ij.1.2) =
            (fun (ij : {p : Fin (Nseq n) × Fin (Nseq n) // (p.1 : ℕ) ≤ (p.2 : ℕ)}) =>
              g ij ∘ fun x : Ω0 => x (ind ij)) := by
          funext ij x
          have hle : (ij.1.1 : ℕ) ≤ (ij.1.2 : ℕ) := ij.2
          rcases lt_or_eq_of_le hle with hlt | heq
          · have hnot : ¬ (ij.1.2 : ℕ) < (ij.1.1 : ℕ) := by omega
            dsimp only [h, ind, g, Function.comp_apply]
            simp only [dif_pos hlt, dif_neg hnot, if_pos hlt]
          · have hn1 : ¬ (ij.1.1 : ℕ) < (ij.1.2 : ℕ) := by omega
            have hn2 : ¬ (ij.1.2 : ℕ) < (ij.1.1 : ℕ) := by omega
            dsimp only [h, ind, g, Function.comp_apply]
            simp only [dif_neg hn1, dif_neg hn2, if_neg hn1]
        rw [hfun]
        exact hcomp)
      (h_herm := by
        intro n i j ω
        dsimp [h]
        by_cases hij : (i : ℕ) < (j : ℕ)
        · have hji : ¬ (j : ℕ) < (i : ℕ) := by omega
          simp [hij, hji, Complex.conj_ofReal, Complex.conj_I]
        · by_cases hji : (j : ℕ) < (i : ℕ)
          · simp [hij, hji, Complex.conj_ofReal, Complex.conj_I]
          · have heq : i = j := Fin.ext (by omega)
            subst j
            simp [h])
      (h_diag_real := by intro n i ω; simp [h])
      (h_mean := by
        intro n hn i j
        dsimp [h]
        split_ifs with hij hji
        · rw [integral_const_mul, integral_const_mul]
          simp [hcoord_mean ⟨((i : ℕ), (j : ℕ)), hij⟩]
        · simp [hcoord_mean ⟨((j : ℕ), (i : ℕ)), hji⟩,
            MeasureTheory.integral_neg, MeasureTheory.integral_const_mul]
        · simp) (S := S) (hS_real := by
        intro n hn i j
        dsimp [S]
        by_cases hijeq : i = j
        · subst j
          simp [h]
        · have hif : (if i = j then (0 : ℝ) else ((Nseq n : ℝ) - 1)⁻¹) =
              ((Nseq n : ℝ) - 1)⁻¹ := if_neg hijeq
          rw [hif]
          have hy : (0 : ℝ) < (Nseq n : ℝ) - 1 := by
            have : (3 : ℝ) ≤ (Nseq n : ℝ) := by exact_mod_cast hn
            linarith
          by_cases hij : (i : ℕ) < (j : ℕ)
          · let p : UpperTriIndex := ⟨((i : ℕ), (j : ℕ)), hij⟩
            let c : ℝ := (Real.sqrt ((Nseq n : ℝ) - 1))⁻¹
            have hcongr : (∫ x : Ω0, h n i j x * star (h n i j x) ∂μ0) =
                ((∫ x : Ω0, c ^ 2 * (x p : ℝ) ^ 2 ∂μ0 : ℝ) : ℂ) := by
              rw [show ((∫ x : Ω0, c ^ 2 * (x p : ℝ) ^ 2 ∂μ0 : ℝ) : ℂ) =
                ∫ x : Ω0, ((c ^ 2 * (x p : ℝ) ^ 2 : ℝ) : ℂ) ∂μ0 from
                (integral_ofReal (μ := μ0)
                  (f := fun x : Ω0 => c ^ 2 * (x p : ℝ) ^ 2)).symm]
              apply integral_congr_ae
              filter_upwards with x
              have hh : h n i j x =
                  (c : ℂ) * (Complex.I * (x p : ℂ)) := by
                dsimp [h, c, p]
                rw [dif_pos hij]
              rw [hh]
              simp [Complex.conj_ofReal, Complex.conj_I]
              ring_nf
              rw [Complex.I_sq]
              ring
            change _ = (∫ x : Ω0, h n i j x * star (h n i j x) ∂μ0).re
            rw [hcongr]
            simp only [Complex.ofReal_re]
            rw [MeasureTheory.integral_const_mul, hcoord_sq p, mul_one]
            rw [inv_pow, Real.sq_sqrt (le_of_lt hy)]
          · have hji : (j : ℕ) < (i : ℕ) :=
              lt_of_le_of_ne (le_of_not_gt hij) (by intro h; apply hijeq; ext; omega)
            let p : UpperTriIndex := ⟨((j : ℕ), (i : ℕ)), hji⟩
            let c : ℝ := (Real.sqrt ((Nseq n : ℝ) - 1))⁻¹
            have hcongr : (∫ x : Ω0, h n i j x * star (h n i j x) ∂μ0) =
                ((∫ x : Ω0, c ^ 2 * (x p : ℝ) ^ 2 ∂μ0 : ℝ) : ℂ) := by
              rw [show ((∫ x : Ω0, c ^ 2 * (x p : ℝ) ^ 2 ∂μ0 : ℝ) : ℂ) =
                ∫ x : Ω0, ((c ^ 2 * (x p : ℝ) ^ 2 : ℝ) : ℂ) ∂μ0 from
                (integral_ofReal (μ := μ0)
                  (f := fun x : Ω0 => c ^ 2 * (x p : ℝ) ^ 2)).symm]
              apply integral_congr_ae
              filter_upwards with x
              have hh : h n i j x =
                  -((c : ℂ) * (Complex.I * (x p : ℂ))) := by
                dsimp [h, c, p]
                rw [dif_neg (by omega : ¬ (i : ℕ) < (j : ℕ)), dif_pos hji]
              rw [hh]
              simp [Complex.conj_ofReal, Complex.conj_I]
              ring_nf
              rw [Complex.I_sq]
              ring
            change _ = (∫ x : Ω0, h n i j x * star (h n i j x) ∂μ0).re
            rw [hcongr]
            simp only [Complex.ofReal_re]
            rw [MeasureTheory.integral_const_mul, hcoord_sq p, mul_one]
            rw [inv_pow, Real.sq_sqrt (le_of_lt hy)])
      (hS_symm := by
        intro n hn i j
        dsimp [S]
        by_cases hij : i = j
        · subst j; rfl
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji])
      (hS_stoch := by
        intro n hn i
        have hy : (0 : ℝ) < (Nseq n : ℝ) - 1 := by
          have : (3 : ℝ) ≤ (Nseq n : ℝ) := by exact_mod_cast hn
          linarith
        dsimp [S]
        have hrew : ∀ j : Fin (Nseq n),
            (if i = j then (0 : ℝ) else ((Nseq n : ℝ) - 1)⁻¹) =
              ((Nseq n : ℝ) - 1)⁻¹ -
                (if i = j then ((Nseq n : ℝ) - 1)⁻¹ else 0) := by
          intro j
          split_ifs <;> ring
        rw [Finset.sum_congr rfl (fun j _ => hrew j)]
        rw [Finset.sum_sub_distrib]
        simp [Fintype.card_fin]
        field_simp [ne_of_gt hy])
      (hS_nonneg := by
        intro n hn i j
        have hy : (0 : ℝ) < (Nseq n : ℝ) - 1 := by
          have : (3 : ℝ) ≤ (Nseq n : ℝ) := by exact_mod_cast hn
          linarith
        dsimp [S]
        split_ifs
        · norm_num
        · exact le_of_lt (inv_pos.mpr hy))
      (hS_irred := by
        intro n hn v hv hdiff
        rcases hdiff with ⟨i, j, hij⟩
        have hy : (0 : ℝ) < (Nseq n : ℝ) - 1 := by
          have : (3 : ℝ) ≤ (Nseq n : ℝ) := by exact_mod_cast hn
          linarith
        have hne : i ≠ j := by
          intro heq
          subst j
          exact hij rfl
        refine ⟨i, j, hij, ?_⟩
        dsimp [S]
        simp [hne, inv_pos.mpr hy])
      (M := M) (hM_pow := by
        intro n hn
        dsimp [M]
        have hy3 : (3 : ℝ) ≤ (Nseq n : ℝ) := by exact_mod_cast hn
        have hy0 : 0 ≤ (Nseq n : ℝ) := by linarith
        rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
        constructor
        · linarith
        · nlinarith)
      (hM_le := by intro n hn; dsimp [M]; linarith)
      (hM_def := by
        intro n hn
        have hy3 : 3 ≤ Nseq n := hn
        let i0 : Fin (Nseq n) := ⟨0, by omega⟩
        let j1 : Fin (Nseq n) := ⟨1, by omega⟩
        have hy : (0 : ℝ) < (Nseq n : ℝ) - 1 := by
          have : (3 : ℝ) ≤ (Nseq n : ℝ) := by exact_mod_cast hn
          linarith
        have hij : i0 ≠ j1 := by
          intro h
          have := congrArg (fun x : Fin (Nseq n) => (x : ℕ)) h
          simp [i0, j1] at this
        refine ⟨i0, j1, ?_, ?_⟩
        · dsimp [M, S, i0, j1]
          simp [hij]
        · intro k l
          dsimp [S, i0, j1]
          by_cases hkl : k = l
          · simp [hkl, hij, le_of_lt (inv_pos.mpr hy)]
          · simp [hkl, hij, le_rfl])
      (h_mom := by
        intro p
        refine ⟨0, ?_⟩
        intro n hn hN i j
        constructor
        · intro hSij
          have hne : i ≠ j := by
            intro heq
            subst j
            dsimp [S] at hSij
            simp at hSij
          have hI : (0 : ℝ) < (Nseq n : ℝ) - 1 := by
            have : (3 : ℝ) ≤ Nseq n := by exact_mod_cast hN
            linarith
          have hS : S n i j = ((Nseq n : ℝ) - 1)⁻¹ := by
            dsimp [S]
            simp [hne]
          have hc : Real.sqrt (S n i j) = (Real.sqrt ((Nseq n : ℝ) - 1))⁻¹ := by
            rw [hS, Real.sqrt_inv]
          have hnorm : ∀ x : Ω0,
              ‖h n i j x / ((Real.sqrt (S n i j) : ℂ))‖ ^ p =
              ‖(x (if h : (i : ℕ) < (j : ℕ) then
                    ⟨((i : ℕ), (j : ℕ)), h⟩
                  else ⟨((j : ℕ), (i : ℕ)), by have := hne; omega⟩) : ℂ)‖ ^ p := by
            intro x
            have hij : (i : ℕ) < (j : ℕ) ∨ (j : ℕ) < (i : ℕ) := by
              have hlt : (i : ℕ) ≠ (j : ℕ) := by intro h; exact hne (Fin.ext h)
              omega
            rcases hij with hij | hij
            · have hji : ¬ (j : ℕ) < (i : ℕ) := by omega
              have hq : h n i j x / ((Real.sqrt (S n i j) : ℂ)) =
                  Complex.I * (x ⟨((i : ℕ), (j : ℕ)), hij⟩ : ℂ) := by
                simp only [h, hij, hji, dif_pos, hc, if_pos hij]
                have hsq : ((Real.sqrt ((Nseq n : ℝ) - 1) : ℂ)) ≠ 0 := by
                  exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr hI))
                field_simp [hsq]
              rw [hq]
              simp [hij]
            · have hji : ¬ (i : ℕ) < (j : ℕ) := by omega
              have hq : h n i j x / ((Real.sqrt (S n i j) : ℂ)) =
                  -(Complex.I * (x ⟨((j : ℕ), (i : ℕ)), hij⟩ : ℂ)) := by
                simp only [h, hij, hji, dif_neg, dif_pos, hc, if_neg hji]
                have hsq : ((Real.sqrt ((Nseq n : ℝ) - 1) : ℂ)) ≠ 0 := by
                  exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr hI))
                field_simp [hsq]
                simp
              rw [hq]
              simp [hij, hji]
          have hint : ∀ idx : UpperTriIndex,
              ∫ x : Ω0, ‖(x idx : ℂ)‖ ^ p ∂μ0 =
                ∫ ω, ‖(upperTriX ε idx ω : ℂ)‖ ^ p ∂μ := by
            intro idx
            have hg : Measurable (fun y : Ω0 => ‖(y idx : ℂ)‖ ^ p) :=
              (Complex.continuous_ofReal.norm.pow p).measurable.comp
                (measurable_pi_apply idx)
            dsimp [μ0]
            exact MeasureTheory.integral_map (μ := μ) hF_meas.aemeasurable
              hg.aestronglyMeasurable
          have hident : ∀ idx : UpperTriIndex,
              ∫ ω, ‖(upperTriX ε idx ω : ℂ)‖ ^ p ∂μ =
                ∫ ω, ‖(upperTriX ε upperTriIndex01 ω : ℂ)‖ ^ p ∂μ := by
            intro idx
            have hlaw := (hε_ident idx).map_eq
            have hm : Measurable (fun r : ℝ => ‖(r : ℂ)‖ ^ p) :=
              (Complex.continuous_ofReal.norm.pow p).measurable
            calc
              ∫ ω, ‖(upperTriX ε idx ω : ℂ)‖ ^ p ∂μ
                  = ∫ r : ℝ, ‖(r : ℂ)‖ ^ p ∂
                      Measure.map (fun ω : Ω => upperTriX ε idx ω) μ := by
                    exact (MeasureTheory.integral_map (μ := μ)
                      (hε_meas idx).aemeasurable hm.aestronglyMeasurable).symm
              _ = ∫ r : ℝ, ‖(r : ℂ)‖ ^ p ∂
                      Measure.map (fun ω : Ω => upperTriX ε upperTriIndex01 ω) μ := by
                    rw [hlaw]
              _ = ∫ ω, ‖(upperTriX ε upperTriIndex01 ω : ℂ)‖ ^ p ∂μ := by
                    exact MeasureTheory.integral_map (μ := μ)
                      (hε_meas upperTriIndex01).aemeasurable hm.aestronglyMeasurable
          calc
            ∫ x : Ω0, ‖h n i j x / ((Real.sqrt (S n i j) : ℂ))‖ ^ p ∂μ0
                = ∫ x : Ω0, ‖(x (if h : (i : ℕ) < (j : ℕ) then
                    ⟨((i : ℕ), (j : ℕ)), h⟩
                  else ⟨((j : ℕ), (i : ℕ)), by have := hne; omega⟩) : ℂ)‖ ^ p ∂μ0 := by
                    apply integral_congr_ae
                    exact Filter.Eventually.of_forall hnorm
            _ = ∫ ω, ‖(upperTriX ε (if h : (i : ℕ) < (j : ℕ) then
                    ⟨((i : ℕ), (j : ℕ)), h⟩
                  else ⟨((j : ℕ), (i : ℕ)), by have := hne; omega⟩) ω : ℂ)‖ ^ p ∂μ :=
                    hint _
            _ = ∫ ω, ‖(upperTriX ε upperTriIndex01 ω : ℂ)‖ ^ p ∂μ := hident _
            _ ≤ μp p := by
                dsimp [μp]
                exact le_trans (le_add_of_nonneg_right zero_le_one)
                  (le_trans (le_max_right _ _) (le_max_right _ _))
        · intro hS0
          dsimp [μp]
          exact le_trans (le_max_left _ _) (le_max_right _ _))
      (m_sc := m_sc) (h_sc_def := by
        intro z hz
        dsimp [m_sc, Statlib.RandomMatrix.Vocabulary.semicircleMeasure,
          Statlib.RandomMatrix.Vocabulary.semicircleDensity]
        rw [integral_withDensity_eq_integral_toReal_smul₀]
        · have hsupp : ∀ x : ℝ,
              (fun x : ℝ => (ENNReal.ofReal
                (if -2 ≤ x ∧ x ≤ 2 then Real.sqrt (4 - x ^ 2) / (2 * Real.pi) else 0)).toReal •
                  (((x : ℂ) - z)⁻¹)) x =
              (Set.Icc (-2 : ℝ) 2).indicator
                (fun x : ℝ => (Real.sqrt (4 - x ^ 2) / (2 * Real.pi) : ℝ) •
                  (((x : ℂ) - z)⁻¹)) x := by
            intro x
            by_cases hx : x ∈ Set.Icc (-2 : ℝ) 2
            · have hd : 0 ≤ Real.sqrt (4 - x ^ 2) / (2 * Real.pi) := by
                positivity
              simp [Set.indicator_of_mem hx, hx.1, hx.2, hd]
            · have hcond : ¬ (-2 ≤ x ∧ x ≤ 2) := hx
              simp [Set.indicator_of_notMem hx, hcond]
          rw [show ∫ x : ℝ, (fun x : ℝ => (ENNReal.ofReal
                (if -2 ≤ x ∧ x ≤ 2 then Real.sqrt (4 - x ^ 2) / (2 * Real.pi) else 0)).toReal •
                  (((x : ℂ) - z)⁻¹)) x =
              ∫ x : ℝ, (Set.Icc (-2 : ℝ) 2).indicator
                (fun x : ℝ => (Real.sqrt (4 - x ^ 2) / (2 * Real.pi) : ℝ) •
                  (((x : ℂ) - z)⁻¹)) x by
                apply integral_congr_ae
                exact Filter.Eventually.of_forall hsupp]
          rw [integral_indicator measurableSet_Icc]
          rw [← integral_const_mul]
          apply integral_congr_ae
          refine Filter.Eventually.of_forall ?_
          intro x
          dsimp only
          rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul,
            Complex.ofReal_ofNat]
          ring_nf
        · apply Measurable.aemeasurable
          apply Measurable.ennreal_ofReal
          apply Measurable.ite measurableSet_Icc
          · exact ((Real.continuous_sqrt.comp
              (continuous_const.sub (continuous_id.pow 2))).div_const
                (2 * Real.pi)).measurable
          · exact measurable_const
        · filter_upwards with x
          simp)
      (h_sc_root := by
        intro z hz
        exact (semicircle_stieltjes_properties_bacc96e2.1 z hz).1)
      (h_sc_im := by
        intro z hz
        exact (semicircle_stieltjes_properties_bacc96e2.1 z hz).2)
      (h_sc_principal := hscp_all) (G := G) (hG := by intro n hn ω z; rfl)
      (GammaT := GammaT) (hGammaT := by intro n hn z; rfl)
      (Adm := Adm) (hAdm := by
        intro n hn E hE t ht
        dsimp [Adm]
        constructor
        · intro h
          rcases h with h0 | ⟨_, hC⟩
          · linarith
          · exact hC
        · intro hC
          exact Or.inr ⟨ht, hC⟩)
      (eta_tilde := eta_tilde) (heta_ne := by
        intro n hn E hE
        exact ⟨0, Or.inl rfl⟩)
      (heta_min := by
        intro n hn E hE
        refine ⟨Or.inl rfl, ?_⟩
        intro t ht
        rcases ht with ht0 | ⟨htpos, _⟩
        · dsimp [eta_tilde]
          rw [ht0]
        · dsimp [eta_tilde]
          exact le_of_lt htpos)
      (eps / 2) (by positivity) D h_D
  rcases hExt with ⟨n0, hn0⟩
  refine ⟨max n0 3, ?_⟩
  intro N hN z hz_re hz_low hz_up
  have hNge3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hNgen0 : n0 ≤ N := le_trans (le_max_left _ _) hN
  have hNseqN : Nseq N = N := hNseq_self N (by omega)
  have hz_im_pos : 0 < z.im := by
    have hNpos_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hpow : (0 : ℝ) < (N : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hNpos_real _
    linarith
  have hz_re10 : |z.re| ≤ 10 := le_trans hz_re (by norm_num)
  have hz_up10 : z.im ≤ 10 := le_trans hz_up (by norm_num)
  let w : ℂ := if 0 ≤ z.re then z else -star z
  have hw_re_nonneg : 0 ≤ w.re := by
    dsimp [w]
    split_ifs with hre
    · exact hre
    · simp [Complex.star_def]
      linarith [le_of_not_ge hre]
  have hw_re_le : w.re ≤ (19 : ℝ) / 2 := by
    dsimp [w]
    split_ifs with hre
    · exact (abs_le.mp hz_re).2
    · simp [Complex.star_def]
      linarith [abs_le.mp hz_re]
  have hw_im_eq : w.im = z.im := by
    dsimp [w]
    split_ifs <;> simp [Complex.star_def]
  have hw_pos : 0 < w.im := by rw [hw_im_eq]; exact hz_im_pos
  have hw_up : w.im ≤ 10 := by rw [hw_im_eq]; exact hz_up10
  have hw_re10 : |w.re| ≤ 10 := by
    rw [abs_of_nonneg hw_re_nonneg]
    exact le_trans hw_re_le (by norm_num)
  obtain ⟨N', rfl⟩ : ∃ N' : ℕ, N = N' + 1 := ⟨N - 1, by omega⟩
  have hExtW := hn0 (N' + 1) hNgen0 (by rw [hNseqN]; exact hNge3)
    w.re hw_re10 w.im hw_pos hw_up (by dsimp [eta_tilde]; exact le_of_lt hw_pos)
  have htransfer := resolvent_event_pushforward_transfer_corrected_81e46246
    (Ω := Ω) (μ := μ) ε hε_meas eps h_eps (N' + 1) hNge3 D h_D z hz_re hz_low hz_up
    (by
      refine Statlib.StatFoundation.BasicAnalysis.measure_le_ofReal_of_measureReal_le
        μ0 _ ?_
      have hscp_w := hscp_all w hw_pos hw_re_nonneg
      have hw_eq : ((w.re : ℂ) + (w.im : ℂ) * Complex.I) = w := by
        apply Complex.ext <;> simp
      have hbase : ∀ x : Ω0,
          Matrix.of (fun i j : Fin (N' + 1) => h (N' + 1) i j x) =
            (((Real.sqrt ((N' + 1 : ℕ) - 1 : ℝ))⁻¹ : ℝ) : ℂ) •
              ((skewNoiseMatrix (fun a b (x : Ω0) =>
                if hh : a < b then x ⟨(a, b), hh⟩ else 0) (N' + 1) x).map
                  (fun t : ℝ => Complex.I * (t : ℂ))) := by
        intro x
        ext i j
        simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply,
          skewNoiseMatrix, h, Nseq, smul_eq_mul, Complex.ofReal_inv]
        by_cases hij : (i : ℕ) < (j : ℕ)
        · have hji : ¬ (j : ℕ) < (i : ℕ) := Nat.not_lt.mpr (le_of_lt hij)
          simp [hij, hji]
        · by_cases hji : (j : ℕ) < (i : ℕ)
          · simp [hij, hji]
          · simp [hij, hji]
      have hGmat : ∀ x : Ω0, G (N' + 1) x w =
          (((((Real.sqrt ((N' + 1 : ℕ) - 1 : ℝ))⁻¹ : ℝ) : ℂ) •
              ((skewNoiseMatrix (fun a b (x : Ω0) =>
                if hh : a < b then x ⟨(a, b), hh⟩ else 0) (N' + 1) x).map
                  (fun t : ℝ => Complex.I * (t : ℂ)))) -
            w • (1 : Matrix (Fin (N' + 1)) (Fin (N' + 1)) ℂ))⁻¹ := by
        intro x
        have hh := congrArg
          (fun A : Matrix (Fin (N' + 1)) (Fin (N' + 1)) ℂ => (A - w • 1)⁻¹)
          (hbase x)
        simpa [G, Nseq] using hh
      have hExtW' := hExtW
      rw [hw_eq, hscp_w] at hExtW'
      dsimp [Nseq] at hExtW'
      simp only [M, hNseqN, hGmat, w, one_div] at hExtW' ⊢
      exact hExtW')
  exact htransfer
  /- @proof-region region.target-node.session.ab2ca95dd9f28d10 end -/

end Statlib.Imported

