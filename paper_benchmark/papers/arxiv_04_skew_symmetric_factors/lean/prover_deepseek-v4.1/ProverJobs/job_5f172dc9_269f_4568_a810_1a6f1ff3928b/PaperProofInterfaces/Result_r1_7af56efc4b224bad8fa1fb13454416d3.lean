import Lean
import ProverJobs.job_paper_8aa42d8541a7477b89232792edfb13c6.ExternalNodes.Node_31d6b2094abe4d64a317
import ProverJobs.job_paper_8aa42d8541a7477b89232792edfb13c6.ExternalNodes.Node_ae913c71495e45efaf1b
import ProverJobs.job_paper_8aa42d8541a7477b89232792edfb13c6.Vocabulary
import ProverJobs.job_paper_8aa42d8541a7477b89232792edfb13c6.ProvedNodes
import ProverJobs.job_paper_8aa42d8541a7477b89232792edfb13c6.Base

namespace PaperProofTasks.job_paper_8aa42d8541a7477b89232792edfb13c6

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

theorem paper_8aa42d8541a7477b89232792edfb13c6
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ε : ℕ → ℕ → Ω → ℝ)
    (hε_meas : ∀ p : UpperTriIndex, Measurable (upperTriX ε p))
    (hε_indep : ProbabilityTheory.iIndepFun
      (fun p : UpperTriIndex => upperTriX ε p) μ)
    (hε_ident : ∀ p : UpperTriIndex,
      ProbabilityTheory.IdentDistrib (upperTriX ε p)
        (upperTriX ε ⟨(0, 1), by norm_num⟩) μ μ)
    (hε_memLp : ∀ (p : UpperTriIndex) (k : ℕ), 1 ≤ k →
      MeasureTheory.MemLp (upperTriX ε p) (k : ENNReal) μ)
    (hε_mean : ∀ p : UpperTriIndex, ∫ ω, upperTriX ε p ω ∂μ = 0)
    (hε_second : ∀ p : UpperTriIndex, ∫ ω, (upperTriX ε p ω) ^ 2 ∂μ = 1)
    (r : ℕ) (θ : Fin r → ℝ)
    (hθ_pos : ∀ j : Fin r, 0 < θ j)
    (hθ_anti : Antitone θ)
    (u v : (n : ℕ) → Fin r → Fin n → ℝ)
    (h_ortho : ∀ n : ℕ, 2 * r ≤ n → IsOrthonormalPair (u n) (v n))
    (K : Set ℂ)
    (hK_compact : IsCompact K)
    (hK_subset : K ⊆ ((fun x : ℝ => ((x : ℝ) : ℂ)) '' Set.Icc (-2 : ℝ) 2)ᶜ) :
    ∀ᵐ ω ∂μ,
      (Tendsto (fun n : ℕ => ⨆ a : K,
          ‖compressedResolvent u v ε n ω (a : ℂ) -
            semicircleStieltjes (a : ℂ) •
              (1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ)‖)
        atTop (𝓝 (0 : ℝ))) ∧
      (Tendsto (fun n : ℕ => ⨆ a : K,
          ‖Matrix.det ((1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) +
              thetaDiagonal θ * compressedResolvent u v ε n ω (a : ℂ)) -
            Matrix.det ((1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) +
              semicircleStieltjes (a : ℂ) • thetaDiagonal θ)‖)
        atTop (𝓝 (0 : ℝ)))
:= by
  /- @proof-region region.root.b719fd17042d begin -/
  by_cases hK_empty : K = ∅
  · filter_upwards with ω
    constructor
    · simpa [hK_empty] using
        (tendsto_const_nhds (x := (0 : ℝ)) (l := atTop) (f := (fun _ : ℕ => (0 : ℝ))))
    · simpa [hK_empty] using
        (tendsto_const_nhds (x := (0 : ℝ)) (l := atTop) (f := (fun _ : ℕ => (0 : ℝ))))
  · have hK_nonempty : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
    have hW_herm : ∀ (n : ℕ) (ω : Ω),
        (hermitianNoiseMatrix ε n ω).IsHermitian := by
      intro n ω
      unfold Matrix.IsHermitian
      ext i j
      have hskew :
          skewNoiseMatrix ε n ω j i = -skewNoiseMatrix ε n ω i j := by
        dsimp [skewNoiseMatrix]
        by_cases hij : (i : ℕ) < (j : ℕ)
        · have hji : ¬ (j : ℕ) < (i : ℕ) := by omega
          simp [hij, hji]
        · by_cases hji : (j : ℕ) < (i : ℕ)
          · simp [hij, hji]
          · simp [hij, hji]
      simp only [Matrix.conjTranspose_apply, hermitianNoiseMatrix, Matrix.of_apply]
      rw [star_div₀, star_mul]
      simp [Complex.star_def]
      rw [show (skewNoiseMatrix ε n ω j i : ℂ) =
          -(skewNoiseMatrix ε n ω i j : ℂ) by exact_mod_cast hskew]
      ring
    have hprobeTrace (x : ℂ) (n : ℕ) (ω : Ω) (hn : 1 ≤ n) :
        PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.normalizedResolventTrace
            ε x n ω =
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerStieltjesTransform
            ε n ω x := by
      have hn0 : n ≠ 0 := by omega
      have hW_eq :
          PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.WComplex
              ε n ω =
            PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix
              ε n ω := by
        ext i j
        simp [PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.WComplex,
          PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.skewNoiseMatrix,
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix,
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.skewNoiseMatrix,
          Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply]
        ring
      simp [PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.normalizedResolventTrace,
        PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.resolventMatrix,
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerStieltjesTransform,
        hW_eq, div_eq_mul_inv, mul_comm, mul_left_comm, hn0]
    have hprobeSemi (x : ℂ) :
        PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.semicircleStieltjesTransform
            x = semicircleStieltjes x := by
      simp [PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.semicircleStieltjesTransform,
        semicircleStieltjes]
    let p0 : UpperTriIndex := ⟨(0, 1), by norm_num⟩
    let ν : Measure ℝ := Measure.map (upperTriX ε p0) μ
    have hν_prob : IsProbabilityMeasure ν := by
      constructor
      change (Measure.map (upperTriX ε p0) μ) Set.univ = 1
      rw [Measure.map_apply (hε_meas p0) MeasurableSet.univ]
      simp
    have hν_mean : ∫ x : ℝ, x ∂ν = 0 := by
      change ∫ x : ℝ, x ∂Measure.map (upperTriX ε p0) μ = 0
      have h_int : ∫ x : ℝ, x ∂Measure.map (upperTriX ε p0) μ =
          ∫ ω : Ω, upperTriX ε p0 ω ∂μ :=
        MeasureTheory.integral_map (μ := μ) (φ := upperTriX ε p0)
          (f := fun x : ℝ => x) (hε_meas p0).aemeasurable
          continuous_id.aestronglyMeasurable
      rw [h_int]
      simpa using hε_mean p0
    have hν_second : ∫ x : ℝ, x ^ 2 ∂ν = 1 := by
      change ∫ x : ℝ, x ^ 2 ∂Measure.map (upperTriX ε p0) μ = 1
      have h_int : ∫ x : ℝ, x ^ 2 ∂Measure.map (upperTriX ε p0) μ =
          ∫ ω : Ω, (upperTriX ε p0 ω) ^ 2 ∂μ :=
        MeasureTheory.integral_map (μ := μ) (φ := upperTriX ε p0)
          (f := fun x : ℝ => x ^ 2) (hε_meas p0).aemeasurable
          ((continuous_id.pow 2).aestronglyMeasurable)
      rw [h_int]
      simpa using hε_second p0
    have hν_integrable : ∀ k : ℕ,
        Integrable (fun x : ℝ => |x| ^ k) ν := by
      intro k
      by_cases hk : k = 0
      · subst k
        simpa using (integrable_const (1 : ℝ) :
          Integrable (fun _ : ℝ => (1 : ℝ)) ν)
      · have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk)
        have hg_cont : Continuous (fun x : ℝ => |x| ^ k) :=
          continuous_abs.pow k
        have hg_meas : AEStronglyMeasurable (fun x : ℝ => |x| ^ k)
            (Measure.map (upperTriX ε p0) μ) :=
          hg_cont.aestronglyMeasurable
        have hcomp : Integrable
            ((fun x : ℝ => |x| ^ k) ∘ (upperTriX ε p0)) μ := by
          have hp := (hε_memLp p0 k hk1).integrable_norm_pow hk
          simpa [Function.comp, Real.norm_eq_abs] using hp
        change Integrable (fun x : ℝ => |x| ^ k)
          (Measure.map (upperTriX ε p0) μ)
        exact (MeasureTheory.integrable_map_measure hg_meas
          (hε_meas p0).aemeasurable).mpr hcomp
    have hν_map : ∀ p : UpperTriIndex,
        Measure.map (upperTriX ε p) μ = ν := by
      intro p
      simpa [ν, p0] using (hε_ident p).map_eq
    have hExt2 :=
      PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.paper_50cb5d4118fe442f8b084f6b51bd5c0b
        ν hν_mean hν_second hν_integrable ε hε_meas hε_indep hν_map
    obtain ⟨_, hEig1_ae, hEig2_ae, hStieltjes_ae, _⟩ := hExt2
    let S : Set ℝ :=
      {t : ℝ | ∃ z ∈ K, ∃ x ∈ Set.Icc (-2 : ℝ) 2,
        t = dist z ((x : ℝ) : ℂ)}
    let dK : ℝ := sInf S
    have hsemi :=
      semicircle_stieltjes_bound_lip_59726aa5 K hK_nonempty hK_compact hK_subset
    change 0 < dK ∧
      (∀ z ∈ K, ‖semicircleStieltjes z‖ ≤ (1 : ℝ) / dK) ∧
      (∀ z ∈ K, ∀ w ∈ K,
        ‖semicircleStieltjes z - semicircleStieltjes w‖ ≤ ‖z - w‖ / dK ^ 2)
      at hsemi
    rcases hsemi with ⟨hdK_pos, hsc_bound, hsc_lip⟩
    obtain ⟨DK, hDK_count, hDK_dense⟩ :=
      TopologicalSpace.SeparableSpace.exists_countable_dense (α := K)
    let D : Set ℂ := Subtype.val '' DK
    have hD_sub : D ⊆ K := by
      rintro z ⟨w, _hw, rfl⟩
      exact w.2
    have hD_count : D.Countable := hDK_count.image Subtype.val
    have hD_dense : K ⊆ closure D := by
      intro z hz
      have hzmem : (⟨z, hz⟩ : K) ∈ closure DK := by
        rw [hDK_dense.closure_eq]
        trivial
      rw [Metric.mem_closure_iff] at hzmem
      rw [Metric.mem_closure_iff]
      intro η hη
      obtain ⟨w, hwDK, hdist⟩ := hzmem η hη
      exact ⟨w.1, ⟨w, hwDK, rfl⟩, by simpa using hdist⟩
    have hU_ortho : ∀ n : ℕ, 2 * r ≤ n →
        Matrix.conjTranspose (complexSignalBasis (u n) (v n)) *
          complexSignalBasis (u n) (v n) = 1 := by
      intro n hn
      have hor := h_ortho n hn
      dsimp only [IsOrthonormalPair] at hor
      have h_uu (p q : Fin r) :
          (∑ i : Fin n, u n p i * u n q i) =
            if p = q then (1 : ℝ) else 0 := by
        simpa using hor (Sum.inl p) (Sum.inl q)
      have h_vv (p q : Fin r) :
          (∑ i : Fin n, v n p i * v n q i) =
            if p = q then (1 : ℝ) else 0 := by
        simpa using hor (Sum.inr p) (Sum.inr q)
      have h_uv (p q : Fin r) :
          (∑ i : Fin n, u n p i * v n q i) = 0 := by
        simpa using hor (Sum.inl p) (Sum.inr q)
      have h_vu (p q : Fin r) :
          (∑ i : Fin n, v n p i * u n q i) = 0 := by
        simpa using hor (Sum.inr p) (Sum.inl q)
      have hAA (p q : Fin r) :
          (∑ i : Fin n,
            (((u n p i : ℝ) : ℂ) + Complex.I * ((v n p i : ℝ) : ℂ)) *
            (((u n q i : ℝ) : ℂ) - Complex.I * ((v n q i : ℝ) : ℂ))) =
          2 * (if p = q then (1 : ℂ) else 0) := by
        have hre : ∀ i : Fin n,
            ((((u n p i : ℝ) : ℂ) + Complex.I * ((v n p i : ℝ) : ℂ)) *
              (((u n q i : ℝ) : ℂ) - Complex.I * ((v n q i : ℝ) : ℂ))).re =
            u n p i * u n q i + v n p i * v n q i := by
          intro i
          simp [Complex.mul_re]
        have him : ∀ i : Fin n,
            ((((u n p i : ℝ) : ℂ) + Complex.I * ((v n p i : ℝ) : ℂ)) *
              (((u n q i : ℝ) : ℂ) - Complex.I * ((v n q i : ℝ) : ℂ))).im =
            v n p i * u n q i - u n p i * v n q i := by
          intro i
          simp [Complex.mul_im]
          ring
        have hreal : (∑ i : Fin n,
              (u n p i * u n q i + v n p i * v n q i)) =
            if p = q then (2 : ℝ) else 0 := by
          rw [Finset.sum_add_distrib, h_uu p q, h_vv p q]
          split_ifs <;> norm_num
        have himag : (∑ i : Fin n,
              (v n p i * u n q i - u n p i * v n q i)) = 0 := by
          rw [Finset.sum_sub_distrib, h_vu p q, h_uv p q]
          simp
        apply Complex.ext
        · rw [Complex.re_sum]
          simp_rw [hre]
          rw [hreal]
          by_cases hpq : p = q <;> simp [hpq]
        · rw [Complex.im_sum]
          simp_rw [him]
          rw [himag]
          by_cases hpq : p = q <;> simp [hpq]
      have hAB (p q : Fin r) :
          (∑ i : Fin n,
            (((u n p i : ℝ) : ℂ) + Complex.I * ((v n p i : ℝ) : ℂ)) *
            (((u n q i : ℝ) : ℂ) + Complex.I * ((v n q i : ℝ) : ℂ))) = 0 := by
        have hre : ∀ i : Fin n,
            ((((u n p i : ℝ) : ℂ) + Complex.I * ((v n p i : ℝ) : ℂ)) *
              (((u n q i : ℝ) : ℂ) + Complex.I * ((v n q i : ℝ) : ℂ))).re =
            u n p i * u n q i - v n p i * v n q i := by
          intro i
          simp [Complex.mul_re]
        have him : ∀ i : Fin n,
            ((((u n p i : ℝ) : ℂ) + Complex.I * ((v n p i : ℝ) : ℂ)) *
              (((u n q i : ℝ) : ℂ) + Complex.I * ((v n q i : ℝ) : ℂ))).im =
            v n p i * u n q i + u n p i * v n q i := by
          intro i
          simp [Complex.mul_im]
          ring
        have hreal : (∑ i : Fin n,
              (u n p i * u n q i - v n p i * v n q i)) = 0 := by
          rw [Finset.sum_sub_distrib, h_uu p q, h_vv p q]
          simp
        have himag : (∑ i : Fin n,
              (v n p i * u n q i + u n p i * v n q i)) = 0 := by
          rw [Finset.sum_add_distrib, h_vu p q, h_uv p q]
          simp
        apply Complex.ext
        · rw [Complex.re_sum]
          simp_rw [hre]
          rw [hreal]
          simp
        · rw [Complex.im_sum]
          simp_rw [him]
          rw [himag]
          simp
      have hBA (p q : Fin r) :
          (∑ i : Fin n,
            (((u n p i : ℝ) : ℂ) - Complex.I * ((v n p i : ℝ) : ℂ)) *
            (((u n q i : ℝ) : ℂ) - Complex.I * ((v n q i : ℝ) : ℂ))) = 0 := by
        have hre : ∀ i : Fin n,
            ((((u n p i : ℝ) : ℂ) - Complex.I * ((v n p i : ℝ) : ℂ)) *
              (((u n q i : ℝ) : ℂ) - Complex.I * ((v n q i : ℝ) : ℂ))).re =
            u n p i * u n q i - v n p i * v n q i := by
          intro i
          simp [Complex.mul_re]
        have him : ∀ i : Fin n,
            ((((u n p i : ℝ) : ℂ) - Complex.I * ((v n p i : ℝ) : ℂ)) *
              (((u n q i : ℝ) : ℂ) - Complex.I * ((v n q i : ℝ) : ℂ))).im =
            -(v n p i * u n q i + u n p i * v n q i) := by
          intro i
          simp [Complex.mul_im]
        have hreal : (∑ i : Fin n,
              (u n p i * u n q i - v n p i * v n q i)) = 0 := by
          rw [Finset.sum_sub_distrib, h_uu p q, h_vv p q]
          simp
        have himag : (∑ i : Fin n,
              (-(v n p i * u n q i + u n p i * v n q i))) = 0 := by
          rw [Finset.sum_neg_distrib, Finset.sum_add_distrib,
            h_vu p q, h_uv p q]
          simp
        apply Complex.ext
        · rw [Complex.re_sum]
          simp_rw [hre]
          rw [hreal]
          simp
        · rw [Complex.im_sum]
          simp_rw [him]
          rw [himag]
          simp
      have hBB (p q : Fin r) :
          (∑ i : Fin n,
            (((u n p i : ℝ) : ℂ) - Complex.I * ((v n p i : ℝ) : ℂ)) *
            (((u n q i : ℝ) : ℂ) + Complex.I * ((v n q i : ℝ) : ℂ))) =
          2 * (if p = q then (1 : ℂ) else 0) := by
        have hre : ∀ i : Fin n,
            ((((u n p i : ℝ) : ℂ) - Complex.I * ((v n p i : ℝ) : ℂ)) *
              (((u n q i : ℝ) : ℂ) + Complex.I * ((v n q i : ℝ) : ℂ))).re =
            u n p i * u n q i + v n p i * v n q i := by
          intro i
          simp [Complex.mul_re]
        have him : ∀ i : Fin n,
            ((((u n p i : ℝ) : ℂ) - Complex.I * ((v n p i : ℝ) : ℂ)) *
              (((u n q i : ℝ) : ℂ) + Complex.I * ((v n q i : ℝ) : ℂ))).im =
            u n p i * v n q i - v n p i * u n q i := by
          intro i
          simp [Complex.mul_im]
          ring
        have hreal : (∑ i : Fin n,
              (u n p i * u n q i + v n p i * v n q i)) =
            if p = q then (2 : ℝ) else 0 := by
          rw [Finset.sum_add_distrib, h_uu p q, h_vv p q]
          split_ifs <;> norm_num
        have himag : (∑ i : Fin n,
              (u n p i * v n q i - v n p i * u n q i)) = 0 := by
          rw [Finset.sum_sub_distrib, h_uv p q, h_vu p q]
          simp
        apply Complex.ext
        · rw [Complex.re_sum]
          simp_rw [hre]
          rw [hreal]
          by_cases hpq : p = q <;> simp [hpq]
        · rw [Complex.im_sum]
          simp_rw [him]
          rw [himag]
          by_cases hpq : p = q <;> simp [hpq]
      let U : Matrix (Fin n) (Fin (2 * r)) ℂ := complexSignalBasis (u n) (v n)
      let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
      have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hs_ne : s ≠ 0 := by
        dsimp [s]
        exact_mod_cast hs_pos.ne'
      have hs_sq : s * s = 2 := by
        dsimp [s]
        norm_cast
        rw [← pow_two]
        exact Real.sq_sqrt (by norm_num)
      have hsInv_sq : s⁻¹ * s⁻¹ = ((1 / 2 : ℝ) : ℂ) := by
        rw [← mul_inv, hs_sq]
        norm_num
      have hs_star : star s = s := by
        dsimp [s]
        simpa [Complex.star_def] using Complex.conj_ofReal (Real.sqrt 2)
      have hstarI : star Complex.I = -Complex.I := by
        simp [Complex.star_def]
      have hstarReal (x : ℝ) : star ((x : ℝ) : ℂ) = ((x : ℝ) : ℂ) := by
        simp [Complex.star_def]
      have hsInv_star : star s⁻¹ = s⁻¹ := by
        rw [star_inv₀, hs_star]
      ext k l
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hk : (k : ℕ) < r
      · by_cases hl : (l : ℕ) < r
        · let p : Fin r := ⟨k.val, hk⟩
          let q : Fin r := ⟨l.val, hl⟩
          have hentry_k : ∀ i : Fin n,
              U i k =
                ((((u n p i : ℝ) : ℂ) - Complex.I * ((v n p i : ℝ) : ℂ))) * s⁻¹ := by
            intro i
            dsimp [U, p, s]
            rw [complexSignalBasis, Matrix.of_apply, dif_pos hk, div_eq_mul_inv]
          have hentry_l : ∀ i : Fin n,
              U i l =
                ((((u n q i : ℝ) : ℂ) - Complex.I * ((v n q i : ℝ) : ℂ))) * s⁻¹ := by
            intro i
            dsimp [U, q, s]
            rw [complexSignalBasis, Matrix.of_apply, dif_pos hl, div_eq_mul_inv]
          have hterm : ∀ i : Fin n,
              star (U i k) * U i l =
                (((((u n p i : ℝ) : ℂ) + Complex.I * ((v n p i : ℝ) : ℂ)) *
                    (((u n q i : ℝ) : ℂ) - Complex.I * ((v n q i : ℝ) : ℂ))) *
                  (s⁻¹ * s⁻¹)) := by
            intro i
            have hstar :
                star ((((u n p i : ℝ) : ℂ) - Complex.I * ((v n p i : ℝ) : ℂ))) =
                  ((u n p i : ℝ) : ℂ) + Complex.I * ((v n p i : ℝ) : ℂ) := by
              simp only [star_sub, star_add, star_mul, hstarI, hstarReal]
              try ring
            rw [hentry_k i, hentry_l i, star_mul, hsInv_star, hstar]
            ring
          have hsum : (∑ i : Fin n, star (U i k) * U i l) =
              (∑ i : Fin n,
                (((u n p i : ℝ) : ℂ) + Complex.I * ((v n p i : ℝ) : ℂ)) *
                  (((u n q i : ℝ) : ℂ) - Complex.I * ((v n q i : ℝ) : ℂ))) *
                (s⁻¹ * s⁻¹) := by
            rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_mul]
          simp only [Matrix.conjTranspose_apply]
          rw [hsum, hAA p q, hsInv_sq]
          have hpq : (p = q) ↔ (k = l) := by
            constructor
            · intro h
              ext
              simpa [p, q] using congrArg Fin.val h
            · intro h
              subst h
              rfl
          have hif : (if p = q then (1 : ℂ) else 0) =
              if k = l then (1 : ℂ) else 0 := by
            by_cases hkl : k = l
            · rw [if_pos hkl, if_pos (hpq.mpr hkl)]
            · rw [if_neg hkl, if_neg (fun hp => hkl (hpq.mp hp))]
          rw [hif]
          split_ifs <;> norm_num
        · let p : Fin r := ⟨k.val, hk⟩
          let q : Fin r := ⟨(l : ℕ) - r, by have hlt := l.isLt; omega⟩
          have hentry_k : ∀ i : Fin n,
              U i k =
                ((((u n p i : ℝ) : ℂ) - Complex.I * ((v n p i : ℝ) : ℂ))) * s⁻¹ := by
            intro i
            dsimp [U, p, s]
            rw [complexSignalBasis, Matrix.of_apply, dif_pos hk, div_eq_mul_inv]
          have hentry_l : ∀ i : Fin n,
              U i l =
                ((((u n q i : ℝ) : ℂ) + Complex.I * ((v n q i : ℝ) : ℂ))) * s⁻¹ := by
            intro i
            dsimp [U, q, s]
            rw [complexSignalBasis, Matrix.of_apply, dif_neg hl, div_eq_mul_inv]
          have hterm : ∀ i : Fin n,
              star (U i k) * U i l =
                (((((u n p i : ℝ) : ℂ) + Complex.I * ((v n p i : ℝ) : ℂ)) *
                    (((u n q i : ℝ) : ℂ) + Complex.I * ((v n q i : ℝ) : ℂ))) *
                  (s⁻¹ * s⁻¹)) := by
            intro i
            have hstar :
                star ((((u n p i : ℝ) : ℂ) - Complex.I * ((v n p i : ℝ) : ℂ))) =
                  ((u n p i : ℝ) : ℂ) + Complex.I * ((v n p i : ℝ) : ℂ) := by
              simp only [star_sub, star_add, star_mul, hstarI, hstarReal]
              try ring
            rw [hentry_k i, hentry_l i, star_mul, hsInv_star, hstar]
            ring
          have hsum : (∑ i : Fin n, star (U i k) * U i l) =
              (∑ i : Fin n,
                (((u n p i : ℝ) : ℂ) + Complex.I * ((v n p i : ℝ) : ℂ)) *
                  (((u n q i : ℝ) : ℂ) + Complex.I * ((v n q i : ℝ) : ℂ))) *
                (s⁻¹ * s⁻¹) := by
            rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_mul]
          simp only [Matrix.conjTranspose_apply]
          rw [hsum, hAB p q]
          have hkl : k ≠ l := by
            intro h
            exact hl (by simpa [h] using hk)
          simp [hkl]
      · by_cases hl : (l : ℕ) < r
        · let p : Fin r := ⟨(k : ℕ) - r, by have hlt := k.isLt; omega⟩
          let q : Fin r := ⟨l.val, hl⟩
          have hentry_k : ∀ i : Fin n,
              U i k =
                ((((u n p i : ℝ) : ℂ) + Complex.I * ((v n p i : ℝ) : ℂ))) * s⁻¹ := by
            intro i
            dsimp [U, p, s]
            rw [complexSignalBasis, Matrix.of_apply, dif_neg hk, div_eq_mul_inv]
          have hentry_l : ∀ i : Fin n,
              U i l =
                ((((u n q i : ℝ) : ℂ) - Complex.I * ((v n q i : ℝ) : ℂ))) * s⁻¹ := by
            intro i
            dsimp [U, q, s]
            rw [complexSignalBasis, Matrix.of_apply, dif_pos hl, div_eq_mul_inv]
          have hterm : ∀ i : Fin n,
              star (U i k) * U i l =
                (((((u n p i : ℝ) : ℂ) - Complex.I * ((v n p i : ℝ) : ℂ)) *
                    (((u n q i : ℝ) : ℂ) - Complex.I * ((v n q i : ℝ) : ℂ))) *
                  (s⁻¹ * s⁻¹)) := by
            intro i
            have hstar :
                star ((((u n p i : ℝ) : ℂ) + Complex.I * ((v n p i : ℝ) : ℂ))) =
                  ((u n p i : ℝ) : ℂ) - Complex.I * ((v n p i : ℝ) : ℂ) := by
              simp only [star_sub, star_add, star_mul, hstarI, hstarReal]
              try ring
            rw [hentry_k i, hentry_l i, star_mul, hsInv_star, hstar]
            ring
          have hsum : (∑ i : Fin n, star (U i k) * U i l) =
              (∑ i : Fin n,
                (((u n p i : ℝ) : ℂ) - Complex.I * ((v n p i : ℝ) : ℂ)) *
                  (((u n q i : ℝ) : ℂ) - Complex.I * ((v n q i : ℝ) : ℂ))) *
                (s⁻¹ * s⁻¹) := by
            rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_mul]
          simp only [Matrix.conjTranspose_apply]
          rw [hsum, hBA p q]
          have hkl : k ≠ l := by
            intro h
            exact hk (by simpa [h] using hl)
          simp [hkl]
        · let p : Fin r := ⟨(k : ℕ) - r, by have hlt := k.isLt; omega⟩
          let q : Fin r := ⟨(l : ℕ) - r, by have hlt := l.isLt; omega⟩
          have hentry_k : ∀ i : Fin n,
              U i k =
                ((((u n p i : ℝ) : ℂ) + Complex.I * ((v n p i : ℝ) : ℂ))) * s⁻¹ := by
            intro i
            dsimp [U, p, s]
            rw [complexSignalBasis, Matrix.of_apply, dif_neg hk, div_eq_mul_inv]
          have hentry_l : ∀ i : Fin n,
              U i l =
                ((((u n q i : ℝ) : ℂ) + Complex.I * ((v n q i : ℝ) : ℂ))) * s⁻¹ := by
            intro i
            dsimp [U, q, s]
            rw [complexSignalBasis, Matrix.of_apply, dif_neg hl, div_eq_mul_inv]
          have hterm : ∀ i : Fin n,
              star (U i k) * U i l =
                (((((u n p i : ℝ) : ℂ) - Complex.I * ((v n p i : ℝ) : ℂ)) *
                    (((u n q i : ℝ) : ℂ) + Complex.I * ((v n q i : ℝ) : ℂ))) *
                  (s⁻¹ * s⁻¹)) := by
            intro i
            have hstar :
                star ((((u n p i : ℝ) : ℂ) + Complex.I * ((v n p i : ℝ) : ℂ))) =
                  ((u n p i : ℝ) : ℂ) - Complex.I * ((v n p i : ℝ) : ℂ) := by
              simp only [star_sub, star_add, star_mul, hstarI, hstarReal]
              try ring
            rw [hentry_k i, hentry_l i, star_mul, hsInv_star, hstar]
            ring
          have hsum : (∑ i : Fin n, star (U i k) * U i l) =
              (∑ i : Fin n,
                (((u n p i : ℝ) : ℂ) - Complex.I * ((v n p i : ℝ) : ℂ)) *
                  (((u n q i : ℝ) : ℂ) + Complex.I * ((v n q i : ℝ) : ℂ))) *
                (s⁻¹ * s⁻¹) := by
            rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_mul]
          simp only [Matrix.conjTranspose_apply]
          rw [hsum, hBB p q, hsInv_sq]
          have hpq : (p = q) ↔ (k = l) := by
            constructor
            · intro h
              ext
              have hval := congrArg Fin.val h
              dsimp [p, q] at hval
              omega
            · intro h
              subst h
              rfl
          have hif : (if p = q then (1 : ℂ) else 0) =
              if k = l then (1 : ℂ) else 0 := by
            by_cases hkl : k = l
            · rw [if_pos hkl, if_pos (hpq.mpr hkl)]
            · rw [if_neg hkl, if_neg (fun hp => hkl (hpq.mp hp))]
          rw [hif]
          split_ifs <;> norm_num
    let col : Fin (2 * r) → (n : ℕ) → Fin n → ℂ :=
      fun p n i =>
        if h : 2 * r ≤ n then
          complexSignalBasis (u n) (v n) i p
        else if (i : ℕ) = 0 then 1 else 0
    have hcol_norm : ∀ (p : Fin (2 * r)) (n : ℕ), 1 ≤ n →
        (∑ i : Fin n, ‖col p n i‖ ^ 2) = 1 := by
      intro p n hn1
      by_cases h2r : 2 * r ≤ n
      · simp only [col, dif_pos h2r]
        let U := complexSignalBasis (u n) (v n)
        have hppC : (∑ i : Fin n, star (U i p) * U i p) = 1 := by
          have hmat := congrFun (congrFun (hU_ortho n h2r) p) p
          simpa [U, Matrix.mul_apply] using hmat
        have hterm : ∀ i : Fin n,
            star (U i p) * U i p = ((‖U i p‖ ^ 2 : ℝ) : ℂ) := by
          intro i
          have hc := RCLike.conj_mul (U i p)
          simpa [Complex.star_def, sq] using hc
        have hsumC : (∑ i : Fin n, ((‖U i p‖ ^ 2 : ℝ) : ℂ)) = 1 := by
          calc
            (∑ i : Fin n, ((‖U i p‖ ^ 2 : ℝ) : ℂ))
                = ∑ i : Fin n, star (U i p) * U i p :=
                  Finset.sum_congr rfl (fun i _ => (hterm i).symm)
            _ = 1 := hppC
        have hsumR : (∑ i : Fin n, ‖U i p‖ ^ 2) = 1 := by
          apply Complex.ofReal_injective
          rw [Complex.ofReal_sum]
          simpa using hsumC
        simpa [U] using hsumR
      · simp only [col, dif_neg h2r]
        let i0 : Fin n := ⟨0, by omega⟩
        have hsum : (∑ i : Fin n,
              ‖(if (i : ℕ) = 0 then (1 : ℂ) else 0)‖ ^ 2) =
            ‖(if (i0 : ℕ) = 0 then (1 : ℂ) else 0)‖ ^ 2 := by
          apply Finset.sum_eq_single i0
          · intro b _ hb0
            have hbval : (b : ℕ) ≠ 0 := by
              intro hv
              apply hb0
              ext
              exact hv
            simp [hbval]
          · intro hnot
            simp at hnot
        rw [hsum]
        simp [i0]
    haveI : Countable D := hD_count.to_subtype
    have hPairs_ae :
        ∀ᵐ ω ∂μ, ∀ (z : D) (k l : Fin (2 * r)),
          Tendsto (fun n : ℕ =>
            PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.conjInner
                (col k n)
                (Matrix.mulVec
                  (PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.resolventMatrix
                    ε (z : ℂ) n ω)
                  (col l n)) -
            PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.normalizedResolventTrace
                ε (z : ℂ) n ω *
              PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.conjInner
                (col k n) (col l n))
            atTop (𝓝 (0 : ℂ)) := by
      rw [MeasureTheory.ae_all_iff]
      intro z
      rw [MeasureTheory.ae_all_iff]
      intro k
      rw [MeasureTheory.ae_all_iff]
      intro l
      have hx :
          (z : ℂ) ∉
            PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.realSegmentInComplex
              (-2) 2 := by
        intro hz
        have hz' : (z : ℂ).im = 0 ∧ -2 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 2 := by
          simpa [PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.realSegmentInComplex]
            using hz
        apply hK_subset (hD_sub z.2)
        refine ⟨(z : ℂ).re, ⟨hz'.2.1, hz'.2.2⟩, ?_⟩
        apply Complex.ext
        · simp
        · simp [hz'.1]
      exact
        PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.paper_e0836cda78ba4264a99f746c44209f17
          ε hε_meas hε_indep hε_ident hε_memLp hε_mean hε_second
          (z : ℂ) hx (col l) (col k)
          (fun n hn1 => hcol_norm l n hn1)
          (fun n hn1 => hcol_norm k n hn1)
    have hStieltjesD_ae :
        ∀ᵐ ω ∂μ, ∀ z : D,
          Tendsto
            (fun n : ℕ =>
              PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerStieltjesTransform
                ε n ω (z : ℂ))
            atTop
            (𝓝
              (PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.semicircleStieltjesTransform
                (z : ℂ))) := by
      rw [MeasureTheory.ae_all_iff]
      intro z
      have hx :
          (z : ℂ) ∉
            PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.realSegmentInComplex
              (-2) 2 := by
        intro hz
        have hz' : (z : ℂ).im = 0 ∧ -2 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 2 := by
          simpa [PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.realSegmentInComplex]
            using hz
        apply hK_subset (hD_sub z.2)
        refine ⟨(z : ℂ).re, ⟨hz'.2.1, hz'.2.2⟩, ?_⟩
        apply Complex.ext
        · simp
        · simp [hz'.1]
      exact hStieltjes_ae (z : ℂ) hx
    filter_upwards [hEig1_ae, hEig2_ae, hStieltjesD_ae, hPairs_ae]
      with ω hEig1 hEig2 hStD hPairs
    have h8pos : 0 < dK / 8 := by linarith [hdK_pos]
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hEig1 (dK / 8) h8pos
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hEig2 (dK / 8) h8pos
    let n0 : ℕ := max (2 * r) (max 1 (max N1 N2))
    have hW_spec : ∀ n : ℕ, n0 ≤ n → ∀ i : Fin n,
        (hW_herm n ω).eigenvalues i ∈
          Set.Icc ((-2 : ℝ) - dK / 4) ((2 : ℝ) + dK / 4) := by
      intro n hn i
      have h2r : 2 * r ≤ n :=
        le_trans (le_max_left _ _) hn
      have hn1 : 1 ≤ n :=
        le_trans (le_max_left 1 (max N1 N2))
          (le_trans (le_max_right (2 * r) (max 1 (max N1 N2))) hn)
      have hN1' : N1 ≤ n :=
        le_trans (le_max_left N1 N2)
          (le_trans (le_max_right 1 (max N1 N2))
            (le_trans (le_max_right (2 * r) (max 1 (max N1 N2))) hn))
      have hN2' : N2 ≤ n :=
        le_trans (le_max_right N1 N2)
          (le_trans (le_max_right 1 (max N1 N2))
            (le_trans (le_max_right (2 * r) (max 1 (max N1 N2))) hn))
      have hdev1 := hN1 n hN1'
      have habs1 : |PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess ε n 1 ω - 2| < dK / 8 := by
        simpa [Real.dist_eq] using hdev1
      have htop_le : PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess ε n 1 ω ≤ 2 + dK / 4 := by
        have := (abs_lt.mp habs1).2
        linarith
      have hdev2 := hN2 n hN2'
      have habs2 : |PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess ε n n ω + 2| < dK / 8 := by
        simpa [Real.dist_eq, sub_eq_add_neg] using hdev2
      have hbot_ge : -2 - dK / 4 ≤ PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess ε n n ω := by
        have := (abs_lt.mp habs2).1
        linarith
      let hAn : (hermitianNoiseMatrix ε n ω).IsHermitian := hW_herm n ω
      have hWmat :
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix
              ε n ω =
            hermitianNoiseMatrix ε n ω := by
        ext i j
        simp [PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix,
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.skewNoiseMatrix,
          hermitianNoiseMatrix, skewNoiseMatrix,
          Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply]
        ring
      let hAw :
          (PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerHermitianMatrix
            ε n ω).IsHermitian := hWmat.symm ▸ hAn
      let top : Fin (Fintype.card (Fin n)) :=
        ⟨0, by rw [Fintype.card_fin]; omega⟩
      let bot : Fin (Fintype.card (Fin n)) :=
        ⟨n - 1, by rw [Fintype.card_fin]; omega⟩
      have hnoise1 :
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess ε n 1 ω =
            hAw.eigenvalues₀ top := by
        dsimp [PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess,
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.jthEigenvalue,
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.descendingEigenvalues,
          top]
        rw [dif_pos (show 1 ≤ 1 ∧ 1 ≤ n from ⟨le_rfl, hn1⟩)]
      have hnoiseN :
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess ε n n ω =
            hAw.eigenvalues₀ bot := by
        dsimp [PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.noiseEigenvalueProcess,
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.jthEigenvalue,
          PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.descendingEigenvalues,
          bot]
        rw [dif_pos (show 1 ≤ n ∧ n ≤ n from ⟨hn1, le_rfl⟩)]
      have hTopBound : hAw.eigenvalues₀ top ≤ 2 + dK / 4 := by
        simpa [hnoise1] using htop_le
      have hBotBound : -2 - dK / 4 ≤ hAw.eigenvalues₀ bot := by
        simpa [hnoiseN] using hbot_ge
      have hAll0 : ∀ j : Fin (Fintype.card (Fin n)),
          -2 - dK / 4 ≤ hAw.eigenvalues₀ j ∧
            hAw.eigenvalues₀ j ≤ 2 + dK / 4 := by
        intro j
        have hanti := hAw.eigenvalues₀_antitone
        constructor
        · exact le_trans hBotBound
            (hanti (by
              dsimp [bot]
              exact Fin.mk_le_mk.mpr (by
                have hlt : (j : ℕ) < n := by simpa using j.isLt
                omega)))
        · exact le_trans
            (hanti (by
              dsimp [top]
              exact Fin.mk_le_mk.mpr (Nat.zero_le (j : ℕ)))) hTopBound
      have hrootEq :
          Multiset.map (Complex.ofReal ∘ hAn.eigenvalues) Finset.univ.val =
            Multiset.map (Complex.ofReal ∘ hAw.eigenvalues₀) Finset.univ.val := by
        change Multiset.map (RCLike.ofReal ∘ hAn.eigenvalues) Finset.univ.val =
          Multiset.map (RCLike.ofReal ∘ hAw.eigenvalues₀) Finset.univ.val
        rw [← hAn.roots_charpoly_eq_eigenvalues,
          ← hAw.roots_charpoly_eq_eigenvalues₀, hWmat]
      have hmem : ∃ j : Fin (Fintype.card (Fin n)),
          hAw.eigenvalues₀ j = hAn.eigenvalues i := by
        have hmem' : (Complex.ofReal (hAn.eigenvalues i)) ∈
            Multiset.map (Complex.ofReal ∘ hAw.eigenvalues₀) Finset.univ.val := by
          rw [← hrootEq]
          exact Multiset.mem_map.2 ⟨i, by simp, rfl⟩
        obtain ⟨j, _hj, hjeq⟩ := Multiset.mem_map.1 hmem'
        exact ⟨j, Complex.ofReal_injective (by simpa [Function.comp] using hjeq)⟩
      obtain ⟨j, hj⟩ := hmem
      rw [← hj]
      exact hAll0 j
    have hUortho_N0 : ∀ n : ℕ, n0 ≤ n →
        Matrix.conjTranspose (complexSignalBasis (u n) (v n)) *
          complexSignalBasis (u n) (v n) = 1 := by
      intro n hn
      exact hU_ortho n (le_trans (le_max_left (2 * r) _) hn)
    have hres :=
      resolvent_compression_uniform_estimate_a9610a3d
        r n0 K hK_nonempty dK (by simp [dK, S, Set.Icc, and_assoc]) hdK_pos
        (fun n => hermitianNoiseMatrix ε n ω)
        (fun n => hW_herm n ω)
        (fun n => complexSignalBasis (u n) (v n))
        hUortho_N0 hW_spec
    have hM_point : ∀ z : D,
        Tendsto
          (fun n : ℕ =>
            compressedResolvent u v ε n ω (z : ℂ) -
              semicircleStieltjes (z : ℂ) •
                (1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ))
          atTop (𝓝 0) := by
      intro z
      have hMsc : Tendsto
          (fun n : ℕ =>
            PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.normalizedResolventTrace
              ε (z : ℂ) n ω)
          atTop (𝓝 (semicircleStieltjes (z : ℂ))) := by
        have hWcov : Tendsto
            (fun n : ℕ =>
              PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerStieltjesTransform
                ε n ω (z : ℂ))
            atTop
            (𝓝 (PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.semicircleStieltjesTransform
              (z : ℂ))) := hStD z
        have hWcov' : Tendsto
            (fun n : ℕ =>
              PaperProofTasks.job_paper_50cb5d4118fe442f8b084f6b51bd5c0b.Statlib.Imported.wignerStieltjesTransform
                ε n ω (z : ℂ))
            atTop (𝓝 (semicircleStieltjes (z : ℂ))) := by
          simpa [hprobeSemi (z : ℂ)] using hWcov
        exact hWcov'.congr'
          (by
            filter_upwards [Filter.eventually_ge_atTop 1] with n hn
            exact (hprobeTrace (z : ℂ) n ω hn).symm)
      have hentry : ∀ k l : Fin (2 * r),
          Tendsto
            (fun n : ℕ =>
              (compressedResolvent u v ε n ω (z : ℂ) -
                semicircleStieltjes (z : ℂ) •
                  (1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ)) k l)
            atTop (𝓝 0) := by
        intro k l
        let Eseq : ℕ → ℂ := fun n =>
          PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.conjInner
            (col k n)
            (Matrix.mulVec
              (PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.resolventMatrix
                ε (z : ℂ) n ω)
              (col l n))
        let Bseq : ℕ → ℂ := fun n =>
          PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.conjInner
            (col k n) (col l n)
        let mn : ℕ → ℂ := fun n =>
          PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.normalizedResolventTrace
            ε (z : ℂ) n ω
        let δ : ℂ := if k = l then 1 else 0
        have hBdelta : ∀ n : ℕ, 2 * r ≤ n → Bseq n = δ := by
          intro n h2r
          have hUorth := hU_ortho n h2r
          have hent := congrFun (congrFun hUorth k) l
          have hent' :
              (∑ i : Fin n,
                star (complexSignalBasis (u n) (v n) i k) *
                  complexSignalBasis (u n) (v n) i l) =
                if k = l then (1 : ℂ) else 0 := by
            simpa [Matrix.mul_apply] using hent
          dsimp [Bseq, δ]
          simp only [col, dif_pos h2r]
          simpa [PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.conjInner]
            using hent'
        have hEeq : ∀ n : ℕ, 2 * r ≤ n →
            Eseq n =
              (compressedResolvent u v ε n ω (z : ℂ)) k l := by
          intro n h2r
          have hWc :
              PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.WComplex
                  ε n ω =
                hermitianNoiseMatrix ε n ω := by
            ext i j
            simp [PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.WComplex,
              PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.skewNoiseMatrix,
              hermitianNoiseMatrix, skewNoiseMatrix,
              Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply]
            ring
          have hresmat :
              PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.resolventMatrix
                  ε (z : ℂ) n ω =
                (hermitianNoiseMatrix ε n ω - (z : ℂ) • 1)⁻¹ := by
            simp [PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.resolventMatrix,
              hWc]
          dsimp [Eseq]
          rw [hresmat]
          simp only [col, dif_pos h2r]
          simp only [PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported.conjInner,
            compressedResolvent, Matrix.mulVec, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
            Matrix.one_apply, dotProduct, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
        have hsum_lim : Tendsto
            (fun n : ℕ =>
              (Eseq n - mn n * Bseq n) +
                (mn n * δ - semicircleStieltjes (z : ℂ) * δ))
            atTop (𝓝 0) := by
          have h1 := hPairs z k l
          have hsub : Tendsto (fun n => mn n - semicircleStieltjes (z : ℂ))
              atTop (𝓝 0) := by
            have hconst : Tendsto (fun _ : ℕ => semicircleStieltjes (z : ℂ))
                atTop (𝓝 (semicircleStieltjes (z : ℂ))) := tendsto_const_nhds
            simpa [mn] using hMsc.sub hconst
          have h2 : Tendsto
              (fun n => mn n * δ - semicircleStieltjes (z : ℂ) * δ)
              atTop (𝓝 0) := by
            have hmul := hsub.mul_const δ
            simpa [sub_mul] using hmul
          simpa using h1.add h2
        have hevent : ∀ᶠ n : ℕ in atTop,
            (Eseq n - mn n * Bseq n) +
                (mn n * δ - semicircleStieltjes (z : ℂ) * δ) =
              (compressedResolvent u v ε n ω (z : ℂ) -
                semicircleStieltjes (z : ℂ) •
                  (1 : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ)) k l := by
          filter_upwards [Filter.eventually_ge_atTop (2 * r)] with n hn
          rw [hEeq n hn, hBdelta n hn]
          simp [δ, Matrix.smul_apply, Matrix.one_apply]
        exact hsum_lim.congr' hevent
      rw [tendsto_pi_nhds]
      intro k
      rw [tendsto_pi_nhds]
      intro l
      simpa using hentry k l
    have hdK2pos : 0 < dK ^ 2 := pow_pos hdK_pos 2
    have hinv_nonneg : 0 ≤ (4 : ℝ) / dK ^ 2 := by positivity
    let Mat := Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ
    let L : ℝ := ((4 : ℝ) / dK ^ 2) * (‖(1 : Mat)‖ + 1)
    have hL : 0 ≤ L := by
      dsimp [L]
      exact mul_nonneg hinv_nonneg (by positivity)
    have hFn_lip : ∀ n : ℕ, n0 ≤ n → ∀ a b : K,
        ‖compressedResolvent u v ε n ω (a : ℂ) -
            compressedResolvent u v ε n ω (b : ℂ)‖ ≤
          L * ‖(a : ℂ) - (b : ℂ)‖ := by
      intro n hn a b
      have hb := (hres n hn).2.2 (a : ℂ) a.2 (b : ℂ) b.2
      have hdist_nonneg : 0 ≤ ‖(a : ℂ) - (b : ℂ)‖ := norm_nonneg _
      have hnorm_one_nonneg : 0 ≤ ‖(1 : Mat)‖ := norm_nonneg _
      have hfactor : (4 : ℝ) / dK ^ 2 ≤
          ((4 : ℝ) / dK ^ 2) * (‖(1 : Mat)‖ + 1) :=
        le_mul_of_one_le_right hinv_nonneg (by linarith)
      calc
        ‖compressedResolvent u v ε n ω (a : ℂ) -
            compressedResolvent u v ε n ω (b : ℂ)‖ ≤
            ((4 : ℝ) / dK ^ 2) * ‖(a : ℂ) - (b : ℂ)‖ := hb
        _ ≤ (((4 : ℝ) / dK ^ 2) * (‖(1 : Mat)‖ + 1)) *
              ‖(a : ℂ) - (b : ℂ)‖ :=
          mul_le_mul_of_nonneg_right hfactor hdist_nonneg
        _ = L * ‖(a : ℂ) - (b : ℂ)‖ := by rfl
    have hF_lip : ∀ a b : K,
        ‖semicircleStieltjes (a : ℂ) • (1 : Mat) -
            semicircleStieltjes (b : ℂ) • (1 : Mat)‖ ≤
          L * ‖(a : ℂ) - (b : ℂ)‖ := by
      intro a b
      have hsc := hsc_lip (a : ℂ) a.2 (b : ℂ) b.2
      have hsm := norm_smul_le
        (semicircleStieltjes (a : ℂ) - semicircleStieltjes (b : ℂ))
        (1 : Mat)
      have hnorm_one_nonneg : 0 ≤ ‖(1 : Mat)‖ := norm_nonneg _
      have hdist_nonneg : 0 ≤ ‖(a : ℂ) - (b : ℂ)‖ := norm_nonneg _
      have h1le4 : (1 : ℝ) / dK ^ 2 ≤ (4 : ℝ) / dK ^ 2 := by
        gcongr
        norm_num
      have hsm' : ‖semicircleStieltjes (a : ℂ) - semicircleStieltjes (b : ℂ)‖ *
          ‖(1 : Mat)‖ ≤ (‖(a : ℂ) - (b : ℂ)‖ / dK ^ 2) * ‖(1 : Mat)‖ :=
        mul_le_mul_of_nonneg_right hsc hnorm_one_nonneg
      rw [← sub_smul]
      have hcoef1 : ((1 : ℝ) / dK ^ 2) * ‖(1 : Mat)‖ ≤
          ((4 : ℝ) / dK ^ 2) * ‖(1 : Mat)‖ :=
        mul_le_mul_of_nonneg_right h1le4 hnorm_one_nonneg
      have hcoef2 : ((4 : ℝ) / dK ^ 2) * ‖(1 : Mat)‖ ≤
          ((4 : ℝ) / dK ^ 2) * (‖(1 : Mat)‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hinv_nonneg
      have hcoef : ((1 : ℝ) / dK ^ 2) * ‖(1 : Mat)‖ ≤
          ((4 : ℝ) / dK ^ 2) * (‖(1 : Mat)‖ + 1) :=
        le_trans hcoef1 hcoef2
      calc
        ‖(semicircleStieltjes (a : ℂ) - semicircleStieltjes (b : ℂ)) •
            (1 : Mat)‖ ≤
            ‖semicircleStieltjes (a : ℂ) - semicircleStieltjes (b : ℂ)‖ *
              ‖(1 : Mat)‖ := hsm
        _ ≤ (‖(a : ℂ) - (b : ℂ)‖ / dK ^ 2) * ‖(1 : Mat)‖ := hsm'
        _ = (((1 : ℝ) / dK ^ 2) * ‖(1 : Mat)‖) *
              ‖(a : ℂ) - (b : ℂ)‖ := by ring
        _ ≤ (((4 : ℝ) / dK ^ 2) * (‖(1 : Mat)‖ + 1)) *
              ‖(a : ℂ) - (b : ℂ)‖ :=
          mul_le_mul_of_nonneg_right hcoef hdist_nonneg
        _ = L * ‖(a : ℂ) - (b : ℂ)‖ := by rfl
    have hM_to_F : ∀ z : D,
        Tendsto
          (fun n : ℕ => compressedResolvent u v ε n ω (z : ℂ))
          atTop (𝓝 (semicircleStieltjes (z : ℂ) • (1 : Mat))) := by
      intro z
      have hc : Tendsto
          (fun _ : ℕ => semicircleStieltjes (z : ℂ) • (1 : Mat))
          atTop (𝓝 (semicircleStieltjes (z : ℂ) • (1 : Mat))) :=
        tendsto_const_nhds
      have h := (hM_point z).add hc
      simpa [sub_add_cancel] using h
    have huniform :=
      dense_pointwise_to_uniform_upgrade_09065b44
        K hK_compact hK_nonempty D hD_sub hD_dense
        (E := Mat) (N0 := n0) (L := L) hL
        (fun a : K => semicircleStieltjes (a : ℂ) • (1 : Mat))
        (fun n (a : K) => compressedResolvent u v ε n ω (a : ℂ))
        hF_lip hFn_lip hM_to_F
    constructor
    · exact huniform
    · let Θ : Mat := thetaDiagonal θ
      let A : ℕ → K → Mat := fun n a =>
        (1 : Mat) + Θ * compressedResolvent u v ε n ω (a : ℂ)
      let B : K → Mat := fun a =>
        (1 : Mat) + semicircleStieltjes (a : ℂ) • Θ
      have hAB_eq : ∀ n : ℕ, ∀ a : K,
          A n a - B a =
            Θ * (compressedResolvent u v ε n ω (a : ℂ) -
              semicircleStieltjes (a : ℂ) • (1 : Mat)) := by
        intro n a
        have h1 : A n a - B a =
            Θ * compressedResolvent u v ε n ω (a : ℂ) -
              semicircleStieltjes (a : ℂ) • Θ := by
          simp [A, B]
        rw [h1]
        have h2 : semicircleStieltjes (a : ℂ) • Θ =
            Θ * (semicircleStieltjes (a : ℂ) • (1 : Mat)) := by
          rw [Matrix.mul_smul]
          simp [Matrix.mul_one]
        rw [h2, ← Matrix.mul_sub]
      have hAB_bound : ∀ n : ℕ, n0 ≤ n → ∀ a : K,
          ‖A n a - B a‖ ≤
            ‖Θ‖ * ‖compressedResolvent u v ε n ω (a : ℂ) -
              semicircleStieltjes (a : ℂ) • (1 : Mat)‖ := by
        intro n hn a
        rw [hAB_eq n a]
        exact norm_mul_le Θ _
      let R : ℝ := ‖(1 : Mat)‖ + 2 * ‖Θ‖ / dK + 1
      have hA_mem : ∀ n : ℕ, n0 ≤ n → ∀ a : K,
          A n a ∈ Metric.closedBall (0 : Mat) R := by
        intro n hn a
        rw [Metric.mem_closedBall, dist_zero_right]
        have hMb := (hres n hn).2.1 (a : ℂ) a.2
        calc
          ‖A n a‖ = ‖(1 : Mat) +
              Θ * compressedResolvent u v ε n ω (a : ℂ)‖ := rfl
          _ ≤ ‖(1 : Mat)‖ +
              ‖Θ * compressedResolvent u v ε n ω (a : ℂ)‖ :=
            norm_add_le _ _
          _ ≤ ‖(1 : Mat)‖ +
              ‖Θ‖ * ‖compressedResolvent u v ε n ω (a : ℂ)‖ := by
            gcongr
            exact norm_mul_le _ _
          _ ≤ ‖(1 : Mat)‖ + ‖Θ‖ * ((2 : ℝ) / dK) :=
            add_le_add (le_refl ‖(1 : Mat)‖)
              (mul_le_mul_of_nonneg_left hMb (norm_nonneg Θ)) 
          _ ≤ R := by
            dsimp [R]
            have : ‖Θ‖ * ((2 : ℝ) / dK) = 2 * ‖Θ‖ / dK := by ring
            linarith
      have hB_mem : ∀ a : K,
          B a ∈ Metric.closedBall (0 : Mat) R := by
        intro a
        rw [Metric.mem_closedBall, dist_zero_right]
        have hscb := hsc_bound (a : ℂ) a.2
        have hsm := norm_smul_le (semicircleStieltjes (a : ℂ)) Θ
        have h1le2 : (1 : ℝ) / dK ≤ (2 : ℝ) / dK := by
          gcongr
          norm_num
        have hTheta_nonneg : 0 ≤ ‖Θ‖ := norm_nonneg _
        calc
          ‖B a‖ = ‖(1 : Mat) + semicircleStieltjes (a : ℂ) • Θ‖ := rfl
          _ ≤ ‖(1 : Mat)‖ + ‖semicircleStieltjes (a : ℂ) • Θ‖ :=
            norm_add_le _ _
          _ ≤ ‖(1 : Mat)‖ +
              ‖semicircleStieltjes (a : ℂ)‖ * ‖Θ‖ := by
            gcongr
          _ ≤ ‖(1 : Mat)‖ + ((1 : ℝ) / dK) * ‖Θ‖ := by
            gcongr
          _ ≤ R := by
            dsimp [R]
            have hm := mul_le_mul_of_nonneg_right h1le2 hTheta_nonneg
            have h2 : ((1 : ℝ) / dK) * ‖Θ‖ = ‖Θ‖ / dK := by ring
            have h3 : ((2 : ℝ) / dK) * ‖Θ‖ = 2 * ‖Θ‖ / dK := by ring
            linarith
      let Ball := Metric.closedBall (0 : Mat) R
      have hcompactBall : IsCompact Ball :=
        ProperSpace.isCompact_closedBall (0 : Mat) R
      haveI : CompactSpace Ball := isCompact_iff_compactSpace.mp hcompactBall
      have hdet_uc : UniformContinuous (fun X : Ball => X.1.det) :=
        CompactSpace.uniformContinuous_of_continuous
          (Continuous.matrix_det continuous_subtype_val)
      haveI : Nonempty K := hK_nonempty.to_subtype
      let a0 : K := Classical.arbitrary K
      have hbdd_Mdiff : BddAbove (Set.range (fun a : K =>
          ‖compressedResolvent u v ε n0 ω (a : ℂ) -
            semicircleStieltjes (a : ℂ) • (1 : Mat)‖)) := by
        refine ⟨(2 + ‖(1 : Mat)‖) / dK, ?_⟩
        rintro _ ⟨a, rfl⟩
        have hM := (hres n0 le_rfl).2.1 (a : ℂ) a.2
        have hscb := hsc_bound (a : ℂ) a.2
        have hsm := norm_smul_le (semicircleStieltjes (a : ℂ)) (1 : Mat)
        have hFb : ‖semicircleStieltjes (a : ℂ) • (1 : Mat)‖ ≤
            ((1 : ℝ) / dK) * ‖(1 : Mat)‖ :=
          le_trans hsm (mul_le_mul_of_nonneg_right hscb (norm_nonneg _))
        have htri := norm_sub_le
          (compressedResolvent u v ε n0 ω (a : ℂ))
          (semicircleStieltjes (a : ℂ) • (1 : Mat))
        have heq : ((2 : ℝ) / dK) + ((1 : ℝ) / dK) * ‖(1 : Mat)‖ =
            (2 + ‖(1 : Mat)‖) / dK := by ring
        calc
          ‖compressedResolvent u v ε n0 ω (a : ℂ) -
              semicircleStieltjes (a : ℂ) • (1 : Mat)‖ ≤
              ‖compressedResolvent u v ε n0 ω (a : ℂ)‖ +
                ‖semicircleStieltjes (a : ℂ) • (1 : Mat)‖ := htri
          _ ≤ ((2 : ℝ) / dK) + ((1 : ℝ) / dK) * ‖(1 : Mat)‖ :=
            add_le_add hM hFb
          _ = (2 + ‖(1 : Mat)‖) / dK := heq
      rw [Metric.tendsto_atTop]
      intro eps heps
      have hδpos : 0 < eps / 2 := by linarith
      obtain ⟨η, hηpos, hη⟩ :=
        Metric.uniformContinuous_iff.mp hdet_uc (eps / 2) hδpos
      let C : ℝ := ‖Θ‖ + 1
      have hCpos : 0 < C := by
        dsimp [C]
        linarith [norm_nonneg Θ]
      have hsmall : 0 < η / C := div_pos hηpos hCpos
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp huniform (η / C) hsmall
      refine ⟨max n0 N, ?_⟩
      intro n hn
      have hn0 : n0 ≤ n := le_trans (le_max_left _ _) hn
      have hnN : N ≤ n := le_trans (le_max_right _ _) hn
      have hdist_sup := hN n hnN
      have hbdd_n : BddAbove (Set.range (fun a : K =>
          ‖compressedResolvent u v ε n ω (a : ℂ) -
            semicircleStieltjes (a : ℂ) • (1 : Mat)‖)) := by
        refine ⟨(2 + ‖(1 : Mat)‖) / dK, ?_⟩
        rintro _ ⟨a, rfl⟩
        have hM := (hres n hn0).2.1 (a : ℂ) a.2
        have hscb := hsc_bound (a : ℂ) a.2
        have hsm := norm_smul_le (semicircleStieltjes (a : ℂ)) (1 : Mat)
        have hFb : ‖semicircleStieltjes (a : ℂ) • (1 : Mat)‖ ≤
            ((1 : ℝ) / dK) * ‖(1 : Mat)‖ :=
          le_trans hsm (mul_le_mul_of_nonneg_right hscb (norm_nonneg _))
        have htri := norm_sub_le
          (compressedResolvent u v ε n ω (a : ℂ))
          (semicircleStieltjes (a : ℂ) • (1 : Mat))
        have heq : ((2 : ℝ) / dK) + ((1 : ℝ) / dK) * ‖(1 : Mat)‖ =
            (2 + ‖(1 : Mat)‖) / dK := by ring
        calc
          ‖compressedResolvent u v ε n ω (a : ℂ) -
              semicircleStieltjes (a : ℂ) • (1 : Mat)‖ ≤
              ‖compressedResolvent u v ε n ω (a : ℂ)‖ +
                ‖semicircleStieltjes (a : ℂ) • (1 : Mat)‖ := htri
          _ ≤ ((2 : ℝ) / dK) + ((1 : ℝ) / dK) * ‖(1 : Mat)‖ :=
            add_le_add hM hFb
          _ = (2 + ‖(1 : Mat)‖) / dK := heq
      have hsup_nonneg : 0 ≤ (⨆ a : K,
          ‖compressedResolvent u v ε n ω (a : ℂ) -
            semicircleStieltjes (a : ℂ) • (1 : Mat)‖) :=
        le_trans (norm_nonneg _) (le_ciSup hbdd_n a0)
      have hsup_lt : (⨆ a : K,
          ‖compressedResolvent u v ε n ω (a : ℂ) -
            semicircleStieltjes (a : ℂ) • (1 : Mat)‖) < η / C := by
        simpa [Real.dist_eq, abs_of_nonneg hsup_nonneg] using hdist_sup
      have hpoint_lt : ∀ a : K,
          ‖compressedResolvent u v ε n ω (a : ℂ) -
              semicircleStieltjes (a : ℂ) • (1 : Mat)‖ < η / C :=
        fun a => lt_of_le_of_lt (le_ciSup hbdd_n a) hsup_lt
      have hdet_pt : ∀ a : K,
          ‖(A n a).det - (B a).det‖ ≤ eps / 2 := by
        intro a
        have hAB_lt : ‖A n a - B a‖ < η := by
          have hb := hAB_bound n hn0 a
          have hle_mul : ‖Θ‖ * ‖compressedResolvent u v ε n ω (a : ℂ) -
              semicircleStieltjes (a : ℂ) • (1 : Mat)‖ ≤
              ‖Θ‖ * (η / C) :=
            mul_le_mul_of_nonneg_left (le_of_lt (hpoint_lt a)) (norm_nonneg Θ)
          have hlt2 : ‖Θ‖ * (η / C) < η := by
            have hθC : ‖Θ‖ < C := by
              dsimp [C]
              linarith
            have hm := mul_lt_mul_of_pos_right hθC hsmall
            simpa [mul_div_cancel₀ _ (ne_of_gt hCpos)] using hm
          exact lt_of_le_of_lt hb (lt_of_le_of_lt hle_mul hlt2)
        let x : Ball := ⟨A n a, hA_mem n hn0 a⟩
        let y : Ball := ⟨B a, hB_mem a⟩
        have hxy : dist x y < η := by
          rw [Subtype.dist_eq, dist_eq_norm]
          exact hAB_lt
        have hd := hη hxy
        rw [dist_eq_norm] at hd
        exact le_of_lt hd
      have hsup_det_le : (⨆ a : K,
          ‖(A n a).det - (B a).det‖) ≤ eps / 2 := by
        exact ciSup_le hdet_pt
      have hbdd_det : BddAbove (Set.range (fun a : K =>
          ‖(A n a).det - (B a).det‖)) := by
        refine ⟨eps / 2, ?_⟩
        rintro _ ⟨a, rfl⟩
        exact hdet_pt a
      have hsup_det_nonneg : 0 ≤ (⨆ a : K,
          ‖(A n a).det - (B a).det‖) :=
        le_trans (norm_nonneg _) (le_ciSup hbdd_det a0)
      change |(⨆ a : K, ‖(A n a).det - (B a).det‖) - 0| < eps
      rw [sub_zero, abs_of_nonneg hsup_det_nonneg]
      linarith
  /- @proof-region region.root.b719fd17042d end -/

end Statlib.Imported

