import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v

set_option autoImplicit false in
theorem weighted_laplacian_uniform_smoothing_018492a9 : ∀ (r : ℕ) (hr : 1 ≤ r)
    (V f : EuclideanSpace ℝ (Fin r) → ℝ)
    (hV : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) V)
    (hf : ContDiff ℝ 2 f) (hf_compact : HasCompactSupport f)
    (delta : ℝ) (hdelta : 0 < delta),
    let L : (EuclideanSpace ℝ (Fin r) → ℝ) → EuclideanSpace ℝ (Fin r) → ℝ :=
      fun u y => Laplacian.laplacian u y - inner ℝ (gradient V y) (gradient u y)
    ∃ g : EuclideanSpace ℝ (Fin r) → ℝ,
      ContDiff ℝ ((⊤ : ENat) : WithTop ENat) g ∧ HasCompactSupport g ∧
      ∀ y : EuclideanSpace ℝ (Fin r), |L g y - L f y| ≤ delta := by
  /- @proof-region region.target-node.session.3768ac4b71e2aa39 begin -/
  intro r hr V f hV hf hf_compact delta hdelta L
  let E := EuclideanSpace ℝ (Fin r)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hf2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv (by norm_num)
  have hgdef (u : E → ℝ) (x : E) :
      gradient u x = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u x) := rfl
  let b := stdOrthonormalBasis ℝ E
  have hlap (u : E → ℝ) (x : E) : Laplacian.laplacian u x =
      ∑ i, fderiv ℝ (fderiv ℝ u) x (b i) (b i) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedFDeriv_two_apply]
    rfl
  have hvanish (u : E → ℝ) (x : E) (hx : x ∉ tsupport u) : L u x = 0 := by
    have hd : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
        (v : E → F), x ∉ tsupport v → fderiv ℝ v x = 0 := by
      intro F _ _ v hv
      by_contra hn
      exact hv (tsupport_fderiv_subset ℝ (subset_closure hn))
    have hx' : x ∉ tsupport (fderiv ℝ u) :=
      fun h => hx (tsupport_fderiv_subset ℝ h)
    change Laplacian.laplacian u x - inner ℝ (gradient V x) (gradient u x) = 0
    rw [hlap, hgdef u x, hd _ u hx, hd _ _ hx']
    simp
  have hbound (K : Set E) (hK : IsCompact K) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖gradient V x‖ ≤ M := by
    have hcont : Continuous (gradient V) := by
      change Continuous ((InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ V)
      exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (hV.continuous_fderiv (by simp))
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun x hx => (hM x hx).trans (le_max_left _ _)⟩
  let K : Set E := (fun p : E × E => p.1 + p.2) ''
    (Metric.closedBall (0 : E) 1 ×ˢ tsupport f)
  have hK : IsCompact K :=
    ((ProperSpace.isCompact_closedBall (0 : E) 1).prod hf_compact).image
      (continuous_fst.add continuous_snd)
  have happrox : ∀ ε : ℝ, 0 < ε → ∃ g : E → ℝ,
      ContDiff ℝ ((⊤ : ENat) : WithTop ENat) g ∧
      tsupport g ⊆ K ∧
      (∀ x, ‖fderiv ℝ g x - fderiv ℝ f x‖ ≤ ε) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ f) x‖ ≤ ε) := by
    intro ε hε
    have hc₁ : HasCompactSupport (fderiv ℝ f) := hf_compact.fderiv ℝ
    have hc₂ : HasCompactSupport (fderiv ℝ (fderiv ℝ f)) := hc₁.fderiv ℝ
    obtain ⟨a₁, ha₁, hu₁⟩ :=
      Metric.uniformContinuous_iff.mp (hc₁.uniformContinuous_of_continuous hf1.continuous) ε hε
    let D := E →L[ℝ] ℝ
    let H := E →L[ℝ] D
    have huc₂ : UniformContinuous (fderiv ℝ (fderiv ℝ f) : E → H) :=
      hc₂.uniformContinuous_of_continuous hf2
    obtain ⟨a₂, ha₂, hu₂⟩ :=
      (Metric.uniformContinuous_iff (f := (fderiv ℝ (fderiv ℝ f) : E → H))).mp huc₂ ε hε
    let a := min 1 (min a₁ a₂)
    have ha : 0 < a := lt_min (by norm_num) (lt_min ha₁ ha₂)
    let φ : ContDiffBump (0 : E) :=
      { rIn := a / 2, rOut := a, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
    let k : E → ℝ := φ.normed volume
    have hk : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) k := φ.contDiff_normed
    have hkc : HasCompactSupport k := φ.hasCompactSupport_normed
    have hki : Integrable k volume := hk.continuous.integrable_of_hasCompactSupport hkc
    have hks : Function.support k = Metric.ball (0 : E) a := φ.support_normed_eq
    let g : E → ℝ := convolution k f (ContinuousLinearMap.lsmul ℝ ℝ) volume
    have hg : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) g :=
      hkc.contDiff_convolution_left _ hk
        (hf.continuous.integrable_of_hasCompactSupport hf_compact).locallyIntegrable
    have hgK : tsupport g ⊆ K := by
      apply closure_minimal _ hK.isClosed
      intro x hx
      obtain ⟨t, ht, z, hz, htz⟩ := Set.mem_add.mp (support_convolution_subset _ hx)
      rw [hks] at ht
      refine ⟨(t, z), ⟨?_, subset_closure hz⟩, htz⟩
      exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp ht).le.trans (min_le_left _ _))
    let S (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
        ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
    have hpre (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
        ContinuousLinearMap.precompR E (S F) = S (E →L[ℝ] F) := by
      apply ContinuousLinearMap.ext
      intro t
      apply ContinuousLinearMap.ext
      intro A
      apply ContinuousLinearMap.ext
      intro x
      rfl
    have hd (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
        (u : E → F) (hu : ContDiff ℝ 1 u) (huc : HasCompactSupport u) :
        fderiv ℝ (convolution k u (S F) volume) =
          convolution k (fderiv ℝ u) (S (E →L[ℝ] F)) volume := by
      funext x
      rw [← hpre F]
      exact (huc.hasFDerivAt_convolution_right (S F) hki.locallyIntegrable hu x).fderiv
    have hg₁ : fderiv ℝ g = convolution k (fderiv ℝ f) (S D) volume :=
      hd ℝ f (hf.of_le (by norm_num)) hf_compact
    have hg₂ : fderiv ℝ (fderiv ℝ g) = convolution k (fderiv ℝ (fderiv ℝ f)) (S H) volume := by
      rw [hg₁]
      exact hd D (fderiv ℝ f) hf1 hc₁
    have hmass : ∫ t, k t = 1 := φ.integral_normed
    have havg (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        (u : E → F) (hu : Continuous u)
        (hsmall : ∀ x t : E, dist t 0 < a → ‖u (x - t) - u x‖ ≤ ε) (x : E) :
        ‖convolution k u (S F) volume x - u x‖ ≤ ε := by
      have hshift : Continuous (fun t : E => u (x - t)) :=
        hu.comp (continuous_const.sub continuous_id)
      have hi₁ : Integrable (fun t => k t • u (x - t)) volume :=
        (hk.continuous.smul hshift).integrable_of_hasCompactSupport hkc.smul_right
      have hi₂ : Integrable (fun t => k t • u x) volume :=
        (hk.continuous.smul continuous_const).integrable_of_hasCompactSupport hkc.smul_right
      have heq : (∫ t, k t • u x) = u x := by
        rw [integral_smul_const k, hmass, one_smul]
      change ‖(∫ t, k t • u (x - t)) - u x‖ ≤ ε
      rw [← heq, ← integral_sub hi₁ hi₂]
      calc
        _ ≤ ∫ t, k t * ε := by
          apply norm_integral_le_of_norm_le (hki.mul_const ε)
          filter_upwards with t
          by_cases ht : t ∈ Function.support k
          · have ht' : dist t 0 < a := Metric.mem_ball.mp (hks ▸ ht)
            rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed t)]
            exact mul_le_mul_of_nonneg_left (hsmall x t ht') (φ.nonneg_normed t)
          · have ht' : k t = 0 := by simpa [Function.support] using ht
            simp [ht']
        _ = ε := by rw [integral_mul_const, hmass, one_mul]
    have hdist (x t : E) : dist (x - t) x = dist t 0 := by
      calc
        dist (x - t) x = dist (x - t) (x - 0) := by rw [sub_zero]
        _ = dist t 0 := dist_sub_left x t 0
    refine ⟨g, hg, hgK, ?_, ?_⟩
    · rw [hg₁]
      apply havg D _ hf1.continuous
      intro x t ht
      rw [← dist_eq_norm]
      apply (hu₁ _).le
      rw [hdist]
      exact ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · rw [hg₂]
      apply havg H _ hf2
      intro x t ht
      let u : E → H := fderiv ℝ (fderiv ℝ f)
      change ‖u (x - t) - u x‖ ≤ ε
      rw [← dist_eq_norm (u (x - t)) (u x)]
      apply (hu₂ _).le
      rw [hdist]
      exact ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨M, hM0, hM⟩ := hbound K hK
  let N : ℝ := Module.finrank ℝ E
  have hN : 0 ≤ N := by positivity
  let ε := delta / (1 + N + M)
  have hε : 0 < ε := div_pos hdelta (by linarith)
  obtain ⟨g, hg, hgK, hg1, hg2⟩ := happrox ε hε
  have hfK : tsupport f ⊆ K := by
    intro x hx
    exact ⟨(0, x), ⟨by simp [Metric.mem_closedBall], hx⟩, zero_add x⟩
  refine ⟨g, hg, hK.of_isClosed_subset isClosed_closure hgK, ?_⟩
  intro x
  by_cases hx : x ∈ K
  · have hgrad : ‖gradient g x - gradient f x‖ ≤ ε := by
      rw [hgdef, hgdef, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
      exact hg1 x
    have hdrift : ‖inner ℝ (gradient V x) (gradient g x) -
        inner ℝ (gradient V x) (gradient f x)‖ ≤ M * ε := by
      rw [← inner_sub_right]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (hM x hx) hgrad (norm_nonneg _) hM0)
    have htrace : ‖Laplacian.laplacian g x - Laplacian.laplacian f x‖ ≤ N * ε := by
      rw [hlap, hlap, ← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ i, ‖(fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ f) x) (b i) (b i)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _i : Fin (Module.finrank ℝ E), ε := by
          apply Finset.sum_le_sum
          intro i _
          let A := fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ f) x
          have h1 : ‖A (b i)‖ ≤ ‖A‖ := by
            calc
              _ ≤ ‖A‖ * ‖b i‖ := A.le_opNorm (b i)
              _ = _ := by rw [b.norm_eq_one, mul_one]
          have h2 : ‖A (b i) (b i)‖ ≤ ‖A (b i)‖ := by
            calc
              _ ≤ ‖A (b i)‖ * ‖b i‖ := (A (b i)).le_opNorm (b i)
              _ = _ := by rw [b.norm_eq_one, mul_one]
          exact h2.trans (h1.trans (hg2 x))
        _ = N * ε := by simp [N, nsmul_eq_mul]
    rw [← Real.norm_eq_abs]
    change ‖(Laplacian.laplacian g x - inner ℝ (gradient V x) (gradient g x)) -
      (Laplacian.laplacian f x - inner ℝ (gradient V x) (gradient f x))‖ ≤ delta
    rw [show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) by intros; ring]
    refine (norm_sub_le _ _).trans ((add_le_add htrace hdrift).trans ?_)
    have hεeq : (1 + N + M) * ε = delta := by
      dsimp [ε]
      field_simp
    linarith [mul_add ε (1 + N) M, mul_add ε 1 N, mul_comm ε (1 + N + M),
      mul_comm ε N, mul_comm ε M]
  · rw [hvanish g x (fun h => hx (hgK h)), hvanish f x (fun h => hx (hfK h))]
    simpa using hdelta.le
  /- @proof-region region.target-node.session.3768ac4b71e2aa39 end -/

end Statlib.Imported

