import Common
import UStat
import Bias

open MeasureTheory Measure ProbabilityTheory Filter Matrix
open scoped Topology BigOperators ENNReal NNReal Pointwise

namespace LocalPolyDensity

noncomputable section

set_option maxHeartbeats 1000000

/-! ### Independence of pairs of observations -/

lemma measurable_pair_obs (a b : ℕ) :
    Measurable (fun ω : SampleSpace => (obs a ω, obs b ω)) :=
  (measurable_obs a).prodMk (measurable_obs b)

lemma indepFun_pair_obs {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b c : ℕ}
    (hca : c ≠ a) (hcb : c ≠ b) :
    IndepFun (fun ω => (obs a ω, obs b ω)) (obs c) (sampleMeasure μ) := by
  let S : Finset ℕ := {a, b}
  have hc : c ∉ S := by
    simp [S, hca, hcb]
  let φ : (S → ℝ) → ℝ × ℝ := fun y =>
    (y ⟨a, by simp [S]⟩, y ⟨b, by simp [S]⟩)
  have hφ : Measurable φ :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have h := @DGP.indepFun_obs_finset_map_last μ _ S c hc _ _ φ hφ
  have hleft : (fun ω => φ (fun i : S => obs (i : ℕ) ω)) =
      fun ω => (obs a ω, obs b ω) := by
    funext ω
    rfl
  rw [hleft] at h
  exact h

lemma indepFun_pair_pair {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b c d : ℕ}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    IndepFun (fun ω => (obs a ω, obs b ω)) (fun ω => (obs c ω, obs d ω))
      (sampleMeasure μ) := by
  let S : Finset ℕ := {a, b}
  let T : Finset ℕ := {c, d}
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    simp only [S, T, Finset.mem_insert, Finset.mem_singleton] at hxS hxT
    rcases hxS with rfl | rfl <;> rcases hxT with h | h
    · exact hac h
    · exact had h
    · exact hbc h
    · exact hbd h
  let φ : (S → ℝ) → ℝ × ℝ := fun y =>
    (y ⟨a, by simp [S]⟩, y ⟨b, by simp [S]⟩)
  let ψ : (T → ℝ) → ℝ × ℝ := fun y =>
    (y ⟨c, by simp [T]⟩, y ⟨d, by simp [T]⟩)
  have hφ : Measurable φ :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hψ : Measurable ψ :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  letI := sampleMeasure_isProbability μ
  have h := (obs_iIndepFun μ).indepFun_finset S T hdisj measurable_obs
  have hcomp := h.comp hφ hψ
  have hleft : (fun ω => φ (fun i : S => obs (i : ℕ) ω)) =
      fun ω => (obs a ω, obs b ω) := by
    funext ω
    rfl
  have hright : (fun ω => ψ (fun i : T => obs (i : ℕ) ω)) =
      fun ω => (obs c ω, obs d ω) := by
    funext ω
    rfl
  simpa [Function.comp_def, hleft, hright] using hcomp

/-! ### General degenerate U-statistic variance formula -/

section GeneralUStat

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
variable {U : ℝ → ℝ → ℝ}

lemma integrable_pair_U
    (hU_meas : Measurable (Function.uncurry U))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t s, |U t s| ≤ C) (a b : ℕ) :
    Integrable (fun ω => U (obs a ω) (obs b ω)) (sampleMeasure μ) := by
  letI := sampleMeasure_isProbability μ
  have hmeas : Measurable (fun ω => U (obs a ω) (obs b ω)) :=
    hU_meas.comp (measurable_pair_obs a b)
  refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
  refine Eventually.of_forall ?_
  intro ω
  simpa [Real.norm_eq_abs] using hC (obs a ω) (obs b ω)

lemma integral_pair_U_zero
    (hU_meas : Measurable (Function.uncurry U))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t s, |U t s| ≤ C)
    (hU_second : ∀ t, ∫ s, U t s ∂μ = 0)
    {a b : ℕ} (hab : a ≠ b) :
    ∫ ω, U (obs a ω) (obs b ω) ∂(sampleMeasure μ) = 0 := by
  letI := sampleMeasure_isProbability μ
  let F : ℝ × ℝ → ℝ := fun p => U p.1 p.2
  have hF_meas : Measurable F := hU_meas
  have hF_int : Integrable F (μ.prod μ) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable C ?_
    exact Eventually.of_forall (fun p => by
      simpa [Real.norm_eq_abs, F] using hC p.1 p.2)
  have hmap := map_obs_pair_eq_prod μ hab
  calc
    ∫ ω, U (obs a ω) (obs b ω) ∂(sampleMeasure μ)
        = ∫ ω, F (obs a ω, obs b ω) ∂(sampleMeasure μ) := rfl
    _ = ∫ q, F q ∂((sampleMeasure μ).map (fun ω => (obs a ω, obs b ω))) :=
          (integral_map (measurable_pair_obs a b).aemeasurable hF_meas.aestronglyMeasurable).symm
    _ = ∫ q, F q ∂(μ.prod μ) := by rw [hmap]
    _ = ∫ t, ∫ s, F (t, s) ∂μ ∂μ := integral_prod F hF_int
    _ = ∫ t, ∫ s, U t s ∂μ ∂μ := rfl
    _ = 0 := by simp [hU_second]

lemma integral_pair_U_sq
    (hU_meas : Measurable (Function.uncurry U))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t s, |U t s| ≤ C)
    {a b : ℕ} (hab : a ≠ b) :
    ∫ ω, (U (obs a ω) (obs b ω)) ^ 2 ∂(sampleMeasure μ)
      = ∫ t, ∫ s, (U t s) ^ 2 ∂μ ∂μ := by
  letI := sampleMeasure_isProbability μ
  let F : ℝ × ℝ → ℝ := fun p => (U p.1 p.2) ^ 2
  have hF_meas : Measurable F := hU_meas.pow_const 2
  have hF_bound : ∀ p : ℝ × ℝ, |F p| ≤ C ^ 2 := by
    intro p
    dsimp [F]
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC p.1 p.2) 2
  have hF_int : Integrable F (μ.prod μ) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable (C ^ 2) (ae_of_all _ hF_bound)
  have hmap := map_obs_pair_eq_prod μ hab
  calc
    ∫ ω, (U (obs a ω) (obs b ω)) ^ 2 ∂(sampleMeasure μ)
        = ∫ ω, F (obs a ω, obs b ω) ∂(sampleMeasure μ) := rfl
    _ = ∫ q, F q ∂((sampleMeasure μ).map (fun ω => (obs a ω, obs b ω))) :=
          (integral_map (measurable_pair_obs a b).aemeasurable hF_meas.aestronglyMeasurable).symm
    _ = ∫ q, F q ∂(μ.prod μ) := by rw [hmap]
    _ = ∫ t, ∫ s, F (t, s) ∂μ ∂μ := integral_prod F hF_int
    _ = ∫ t, ∫ s, (U t s) ^ 2 ∂μ ∂μ := rfl

lemma integral_pair_U_mul_shared
    (hU_meas : Measurable (Function.uncurry U))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t s, |U t s| ≤ C)
    (hU_first : ∀ s, ∫ t, U t s ∂μ = 0)
    {x y s : ℕ} (hxy : x ≠ y) (hxs : x ≠ s) (hys : y ≠ s) :
    ∫ ω, U (obs x ω) (obs s ω) * U (obs y ω) (obs s ω) ∂(sampleMeasure μ) = 0 := by
  letI := sampleMeasure_isProbability μ
  have hYlaw : (sampleMeasure μ).map (fun ω => (obs x ω, obs y ω)) = μ.prod μ :=
    map_obs_pair_eq_prod μ hxy
  have hZlaw : (sampleMeasure μ).map (obs s) = μ := (obs_hasLaw μ s).map_eq
  have hYZ : (fun ω => (obs x ω, obs y ω)) ⟂ᵢ[sampleMeasure μ] obs s :=
    indepFun_pair_obs (μ := μ) hxs.symm hys.symm
  exact integral_mul_mul_eq_zero_of_indep_pair
    (measurable_pair_obs x y) (measurable_obs s) hYlaw hYZ hZlaw
    hU_meas ⟨C, hC⟩ hU_first

lemma integral_pair_U_mul_disjoint
    (hU_meas : Measurable (Function.uncurry U))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t s, |U t s| ≤ C)
    (hU_second : ∀ t, ∫ s, U t s ∂μ = 0)
    {a b c d : ℕ} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hab : a ≠ b) (hcd : c ≠ d) :
    ∫ ω, U (obs a ω) (obs b ω) * U (obs c ω) (obs d ω) ∂(sampleMeasure μ) = 0 := by
  letI := sampleMeasure_isProbability μ
  let Y : SampleSpace → ℝ × ℝ := fun ω => (obs a ω, obs b ω)
  let Z : SampleSpace → ℝ × ℝ := fun ω => (obs c ω, obs d ω)
  have hYZ : Y ⟂ᵢ[sampleMeasure μ] Z :=
    indepFun_pair_pair (μ := μ) hac had hbc hbd
  have hInt := hYZ.integral_fun_comp_mul_comp
    (measurable_pair_obs a b).aemeasurable (measurable_pair_obs c d).aemeasurable
    hU_meas.aestronglyMeasurable hU_meas.aestronglyMeasurable
  simp only [Y, Z, Function.uncurry] at hInt
  rw [integral_pair_U_zero (μ := μ) (U := U) hU_meas hC0 hC hU_second hab,
      integral_pair_U_zero (μ := μ) (U := U) hU_meas hC0 hC hU_second hcd, mul_zero] at hInt
  exact hInt

lemma integral_pair_U_mul_zero_of_ne
    (hU_meas : Measurable (Function.uncurry U))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t s, |U t s| ≤ C)
    (hU_symm : ∀ t s, U t s = U s t)
    (hU_first : ∀ s, ∫ t, U t s ∂μ = 0)
    (hU_second : ∀ t, ∫ s, U t s ∂μ = 0)
    {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (hne : (a, b) ≠ (c, d)) :
    ∫ ω, U (obs a ω) (obs b ω) * U (obs c ω) (obs d ω) ∂(sampleMeasure μ) = 0 := by
  by_cases hac : a = c
  · subst c
    have hbd : b ≠ d := by
      intro h
      exact hne (by simp [h])
    have hsymm : (fun ω => U (obs a ω) (obs b ω) * U (obs a ω) (obs d ω)) =
        fun ω => U (obs b ω) (obs a ω) * U (obs d ω) (obs a ω) := by
      funext ω
      rw [hU_symm (obs a ω) (obs b ω), hU_symm (obs a ω) (obs d ω)]
    rw [hsymm]
    exact integral_pair_U_mul_shared (μ := μ) (U := U) hU_meas hC0 hC hU_first
      hbd (ne_of_gt hab) (ne_of_gt hcd)
  · by_cases had : a = d
    · subst d
      have hbc : b ≠ c := by omega
      have hsymm : (fun ω => U (obs a ω) (obs b ω) * U (obs c ω) (obs a ω)) =
          fun ω => U (obs b ω) (obs a ω) * U (obs c ω) (obs a ω) := by
        funext ω
        rw [hU_symm (obs a ω) (obs b ω)]
      rw [hsymm]
      exact integral_pair_U_mul_shared (μ := μ) (U := U) hU_meas hC0 hC hU_first
        hbc (ne_of_gt hab) (ne_of_gt hcd).symm
    · by_cases hbc : b = c
      · subst c
        have had : a ≠ d := by omega
        have hsymm : (fun ω => U (obs a ω) (obs b ω) * U (obs b ω) (obs d ω)) =
            fun ω => U (obs a ω) (obs b ω) * U (obs d ω) (obs b ω) := by
          funext ω
          rw [hU_symm (obs b ω) (obs d ω)]
        rw [hsymm]
        exact integral_pair_U_mul_shared (μ := μ) (U := U) hU_meas hC0 hC hU_first
          had (ne_of_gt hab).symm (ne_of_lt hcd).symm
      · by_cases hbd : b = d
        · subst d
          have hac : a ≠ c := by
            intro h
            exact hne (by simp [h])
          have hsymm : (fun ω => U (obs a ω) (obs b ω) * U (obs c ω) (obs b ω)) =
              fun ω => U (obs a ω) (obs b ω) * U (obs c ω) (obs b ω) := rfl
          rw [hsymm]
          exact integral_pair_U_mul_shared (μ := μ) (U := U) hU_meas hC0 hC hU_first
            hac (ne_of_gt hab).symm (ne_of_lt hcd)
        · exact integral_pair_U_mul_disjoint (μ := μ) (U := U) hU_meas hC0 hC hU_second
            hac had hbc hbd (ne_of_lt hab) (ne_of_lt hcd)

def upperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)

lemma upperPairs_card_le_sq (n : ℕ) :
    ((upperPairs n).card : ℝ) ≤ (n : ℝ) ^ 2 := by
  have hle : (upperPairs n).card ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hcard : (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by
    simp [Finset.card_product]
  have hle' : (upperPairs n).card ≤ n * n := hle.trans_eq hcard
  have hleR : ((upperPairs n).card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
    exact_mod_cast hle'
  simpa [Nat.cast_mul, sq] using hleR

lemma integral_sum_U_sq
    (hU_meas : Measurable (Function.uncurry U))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t s, |U t s| ≤ C)
    (hU_symm : ∀ t s, U t s = U s t)
    (hU_first : ∀ s, ∫ t, U t s ∂μ = 0)
    (hU_second : ∀ t, ∫ s, U t s ∂μ = 0)
    (n : ℕ) :
    ∫ ω, (∑ p ∈ upperPairs n, U (obs p.1 ω) (obs p.2 ω)) ^ 2 ∂(sampleMeasure μ)
      = ((upperPairs n).card : ℝ) * ∫ t, ∫ s, (U t s) ^ 2 ∂μ ∂μ := by
  letI := sampleMeasure_isProbability μ
  classical
  let P := upperPairs n
  let W : Fin n × Fin n → SampleSpace → ℝ :=
    fun p ω => U (obs p.1 ω) (obs p.2 ω)
  have hpair_meas : ∀ p q, Measurable (fun ω => W p ω * W q ω) := by
    intro p q
    have hp : Measurable (fun ω => U (obs p.1 ω) (obs p.2 ω)) :=
      hU_meas.comp (measurable_pair_obs p.1 p.2)
    have hq : Measurable (fun ω => U (obs q.1 ω) (obs q.2 ω)) :=
      hU_meas.comp (measurable_pair_obs q.1 q.2)
    exact hp.mul hq
  have hpair_int : ∀ p q, Integrable (fun ω => W p ω * W q ω) (sampleMeasure μ) := by
    intro p q
    refine Integrable.of_bound (hpair_meas p q).aestronglyMeasurable (C * C) ?_
    refine Eventually.of_forall ?_
    intro ω
    have hp := hC (obs (p.1 : ℕ) ω) (obs (p.2 : ℕ) ω)
    have hq := hC (obs (q.1 : ℕ) ω) (obs (q.2 : ℕ) ω)
    simp only [W, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hp hq (abs_nonneg _) (le_trans (abs_nonneg _) hp)
  have hsq : (fun ω => (∑ p ∈ P, W p ω) ^ 2) =
      fun ω => ∑ p ∈ P, ∑ q ∈ P, W p ω * W q ω := by
    funext ω
    rw [sq, Finset.sum_mul_sum]
  rw [hsq]
  have hinner_int : ∀ p, Integrable (fun ω => ∑ q ∈ P, W p ω * W q ω) (sampleMeasure μ) := by
    intro p
    exact integrable_finset_sum _ (fun q _ => hpair_int p q)
  rw [integral_finset_sum P (fun p _ => hinner_int p)]
  have hterm : ∀ p ∈ P,
      (∫ ω, ∑ q ∈ P, W p ω * W q ω ∂(sampleMeasure μ))
        = ∫ t, ∫ s, (U t s) ^ 2 ∂μ ∂μ := by
    intro p hp
    rw [integral_finset_sum P (fun q _ => hpair_int p q)]
    rw [← Finset.add_sum_erase P (fun q => ∫ ω, W p ω * W q ω ∂(sampleMeasure μ)) hp]
    have hp_lt : p.1 < p.2 := by simpa [P, upperPairs] using hp
    have hdiag : (∫ ω, W p ω * W p ω ∂(sampleMeasure μ))
        = ∫ t, ∫ s, (U t s) ^ 2 ∂μ ∂μ := by
      have hfun : (fun ω => W p ω * W p ω) = fun ω => (U (obs p.1 ω) (obs p.2 ω)) ^ 2 := by
        funext ω
        simp [W, sq]
      rw [hfun]
      exact integral_pair_U_sq (μ := μ) (U := U) hU_meas hC0 hC (ne_of_lt hp_lt)
    rw [hdiag]
    have hoff : ∑ q ∈ P.erase p, (∫ ω, W p ω * W q ω ∂(sampleMeasure μ)) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
      have hqP : q ∈ P := (Finset.mem_erase.mp hq).2
      have hq_lt : q.1 < q.2 := by simpa [P, upperPairs] using hqP
      have hne : ((p.1 : ℕ), (p.2 : ℕ)) ≠ ((q.1 : ℕ), (q.2 : ℕ)) := by
        intro h
        exact hqp (Prod.ext (Fin.ext (congrArg Prod.fst h).symm)
          (Fin.ext (congrArg Prod.snd h).symm))
      have hval : (∫ ω, W p ω * W q ω ∂(sampleMeasure μ)) =
          ∫ ω, U (obs p.1 ω) (obs p.2 ω) * U (obs q.1 ω) (obs q.2 ω)
            ∂(sampleMeasure μ) := rfl
      rw [hval]
      exact integral_pair_U_mul_zero_of_ne (μ := μ) (U := U) hU_meas hC0 hC
        hU_symm hU_first hU_second hp_lt hq_lt hne
    rw [hoff, add_zero]
  calc
    ∑ p ∈ P, (∫ ω, ∑ q ∈ P, W p ω * W q ω ∂(sampleMeasure μ))
        = ∑ p ∈ P, ∫ t, ∫ s, (U t s) ^ 2 ∂μ ∂μ :=
          Finset.sum_congr rfl hterm
    _ = (P.card : ℝ) * ∫ t, ∫ s, (U t s) ^ 2 ∂μ ∂μ := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((upperPairs n).card : ℝ) * ∫ t, ∫ s, (U t s) ^ 2 ∂μ ∂μ := rfl

end GeneralUStat

/-! ### The signed U-statistic kernel for the local polynomial estimator -/

namespace DGP

def uKernel {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x : ℝ) (pt : PointType) (c : ℝ) (h : ℝ)
    (k : Fin (p + 1)) (t s : ℝ) : ℝ :=
  offKernel d K x h k t s + offKernel d K x h k s t
    - linInfluence d K x pt c h k s - linInfluence d K x pt c h k t

lemma uKernel_symm {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x : ℝ) (pt : PointType) (c : ℝ) (h : ℝ)
    (k : Fin (p + 1)) (t s : ℝ) :
    uKernel d K x pt c h k t s = uKernel d K x pt c h k s t := by
  unfold uKernel
  ring

lemma measurable_uKernel {p : ℕ} (d : DGP p) (hk : Kernel) (x : ℝ) (pt : PointType) (c : ℝ)
    (h : ℝ) (k : Fin (p + 1)) :
    Measurable (Function.uncurry (uKernel d hk.K x pt c h k)) := by
  have hoff : Measurable (Function.uncurry (offKernel d hk.K x h k)) :=
    measurable_offKernel d hk x h k
  have hoff_swap : Measurable (fun z : ℝ × ℝ => offKernel d hk.K x h k z.2 z.1) :=
    hoff.comp measurable_swap
  have hL_first : Measurable (fun z : ℝ × ℝ => linInfluence d hk.K x pt c h k z.1) :=
    (d.linInfluence_measurable_coord hk x pt c h k).comp measurable_fst
  have hL_second : Measurable (fun z : ℝ × ℝ => linInfluence d hk.K x pt c h k z.2) :=
    (d.linInfluence_measurable_coord hk x pt c h k).comp measurable_snd
  change Measurable (fun z : ℝ × ℝ =>
    offKernel d hk.K x h k z.1 z.2 + offKernel d hk.K x h k z.2 z.1
      - linInfluence d hk.K x pt c h k z.2 - linInfluence d hk.K x pt c h k z.1)
  exact ((hoff.add hoff_swap).sub hL_second).sub hL_first

lemma abs_offKernel_le {p : ℕ} (d : DGP p) (hk : Kernel) (x h : ℝ) (hh : 0 < h)
    (k : Fin (p + 1)) {MK : ℝ} (hMK : ∀ u, |hk.K u| ≤ MK) (t s : ℝ) :
    |offKernel d hk.K x h k t s| ≤ MK / h := by
  let u := (t - x) / h
  have hF2 : d.F t ≤ 1 := d.F_le_one t
  have hF1 : 0 ≤ d.F t := d.F_nonneg t
  have hind : |((if s ≤ t then (1 : ℝ) else 0) - d.F t)| ≤ 1 := by
    by_cases hle : s ≤ t
    · simp only [hle, if_true]
      rw [abs_of_nonneg (sub_nonneg.mpr hF2)]
      linarith
    · have hzero : (if s ≤ t then (1 : ℝ) else 0) = 0 := by simp [hle]
      rw [hzero]
      have hle0 : 0 - d.F t ≤ 0 := by linarith
      rw [abs_of_nonpos hle0]
      linarith
  have hval : offKernel d hk.K x h k t s =
      (1 / h) * hk.K u * ((if s ≤ t then (1 : ℝ) else 0) - d.F t) * polyVec p u k := rfl
  rw [hval]
  by_cases hu : |u| ≤ 1
  · have hpoly : |polyVec p u k| ≤ 1 := polyVec_abs_le_one p (abs_le.mp hu) k
    have hcoef : |(1 : ℝ) / h| = 1 / h := abs_of_pos (by positivity)
    have hEq : |(1 / h) * hk.K u * ((if s ≤ t then (1 : ℝ) else 0) - d.F t) * polyVec p u k|
        = (1 / h) * |hk.K u| * |((if s ≤ t then (1 : ℝ) else 0) - d.F t)| * |polyVec p u k| := by
      simp only [abs_mul, hcoef]
    rw [hEq]
    calc
      (1 / h) * |hk.K u| * |((if s ≤ t then (1 : ℝ) else 0) - d.F t)| * |polyVec p u k|
          ≤ (1 / h) * |hk.K u| * |((if s ≤ t then (1 : ℝ) else 0) - d.F t)| * 1 := by
            gcongr
      _ ≤ (1 / h) * |hk.K u| * 1 * 1 := by gcongr
      _ ≤ (1 / h) * MK * 1 * 1 := by
            gcongr
            exact hMK u
      _ = MK / h := by ring
  · have hKzero : hk.K u = 0 := by
      apply hk.h_support
      have hnot : ¬ (-1 ≤ u ∧ u ≤ 1) := by
        intro hmem
        exact hu (abs_le.mpr hmem)
      simpa [not_le] using not_and_or.mp hnot
    rw [hKzero]
    simp
    exact div_nonneg ((abs_nonneg (hk.K 0)).trans (hMK 0)) hh.le

lemma integrable_offKernel_first {p : ℕ} (d : DGP p) (hk : Kernel) (x h : ℝ) (hh : 0 < h)
    (k : Fin (p + 1)) {MK : ℝ} (hMK : ∀ u, |hk.K u| ≤ MK) (s : ℝ) :
    Integrable (fun t => offKernel d hk.K x h k t s) (densityMeasure d.f) := by
  letI : IsProbabilityMeasure (densityMeasure d.f) := d.hprob
  have hmeas : Measurable (fun t => offKernel d hk.K x h k t s) :=
    (measurable_offKernel d hk x h k).comp (measurable_id.prodMk measurable_const)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (MK / h) ?_
  refine Eventually.of_forall ?_
  intro t
  simpa [Real.norm_eq_abs] using abs_offKernel_le d hk x h hh k hMK t s

lemma integrable_offKernel_second {p : ℕ} (d : DGP p) (hk : Kernel) (x h : ℝ) (hh : 0 < h)
    (k : Fin (p + 1)) {MK : ℝ} (hMK : ∀ u, |hk.K u| ≤ MK) (t : ℝ) :
    Integrable (fun s => offKernel d hk.K x h k t s) (densityMeasure d.f) := by
  letI : IsProbabilityMeasure (densityMeasure d.f) := d.hprob
  have hmeas : Measurable (fun s => offKernel d hk.K x h k t s) :=
    (measurable_offKernel d hk x h k).comp (measurable_const.prodMk measurable_id)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (MK / h) ?_
  refine Eventually.of_forall ?_
  intro s
  simpa [Real.norm_eq_abs] using abs_offKernel_le d hk x h hh k hMK t s

lemma integrable_offKernel_sq_first {p : ℕ} (d : DGP p) (hk : Kernel) (x h : ℝ) (hh : 0 < h)
    (k : Fin (p + 1)) {MK : ℝ} (hMK0 : 0 ≤ MK) (hMK : ∀ u, |hk.K u| ≤ MK) (s : ℝ) :
    Integrable (fun t => (offKernel d hk.K x h k t s) ^ 2) (densityMeasure d.f) := by
  letI : IsProbabilityMeasure (densityMeasure d.f) := d.hprob
  have hmeas : Measurable (fun t => (offKernel d hk.K x h k t s) ^ 2) :=
    ((measurable_offKernel d hk x h k).comp (measurable_id.prodMk measurable_const)).pow_const 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((MK / h) ^ 2) ?_
  refine Eventually.of_forall ?_
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_offKernel_le d hk x h hh k hMK t s) 2

lemma integrable_offKernel_sq_second {p : ℕ} (d : DGP p) (hk : Kernel) (x h : ℝ) (hh : 0 < h)
    (k : Fin (p + 1)) {MK : ℝ} (hMK0 : 0 ≤ MK) (hMK : ∀ u, |hk.K u| ≤ MK) (t : ℝ) :
    Integrable (fun s => (offKernel d hk.K x h k t s) ^ 2) (densityMeasure d.f) := by
  letI : IsProbabilityMeasure (densityMeasure d.f) := d.hprob
  have hmeas : Measurable (fun s => (offKernel d hk.K x h k t s) ^ 2) :=
    ((measurable_offKernel d hk x h k).comp (measurable_const.prodMk measurable_id)).pow_const 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((MK / h) ^ 2) ?_
  refine Eventually.of_forall ?_
  intro s
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_offKernel_le d hk x h hh k hMK t s) 2

lemma integrable_linInfluence {p : ℕ} (d : DGP p) (hk : Kernel) (x : ℝ) (pt : PointType) (c : ℝ)
    (h : ℝ) (k : Fin (p + 1)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ t, |linInfluence d hk.K x pt c h k t| ≤ C) :
    Integrable (fun t => linInfluence d hk.K x pt c h k t) (densityMeasure d.f) := by
  letI : IsProbabilityMeasure (densityMeasure d.f) := d.hprob
  have hmeas : Measurable (fun t => linInfluence d hk.K x pt c h k t) :=
    d.linInfluence_measurable_coord hk x pt c h k
  refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
  refine Eventually.of_forall ?_
  intro t
  simpa [Real.norm_eq_abs] using hC t

lemma integral_uKernel_first_zero {p : ℕ} (d : DGP p) (hk : Kernel) (x : ℝ) (pt : PointType)
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h : ℝ) (hh : 0 < h)
    (heval : EvaluationAt d pt c x h) (k : Fin (p + 1)) (s : ℝ) :
    (∫ t, uKernel d hk.K x pt c h k t s ∂(densityMeasure d.f)) = 0 := by
  letI : IsProbabilityMeasure (densityMeasure d.f) := d.hprob
  obtain ⟨MK, hMK0, hMK⟩ := hk.exists_abs_bound
  obtain ⟨CL, hCL0, hCL⟩ := d.exists_linInfluence_uniform_bound hk pt c hc0 hc1
  have hA : Integrable (fun t => offKernel d hk.K x h k t s) (densityMeasure d.f) :=
    integrable_offKernel_first d hk x h hh k hMK s
  have hB : Integrable (fun t => offKernel d hk.K x h k s t) (densityMeasure d.f) :=
    integrable_offKernel_second d hk x h hh k hMK s
  have hCs : Integrable (fun _ : ℝ => linInfluence d hk.K x pt c h k s) (densityMeasure d.f) :=
    integrable_const _
  have hCt : Integrable (fun t => linInfluence d hk.K x pt c h k t) (densityMeasure d.f) :=
    integrable_linInfluence d hk x pt c h k hCL0 (fun t => hCL x h k t)
  have hAB : Integrable (fun t =>
      offKernel d hk.K x h k t s + offKernel d hk.K x h k s t) (densityMeasure d.f) := by
    simpa only [Pi.add_apply] using hA.add hB
  have hABC : Integrable (fun t =>
      offKernel d hk.K x h k t s + offKernel d hk.K x h k s t
        - linInfluence d hk.K x pt c h k s) (densityMeasure d.f) := by
    simpa only [Pi.sub_apply] using hAB.sub hCs
  have hstep1 : (∫ t, uKernel d hk.K x pt c h k t s ∂(densityMeasure d.f)) =
      (∫ t, (offKernel d hk.K x h k t s + offKernel d hk.K x h k s t
        - linInfluence d hk.K x pt c h k s) ∂(densityMeasure d.f))
        - ∫ t, linInfluence d hk.K x pt c h k t ∂(densityMeasure d.f) := by
    simpa [uKernel] using integral_sub hABC hCt
  rw [hstep1, integral_sub hAB hCs, integral_add hA hB,
    integral_const, probReal_univ, one_smul,
    integral_offKernel_first_eq_linInfluence d hk pt c hc0 hc1 hh heval k s,
    integral_offKernel_second_zero d hk x h k s,
    d.linInfluence_mean_zero hk pt c hc0 hc1 x h k]
  ring

lemma integral_uKernel_second_zero {p : ℕ} (d : DGP p) (hk : Kernel) (x : ℝ) (pt : PointType)
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h : ℝ) (hh : 0 < h)
    (heval : EvaluationAt d pt c x h) (k : Fin (p + 1)) (t : ℝ) :
    (∫ s, uKernel d hk.K x pt c h k t s ∂(densityMeasure d.f)) = 0 := by
  letI : IsProbabilityMeasure (densityMeasure d.f) := d.hprob
  obtain ⟨MK, hMK0, hMK⟩ := hk.exists_abs_bound
  obtain ⟨CL, hCL0, hCL⟩ := d.exists_linInfluence_uniform_bound hk pt c hc0 hc1
  have hA : Integrable (fun s => offKernel d hk.K x h k t s) (densityMeasure d.f) :=
    integrable_offKernel_second d hk x h hh k hMK t
  have hB : Integrable (fun s => offKernel d hk.K x h k s t) (densityMeasure d.f) :=
    integrable_offKernel_first d hk x h hh k hMK t
  have hCs : Integrable (fun s => linInfluence d hk.K x pt c h k s) (densityMeasure d.f) :=
    integrable_linInfluence d hk x pt c h k hCL0 (fun u => hCL x h k u)
  have hCt : Integrable (fun _ : ℝ => linInfluence d hk.K x pt c h k t) (densityMeasure d.f) :=
    integrable_const _
  have hAB : Integrable (fun s =>
      offKernel d hk.K x h k t s + offKernel d hk.K x h k s t) (densityMeasure d.f) := by
    simpa only [Pi.add_apply] using hA.add hB
  have hABC : Integrable (fun s =>
      offKernel d hk.K x h k t s + offKernel d hk.K x h k s t
        - linInfluence d hk.K x pt c h k s) (densityMeasure d.f) := by
    simpa only [Pi.sub_apply] using hAB.sub hCs
  have hstep1 : (∫ s, uKernel d hk.K x pt c h k t s ∂(densityMeasure d.f)) =
      (∫ s, (offKernel d hk.K x h k t s + offKernel d hk.K x h k s t
        - linInfluence d hk.K x pt c h k s) ∂(densityMeasure d.f))
        - ∫ s, linInfluence d hk.K x pt c h k t ∂(densityMeasure d.f) := by
    simpa [uKernel] using integral_sub hABC hCt
  rw [hstep1, integral_sub hAB hCs, integral_add hA hB,
    integral_const, probReal_univ, one_smul,
    integral_offKernel_second_zero d hk x h k t,
    integral_offKernel_first_eq_linInfluence d hk pt c hc0 hc1 hh heval k t,
    d.linInfluence_mean_zero hk pt c hc0 hc1 x h k]
  ring

/-! ### Reindexing the degenerate U-statistic over unordered pairs -/

lemma sum_offdiag_eq_sum_upperPairs {n : ℕ} (G : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else G i j)
      = ∑ p ∈ upperPairs n, (G p.1 p.2 + G p.2 p.1) := by
  classical
  let U : Finset (Fin n × Fin n) := Finset.univ
  let A : Finset (Fin n × Fin n) := U.filter (fun p => p.1 < p.2)
  let B : Finset (Fin n × Fin n) := U.filter (fun p => p.2 < p.1)
  let D : Finset (Fin n × Fin n) := U.filter (fun p => p.1 ≠ p.2)
  have hA : A = upperPairs n := rfl
  have h₁ : (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else G i j)
      = ∑ p ∈ D, G p.1 p.2 := by
    have hprod : (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else G i j)
        = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
            if p.1 = p.2 then (0 : ℝ) else G p.1 p.2 := by
      rw [← Finset.sum_product' (Finset.univ : Finset (Fin n))
        (Finset.univ : Finset (Fin n)) (fun i j => if i = j then (0 : ℝ) else G i j)]
      simp
    have hDsum : (∑ p ∈ D, G p.1 p.2)
        = ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
            if p.1 = p.2 then (0 : ℝ) else G p.1 p.2 := by
      dsimp [D]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : p.1 = p.2 <;> simp [h]
    rw [hprod, hDsum]
  have hD : D = A ∪ B := by
    ext p
    simp only [D, A, B, U, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · intro hne
      exact lt_or_gt_of_ne hne
    · rintro (hlt | hgt)
      · exact ne_of_lt hlt
      · exact ne_of_gt hgt
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, U, Finset.mem_filter, Finset.mem_univ, true_and] at hpA hpB
    exact (lt_asymm hpA) hpB
  have hBsum : (∑ p ∈ B, G p.1 p.2) = ∑ p ∈ A, G p.2 p.1 := by
    refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [A, B, U, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro q hq
      refine ⟨q.swap, ?_, by simp⟩
      simp only [A, B, U, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
    · intro p _
      rfl
  rw [h₁, hD, Finset.sum_union hdisj, hBsum, Finset.sum_add_distrib]
  simp [A, hA]

lemma uStatResidual_eq_sum_uKernel {p : ℕ} (d : DGP p) (K : ℝ → ℝ) (x : ℝ)
    (pt : PointType) (c : ℝ) (n : ℕ) (h : ℝ) (ω : SampleSpace) (k : Fin (p + 1)) :
    uStatResidual d K x pt c n h ω k =
      ((n : ℝ)⁻¹) ^ 2 *
        ∑ q ∈ upperPairs n,
          uKernel d K x pt c h k (obs (q.1 : ℕ) ω) (obs (q.2 : ℕ) ω) := by
  classical
  unfold uStatResidual
  have hG : ∀ i j : Fin n,
      (if i = j then (0 : ℝ) else
        offPair d K x n h ω i j k - linInfluence d K x pt c h k (obs (j : ℕ) ω))
      = if i = j then 0 else
          (offKernel d K x h k (obs (i : ℕ) ω) (obs (j : ℕ) ω)
            - linInfluence d K x pt c h k (obs (j : ℕ) ω)) := by
    intro i j
    by_cases hij : i = j <;> simp [hij, offPair_eq_offKernel]
  simp_rw [hG]
  have hsum : (∑ i : Fin n, ∑ j : Fin n,
        if i = j then (0 : ℝ) else
          offKernel d K x h k (obs (i : ℕ) ω) (obs (j : ℕ) ω)
            - linInfluence d K x pt c h k (obs (j : ℕ) ω))
      = ∑ q ∈ upperPairs n,
          uKernel d K x pt c h k (obs (q.1 : ℕ) ω) (obs (q.2 : ℕ) ω) := by
    rw [sum_offdiag_eq_sum_upperPairs
      (fun i j : Fin n =>
        offKernel d K x h k (obs (i : ℕ) ω) (obs (j : ℕ) ω)
          - linInfluence d K x pt c h k (obs (j : ℕ) ω))]
    apply Finset.sum_congr rfl
    intro q _
    unfold uKernel
    ring
  rw [hsum]
  ring

/-! ### Bounds for the kernel coefficient and the U-statistic kernel -/

lemma integral_sq_offKernelCoeff_le {p : ℕ} (d : DGP p) (hk : Kernel) (x h : ℝ) (hh : 0 < h)
    (k : Fin (p + 1)) {MK Mf : ℝ} (hMK0 : 0 ≤ MK) (hMK : ∀ u, |hk.K u| ≤ MK)
    (hMf0 : 0 ≤ Mf) (hMf : ∀ t ∈ Set.Icc d.xL d.xU, d.f t ≤ Mf) :
    (∫ t, ((1 / h) * hk.K ((t - x) / h) * polyVec p ((t - x) / h) k) ^ 2
        ∂(densityMeasure d.f)) ≤ 2 * MK ^ 2 * Mf / h := by
  letI : IsProbabilityMeasure (densityMeasure d.f) := d.hprob
  let c : ℝ → ℝ := fun t => (1 / h) * hk.K ((t - x) / h) * polyVec p ((t - x) / h) k
  let M : ℝ := MK / h
  have hM0 : 0 ≤ M := div_nonneg hMK0 hh.le
  have hc_meas : Measurable c := by
    have hK : Measurable (fun t : ℝ => hk.K ((t - x) / h)) :=
      hk.measurable.comp ((measurable_id.sub measurable_const).div_const h)
    have hpoly : Measurable (fun t : ℝ => polyVec p ((t - x) / h) k) := by
      have hcont : Continuous (fun t : ℝ => polyVec p ((t - x) / h) k) := by
        simp only [polyVec]
        fun_prop
      exact hcont.measurable
    exact (measurable_const.mul hK).mul hpoly
  have hc_bound : ∀ t, |c t| ≤ M := by
    intro t
    by_cases hu : |(t - x) / h| ≤ 1
    · have hpoly : |polyVec p ((t - x) / h) k| ≤ 1 :=
        polyVec_abs_le_one p (abs_le.mp hu) k
      have hcoef : |(1 : ℝ) / h| = 1 / h := abs_of_pos (by positivity)
      simp only [c, abs_mul, hcoef]
      calc
        (1 / h) * |hk.K ((t - x) / h)| * |polyVec p ((t - x) / h) k|
            ≤ (1 / h) * MK * 1 := by gcongr; exact hMK _
        _ = M := by dsimp [M]; ring
    · have hKzero : hk.K ((t - x) / h) = 0 := by
        apply hk.h_support
        have hnot : ¬ (-1 ≤ (t - x) / h ∧ (t - x) / h ≤ 1) := by
          intro hmem
          exact hu (abs_le.mpr hmem)
        simpa [not_le] using not_and_or.mp hnot
      simp [c, hKzero, hM0]
  have hc2_int : Integrable (fun t => (c t) ^ 2) (densityMeasure d.f) := by
    refine Integrable.of_bound (hc_meas.pow_const 2).aestronglyMeasurable (M ^ 2) ?_
    refine Eventually.of_forall ?_
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc_bound t) 2
  let R : ℝ → ℝ := fun t => if |t - x| ≤ h then M ^ 2 else 0
  have hR_int : Integrable R (densityMeasure d.f) := by
    refine Integrable.of_bound ?_ (M ^ 2) ?_
    · exact (measurable_const.ite (by measurability) measurable_const).aestronglyMeasurable
    · filter_upwards with t
      by_cases ht : |t - x| ≤ h
      · simp [R, ht, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg M)]
      · simp [R, ht, Real.norm_eq_abs, sq_nonneg M]
  have hpoint : ∀ t, (c t) ^ 2 ≤ R t := by
    intro t
    by_cases ht : |t - x| ≤ h
    · have hu : |(t - x) / h| ≤ 1 := by
        rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
        simpa [abs_sub_comm] using ht
      have hM_sq : (c t) ^ 2 ≤ (MK / h) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc_bound t) 2
      simpa [R, ht, M] using hM_sq
    · have hgt : 1 < |(t - x) / h| := by
        rw [abs_div, abs_of_pos hh]
        rw [lt_div_iff₀ hh]
        simpa [abs_sub_comm] using lt_of_not_ge ht
      have hKzero : hk.K ((t - x) / h) = 0 := by
        apply hk.h_support
        rcases lt_abs.mp hgt with hpos | hneg
        · exact Or.inr hpos
        · exact Or.inl (by linarith)
      simp [c, hKzero, R, ht]
  have hmono : (∫ t, (c t) ^ 2 ∂(densityMeasure d.f)) ≤ ∫ t, R t ∂(densityMeasure d.f) :=
    integral_mono hc2_int hR_int hpoint
  have hR_eval : (∫ t, R t ∂(densityMeasure d.f)) =
      M ^ 2 * (∫ t, (if |t - x| ≤ h then (1 : ℝ) else 0) * d.f t ∂volume) := by
    rw [d.densityIntegral R]
    have hfun : (fun t : ℝ => d.f t * R t) =
        fun t => M ^ 2 * ((if |t - x| ≤ h then (1 : ℝ) else 0) * d.f t) := by
      funext t
      by_cases ht : |t - x| ≤ h <;> simp [R, ht] <;> ring
    rw [hfun, integral_const_mul]
  have hInd := d.integral_indicator_abs_le_mul_f (x := x) (h := h) hh.le hMf0 hMf
  calc
    (∫ t, ((1 / h) * hk.K ((t - x) / h) * polyVec p ((t - x) / h) k) ^ 2
        ∂(densityMeasure d.f))
        = ∫ t, (c t) ^ 2 ∂(densityMeasure d.f) := rfl
    _ ≤ ∫ t, R t ∂(densityMeasure d.f) := hmono
    _ = M ^ 2 * (∫ t, (if |t - x| ≤ h then (1 : ℝ) else 0) * d.f t ∂volume) := hR_eval
    _ ≤ M ^ 2 * (2 * Mf * h) := mul_le_mul_of_nonneg_left hInd (sq_nonneg M)
    _ = 2 * MK ^ 2 * Mf / h := by dsimp [M]; field_simp [hh.ne']

lemma integral_sq_offKernel_first_le {p : ℕ} (d : DGP p) (hk : Kernel) (x h : ℝ) (hh : 0 < h)
    (k : Fin (p + 1)) {MK Mf : ℝ} (hMK0 : 0 ≤ MK) (hMK : ∀ u, |hk.K u| ≤ MK)
    (hMf0 : 0 ≤ Mf) (hMf : ∀ t ∈ Set.Icc d.xL d.xU, d.f t ≤ Mf) :
    (∫ t, ∫ s, (offKernel d hk.K x h k t s) ^ 2
        ∂(densityMeasure d.f) ∂(densityMeasure d.f)) ≤ 2 * MK ^ 2 * Mf / h := by
  let μ := densityMeasure d.f
  letI : IsProbabilityMeasure μ := d.hprob
  let c : ℝ → ℝ := fun t => (1 / h) * hk.K ((t - x) / h) * polyVec p ((t - x) / h) k
  have hc_int := d.integral_sq_offKernelCoeff_le hk x h hh k hMK0 hMK hMf0 hMf
  have hc2_int : Integrable (fun t => (c t) ^ 2) μ := by
    have hc_meas : Measurable c := by
      have hK : Measurable (fun t : ℝ => hk.K ((t - x) / h)) :=
        hk.measurable.comp ((measurable_id.sub measurable_const).div_const h)
      have hpoly : Measurable (fun t : ℝ => polyVec p ((t - x) / h) k) := by
        have hcont : Continuous (fun t : ℝ => polyVec p ((t - x) / h) k) := by
          simp only [polyVec]
          fun_prop
        exact hcont.measurable
      exact (measurable_const.mul hK).mul hpoly
    have hbound : ∀ t, |c t| ≤ MK / h := by
      intro t
      by_cases hu : |(t - x) / h| ≤ 1
      · have hpoly : |polyVec p ((t - x) / h) k| ≤ 1 :=
          polyVec_abs_le_one p (abs_le.mp hu) k
        have hcoef : |(1 : ℝ) / h| = 1 / h := abs_of_pos (by positivity)
        simp only [c, abs_mul, hcoef]
        calc
          (1 / h) * |hk.K ((t - x) / h)| * |polyVec p ((t - x) / h) k|
              ≤ (1 / h) * MK * 1 := by gcongr; exact hMK _
          _ = MK / h := by ring
      · have hKzero : hk.K ((t - x) / h) = 0 := by
          apply hk.h_support
          have hnot : ¬ (-1 ≤ (t - x) / h ∧ (t - x) / h ≤ 1) := by
            intro hmem
            exact hu (abs_le.mpr hmem)
          simpa [not_le] using not_and_or.mp hnot
        simp [c, hKzero, div_nonneg hMK0 hh.le]
    refine Integrable.of_bound (hc_meas.pow_const 2).aestronglyMeasurable ((MK / h) ^ 2) ?_
    refine Eventually.of_forall ?_
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbound t) 2
  have hinner : ∀ t, (∫ s, (offKernel d hk.K x h k t s) ^ 2 ∂μ) ≤ (c t) ^ 2 := by
    intro t
    have hmeas_off : Measurable (fun s : ℝ => offKernel d hk.K x h k t s) :=
      (measurable_offKernel d hk x h k).comp (measurable_const.prodMk measurable_id)
    have hdelta : ∀ s : ℝ,
        ((if s ≤ t then (1 : ℝ) else 0) - d.F t) ^ 2 ≤ 1 := by
      intro s
      have hF0 := d.F_nonneg t
      have hF1 := d.F_le_one t
      by_cases hst : s ≤ t
      · simp only [hst, if_true]
        have h0 : 0 ≤ 1 - d.F t := by linarith
        nlinarith
      · simp only [hst, if_false]
        nlinarith [sq_nonneg (d.F t)]
    have hfun_eq : ∀ s, offKernel d hk.K x h k t s =
        c t * (((if s ≤ t then (1 : ℝ) else 0) - d.F t)) := by
      intro s
      simp only [offKernel, c]
      ring
    have hbound : ∀ s, (offKernel d hk.K x h k t s) ^ 2 ≤ (c t) ^ 2 := by
      intro s
      rw [hfun_eq s, mul_pow]
      have hsq0 : 0 ≤ (c t) ^ 2 := sq_nonneg _
      exact mul_le_of_le_one_right hsq0 (hdelta s)
    have hL_int : Integrable (fun s => (offKernel d hk.K x h k t s) ^ 2) μ := by
      refine Integrable.of_bound (hmeas_off.pow_const 2).aestronglyMeasurable ((c t) ^ 2) ?_
      refine Eventually.of_forall ?_
      intro s
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hbound s
    have hR_int : Integrable (fun _ : ℝ => (c t) ^ 2) μ := integrable_const _
    calc
      (∫ s, (offKernel d hk.K x h k t s) ^ 2 ∂μ) ≤ ∫ _ : ℝ, (c t) ^ 2 ∂μ :=
        integral_mono hL_int hR_int hbound
      _ = (c t) ^ 2 := by simp
  have hmeas_int : Measurable (fun t => ∫ s, (offKernel d hk.K x h k t s) ^ 2 ∂μ) := by
    have hjoint : Measurable (Function.uncurry (fun t s : ℝ => (offKernel d hk.K x h k t s) ^ 2)) :=
      (measurable_offKernel d hk x h k).pow_const 2
    have hsm : StronglyMeasurable (Function.uncurry (fun t s : ℝ => (offKernel d hk.K x h k t s) ^ 2)) :=
      hjoint.stronglyMeasurable
    exact (hsm.integral_prod_right' (ν := μ)).measurable
  have hinner_int : Integrable (fun t => ∫ s, (offKernel d hk.K x h k t s) ^ 2 ∂μ) μ := by
    refine hc2_int.mono' hmeas_int.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
    exact hinner t
  calc
    (∫ t, ∫ s, (offKernel d hk.K x h k t s) ^ 2 ∂μ ∂μ)
        ≤ ∫ t, (c t) ^ 2 ∂μ := integral_mono hinner_int hc2_int hinner
    _ ≤ 2 * MK ^ 2 * Mf / h := hc_int

lemma integral_sq_offKernel_second_le {p : ℕ} (d : DGP p) (hk : Kernel) (x h : ℝ) (hh : 0 < h)
    (k : Fin (p + 1)) {MK Mf : ℝ} (hMK0 : 0 ≤ MK) (hMK : ∀ u, |hk.K u| ≤ MK)
    (hMf0 : 0 ≤ Mf) (hMf : ∀ t ∈ Set.Icc d.xL d.xU, d.f t ≤ Mf) :
    (∫ t, ∫ s, (offKernel d hk.K x h k s t) ^ 2
        ∂(densityMeasure d.f) ∂(densityMeasure d.f)) ≤ 2 * MK ^ 2 * Mf / h := by
  let μ := densityMeasure d.f
  letI : IsProbabilityMeasure μ := d.hprob
  let c : ℝ → ℝ := fun s => (1 / h) * hk.K ((s - x) / h) * polyVec p ((s - x) / h) k
  let J : ℝ := ∫ s, (c s) ^ 2 ∂μ
  have hJ : J ≤ 2 * MK ^ 2 * Mf / h :=
    d.integral_sq_offKernelCoeff_le hk x h hh k hMK0 hMK hMf0 hMf
  have hJ0 : 0 ≤ J := integral_nonneg (fun _ => sq_nonneg _)
  have hinner : ∀ t, (∫ s, (offKernel d hk.K x h k s t) ^ 2 ∂μ) ≤ J := by
    intro t
    have hmeas_off : Measurable (fun s : ℝ => offKernel d hk.K x h k s t) :=
      (measurable_offKernel d hk x h k).comp (measurable_id.prodMk measurable_const)
    have hpoint : ∀ s, (offKernel d hk.K x h k s t) ^ 2 ≤ (c s) ^ 2 := by
      intro s
      have hF0 := d.F_nonneg s
      have hF1 := d.F_le_one s
      have hdelta : ((if t ≤ s then (1 : ℝ) else 0) - d.F s) ^ 2 ≤ 1 := by
        by_cases hts : t ≤ s
        · simp only [hts, if_true]
          have h0 : 0 ≤ 1 - d.F s := by linarith
          nlinarith
        · simp only [hts, if_false]
          nlinarith [sq_nonneg (d.F s)]
      have hfun_eq : offKernel d hk.K x h k s t =
          c s * (((if t ≤ s then (1 : ℝ) else 0) - d.F s)) := by
        simp only [offKernel, c]
        ring
      rw [hfun_eq, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) hdelta
    have hL_int : Integrable (fun s => (c s) ^ 2) μ := by
      have hc_meas : Measurable c := by
        have hK : Measurable (fun s : ℝ => hk.K ((s - x) / h)) :=
          hk.measurable.comp ((measurable_id.sub measurable_const).div_const h)
        have hpoly : Measurable (fun s : ℝ => polyVec p ((s - x) / h) k) := by
          have hcont : Continuous (fun s : ℝ => polyVec p ((s - x) / h) k) := by
            simp only [polyVec]
            fun_prop
          exact hcont.measurable
        exact (measurable_const.mul hK).mul hpoly
      have hbound : ∀ s, |c s| ≤ MK / h := by
        intro s
        by_cases hu : |(s - x) / h| ≤ 1
        · have hpoly : |polyVec p ((s - x) / h) k| ≤ 1 :=
            polyVec_abs_le_one p (abs_le.mp hu) k
          have hcoef : |(1 : ℝ) / h| = 1 / h := abs_of_pos (by positivity)
          simp only [c, abs_mul, hcoef]
          calc
            (1 / h) * |hk.K ((s - x) / h)| * |polyVec p ((s - x) / h) k|
                ≤ (1 / h) * MK * 1 := by gcongr; exact hMK _
            _ = MK / h := by ring
        · have hKzero : hk.K ((s - x) / h) = 0 := by
            apply hk.h_support
            have hnot : ¬ (-1 ≤ (s - x) / h ∧ (s - x) / h ≤ 1) := by
              intro hmem
              exact hu (abs_le.mpr hmem)
            simpa [not_le] using not_and_or.mp hnot
          simp [c, hKzero, div_nonneg hMK0 hh.le]
      refine Integrable.of_bound (hc_meas.pow_const 2).aestronglyMeasurable ((MK / h) ^ 2) ?_
      refine Eventually.of_forall ?_
      intro s
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound s) 2
    have hsq_int : Integrable (fun s => (offKernel d hk.K x h k s t) ^ 2) μ := by
      refine Integrable.of_bound (hmeas_off.pow_const 2).aestronglyMeasurable ((MK / h) ^ 2) ?_
      refine Eventually.of_forall ?_
      intro s
      have hoff := abs_offKernel_le d hk x h hh k hMK s t
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hoff 2).trans
        (pow_le_pow_left₀ (div_nonneg hMK0 hh.le) (by rfl) 2)
    calc
      (∫ s, (offKernel d hk.K x h k s t) ^ 2 ∂μ) ≤ ∫ s, (c s) ^ 2 ∂μ :=
        integral_mono hsq_int hL_int hpoint
      _ = J := rfl
  have hinner_meas : Measurable (fun t => ∫ s, (offKernel d hk.K x h k s t) ^ 2 ∂μ) := by
    have hjoint : Measurable (Function.uncurry (fun t s : ℝ => (offKernel d hk.K x h k s t) ^ 2)) := by
      have h := (measurable_offKernel d hk x h k).pow_const 2
      exact h.comp measurable_swap
    exact hjoint.stronglyMeasurable.integral_prod_right'.measurable
  have hinner_int : Integrable (fun t => ∫ s, (offKernel d hk.K x h k s t) ^ 2 ∂μ) μ := by
    refine Integrable.of_bound hinner_meas.aestronglyMeasurable J ?_
    refine Eventually.of_forall ?_
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
    exact hinner t
  calc
    (∫ t, ∫ s, (offKernel d hk.K x h k s t) ^ 2 ∂μ ∂μ)
        ≤ ∫ _ : ℝ, J ∂μ := integral_mono hinner_int (integrable_const J) hinner
    _ = J := by simp
    _ ≤ 2 * MK ^ 2 * Mf / h := hJ

lemma abs_uKernel_le {p : ℕ} (d : DGP p) (hk : Kernel) {x h : ℝ} (hh : 0 < h)
    (pt : PointType) (c : ℝ) (k : Fin (p + 1)) {MK CL : ℝ}
    (hMK : ∀ u, |hk.K u| ≤ MK)
    (hCL : ∀ t, |linInfluence d hk.K x pt c h k t| ≤ CL) (t s : ℝ) :
    |uKernel d hk.K x pt c h k t s| ≤ 2 * (MK / h) + 2 * CL := by
  have hA := abs_offKernel_le d hk x h hh k hMK t s
  have hB := abs_offKernel_le d hk x h hh k hMK s t
  have hC := hCL s
  have hD := hCL t
  unfold uKernel
  calc
    |offKernel d hk.K x h k t s + offKernel d hk.K x h k s t
        - linInfluence d hk.K x pt c h k s - linInfluence d hk.K x pt c h k t|
        ≤ |offKernel d hk.K x h k t s| + |offKernel d hk.K x h k s t|
          + |linInfluence d hk.K x pt c h k s| + |linInfluence d hk.K x pt c h k t| := by
          have h1 : |offKernel d hk.K x h k t s + offKernel d hk.K x h k s t
              - linInfluence d hk.K x pt c h k s - linInfluence d hk.K x pt c h k t| ≤
              |offKernel d hk.K x h k t s + offKernel d hk.K x h k s t
                - linInfluence d hk.K x pt c h k s| +
              |linInfluence d hk.K x pt c h k t| := abs_sub _ _
          have h2 : |offKernel d hk.K x h k t s + offKernel d hk.K x h k s t
              - linInfluence d hk.K x pt c h k s| ≤
              |offKernel d hk.K x h k t s + offKernel d hk.K x h k s t| +
              |linInfluence d hk.K x pt c h k s| := abs_sub _ _
          have h3 : |offKernel d hk.K x h k t s + offKernel d hk.K x h k s t| ≤
              |offKernel d hk.K x h k t s| + |offKernel d hk.K x h k s t| := abs_add_le _ _
          linarith
    _ ≤ MK / h + MK / h + CL + CL := by gcongr
    _ = 2 * (MK / h) + 2 * CL := by ring

lemma integral_sq_uKernel_le_of_bounds {p : ℕ} (d : DGP p) (hk : Kernel) {x h : ℝ}
    (hh : 0 < h) (hle : h ≤ 1) (pt : PointType) (c : ℝ) (k : Fin (p + 1))
    {MK Mf CL : ℝ}
    (hMK0 : 0 ≤ MK) (hMK : ∀ u, |hk.K u| ≤ MK)
    (hMf0 : 0 ≤ Mf) (hMf : ∀ t ∈ Set.Icc d.xL d.xU, d.f t ≤ Mf)
    (hCL : ∀ t, |linInfluence d hk.K x pt c h k t| ≤ CL) :
    (∫ t, ∫ s, (uKernel d hk.K x pt c h k t s) ^ 2
      ∂(densityMeasure d.f) ∂(densityMeasure d.f)) ≤
      4 * (2 * MK ^ 2 * Mf + 2 * MK ^ 2 * Mf + CL ^ 2 + CL ^ 2) / h := by
  let μ := densityMeasure d.f
  letI : IsProbabilityMeasure μ := d.hprob
  let Coff : ℝ := 2 * MK ^ 2 * Mf
  let L : ℝ → ℝ := fun t => linInfluence d hk.K x pt c h k t
  let I1 : ℝ → ℝ := fun t => ∫ s, (offKernel d hk.K x h k t s) ^ 2 ∂μ
  let I2 : ℝ → ℝ := fun t => ∫ s, (offKernel d hk.K x h k s t) ^ 2 ∂μ
  let J : ℝ := ∫ s, (L s) ^ 2 ∂μ
  have hIoff1 : (∫ t, I1 t ∂μ) ≤ Coff / h :=
    d.integral_sq_offKernel_first_le hk x h hh k hMK0 hMK hMf0 hMf
  have hIoff2 : (∫ t, I2 t ∂μ) ≤ Coff / h :=
    d.integral_sq_offKernel_second_le hk x h hh k hMK0 hMK hMf0 hMf
  have hL_meas : Measurable L := d.linInfluence_measurable_coord hk x pt c h k
  have hL2_int : Integrable (fun t => (L t) ^ 2) μ := by
    refine Integrable.of_bound (hL_meas.pow_const 2).aestronglyMeasurable (CL ^ 2) ?_
    refine Eventually.of_forall ?_
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hCL t) 2
  have hJ_le : J ≤ CL ^ 2 := by
    dsimp [J, L]
    calc
      (∫ s, (linInfluence d hk.K x pt c h k s) ^ 2 ∂μ)
          ≤ ∫ _ : ℝ, CL ^ 2 ∂μ := by
            apply integral_mono hL2_int (integrable_const _)
            intro s
            calc
              (linInfluence d hk.K x pt c h k s) ^ 2
                  = |linInfluence d hk.K x pt c h k s| ^ 2 := (sq_abs _).symm
              _ ≤ CL ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) (hCL s) 2
      _ = CL ^ 2 := by simp
  have hJ0 : 0 ≤ J := integral_nonneg (fun _ => sq_nonneg _)
  have hI1_meas : Measurable I1 := by
    have hj : Measurable (Function.uncurry
        (fun t s : ℝ => (offKernel d hk.K x h k t s) ^ 2)) :=
      (measurable_offKernel d hk x h k).pow_const 2
    exact hj.stronglyMeasurable.integral_prod_right'.measurable
  have hI2_meas : Measurable I2 := by
    have hj : Measurable (Function.uncurry
        (fun t s : ℝ => (offKernel d hk.K x h k s t) ^ 2)) :=
      ((measurable_offKernel d hk x h k).pow_const 2).comp measurable_swap
    exact hj.stronglyMeasurable.integral_prod_right'.measurable
  have hI1_int : Integrable I1 μ := by
    refine Integrable.of_bound hI1_meas.aestronglyMeasurable ((MK / h) ^ 2) ?_
    refine Eventually.of_forall ?_
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
    calc
      I1 t ≤ ∫ _ : ℝ, (MK / h) ^ 2 ∂μ := by
        apply integral_mono (integrable_offKernel_sq_second d hk x h hh k hMK0 hMK t)
          (integrable_const _)
        intro s
        calc
          (offKernel d hk.K x h k t s) ^ 2
              = |offKernel d hk.K x h k t s| ^ 2 := (sq_abs _).symm
          _ ≤ (MK / h) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _)
                (abs_offKernel_le d hk x h hh k hMK t s) 2
      _ = (MK / h) ^ 2 := by simp
  have hI2_int : Integrable I2 μ := by
    refine Integrable.of_bound hI2_meas.aestronglyMeasurable ((MK / h) ^ 2) ?_
    refine Eventually.of_forall ?_
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
    calc
      I2 t ≤ ∫ _ : ℝ, (MK / h) ^ 2 ∂μ := by
        apply integral_mono (integrable_offKernel_sq_first d hk x h hh k hMK0 hMK t)
          (integrable_const _)
        intro s
        calc
          (offKernel d hk.K x h k s t) ^ 2
              = |offKernel d hk.K x h k s t| ^ 2 := (sq_abs _).symm
          _ ≤ (MK / h) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _)
                (abs_offKernel_le d hk x h hh k hMK s t) 2
      _ = (MK / h) ^ 2 := by simp
  let R : ℝ → ℝ → ℝ := fun t s =>
    4 * ((offKernel d hk.K x h k t s) ^ 2 + (offKernel d hk.K x h k s t) ^ 2
      + (L s) ^ 2 + (L t) ^ 2)
  have hR_int : ∀ t, Integrable (fun s => R t s) μ := by
    intro t
    have hA := integrable_offKernel_sq_second d hk x h hh k hMK0 hMK t
    have hB := integrable_offKernel_sq_first d hk x h hh k hMK0 hMK t
    have hC : Integrable (fun s => (L s) ^ 2) μ := hL2_int
    have hD : Integrable (fun _ : ℝ => (L t) ^ 2) μ := integrable_const _
    dsimp [R]
    exact ((hA.add hB |>.add hC |>.add hD).const_mul 4)
  have hpoint : ∀ t s, (uKernel d hk.K x pt c h k t s) ^ 2 ≤ R t s := by
    intro t s
    let A := offKernel d hk.K x h k t s
    let B := offKernel d hk.K x h k s t
    let C := L s
    let D := L t
    have h1 : (A + B - C - D) ^ 2 ≤ 2 * ((A - C) ^ 2 + (B - D) ^ 2) := by
      nlinarith [sq_nonneg (A - C - (B - D))]
    have h2 : (A - C) ^ 2 ≤ 2 * (A ^ 2 + C ^ 2) := by
      nlinarith [sq_nonneg (A + C)]
    have h3 : (B - D) ^ 2 ≤ 2 * (B ^ 2 + D ^ 2) := by
      nlinarith [sq_nonneg (B + D)]
    have h4 : (A + B - C - D) ^ 2 ≤ 4 * (A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2) := by
      nlinarith
    simpa [uKernel, R, A, B, C, D, L] using h4
  have houter_int : Integrable (fun t => 4 * (I1 t + I2 t + J + (L t) ^ 2)) μ := by
    have hJc : Integrable (fun _ : ℝ => J) μ := integrable_const _
    exact ((hI1_int.add hI2_int |>.add hJc |>.add hL2_int).const_mul 4)
  have houter : (∫ t, ∫ s, (uKernel d hk.K x pt c h k t s) ^ 2 ∂μ ∂μ) ≤
      ∫ t, 4 * (I1 t + I2 t + J + (L t) ^ 2) ∂μ := by
    apply integral_mono_of_nonneg
    · exact Eventually.of_forall fun t => integral_nonneg (fun _ => sq_nonneg _)
    · exact houter_int
    · refine Eventually.of_forall ?_
      intro t
      have hinner := integral_mono_of_nonneg
        (μ := μ) (f := fun s => (uKernel d hk.K x pt c h k t s) ^ 2)
        (g := fun s => R t s)
        (Eventually.of_forall fun s => sq_nonneg _) (hR_int t)
        (Eventually.of_forall (hpoint t))
      have hA := integrable_offKernel_sq_second d hk x h hh k hMK0 hMK t
      have hB := integrable_offKernel_sq_first d hk x h hh k hMK0 hMK t
      have hC : Integrable (fun s => (L s) ^ 2) μ := hL2_int
      have hD : Integrable (fun _ : ℝ => (L t) ^ 2) μ := integrable_const _
      have hReval : (∫ s, R t s ∂μ) = 4 * (I1 t + I2 t + J + (L t) ^ 2) := by
        dsimp [R, I1, I2, J]
        have hAB : Integrable (fun s => (offKernel d hk.K x h k t s) ^ 2
            + (offKernel d hk.K x h k s t) ^ 2) μ := by
          simpa only [Pi.add_apply] using hA.add hB
        have hABC : Integrable (fun s => (offKernel d hk.K x h k t s) ^ 2
            + (offKernel d hk.K x h k s t) ^ 2 + (L s) ^ 2) μ := by
          simpa only [Pi.add_apply] using hAB.add hC
        rw [integral_const_mul,
          integral_add (f := fun s => (offKernel d hk.K x h k t s) ^ 2
              + (offKernel d hk.K x h k s t) ^ 2 + (L s) ^ 2)
            (g := fun _ => (L t) ^ 2) hABC hD,
          integral_add (f := fun s => (offKernel d hk.K x h k t s) ^ 2
              + (offKernel d hk.K x h k s t) ^ 2)
            (g := fun s => (L s) ^ 2) hAB hC,
          integral_add (f := fun s => (offKernel d hk.K x h k t s) ^ 2)
            (g := fun s => (offKernel d hk.K x h k s t) ^ 2) hA hB,
          integral_const]
        rw [probReal_univ, one_smul]
      exact hinner.trans_eq hReval
  have houter_eval : (∫ t, 4 * (I1 t + I2 t + J + (L t) ^ 2) ∂μ) =
      4 * ((∫ t, I1 t ∂μ) + (∫ t, I2 t ∂μ) + J + ∫ t, (L t) ^ 2 ∂μ) := by
    have hJc : Integrable (fun _ : ℝ => J) μ := integrable_const _
    have h12 : Integrable (fun t => I1 t + I2 t) μ := by
      simpa only [Pi.add_apply] using hI1_int.add hI2_int
    have h12J : Integrable (fun t => I1 t + I2 t + J) μ := by
      simpa only [Pi.add_apply] using h12.add hJc
    rw [integral_const_mul,
      integral_add (f := fun t => I1 t + I2 t + J) (g := fun t => (L t) ^ 2) h12J hL2_int,
      integral_add (f := fun t => I1 t + I2 t) (g := fun _ => J) h12 hJc,
      integral_add hI1_int hI2_int,
      integral_const]
    simp
  have hCL2_le : CL ^ 2 ≤ CL ^ 2 / h := by
    rw [le_div_iff₀ hh]
    nlinarith [sq_nonneg CL]
  calc
    (∫ t, ∫ s, (uKernel d hk.K x pt c h k t s) ^ 2 ∂μ ∂μ)
        ≤ ∫ t, 4 * (I1 t + I2 t + J + (L t) ^ 2) ∂μ := houter
    _ = 4 * ((∫ t, I1 t ∂μ) + (∫ t, I2 t ∂μ) + J + ∫ t, (L t) ^ 2 ∂μ) := houter_eval
    _ ≤ 4 * (Coff / h + Coff / h + CL ^ 2 / h + CL ^ 2 / h) := by
          have hJ' : J ≤ CL ^ 2 / h := hJ_le.trans hCL2_le
          have hL' : (∫ t, (L t) ^ 2 ∂μ) ≤ CL ^ 2 / h := by
            simpa [J] using hJ'
          gcongr
    _ = 4 * (2 * MK ^ 2 * Mf + 2 * MK ^ 2 * Mf + CL ^ 2 + CL ^ 2) / h := by
          dsimp [Coff]
          field_simp [hh.ne']

lemma integral_sq_uKernel_le {p : ℕ} (d : DGP p) (hk : Kernel) {x h : ℝ} (hh : 0 < h)
    (hle : h ≤ 1) (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (heval : EvaluationAt d pt c x h) (k : Fin (p + 1)) :
    ∃ Cu ≥ (0 : ℝ),
      (∫ t, ∫ s, (uKernel d hk.K x pt c h k t s) ^ 2
        ∂(densityMeasure d.f) ∂(densityMeasure d.f)) ≤ Cu / h := by
  obtain ⟨MK, hMK0, hMK⟩ := hk.exists_abs_bound
  obtain ⟨Mf, hMf0, hMf⟩ := d.exists_f_upper_bound
  obtain ⟨CL, _, hCL⟩ := d.exists_linInfluence_uniform_bound hk pt c hc0 hc1
  let Cu : ℝ := 4 * (2 * MK ^ 2 * Mf + 2 * MK ^ 2 * Mf + CL ^ 2 + CL ^ 2)
  have hCu0 : 0 ≤ Cu := by
    dsimp [Cu]
    have hMK2 : 0 ≤ MK ^ 2 := sq_nonneg _
    have hCL2 : 0 ≤ CL ^ 2 := sq_nonneg _
    have hprod : 0 ≤ MK ^ 2 * Mf := mul_nonneg hMK2 hMf0
    nlinarith
  refine ⟨Cu, hCu0, ?_⟩
  exact d.integral_sq_uKernel_le_of_bounds hk hh hle pt c k hMK0 hMK hMf0 hMf (hCL x h k)

lemma integral_sq_uKernel_le_uniform {p : ℕ} (d : DGP p) (hk : Kernel)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ Cu ≥ (0 : ℝ), ∀ (x h : ℝ), 0 < h → h ≤ 1 → ∀ (k : Fin (p + 1)),
      (∫ t, ∫ s, (uKernel d hk.K x pt c h k t s) ^ 2
        ∂(densityMeasure d.f) ∂(densityMeasure d.f)) ≤ Cu / h := by
  obtain ⟨MK, hMK0, hMK⟩ := hk.exists_abs_bound
  obtain ⟨Mf, hMf0, hMf⟩ := d.exists_f_upper_bound
  obtain ⟨CL, _, hCL⟩ := d.exists_linInfluence_uniform_bound hk pt c hc0 hc1
  let Cu : ℝ := 4 * (2 * MK ^ 2 * Mf + 2 * MK ^ 2 * Mf + CL ^ 2 + CL ^ 2)
  have hCu0 : 0 ≤ Cu := by
    dsimp [Cu]
    have hMK2 : 0 ≤ MK ^ 2 := sq_nonneg _
    have hCL2 : 0 ≤ CL ^ 2 := sq_nonneg _
    have hprod : 0 ≤ MK ^ 2 * Mf := mul_nonneg hMK2 hMf0
    nlinarith
  refine ⟨Cu, hCu0, ?_⟩
  intro x h hh hle k
  exact d.integral_sq_uKernel_le_of_bounds hk hh hle pt c k hMK0 hMK hMf0 hMf (hCL x h k)

/-! ### The `L²` bound and convergence in measure for the U-statistic residual -/

lemma measurable_uStatResidual {p : ℕ} (d : DGP p) (hk : Kernel) (x : ℝ) (pt : PointType)
    (c : ℝ) (n : ℕ) (h : ℝ) (k : Fin (p + 1)) :
    Measurable (fun ω : SampleSpace => uStatResidual d hk.K x pt c n h ω k) := by
  classical
  have hterm : ∀ i j : Fin n, Measurable (fun ω : SampleSpace =>
      if i = j then (0 : ℝ) else
        offPair d hk.K x n h ω i j k
          - linInfluence d hk.K x pt c h k (obs (j : ℕ) ω)) := by
    intro i j
    by_cases hij : i = j
    · simp [hij]
    · have hoff : Measurable (fun ω : SampleSpace =>
          offPair d hk.K x n h ω i j k) := by
        have h := (measurable_offKernel d hk x h k).comp
          (measurable_pair_obs (i : ℕ) (j : ℕ))
        simpa only [offPair_eq_offKernel] using h
      have hL : Measurable (fun ω : SampleSpace =>
          linInfluence d hk.K x pt c h k (obs (j : ℕ) ω)) :=
        (d.linInfluence_measurable_coord hk x pt c h k).comp (measurable_obs (j : ℕ))
      simp only [hij, if_false]
      exact hoff.sub hL
  have hinner : ∀ i : Fin n, Measurable (fun ω : SampleSpace =>
      ∑ j : Fin n, if i = j then (0 : ℝ) else
        offPair d hk.K x n h ω i j k
          - linInfluence d hk.K x pt c h k (obs (j : ℕ) ω)) := by
    intro i
    exact Finset.measurable_sum Finset.univ (fun j _ => hterm i j)
  have houter : Measurable (fun ω : SampleSpace =>
      ∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else
        offPair d hk.K x n h ω i j k
          - linInfluence d hk.K x pt c h k (obs (j : ℕ) ω)) :=
    Finset.measurable_sum Finset.univ (fun i _ => hinner i)
  simpa [uStatResidual] using houter.const_mul (((n : ℝ)⁻¹) * ((n : ℝ)⁻¹))

lemma integrable_uStatResidual_sq {p : ℕ} (d : DGP p) (hk : Kernel) {x h : ℝ} (hh : 0 < h)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) (k : Fin (p + 1)) :
    Integrable (fun ω => (uStatResidual d hk.K x pt c n h ω k) ^ 2)
      (sampleMeasure (densityMeasure d.f)) := by
  letI : IsProbabilityMeasure (densityMeasure d.f) := d.hprob
  letI : IsProbabilityMeasure (sampleMeasure (densityMeasure d.f)) :=
    sampleMeasure_isProbability (densityMeasure d.f)
  obtain ⟨MK, _, hMK⟩ := hk.exists_abs_bound
  obtain ⟨CL, hCL0, hCL⟩ := d.exists_linInfluence_uniform_bound hk pt c hc0 hc1
  let C : ℝ := 2 * (MK / h) + 2 * CL
  have hC0 : 0 ≤ C := by
    dsimp [C]
    have h1 : 0 ≤ MK / h := div_nonneg (le_trans (abs_nonneg _) (hMK 0)) hh.le
    nlinarith
  have hC : ∀ t s, |uKernel d hk.K x pt c h k t s| ≤ C := by
    intro t s
    exact d.abs_uKernel_le hk hh pt c k hMK (hCL x h k) t s
  have hmeas := (d.measurable_uStatResidual hk x pt c n h k).pow_const 2
  have hbound : ∀ ω, |uStatResidual d hk.K x pt c n h ω k| ≤ C := by
    intro ω
    rw [uStatResidual_eq_sum_uKernel d hk.K x pt c n h ω k]
    have hsum_bound : |∑ q ∈ upperPairs n,
        uKernel d hk.K x pt c h k (obs (q.1 : ℕ) ω) (obs (q.2 : ℕ) ω)| ≤
        ((upperPairs n).card : ℝ) * C := by
      calc
        |∑ q ∈ upperPairs n,
            uKernel d hk.K x pt c h k (obs (q.1 : ℕ) ω) (obs (q.2 : ℕ) ω)|
            ≤ ∑ q ∈ upperPairs n,
                |uKernel d hk.K x pt c h k (obs (q.1 : ℕ) ω) (obs (q.2 : ℕ) ω)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q ∈ upperPairs n, C :=
              Finset.sum_le_sum (fun q _ => hC _ _)
        _ = ((upperPairs n).card : ℝ) * C := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hcoef0 : 0 ≤ ((n : ℝ)⁻¹) ^ 2 := sq_nonneg _
    calc
      |((n : ℝ)⁻¹) ^ 2 * ∑ q ∈ upperPairs n,
          uKernel d hk.K x pt c h k (obs (q.1 : ℕ) ω) (obs (q.2 : ℕ) ω)|
          = ((n : ℝ)⁻¹) ^ 2 * |∑ q ∈ upperPairs n,
              uKernel d hk.K x pt c h k (obs (q.1 : ℕ) ω) (obs (q.2 : ℕ) ω)| := by
            rw [abs_mul, abs_of_nonneg hcoef0]
      _ ≤ ((n : ℝ)⁻¹) ^ 2 * (((upperPairs n).card : ℝ) * C) :=
            mul_le_mul_of_nonneg_left hsum_bound hcoef0
      _ = ((((n : ℝ)⁻¹) ^ 2) * ((upperPairs n).card : ℝ)) * C := by ring
      _ ≤ C := by
            by_cases hn : n = 0
            · subst n
              simp [upperPairs, hC0]
            · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
              have hcard := upperPairs_card_le_sq n
              have hcoef_le : (((n : ℝ)⁻¹) ^ 2) * ((upperPairs n).card : ℝ) ≤ 1 := by
                calc
                  ((n : ℝ)⁻¹) ^ 2 * ((upperPairs n).card : ℝ)
                      ≤ ((n : ℝ)⁻¹) ^ 2 * (n : ℝ) ^ 2 :=
                        mul_le_mul_of_nonneg_left hcard (sq_nonneg _)
                  _ = 1 := by field_simp [hnpos.ne']
              calc
                (((n : ℝ)⁻¹) ^ 2 * ((upperPairs n).card : ℝ)) * C ≤ 1 * C :=
                  mul_le_mul_of_nonneg_right hcoef_le hC0
                _ = C := one_mul C
  refine Integrable.of_bound hmeas.aestronglyMeasurable (C ^ 2) ?_
  refine Eventually.of_forall ?_
  intro ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hbound ω) 2

lemma integral_sq_uStatResidual_le {p : ℕ} (d : DGP p) (hk : Kernel)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ Cu ≥ (0 : ℝ), ∀ (x h : ℝ), 0 < h → h ≤ 1 →
      EvaluationAt d pt c x h → ∀ (n : ℕ) (k : Fin (p + 1)),
      (∫ ω, (uStatResidual d hk.K x pt c n h ω k) ^ 2
        ∂(sampleMeasure (densityMeasure d.f))) ≤ Cu / ((n : ℝ) ^ 2 * h) := by
  obtain ⟨CuK, hCuK0, hCuK⟩ := d.integral_sq_uKernel_le_uniform hk pt c hc0 hc1
  refine ⟨CuK, hCuK0, ?_⟩
  intro x h hh hle heval n k
  let μ := densityMeasure d.f
  letI : IsProbabilityMeasure μ := d.hprob
  letI : IsProbabilityMeasure (sampleMeasure μ) := sampleMeasure_isProbability μ
  obtain ⟨MK, hMK0, hMK⟩ := hk.exists_abs_bound
  obtain ⟨CL, hCL0, hCL⟩ := d.exists_linInfluence_uniform_bound hk pt c hc0 hc1
  let C : ℝ := 2 * (MK / h) + 2 * CL
  have hC0 : 0 ≤ C := by
    dsimp [C]
    have h1 : 0 ≤ MK / h := div_nonneg hMK0 hh.le
    nlinarith
  have hC : ∀ t s, |uKernel d hk.K x pt c h k t s| ≤ C := by
    intro t s
    exact d.abs_uKernel_le hk hh pt c k hMK (hCL x h k) t s
  have hsum_eq := integral_sum_U_sq (μ := μ) (U := uKernel d hk.K x pt c h k)
    (d.measurable_uKernel hk x pt c h k) hC0 hC
    (d.uKernel_symm hk.K x pt c h k)
    (d.integral_uKernel_first_zero hk x pt c hc0 hc1 h hh heval k)
    (d.integral_uKernel_second_zero hk x pt c hc0 hc1 h hh heval k) n
  let S : SampleSpace → ℝ := fun ω =>
    ∑ q ∈ upperPairs n,
      uKernel d hk.K x pt c h k (obs (q.1 : ℕ) ω) (obs (q.2 : ℕ) ω)
  have hpoint : (fun ω => (uStatResidual d hk.K x pt c n h ω k) ^ 2) =
      fun ω => ((((n : ℝ)⁻¹) ^ 2) ^ 2) * (S ω) ^ 2 := by
    funext ω
    rw [uStatResidual_eq_sum_uKernel d hk.K x pt c n h ω k]
    dsimp [S]
    ring
  have hcard : ((upperPairs n).card : ℝ) ≤ (n : ℝ) ^ 2 := upperPairs_card_le_sq n
  have hIntLe : (∫ t, ∫ s, (uKernel d hk.K x pt c h k t s) ^ 2 ∂μ ∂μ) ≤ CuK / h :=
    hCuK x h hh hle k
  have hcoef_nonneg : 0 ≤ (((n : ℝ)⁻¹) ^ 2) ^ 2 := sq_nonneg _
  have hcoef_card_le : (((n : ℝ)⁻¹) ^ 2) ^ 2 * ((upperPairs n).card : ℝ) ≤
      ((n : ℝ) ^ 2)⁻¹ := by
    by_cases hn : n = 0
    · subst n
      simp [upperPairs]
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      calc
        (((n : ℝ)⁻¹) ^ 2) ^ 2 * ((upperPairs n).card : ℝ)
            ≤ (((n : ℝ)⁻¹) ^ 2) ^ 2 * (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hcard hcoef_nonneg
        _ = ((n : ℝ) ^ 2)⁻¹ := by field_simp [hnpos.ne']
  have hCuKdiv0 : 0 ≤ CuK / h := div_nonneg hCuK0 hh.le
  calc
    (∫ ω, (uStatResidual d hk.K x pt c n h ω k) ^ 2 ∂(sampleMeasure μ))
        = ∫ ω, ((((n : ℝ)⁻¹) ^ 2) ^ 2) * (S ω) ^ 2 ∂(sampleMeasure μ) := by
          rw [hpoint]
    _ = ((((n : ℝ)⁻¹) ^ 2) ^ 2) * ∫ ω, (S ω) ^ 2 ∂(sampleMeasure μ) := by
          rw [integral_const_mul]
    _ = ((((n : ℝ)⁻¹) ^ 2) ^ 2) * (((upperPairs n).card : ℝ) *
          ∫ t, ∫ s, (uKernel d hk.K x pt c h k t s) ^ 2 ∂μ ∂μ) := by
          rw [hsum_eq]
    _ ≤ ((((n : ℝ)⁻¹) ^ 2) ^ 2) * (((upperPairs n).card : ℝ) * (CuK / h)) := by
          apply mul_le_mul_of_nonneg_left _ hcoef_nonneg
          exact mul_le_mul_of_nonneg_left hIntLe (Nat.cast_nonneg _)
    _ = ((((n : ℝ)⁻¹) ^ 2) ^ 2 * ((upperPairs n).card : ℝ)) * (CuK / h) := by ring
    _ ≤ ((n : ℝ) ^ 2)⁻¹ * (CuK / h) :=
          mul_le_mul_of_nonneg_right hcoef_card_le hCuKdiv0
    _ = CuK / ((n : ℝ) ^ 2 * h) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, _root_.mul_inv_rev]
          ring

lemma uStatResidual_scaled_tendstoInMeasure_zero {p : ℕ} (d : DGP p) (hk : Kernel)
    (pt : PointType) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {h x : ℕ → ℝ} (heval : EvaluationSequence d pt c h x)
    (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh2 : Tendsto (fun n : ℕ => (n : ℝ) * (h n) ^ 2) atTop atTop)
    (k : Fin (p + 1)) :
    TendstoInMeasure (sampleMeasure (densityMeasure d.f))
      (fun (n : ℕ) (ω : SampleSpace) => Real.sqrt ((n : ℝ) / (h n)) *
        uStatResidual d hk.K (x n) pt c n (h n) ω k)
      atTop (fun _ => 0) := by
  let μ := densityMeasure d.f
  letI : IsProbabilityMeasure μ := d.hprob
  letI : IsProbabilityMeasure (sampleMeasure μ) := sampleMeasure_isProbability μ
  obtain ⟨Cu, hCu0, hCu⟩ := d.integral_sq_uStatResidual_le hk pt c hc0 hc1
  let X : ℕ → SampleSpace → ℝ := fun (n : ℕ) (ω : SampleSpace) =>
    Real.sqrt ((n : ℝ) / (h n)) * uStatResidual d hk.K (x n) pt c n (h n) ω k
  let B : ℕ → ℝ := fun n => Cu / ((n : ℝ) * (h n) ^ 2)
  have hX2 : ∀ᶠ n in atTop, Integrable (fun ω => (X n ω) ^ 2) (sampleMeasure μ) := by
    filter_upwards [hh_pos] with n hhn
    have hint := d.integrable_uStatResidual_sq hk (x := x n) (h := h n) hhn pt c hc0 hc1 n k
    have hfun : (fun ω => (X n ω) ^ 2) =
        fun ω => ((n : ℝ) / (h n)) *
          (uStatResidual d hk.K (x n) pt c n (h n) ω k) ^ 2 := by
      funext ω
      dsimp [X]
      rw [mul_pow, Real.sq_sqrt]
      positivity
    rw [hfun]
    exact hint.const_mul _
  have hgood : ∀ᶠ n in atTop,
      0 < h n ∧ h n ≤ 1 ∧ 0 < n ∧ EvaluationAt d pt c (x n) (h n) := by
    filter_upwards [hh_pos,
      hh_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_gt_atTop 0,
      DGP.EvaluationSequence.eventually_evaluationAt d heval] with n hhn hhle hn hEv
    exact ⟨hhn, hhle, hn, hEv⟩
  have hB0 : ∀ᶠ n in atTop, 0 ≤ B n := by
    filter_upwards [hgood] with n hg
    rcases hg with ⟨hhn, hle1, hnpos, hEv⟩
    dsimp [B]
    have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast Nat.zero_le n
    exact div_nonneg hCu0 (mul_nonneg hn0 (sq_nonneg _))
  have hle : ∀ᶠ n in atTop, ∫ ω, (X n ω) ^ 2 ∂(sampleMeasure μ) ≤ B n := by
    filter_upwards [hgood] with n hg
    rcases hg with ⟨hhn, hle1, hnpos, hEv⟩
    have hfun : (fun ω => (X n ω) ^ 2) =
        fun ω => ((n : ℝ) / (h n)) *
          (uStatResidual d hk.K (x n) pt c n (h n) ω k) ^ 2 := by
      funext ω
      dsimp [X]
      rw [mul_pow, Real.sq_sqrt]
      positivity
    have hInt := hCu (x n) (h n) hhn hle1 hEv n k
    have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast Nat.zero_le n
    have hscale0 : 0 ≤ (n : ℝ) / (h n) := div_nonneg hn0 hhn.le
    calc
      ∫ ω, (X n ω) ^ 2 ∂(sampleMeasure μ)
          = ∫ ω, ((n : ℝ) / (h n)) *
              (uStatResidual d hk.K (x n) pt c n (h n) ω k) ^ 2
                ∂(sampleMeasure μ) := by rw [hfun]
      _ = ((n : ℝ) / (h n)) *
            ∫ ω, (uStatResidual d hk.K (x n) pt c n (h n) ω k) ^ 2
              ∂(sampleMeasure μ) := by rw [integral_const_mul]
      _ ≤ ((n : ℝ) / (h n)) * (Cu / ((n : ℝ) ^ 2 * h n)) :=
            mul_le_mul_of_nonneg_left hInt hscale0
      _ = Cu / ((n : ℝ) * (h n) ^ 2) := by
            have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
            have hhR : h n ≠ 0 := hhn.ne'
            field_simp [hnR, hhR]
  have hBlim : Tendsto B atTop (𝓝 0) := by
    simpa [B] using
      (Filter.Tendsto.div_atTop (f := fun _ : ℕ => Cu) tendsto_const_nhds hnh2)
  exact tendstoInMeasure_zero_of_eventually_sq_integral_le hX2 hB0 hle hBlim

end DGP

end

end LocalPolyDensity
