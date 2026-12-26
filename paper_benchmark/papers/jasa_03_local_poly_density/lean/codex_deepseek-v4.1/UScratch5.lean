import Common
import UStat

open MeasureTheory Measure ProbabilityTheory Filter Matrix
open scoped Topology BigOperators ENNReal NNReal Pointwise

namespace LocalPolyDensity

noncomputable section

set_option maxHeartbeats 1000000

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
  have hF_int : Integrable F (μ.prod μ) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable (C ^ 2) ?_
    exact Eventually.of_forall hF_bound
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

end

end LocalPolyDensity
