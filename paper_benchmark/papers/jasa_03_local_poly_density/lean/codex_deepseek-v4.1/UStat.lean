import LocalPolyDensity

open MeasureTheory Measure ProbabilityTheory Filter Matrix
open scoped Topology BigOperators ENNReal NNReal Pointwise

namespace LocalPolyDensity

noncomputable section

set_option maxHeartbeats 1000000

/-! ### Generic independence and degenerate U-statistic variance bounds -/

lemma indepFun_prefix_last_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ₀) (hXm : ∀ i, Measurable (X i)) (n : ℕ) :
    IndepFun (fun ω (i : Fin n) => X (i : ℕ) ω) (fun ω => X n ω) μ₀ := by
  let S : Finset ℕ := Finset.univ.image (fun i : Fin n => (i : ℕ))
  let T : Finset ℕ := {n}
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_singleton_right]
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j hj
    exact j.2.ne hj
  have hpair : IndepFun (fun ω (i : S) => X (i : ℕ) ω)
      (fun ω (i : T) => X (i : ℕ) ω) μ₀ :=
    hX.indepFun_finset S T hdisj hXm
  let e : S ≃ Fin n :=
    { toFun := fun i => ⟨i.1, by
        rcases Finset.mem_image.mp i.2 with ⟨j, _, hj⟩
        rw [← hj]
        exact j.2⟩
      invFun := fun j => ⟨j.1, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
      left_inv := fun i => by
        ext
        rfl
      right_inv := fun j => by
        ext
        rfl }
  let φ : (S → ℝ) → (Fin n → ℝ) := fun y i => y (e.symm i)
  let ψ : (T → ℝ) → ℝ := fun z => z ⟨n, Finset.mem_singleton.mpr rfl⟩
  have hφ : Measurable φ :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (e.symm i))
  have hψ : Measurable ψ := measurable_pi_apply _
  have hcomp := hpair.comp hφ hψ
  have hleft : (fun ω => φ (fun i : S => X (i : ℕ) ω)) =
      fun ω (i : Fin n) => X (i : ℕ) ω := by
    funext ω i
    rfl
  have hright : (fun ω => ψ (fun i : T => X (i : ℕ) ω)) =
      fun ω => X n ω := by
    funext ω
    rfl
  simpa only [Function.comp_def, hleft, hright] using hcomp

lemma map_pair_eq_prod_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : iIndepFun X μ₀) (hXm : ∀ i, Measurable (X i))
    (hXlaw : ∀ i, μ₀.map (X i) = μ) {i j : ℕ} (hij : i ≠ j) :
    μ₀.map (fun ω => (X i ω, X j ω)) = μ.prod μ := by
  have h_indep : X i ⟂ᵢ[μ₀] X j := hX.indepFun hij
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (hXm i).aemeasurable
    (hXm j).aemeasurable).1 h_indep
  rw [hmap, hXlaw i, hXlaw j]

lemma map_obs_pair_eq_prod (μ : Measure ℝ) [IsProbabilityMeasure μ] {i j : ℕ} (hij : i ≠ j) :
    (sampleMeasure μ).map (fun ω => (obs i ω, obs j ω)) = μ.prod μ :=
  letI := sampleMeasure_isProbability μ
  map_pair_eq_prod_of_iIndepFun (obs_iIndepFun μ) measurable_obs
    (fun _ => (obs_hasLaw μ _).map_eq) hij

lemma indepFun_prefix_last_obs (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    IndepFun (fun ω (i : Fin n) => obs (i : ℕ) ω) (fun ω => obs n ω) (sampleMeasure μ) :=
  letI := sampleMeasure_isProbability μ
  indepFun_prefix_last_of_iIndepFun (obs_iIndepFun μ) measurable_obs n

lemma integral_mul_eq_zero_of_indep_condmean
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {Y : Ω → β} {Z : Ω → ℝ} {g : β → ℝ} {f : β → ℝ → ℝ}
    (hY : Measurable Y) (hZ : Measurable Z)
    (hYZ : Y ⟂ᵢ[μ₀] Z) (hZlaw : μ₀.map Z = μ)
    (hg : Measurable g) (hg_bdd : ∃ C, ∀ y, |g y| ≤ C)
    (hf : Measurable (Function.uncurry f)) (hf_bdd : ∃ C, ∀ y z, |f y z| ≤ C)
    (hcond : ∀ y, ∫ z, f y z ∂μ = 0) :
    ∫ ω, g (Y ω) * f (Y ω) (Z ω) ∂μ₀ = 0 := by
  classical
  have hpair_meas : Measurable (fun ω => (Y ω, Z ω)) := hY.prodMk hZ
  have hmap : μ₀.map (fun ω => (Y ω, Z ω)) = (μ₀.map Y).prod μ := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).1 hYZ
    rw [h, hZlaw]
  let F : β × ℝ → ℝ := fun p => g p.1 * f p.1 p.2
  have hF_meas : Measurable F :=
    (hg.comp measurable_fst).mul (hf.comp (measurable_fst.prodMk measurable_snd))
  obtain ⟨Cg, hCg⟩ := hg_bdd
  obtain ⟨Cf, hCf⟩ := hf_bdd
  have hF_bdd : ∀ p : β × ℝ, |F p| ≤ Cg * Cf := by
    intro p
    simp only [F, abs_mul]
    exact mul_le_mul (hCg p.1) (hCf p.1 p.2) (abs_nonneg _)
      (le_trans (abs_nonneg (g p.1)) (hCg p.1))
  have hprod_int : Integrable F ((μ₀.map Y).prod μ) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable (Cg * Cf) (ae_of_all _ hF_bdd)
  have hinner_int : ∀ y : β, Integrable (fun z => F (y, z)) μ := by
    intro y
    refine Integrable.of_bound
      (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (Cg * Cf) ?_
    filter_upwards with z
    exact hF_bdd (y, z)
  calc
    ∫ ω, g (Y ω) * f (Y ω) (Z ω) ∂μ₀
        = ∫ ω, F (Y ω, Z ω) ∂μ₀ := rfl
    _ = ∫ p, F p ∂(μ₀.map (fun ω => (Y ω, Z ω))) := by
          exact (integral_map hpair_meas.aemeasurable hF_meas.aestronglyMeasurable).symm
    _ = ∫ p, F p ∂((μ₀.map Y).prod μ) := by rw [hmap]
    _ = ∫ y, ∫ z, F (y, z) ∂μ ∂(μ₀.map Y) := integral_prod F hprod_int
    _ = ∫ y, ∫ z, g y * f y z ∂μ ∂(μ₀.map Y) := rfl
    _ = ∫ y, g y * (∫ z, f y z ∂μ) ∂(μ₀.map Y) := by
          apply integral_congr_ae
          filter_upwards with y
          exact integral_const_mul (g y) (f y)
    _ = 0 := by simp [hcond]

lemma integral_mul_mul_eq_zero_of_indep_pair
    {Ω : Type*} [MeasurableSpace Ω] {μ₀ : Measure Ω} [IsProbabilityMeasure μ₀]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ × ℝ} {Z : Ω → ℝ} {K : ℝ → ℝ → ℝ}
    (hY : Measurable Y) (hZ : Measurable Z)
    (hYlaw : μ₀.map Y = μ.prod μ)
    (hYZ : Y ⟂ᵢ[μ₀] Z) (hZlaw : μ₀.map Z = μ)
    (hK : Measurable (Function.uncurry K)) (hK_bdd : ∃ C, ∀ x y, |K x y| ≤ C)
    (hK_zero : ∀ z, ∫ x, K x z ∂μ = 0) :
    ∫ ω, K (Y ω).1 (Z ω) * K (Y ω).2 (Z ω) ∂μ₀ = 0 := by
  classical
  have hpair_meas : Measurable (fun ω => (Y ω, Z ω)) := hY.prodMk hZ
  have hmap : μ₀.map (fun ω => (Y ω, Z ω)) = (μ.prod μ).prod μ := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).1 hYZ
    rw [h, hYlaw, hZlaw]
  let F : (ℝ × ℝ) × ℝ → ℝ := fun p => K p.1.1 p.2 * K p.1.2 p.2
  have hK_meas2 : Measurable (fun p : ℝ × ℝ => K p.1 p.2) :=
    hK.comp (measurable_fst.prodMk measurable_snd)
  have hF_meas : Measurable F := by
    have h1 : Measurable (fun p : (ℝ × ℝ) × ℝ => K p.1.1 p.2) :=
      hK.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable (fun p : (ℝ × ℝ) × ℝ => K p.1.2 p.2) :=
      hK.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact h1.mul h2
  obtain ⟨C, hC⟩ := hK_bdd
  have hF_bdd : ∀ p : (ℝ × ℝ) × ℝ, |F p| ≤ C * C := by
    intro p
    simp only [F, abs_mul]
    exact mul_le_mul (hC _ _) (hC _ _) (abs_nonneg _)
      (le_trans (abs_nonneg (K 0 0)) (hC 0 0))
  have hprod_int : Integrable F ((μ.prod μ).prod μ) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable (C * C) (ae_of_all _ hF_bdd)
  have hswap_int : Integrable (Function.uncurry fun y z => F (y, z)) ((μ.prod μ).prod μ) :=
    hprod_int
  have hFz_int : ∀ z : ℝ, Integrable (fun y : ℝ × ℝ => F (y, z)) (μ.prod μ) := by
    intro z
    refine Integrable.of_bound
      (hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (C * C) ?_
    filter_upwards with y
    exact hF_bdd (y, z)
  have hInner_int : Integrable (fun z : ℝ => ∫ y : ℝ × ℝ, F (y, z) ∂(μ.prod μ)) μ :=
    hprod_int.integral_prod_right
  have hInner : ∀ z : ℝ, (∫ y : ℝ × ℝ, F (y, z) ∂(μ.prod μ)) = 0 := by
    intro z
    have hEq : (fun y : ℝ × ℝ => F (y, z)) = fun y => K y.1 z * K y.2 z := rfl
    rw [hEq, integral_prod_mul (fun x => K x z) (fun y => K y z), hK_zero z, zero_mul]
  calc
    ∫ ω, K (Y ω).1 (Z ω) * K (Y ω).2 (Z ω) ∂μ₀
        = ∫ ω, F (Y ω, Z ω) ∂μ₀ := rfl
    _ = ∫ p, F p ∂(μ₀.map (fun ω => (Y ω, Z ω))) := by
          exact (integral_map hpair_meas.aemeasurable hF_meas.aestronglyMeasurable).symm
    _ = ∫ p, F p ∂((μ.prod μ).prod μ) := by rw [hmap]
    _ = ∫ y : ℝ × ℝ, ∫ z : ℝ, F (y, z) ∂μ ∂(μ.prod μ) := integral_prod F hprod_int
    _ = ∫ z : ℝ, ∫ y : ℝ × ℝ, F (y, z) ∂(μ.prod μ) ∂μ :=
          integral_integral_swap hprod_int
    _ = 0 := by simp [hInner]

end

end LocalPolyDensity
