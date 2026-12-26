import AppendixB2

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section

/-! ### Measurability and intersection helpers for probability-one events -/

lemma measurableSet_abs_sub_lt {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℝ} (hf : Measurable f) (c r : ℝ) :
    MeasurableSet {ω : Ω | |f ω - c| < r} := by
  exact measurableSet_lt ((hf.sub measurable_const).abs) measurable_const

/-- Intersection of a probability-one event with a measurable probability-one event. -/
lemma TendstoProbOne.inter_measurable_right {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {A B : ∀ k, Set (Ω k)} (hBmeas : ∀ k, MeasurableSet (B k))
    (hA : TendstoProbOne μ A) (hB : TendstoProbOne μ B) :
    TendstoProbOne μ (fun k => A k ∩ B k) := by
  unfold TendstoProbOne at *
  have hLow : Tendsto (fun k => (μ k (A k)).toReal + (μ k (B k)).toReal - 1)
      atTop (𝓝 ((1 : ℝ) + 1 - 1)) := (hA.add hB).sub tendsto_const_nhds
  have hLow' : Tendsto (fun k => (μ k (A k)).toReal + (μ k (B k)).toReal - 1)
      atTop (𝓝 1) := by simpa using hLow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow'
    (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
  · refine Eventually.of_forall fun k => ?_
    have hcar := measure_inter_add_diff (μ := μ k) (A k) (hBmeas k)
    have hsub : A k \ B k ⊆ (B k)ᶜ := fun x hx => hx.2
    have hBle : μ k (B k) ≤ 1 := by
      simpa [measure_univ] using measure_mono (μ := μ k) (Set.subset_univ (B k))
    have hcompl : μ k (B k)ᶜ = 1 - μ k (B k) := by
      rw [measure_compl (hBmeas k) (measure_ne_top (μ k) (B k)), measure_univ]
    have hcomplR : (μ k (B k)ᶜ).toReal = 1 - (μ k (B k)).toReal := by
      rw [hcompl, ENNReal.toReal_sub_of_le hBle ENNReal.one_ne_top, ENNReal.toReal_one]
    have hdiffR : (μ k (A k \ B k)).toReal ≤ (μ k (B k)ᶜ).toReal :=
      ENNReal.toReal_mono (measure_ne_top (μ k) (B k)ᶜ) (measure_mono hsub)
    have hcarR : (μ k (A k ∩ B k)).toReal + (μ k (A k \ B k)).toReal =
        (μ k (A k)).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top (μ k) (A k ∩ B k))
        (measure_ne_top (μ k) (A k \ B k)), hcar]
    linarith
  · exact Eventually.of_forall fun k => ENNReal.toReal_le_one_of_prob (μ k) (A k ∩ B k)

/-! ### Measurability of the basic sample functionals -/

lemma measurable_opNorm2_Xof {n p : ℕ} :
    Measurable (fun ω : Sample n p => opNorm2 (Xof ω)) := by
  exact continuous_opNorm2_matOfDesign.measurable.comp measurable_fst

lemma measurable_betaOf_norm {n p : ℕ} :
    Measurable (fun ω : Sample n p => ‖betaOf ω‖) := by
  have hcont : Continuous (fun ω : Sample n p => ‖betaOf ω‖) := by
    unfold betaOf
    have h1 : Continuous (fun ω : Sample n p => ω.2.1) :=
      continuous_fst.comp continuous_snd
    have h2 : Continuous (fun x : Fin p → ℝ => WithLp.toLp 2 x) :=
      PiLp.continuous_toLp 2 (fun _ : Fin p => ℝ)
    exact continuous_norm.comp (h2.comp h1)
  exact hcont.measurable

lemma measurable_zOf_norm {n p : ℕ} :
    Measurable (fun ω : Sample n p => ‖zOf ω‖) := by
  have hcont : Continuous (fun ω : Sample n p => ‖zOf ω‖) := by
    unfold zOf
    have h1 : Continuous (fun ω : Sample n p => ω.2.2) :=
      continuous_snd.comp continuous_snd
    have h2 : Continuous (fun x : Fin n → ℝ => WithLp.toLp 2 x) :=
      PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)
    exact continuous_norm.comp (h2.comp h1)
  exact hcont.measurable

lemma measurable_betaOf_sq_div_p {n p : ℕ → ℕ} (k : ℕ) :
    Measurable (fun ω : Sample (n k) (p k) =>
      ‖betaOf ω‖ ^ 2 / (p k : ℝ)) :=
  ((measurable_betaOf_norm.pow_const 2).div_const _)

lemma measurable_zOf_sq_div_p {n p : ℕ → ℕ} (k : ℕ) :
    Measurable (fun ω : Sample (n k) (p k) =>
      ‖zOf ω‖ ^ 2 / (p k : ℝ)) :=
  ((measurable_zOf_norm.pow_const 2).div_const _)

/-! ### A probability-one bound on the response norm -/

set_option maxHeartbeats 800000 in
lemma ySq_bound_probOne {n p : ℕ → ℕ} {δ ε σ : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε) :
    ∃ c5 : ℝ, 0 < c5 ∧
      TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
        (fun k ω => ‖yOf ω‖ ^ 2 ≤ c5 * (p k : ℝ)) := by
  haveI : IsProbabilityMeasure ν := hν.1
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) σ ν) := fun k => by
    unfold modelMeasure
    infer_instance
  let cX : ℝ := 1 + (Real.sqrt δ)⁻¹
  let Eβ2 : ℝ := ∫ x : ℝ, x ^ 2 ∂ν
  let cZ : ℝ := δ * σ ^ 2
  let c5 : ℝ := 2 * (cX + 1) ^ 2 * (Eβ2 + 1) + 2 * (cZ + 1)
  have hcX_nonneg : 0 ≤ cX := by
    dsimp [cX]
    have : 0 ≤ (Real.sqrt δ)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg δ)
    linarith
  have hEβ_nonneg : 0 ≤ Eβ2 := by
    dsimp [Eβ2]
    exact integral_nonneg fun x => sq_nonneg x
  have hc5_pos : 0 < c5 := by
    dsimp [c5]
    positivity
  refine ⟨c5, hc5_pos, ?_⟩
  let A : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    {ω | |opNorm2 (Xof ω) - cX| < 1}
  let B : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    {ω | |‖betaOf ω‖ ^ 2 / (p k : ℝ) - Eβ2| < 1}
  let C : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    {ω | |‖zOf ω‖ ^ 2 / (p k : ℝ) - cZ| < 1}
  have hAmeas : ∀ k, MeasurableSet (A k) := fun k =>
    measurableSet_abs_sub_lt measurable_opNorm2_Xof cX 1
  have hBmeas : ∀ k, MeasurableSet (B k) := fun k =>
    measurableSet_abs_sub_lt (measurable_betaOf_sq_div_p k) Eβ2 1
  have hCmeas : ∀ k, MeasurableSet (C k) := fun k =>
    measurableSet_abs_sub_lt (measurable_zOf_sq_div_p k) cZ 1
  -- Design operator norm event, transported from the design measure.
  let E_X : ∀ k, Set (Fin (n k) × Fin (p k) → ℝ) := fun k =>
    {X | |opNorm2 (matOfDesign X) - cX| < 1}
  have hX_design : TendstoProbOne (fun k => designMeasure (n k) (p k)) E_X :=
    (opNorm2_design_tendstoInProb hδ hnp).tendstoProbOne_lt
      (fun k => measurable_opNorm2_matOfDesign) (by norm_num)
  let μd : ∀ k, Measure (Fin (n k) × Fin (p k) → ℝ) := fun k => designMeasure (n k) (p k)
  let μp : ∀ k, Measure (Fin (p k) → ℝ) := fun k => priorMeasure (p k) ν
  let μn : ∀ k, Measure (Fin (n k) → ℝ) := fun k => noiseMeasure (n k) σ
  let μt : ∀ k, Measure ((Fin (p k) → ℝ) × (Fin (n k) → ℝ)) := fun k => (μp k).prod (μn k)
  have hX_raw := TendstoProbOne.lift_fst_prod
    (Ω := fun k => Fin (n k) × Fin (p k) → ℝ) (μ := μd) (ν := μt) hX_design
  have hA : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) A := by
    refine TendstoProbOne.congr_eventually ?_ hX_raw
    exact Eventually.of_forall fun k => by ext ω; rfl
  -- Prior coefficient norm event.
  have hB0 := wlln_beta_sq_model (n := n) (p := p) (σ := σ) (ν := ν) hν.2.2 hp
  have hB : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) B :=
    hB0.tendstoProbOne_lt (fun k => measurable_betaOf_sq_div_p k) (by norm_num)
  -- Noise norm event, transported up through both product layers.
  let E_Z : ∀ k, Set (Fin (n k) → ℝ) := fun k =>
    {z | |‖WithLp.toLp 2 z‖ ^ 2 / (p k : ℝ) - cZ| < 1}
  have hZ_noise : TendstoProbOne (fun k => noiseMeasure (n k) σ) E_Z := by
    have hraw := wlln_noise_scaled_sq (n := n) (p := p) (δ := δ) (σ := σ) hδ hnp hp
    have hzmeas : ∀ k, Measurable (fun z : Fin (n k) → ℝ =>
        ‖WithLp.toLp 2 z‖ ^ 2 / (p k : ℝ)) := by
      intro k
      have hcont : Continuous (fun z : Fin (n k) → ℝ => ‖WithLp.toLp 2 z‖) :=
        continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin (n k) => ℝ))
      exact ((hcont.measurable.pow_const 2).div_const _)
    exact hraw.tendstoProbOne_lt hzmeas (by norm_num)
  have hZ_prior_noise := TendstoProbOne.lift_snd_prod
    (Ω := fun k => Fin (p k) → ℝ) (μ := μp) (μ' := μn) hZ_noise
  have hZ_raw := TendstoProbOne.lift_snd_prod
    (Ω := fun k => Fin (n k) × Fin (p k) → ℝ) (μ := μd) (μ' := μt) hZ_prior_noise
  have hC : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) C := by
    refine TendstoProbOne.congr_eventually ?_ hZ_raw
    exact Eventually.of_forall fun k => by ext ω; rfl
  -- Intersect the three events.
  have hAB : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k => A k ∩ B k) :=
    TendstoProbOne.inter hAmeas hBmeas hA hB
  have hABC : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k => A k ∩ B k ∩ C k) :=
    TendstoProbOne.inter (fun k => (hAmeas k).inter (hBmeas k)) hCmeas hAB hC
  -- On the intersection, derive the bound on `‖y‖² / p`, then multiply by `p`.
  let D : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    {ω | ‖yOf ω‖ ^ 2 / (p k : ℝ) ≤ c5}
  have hD : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) D := by
    refine TendstoProbOne.mono ?_ hABC
    intro k ω hω
    rcases hω with ⟨⟨hAω, hBω⟩, hCω⟩
    have hAω' : |opNorm2 (Xof ω) - cX| < 1 := by simpa [A] using hAω
    have hBω' : |‖betaOf ω‖ ^ 2 / (p k : ℝ) - Eβ2| < 1 := by simpa [B] using hBω
    have hCω' : |‖zOf ω‖ ^ 2 / (p k : ℝ) - cZ| < 1 := by simpa [C] using hCω
    have hAop : opNorm2 (Xof ω) < cX + 1 := by
      have h := (abs_lt.mp hAω').2
      linarith
    have hAop_nonneg : 0 ≤ opNorm2 (Xof ω) := norm_nonneg _
    have hBlt : ‖betaOf ω‖ ^ 2 / (p k : ℝ) < Eβ2 + 1 := by
      have h := (abs_lt.mp hBω').2
      linarith
    have hClt : ‖zOf ω‖ ^ 2 / (p k : ℝ) < cZ + 1 := by
      have h := (abs_lt.mp hCω').2
      linarith
    have hBnonneg : 0 ≤ ‖betaOf ω‖ ^ 2 / (p k : ℝ) := by positivity
    have hCnonneg : 0 ≤ ‖zOf ω‖ ^ 2 / (p k : ℝ) := by positivity
    have hop_sq : opNorm2 (Xof ω) ^ 2 ≤ (cX + 1) ^ 2 := by
      exact pow_le_pow_left₀ hAop_nonneg hAop.le 2
    have hXβ_le : ‖matVec (Xof ω) (betaOf ω)‖ ^ 2 / (p k : ℝ) ≤
        (cX + 1) ^ 2 * (Eβ2 + 1) := by
      have hnorm := norm_matVec_le_opNorm2_mul (Xof ω) (betaOf ω)
      have hsq : ‖matVec (Xof ω) (betaOf ω)‖ ^ 2 ≤
          opNorm2 (Xof ω) ^ 2 * ‖betaOf ω‖ ^ 2 := by
        calc
          ‖matVec (Xof ω) (betaOf ω)‖ ^ 2
              ≤ (opNorm2 (Xof ω) * ‖betaOf ω‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          _ = opNorm2 (Xof ω) ^ 2 * ‖betaOf ω‖ ^ 2 := by ring
      have hdiv : ‖matVec (Xof ω) (betaOf ω)‖ ^ 2 / (p k : ℝ) ≤
          opNorm2 (Xof ω) ^ 2 * (‖betaOf ω‖ ^ 2 / (p k : ℝ)) := by
        by_cases hpk : (p k : ℝ) = 0
        · simp [hpk]
        · have hpos : 0 < (p k : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hpk)
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hsq hpos.le
      have hB_le : ‖betaOf ω‖ ^ 2 / (p k : ℝ) ≤ Eβ2 + 1 := hBlt.le
      calc
        ‖matVec (Xof ω) (betaOf ω)‖ ^ 2 / (p k : ℝ)
            ≤ opNorm2 (Xof ω) ^ 2 * (‖betaOf ω‖ ^ 2 / (p k : ℝ)) := hdiv
        _ ≤ (cX + 1) ^ 2 * (Eβ2 + 1) := by
              exact mul_le_mul hop_sq hB_le hBnonneg (sq_nonneg _)
    have hXβ_nonneg : 0 ≤ ‖matVec (Xof ω) (betaOf ω)‖ ^ 2 / (p k : ℝ) := by positivity
    have hytri : ‖yOf ω‖ ^ 2 ≤
        2 * ‖matVec (Xof ω) (betaOf ω)‖ ^ 2 + 2 * ‖zOf ω‖ ^ 2 := by
      unfold yOf
      exact norm_add_sq_le_two (matVec (Xof ω) (betaOf ω)) (zOf ω)
    have hdiv_y : ‖yOf ω‖ ^ 2 / (p k : ℝ) ≤
        2 * (‖matVec (Xof ω) (betaOf ω)‖ ^ 2 / (p k : ℝ)) +
          2 * (‖zOf ω‖ ^ 2 / (p k : ℝ)) := by
      by_cases hpk : (p k : ℝ) = 0
      · simp [hpk]
      · have hpos : 0 < (p k : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hpk)
        have hle := div_le_div_of_nonneg_right hytri hpos.le
        have heq : (2 * ‖matVec (Xof ω) (betaOf ω)‖ ^ 2 + 2 * ‖zOf ω‖ ^ 2) /
            (p k : ℝ) = 2 * (‖matVec (Xof ω) (betaOf ω)‖ ^ 2 / (p k : ℝ)) +
              2 * (‖zOf ω‖ ^ 2 / (p k : ℝ)) := by
          rw [add_div, mul_div_assoc, mul_div_assoc]
        rwa [heq] at hle
    have hstep1 : 2 * (‖matVec (Xof ω) (betaOf ω)‖ ^ 2 / (p k : ℝ)) ≤
        2 * ((cX + 1) ^ 2 * (Eβ2 + 1)) :=
      mul_le_mul_of_nonneg_left hXβ_le (by norm_num)
    have hstep2 : 2 * (‖zOf ω‖ ^ 2 / (p k : ℝ)) ≤ 2 * (cZ + 1) := by
      have := mul_le_mul_of_nonneg_left hClt.le (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    calc
      ‖yOf ω‖ ^ 2 / (p k : ℝ)
          ≤ 2 * (‖matVec (Xof ω) (betaOf ω)‖ ^ 2 / (p k : ℝ)) +
              2 * (‖zOf ω‖ ^ 2 / (p k : ℝ)) := hdiv_y
      _ ≤ 2 * ((cX + 1) ^ 2 * (Eβ2 + 1)) + 2 * (cZ + 1) := add_le_add hstep1 hstep2
      _ = c5 := by dsimp [c5]; ring
  have hD' : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => ‖yOf ω‖ ^ 2 ≤ c5 * (p k : ℝ)) := by
    refine TendstoProbOne.congr_eventually ?_ hD
    filter_upwards [hp.eventually (Ioi_mem_atTop 0)] with k hk
    ext ω
    have hkR : (0 : ℝ) < (p k : ℝ) := by exact_mod_cast hk
    simp only [D, Set.mem_setOf_eq]
    exact div_le_iff₀ hkR
  exact hD'

/-! ### Continuity and measurability of response and matrix-vector maps -/

lemma continuous_matVec_pair {n p : ℕ} :
    Continuous (fun q : Mat n p × Vec p => matVec q.1 q.2) := by
  have hsum : Continuous (fun q : Mat n p × Vec p =>
      (fun i : Fin n => ∑ j : Fin p, q.1 i j * q.2 j)) := by
    rw [continuous_pi_iff]
    intro i
    fun_prop
  have hfun : (fun q : Mat n p × Vec p => matVec q.1 q.2) =
      (fun x : Fin n → ℝ => WithLp.toLp 2 x) ∘
        (fun q : Mat n p × Vec p => (fun i : Fin n => ∑ j : Fin p, q.1 i j * q.2 j)) := by
    funext q
    ext i
    simp [matVec, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
  rw [hfun]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp hsum

lemma continuous_Xof {n p : ℕ} :
    Continuous (fun ω : Sample n p => Xof ω) :=
  continuous_matOfDesign.comp continuous_fst

lemma continuous_betaOf {n p : ℕ} :
    Continuous (fun ω : Sample n p => betaOf ω) := by
  unfold betaOf
  exact (PiLp.continuous_toLp 2 (fun _ : Fin p => ℝ)).comp
    (continuous_fst.comp continuous_snd)

lemma continuous_zOf {n p : ℕ} :
    Continuous (fun ω : Sample n p => zOf ω) := by
  unfold zOf
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
    (continuous_snd.comp continuous_snd)

lemma continuous_yOf {n p : ℕ} :
    Continuous (fun ω : Sample n p => yOf ω) := by
  have hpair : Continuous (fun ω : Sample n p => (Xof ω, betaOf ω)) :=
    continuous_Xof.prodMk continuous_betaOf
  exact (continuous_matVec_pair.comp hpair).add continuous_zOf

lemma measurable_norm_sq_yOf {n p : ℕ} :
    Measurable (fun ω : Sample n p => ‖yOf ω‖ ^ 2) :=
  ((continuous_norm.comp continuous_yOf).pow 2).measurable

/-! ### Coordinate restrictions -/

def restrictTo {p : ℕ} (T : Finset (Fin p)) (v : Vec p) : Vec p :=
  WithLp.toLp 2 (fun j => if j ∈ T then v j else 0)

lemma restrictTo_add_compl {p : ℕ} (T : Finset (Fin p)) (v : Vec p) :
    restrictTo T v + restrictTo (Finset.univ \ T) v = v := by
  ext j
  by_cases hj : j ∈ T <;> simp [restrictTo, hj]

lemma support_restrictTo_subset {p : ℕ} (T : Finset (Fin p)) (v : Vec p) :
    support (restrictTo T v) ⊆ T := by
  classical
  intro j hj
  by_contra hnot
  have h0 : restrictTo T v j = 0 := by simp [restrictTo, hnot]
  have : j ∈ support (restrictTo T v) := hj
  simp [support, h0] at this

lemma norm_sq_split_restrictTo {p : ℕ} (T : Finset (Fin p)) (v : Vec p) :
    ‖v‖ ^ 2 = ‖restrictTo T v‖ ^ 2 + ‖restrictTo (Finset.univ \ T) v‖ ^ 2 := by
  rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq, norm_sq_eq_sum_sq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ T <;> simp [restrictTo, hj]

lemma norm_restrictTo_le {p : ℕ} (T : Finset (Fin p)) (v : Vec p) :
    ‖restrictTo T v‖ ≤ ‖v‖ := by
  have hsplit := norm_sq_split_restrictTo T v
  have hnonneg : 0 ≤ ‖restrictTo (Finset.univ \ T) v‖ ^ 2 := sq_nonneg _
  have hsq : ‖restrictTo T v‖ ^ 2 ≤ ‖v‖ ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma sum_sq_restrictTo {p : ℕ} (T : Finset (Fin p)) (v : Vec p) :
    ‖restrictTo T v‖ ^ 2 = ∑ j ∈ T, (v j) ^ 2 := by
  rw [norm_sq_eq_sum_sq]
  have h1 : (∑ j : Fin p, (restrictTo T v j) ^ 2) =
      ∑ j : Fin p, if j ∈ T then (v j) ^ 2 else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ T <;> simp [restrictTo, hj]
  rw [h1, ← Finset.sum_filter]
  congr 1
  ext j
  simp

lemma sum_sq_eq_norm_sq {p : ℕ} (v : Vec p) :
    ∑ j : Fin p, (v j) ^ 2 = ‖v‖ ^ 2 := (norm_sq_eq_sum_sq v).symm

/-! ### Basic consequences of Lasso optimality -/

lemma lasso_ineq_of_isMin {n p : ℕ} (X : Mat n p) (y : Vec n) (lam : ℝ) (b : Vec p)
    (hlam : 0 ≤ lam) (hmin : ∀ c : Vec p, lassoObj X y lam b ≤ lassoObj X y lam c) :
    ‖y - matVec X b‖ ^ 2 + 2 * lam * l1Norm b ≤ ‖y‖ ^ 2 := by
  have h0 := hmin 0
  rw [lassoObj_zero] at h0
  unfold lassoObj at h0
  nlinarith

lemma lasso_resid_sq_le_of_isMin {n p : ℕ} (X : Mat n p) (y : Vec n) (lam : ℝ) (b : Vec p)
    (hlam : 0 ≤ lam) (hmin : ∀ c : Vec p, lassoObj X y lam b ≤ lassoObj X y lam c) :
    ‖y - matVec X b‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  have h := lasso_ineq_of_isMin X y lam b hlam hmin
  have hnonneg : 0 ≤ 2 * lam * l1Norm b := by
    have := l1Norm_nonneg b
    positivity
  linarith

lemma lasso_Xb_sq_le_of_isMin {n p : ℕ} (X : Mat n p) (y : Vec n) (lam : ℝ) (b : Vec p)
    (hlam : 0 ≤ lam) (hmin : ∀ c : Vec p, lassoObj X y lam b ≤ lassoObj X y lam c) :
    ‖matVec X b‖ ^ 2 ≤ 4 * ‖y‖ ^ 2 := by
  have hres := lasso_resid_sq_le_of_isMin X y lam b hlam hmin
  have htri := norm_add_sq_le_two y (-(y - matVec X b))
  have heq : y + (-(y - matVec X b)) = matVec X b := by abel
  rw [heq, norm_neg] at htri
  linarith

lemma lasso_l1_le_of_isMin {n p : ℕ} (X : Mat n p) (y : Vec n) {lam : ℝ} {b : Vec p}
    (hlam : 0 < lam) (hmin : ∀ c : Vec p, lassoObj X y lam b ≤ lassoObj X y lam c) :
    l1Norm b ≤ ‖y‖ ^ 2 / (2 * lam) := by
  have h := lasso_ineq_of_isMin X y lam b hlam.le hmin
  have hres_nonneg : 0 ≤ ‖y - matVec X b‖ ^ 2 := sq_nonneg _
  have htwo : 2 * lam * l1Norm b ≤ ‖y‖ ^ 2 := by linarith
  rw [le_div_iff₀ (by positivity : 0 < 2 * lam)]
  linarith

/-! ### Measurability of the B.4 submatrix event -/

lemma measurableSet_B4_good {n p s : ℕ} :
    MeasurableSet {X : Fin n × Fin p → ℝ |
      ∀ S : Finset (Fin p), S.card = s → SubMatrixGood (matOfDesign X) S (1 / 2)} := by
  classical
  let E : Set (Fin n × Fin p → ℝ) :=
    {X | ∀ S : Finset (Fin p), S.card = s → SubMatrixGood (matOfDesign X) S (1 / 2)}
  let BadS : Finset (Fin p) → Set (Fin n × Fin p → ℝ) := fun S =>
    {X | subMatrixBad (matOfDesign X) S (1 / 2)}
  have hcompl : Eᶜ = ⋃ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin p)), BadS S := by
    ext X
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, E, BadS, Set.mem_iUnion,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · intro hX
      push_neg at hX
      obtain ⟨S, hcard, hnotgood⟩ := hX
      refine ⟨S, hcard, ?_⟩
      by_contra hnotbad
      exact hnotgood ((not_subMatrixBad_iff (matOfDesign X) S (by norm_num : (0 : ℝ) < 1 / 2)).mp hnotbad)
    · rintro ⟨S, hcard, hbad⟩ hgood
      have hnotbad := (not_subMatrixBad_iff (matOfDesign X) S (by norm_num : (0 : ℝ) < 1 / 2)).mpr
        (hgood S hcard)
      exact hnotbad hbad
  change MeasurableSet E
  have hE : E = (Eᶜ)ᶜ := by ext X; simp
  rw [hE, hcompl]
  exact (Finset.measurableSet_biUnion _ (fun S _ =>
    measurableSet_subMatrixBad_design S (1 / 2))).compl

/-! ### External random-matrix inputs for Lemma B.5 -/

/-- Kashin's theorem for the Gaussian null space (Theorem F.1 in [3]) together
with the lower singular-value concentration of the Wishart matrix `Xᵀ X` (see [36])
when `δ < 1`. -/
axiom kashin_wishart_lt_one {n p : ℕ → ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop) :
    ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧
      ∃ E : ∀ k, Set (Fin (n k) × Fin (p k) → ℝ),
        (∀ k, MeasurableSet (E k)) ∧
        TendstoProbOne (fun k => designMeasure (n k) (p k)) E ∧
        (∀ k X, X ∈ E k →
          (∀ v : Vec (p k), v ∈ nullspace (matOfDesign X) →
            ‖v‖ ^ 2 ≤ c1 * (l1Norm v) ^ 2 / (p k : ℝ)) ∧
          (∀ w : Vec (p k), w ∈ (nullspace (matOfDesign X))ᗮ →
            ‖w‖ ^ 2 ≤ c2 * ‖matVec (matOfDesign X) w‖ ^ 2))

/-- For `δ > 1`, a Gaussian `n × p` matrix has full column rank with probability
tending to one, and its smallest singular value is bounded below ([36]). -/
axiom wishart_rowspace_gt_one {n p : ℕ → ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : 1 < δ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop) :
    ∃ c2 : ℝ, 0 < c2 ∧
      ∃ E : ∀ k, Set (Fin (n k) × Fin (p k) → ℝ),
        (∀ k, MeasurableSet (E k)) ∧
        TendstoProbOne (fun k => designMeasure (n k) (p k)) E ∧
        (∀ k X, X ∈ E k →
          (∀ v : Vec (p k), v ∈ nullspace (matOfDesign X) → v = 0) ∧
          (∀ w : Vec (p k), ‖w‖ ^ 2 ≤ c2 * ‖matVec (matOfDesign X) w‖ ^ 2))

/-! ### Lemma B.5, case `δ < 1` -/

set_option maxHeartbeats 1500000 in
lemma lemma_B5_lt_one {n p : ℕ → ℕ} {δ ε σ : ℝ} {ν : Measure ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin) (hlamLt : lamMin < lamMax) :
    ∃ C : ℝ, 0 < C ∧
      ∃ E : ∀ k, Set (Sample (n k) (p k)),
        (∀ k, MeasurableSet (E k)) ∧
        TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
        (∀ k ω, ω ∈ E k → ∀ lam ∈ Set.Icc lamMin lamMax,
          ‖fam.betaHat k ω lam‖ ≤ C * Real.sqrt (p k : ℝ)) := by
  haveI : IsProbabilityMeasure ν := hν.1
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) σ ν) := fun k => by
    unfold modelMeasure
    infer_instance
  obtain ⟨c1, c2, hc1, hc2, Ed, hEdmeas, hEdprob, hEdprop⟩ :=
    kashin_wishart_lt_one hδ0 hδ1 hnp hp
  obtain ⟨c5, hc5, hY⟩ := ySq_bound_probOne hδ0 hε0 hε1 hnp hp hν
  let c3 : ℝ := c2 * (1 + 2 * c1)
  have hc3 : 0 ≤ c3 := by dsimp [c3]; positivity
  let C0 : ℝ := c1 * c5 ^ 2 / (2 * lamMin ^ 2) + 4 * c3 * c5
  have hC0_pos : 0 < C0 := by dsimp [C0, c3]; positivity
  let C : ℝ := Real.sqrt C0
  have hC_pos : 0 < C := Real.sqrt_pos.mpr hC0_pos
  -- Lift the matrix event from the design measure to the full model.
  let μd : ∀ k, Measure (Fin (n k) × Fin (p k) → ℝ) := fun k => designMeasure (n k) (p k)
  let μt : ∀ k, Measure ((Fin (p k) → ℝ) × (Fin (n k) → ℝ)) := fun k =>
    (priorMeasure (p k) ν).prod (noiseMeasure (n k) σ)
  have hgood_raw := TendstoProbOne.lift_fst_prod
    (Ω := fun k => Fin (n k) × Fin (p k) → ℝ) (μ := μd) (ν := μt) hEdprob
  let MatEvent : ∀ k, Set (Sample (n k) (p k)) := fun k => {ω | ω.1 ∈ Ed k}
  have hMatEvent_meas : ∀ k, MeasurableSet (MatEvent k) := fun k =>
    (hEdmeas k).preimage measurable_fst
  have hMatEvent : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) MatEvent := by
    refine TendstoProbOne.congr_eventually ?_ hgood_raw
    exact Eventually.of_forall fun k => by ext ω; rfl
  let YBound : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    {ω | ‖yOf ω‖ ^ 2 ≤ c5 * (p k : ℝ)}
  have hYBound : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) YBound := hY
  have hYBmeas : ∀ k, MeasurableSet (YBound k) := fun k =>
    measurableSet_le measurable_norm_sq_yOf measurable_const
  have hBoth : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k => MatEvent k ∩ YBound k) :=
    TendstoProbOne.inter hMatEvent_meas hYBmeas hMatEvent hYBound
  refine ⟨C, hC_pos, fun k => MatEvent k ∩ YBound k, ?_, hBoth, ?_⟩
  · intro k
    exact (hMatEvent_meas k).inter (hYBmeas k)
  · intro k ω hω lam hlam
    rcases hω with ⟨hmat_event, hYbound⟩
    have hmatrix := hEdprop k ω.1 hmat_event
    have hlam_ge : lamMin ≤ lam := hlam.1
    have hlam_pos : 0 < lam := lt_of_lt_of_le hlamMin hlam_ge
    let b : Vec (p k) := fam.betaHat k ω lam
    have hmin : ∀ c : Vec (p k),
        lassoObj (Xof ω) (yOf ω) lam b ≤ lassoObj (Xof ω) (yOf ω) lam c :=
      fam.isMin_betaHat k ω lam hlam_pos
    by_cases hp0 : p k = 0
    · have hb0 : b = 0 := by
        ext j
        haveI : IsEmpty (Fin (p k)) := by rw [hp0]; infer_instance
        exact isEmptyElim j
      simp [b, hp0, hb0]
    · have hp_pos : 0 < p k := Nat.pos_of_ne_zero hp0
      have hpR : (0 : ℝ) < (p k : ℝ) := by exact_mod_cast hp_pos
      let K : Submodule ℝ (Vec (p k)) := nullspace (Xof ω)
      have hKashin : ‖K.starProjection b‖ ^ 2 ≤
          c1 * (l1Norm (K.starProjection b)) ^ 2 / (p k : ℝ) :=
        hmatrix.1 (K.starProjection b) (K.starProjection_apply_mem b)
      have hRow : ‖Kᗮ.starProjection b‖ ^ 2 ≤
          c2 * ‖matVec (Xof ω) (Kᗮ.starProjection b)‖ ^ 2 :=
        hmatrix.2 (Kᗮ.starProjection b) ((Kᗮ).starProjection_apply_mem b)
      have hdecomp := kashin_rowspace_decomp (Xof ω) K le_rfl hc1 hc2 hp_pos b hKashin hRow
      -- Objective consequences.
      have hobj := lasso_ineq_of_isMin (Xof ω) (yOf ω) lam b hlam_pos.le hmin
      have hXb := lasso_Xb_sq_le_of_isMin (Xof ω) (yOf ω) lam b hlam_pos.le hmin
      have hl1 := lasso_l1_le_of_isMin (Xof ω) (yOf ω) hlam_pos hmin
      have hl1_sq : (l1Norm b) ^ 2 ≤ (‖yOf ω‖ ^ 2) ^ 2 / (4 * lam ^ 2) := by
        have h0 : 0 ≤ l1Norm b := l1Norm_nonneg b
        have hsq := pow_le_pow_left₀ h0 hl1 2
        have heq : (‖yOf ω‖ ^ 2 / (2 * lam)) ^ 2 =
            (‖yOf ω‖ ^ 2) ^ 2 / (4 * lam ^ 2) := by
          field_simp [hlam_pos.ne']
          ring
        rwa [heq] at hsq
      have hterm1 : (2 * c1 / (p k : ℝ)) * (l1Norm b) ^ 2 ≤
          (c1 * c5 ^ 2 / (2 * lamMin ^ 2)) * (p k : ℝ) := by
        have hstep1 : (2 * c1 / (p k : ℝ)) * (l1Norm b) ^ 2 ≤
            (2 * c1 / (p k : ℝ)) * ((‖yOf ω‖ ^ 2) ^ 2 / (4 * lam ^ 2)) :=
          mul_le_mul_of_nonneg_left hl1_sq (by positivity)
        have hstep2 : (2 * c1 / (p k : ℝ)) * ((‖yOf ω‖ ^ 2) ^ 2 / (4 * lam ^ 2)) =
            c1 * (‖yOf ω‖ ^ 2) ^ 2 / (2 * lam ^ 2 * (p k : ℝ)) := by
          field_simp [hlam_pos.ne', hpR.ne']
          ring
        have hy4 : (‖yOf ω‖ ^ 2) ^ 2 ≤ (c5 * (p k : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hYbound 2
        have hnum : c1 * (‖yOf ω‖ ^ 2) ^ 2 ≤ c1 * (c5 * (p k : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hy4 hc1.le
        have hlam_sq : lamMin ^ 2 ≤ lam ^ 2 :=
          pow_le_pow_left₀ hlamMin.le hlam_ge 2
        have hden_le : 2 * lamMin ^ 2 * (p k : ℝ) ≤ 2 * lam ^ 2 * (p k : ℝ) := by
          have hcoef : 2 * lamMin ^ 2 ≤ 2 * lam ^ 2 := by linarith
          exact mul_le_mul_of_nonneg_right hcoef hpR.le
        have hstep3a : c1 * (‖yOf ω‖ ^ 2) ^ 2 / (2 * lam ^ 2 * (p k : ℝ)) ≤
            c1 * (c5 * (p k : ℝ)) ^ 2 / (2 * lam ^ 2 * (p k : ℝ)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
        have hden_pos : 0 < 2 * lamMin ^ 2 * (p k : ℝ) := by positivity
        have hstep3b : c1 * (c5 * (p k : ℝ)) ^ 2 / (2 * lam ^ 2 * (p k : ℝ)) ≤
            c1 * (c5 * (p k : ℝ)) ^ 2 / (2 * lamMin ^ 2 * (p k : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
        have hstep4 : c1 * (c5 * (p k : ℝ)) ^ 2 / (2 * lamMin ^ 2 * (p k : ℝ)) =
            (c1 * c5 ^ 2 / (2 * lamMin ^ 2)) * (p k : ℝ) := by
          field_simp [hlamMin.ne', hpR.ne']
        calc
          (2 * c1 / (p k : ℝ)) * (l1Norm b) ^ 2
              ≤ c1 * (‖yOf ω‖ ^ 2) ^ 2 / (2 * lam ^ 2 * (p k : ℝ)) := by
                rw [← hstep2]; exact hstep1
          _ ≤ c1 * (c5 * (p k : ℝ)) ^ 2 / (2 * lam ^ 2 * (p k : ℝ)) := hstep3a
          _ ≤ c1 * (c5 * (p k : ℝ)) ^ 2 / (2 * lamMin ^ 2 * (p k : ℝ)) := hstep3b
          _ = (c1 * c5 ^ 2 / (2 * lamMin ^ 2)) * (p k : ℝ) := hstep4
      have hterm2 : c3 * ‖matVec (Xof ω) b‖ ^ 2 ≤ (4 * c3 * c5) * (p k : ℝ) := by
        have h1 : c3 * ‖matVec (Xof ω) b‖ ^ 2 ≤ c3 * (4 * ‖yOf ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hXb hc3
        have h2 : c3 * (4 * ‖yOf ω‖ ^ 2) ≤ c3 * (4 * (c5 * (p k : ℝ))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYbound (by norm_num)) hc3
        calc
          c3 * ‖matVec (Xof ω) b‖ ^ 2 ≤ c3 * (4 * ‖yOf ω‖ ^ 2) := h1
          _ ≤ c3 * (4 * (c5 * (p k : ℝ))) := h2
          _ = (4 * c3 * c5) * (p k : ℝ) := by ring
      have hbound_sq : ‖b‖ ^ 2 ≤ C0 * (p k : ℝ) := by
        calc
          ‖b‖ ^ 2 ≤ (2 * c1 / (p k : ℝ)) * (l1Norm b) ^ 2 +
              c3 * ‖matVec (Xof ω) b‖ ^ 2 := hdecomp
          _ ≤ (c1 * c5 ^ 2 / (2 * lamMin ^ 2)) * (p k : ℝ) +
                (4 * c3 * c5) * (p k : ℝ) := add_le_add hterm1 hterm2
          _ = C0 * (p k : ℝ) := by dsimp [C0]; ring
      have hsqrt := Real.le_sqrt_of_sq_le hbound_sq
      have hmul : Real.sqrt (C0 * (p k : ℝ)) = Real.sqrt C0 * Real.sqrt (p k : ℝ) :=
        Real.sqrt_mul hC0_pos.le _
      rw [hmul] at hsqrt
      exact hsqrt

/-! ### Lemma B.5, case `δ > 1` -/

set_option maxHeartbeats 1000000 in
lemma lemma_B5_gt_one {n p : ℕ → ℕ} {δ ε σ : ℝ} {ν : Measure ℝ}
    (hδ0 : 0 < δ) (hδ1 : 1 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin) (hlamLt : lamMin < lamMax) :
    ∃ C : ℝ, 0 < C ∧
      ∃ E : ∀ k, Set (Sample (n k) (p k)),
        (∀ k, MeasurableSet (E k)) ∧
        TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
        (∀ k ω, ω ∈ E k → ∀ lam ∈ Set.Icc lamMin lamMax,
          ‖fam.betaHat k ω lam‖ ≤ C * Real.sqrt (p k : ℝ)) := by
  haveI : IsProbabilityMeasure ν := hν.1
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) σ ν) := fun k => by
    unfold modelMeasure
    infer_instance
  obtain ⟨c2, hc2, Ed, hEdmeas, hEdprob, hEdprop⟩ :=
    wishart_rowspace_gt_one hδ0 hδ1 hnp hp
  obtain ⟨c5, hc5, hY⟩ := ySq_bound_probOne hδ0 hε0 hε1 hnp hp hν
  let C0 : ℝ := 4 * c2 * c5
  have hC0_pos : 0 < C0 := by dsimp [C0]; positivity
  let C : ℝ := Real.sqrt C0
  have hC_pos : 0 < C := Real.sqrt_pos.mpr hC0_pos
  let μd : ∀ k, Measure (Fin (n k) × Fin (p k) → ℝ) := fun k => designMeasure (n k) (p k)
  let μt : ∀ k, Measure ((Fin (p k) → ℝ) × (Fin (n k) → ℝ)) := fun k =>
    (priorMeasure (p k) ν).prod (noiseMeasure (n k) σ)
  have hgood_raw := TendstoProbOne.lift_fst_prod
    (Ω := fun k => Fin (n k) × Fin (p k) → ℝ) (μ := μd) (ν := μt) hEdprob
  let MatEvent : ∀ k, Set (Sample (n k) (p k)) := fun k => {ω | ω.1 ∈ Ed k}
  have hMatEvent_meas : ∀ k, MeasurableSet (MatEvent k) := fun k =>
    (hEdmeas k).preimage measurable_fst
  have hMatEvent : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) MatEvent := by
    refine TendstoProbOne.congr_eventually ?_ hgood_raw
    exact Eventually.of_forall fun k => by ext ω; rfl
  let YBound : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    {ω | ‖yOf ω‖ ^ 2 ≤ c5 * (p k : ℝ)}
  have hYBmeas : ∀ k, MeasurableSet (YBound k) := fun k =>
    measurableSet_le measurable_norm_sq_yOf measurable_const
  have hBoth : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k => MatEvent k ∩ YBound k) :=
    TendstoProbOne.inter hMatEvent_meas hYBmeas hMatEvent hY
  refine ⟨C, hC_pos, fun k => MatEvent k ∩ YBound k, ?_, hBoth, ?_⟩
  · intro k
    exact (hMatEvent_meas k).inter (hYBmeas k)
  · intro k ω hω lam hlam
    rcases hω with ⟨hmat_event, hYbound⟩
    have hmatrix := hEdprop k ω.1 hmat_event
    have hlam_ge : lamMin ≤ lam := hlam.1
    have hlam_pos : 0 < lam := lt_of_lt_of_le hlamMin hlam_ge
    let b : Vec (p k) := fam.betaHat k ω lam
    have hmin : ∀ c : Vec (p k),
        lassoObj (Xof ω) (yOf ω) lam b ≤ lassoObj (Xof ω) (yOf ω) lam c :=
      fam.isMin_betaHat k ω lam hlam_pos
    by_cases hp0 : p k = 0
    · have hb0 : b = 0 := by
        ext j
        haveI : IsEmpty (Fin (p k)) := by rw [hp0]; infer_instance
        exact isEmptyElim j
      simp [b, hp0, hb0]
    · have hp_pos : 0 < p k := Nat.pos_of_ne_zero hp0
      have hpR : (0 : ℝ) < (p k : ℝ) := by exact_mod_cast hp_pos
      have hXb := lasso_Xb_sq_le_of_isMin (Xof ω) (yOf ω) lam b hlam_pos.le hmin
      have hbound := hmatrix.2 b
      have h1 : c2 * ‖matVec (Xof ω) b‖ ^ 2 ≤ c2 * (4 * ‖yOf ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hXb hc2.le
      have h2 : c2 * (4 * ‖yOf ω‖ ^ 2) ≤ c2 * (4 * (c5 * (p k : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYbound (by norm_num)) hc2.le
      have hbound_sq : ‖b‖ ^ 2 ≤ C0 * (p k : ℝ) := by
        calc
          ‖b‖ ^ 2 ≤ c2 * ‖matVec (Xof ω) b‖ ^ 2 := hbound
          _ ≤ c2 * (4 * ‖yOf ω‖ ^ 2) := h1
          _ ≤ c2 * (4 * (c5 * (p k : ℝ))) := h2
          _ = C0 * (p k : ℝ) := by dsimp [C0]; ring
      have hsqrt := Real.le_sqrt_of_sq_le hbound_sq
      have hmul : Real.sqrt (C0 * (p k : ℝ)) = Real.sqrt C0 * Real.sqrt (p k : ℝ) :=
        Real.sqrt_mul hC0_pos.le _
      rw [hmul] at hsqrt
      exact hsqrt

/-! ### Lemma B.5, case `δ = 1` -/

lemma norm_le_of_sq_le_mul_sq_sqrt {x C q : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (h : x ^ 2 ≤ C ^ 2 * q) : x ≤ C * Real.sqrt q := by
  have hrhs : 0 ≤ C * Real.sqrt q := mul_nonneg hC (Real.sqrt_nonneg q)
  have hsq : x ^ 2 ≤ (C * Real.sqrt q) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hq]
    exact h
  exact (sq_le_sq₀ hx hrhs).mp hsq

set_option maxHeartbeats 2000000 in
lemma lemma_B5_eq_one {n p : ℕ → ℕ} {δ ε σ : ℝ} {ν : Measure ℝ}
    (hδ0 : 0 < δ) (hδeq : δ = 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin) (hlamLt : lamMin < lamMax) :
    ∃ C : ℝ, 0 < C ∧
      ∃ E : ∀ k, Set (Sample (n k) (p k)),
        (∀ k, MeasurableSet (E k)) ∧
        TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
        (∀ k ω, ω ∈ E k → ∀ lam ∈ Set.Icc lamMin lamMax,
          ‖fam.betaHat k ω lam‖ ≤ C * Real.sqrt (p k : ℝ)) := by
  haveI : IsProbabilityMeasure ν := hν.1
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) σ ν) := fun k => by
    unfold modelMeasure
    infer_instance
  let s : ℕ → ℕ := fun k => (p k + 99) / 100
  have hsp : Tendsto (fun k => (s k : ℝ) / (p k : ℝ)) atTop (𝓝 (1 / 100)) := by
    have hpR : Tendsto (fun k => (p k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hp
    have hinv : Tendsto (fun k => ((p k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hpR
    have hup : Tendsto (fun k => (1 / 100 : ℝ) + ((p k : ℝ))⁻¹) atTop (𝓝 (1 / 100)) := by
      simpa using (tendsto_const_nhds.add hinv : Tendsto
        (fun k => (1 / 100 : ℝ) + ((p k : ℝ))⁻¹) atTop (𝓝 ((1 / 100 : ℝ) + 0)))
    have hp_pos : ∀ᶠ k in atTop, 0 < p k := hp.eventually (Ioi_mem_atTop 0)
    have hlow : ∀ᶠ k in atTop, (1 / 100 : ℝ) ≤ (s k : ℝ) / (p k : ℝ) := by
      filter_upwards [hp_pos] with k hk
      have hkR : (0 : ℝ) < (p k : ℝ) := by exact_mod_cast hk
      have hmul : p k ≤ 100 * s k := by dsimp [s]; omega
      have hmulR : (p k : ℝ) ≤ 100 * (s k : ℝ) := by exact_mod_cast hmul
      rw [le_div_iff₀ hkR]
      linarith
    have hhigh : ∀ᶠ k in atTop,
        (s k : ℝ) / (p k : ℝ) ≤ (1 / 100 : ℝ) + ((p k : ℝ))⁻¹ := by
      filter_upwards [hp_pos] with k hk
      have hkR : (0 : ℝ) < (p k : ℝ) := by exact_mod_cast hk
      have hmul : 100 * s k ≤ p k + 99 := by dsimp [s]; omega
      have hmulR : 100 * (s k : ℝ) ≤ (p k : ℝ) + 99 := by exact_mod_cast hmul
      have hbound : (s k : ℝ) ≤ (p k : ℝ) / 100 + 1 := by linarith
      calc
        (s k : ℝ) / (p k : ℝ) ≤ ((p k : ℝ) / 100 + 1) / (p k : ℝ) :=
          div_le_div_of_nonneg_right hbound hkR.le
        _ = (1 / 100 : ℝ) + ((p k : ℝ))⁻¹ := by field_simp [hkR.ne']
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup hlow hhigh
  have hnp1 : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 1) := by
    simpa [hδeq] using hnp
  obtain ⟨c5, hc5, hY⟩ := ySq_bound_probOne hδ0 hε0 hε1 hnp hp hν
  let L : ℝ := c5 / (2 * lamMin)
  have hL_pos : 0 < L := by dsimp [L]; positivity
  let Ms : ℝ := 100000000
  have hMs_pos : 0 < Ms := by norm_num [Ms]
  let Csmall : ℝ := Real.sqrt Ms * L
  let Clarge : ℝ := (40 / 3 : ℝ) * Real.sqrt c5
  have hCsmall_pos : 0 < Csmall := by
    dsimp [Csmall]
    have : 0 < Real.sqrt Ms := Real.sqrt_pos.mpr hMs_pos
    positivity
  have hClarge_pos : 0 < Clarge := by
    dsimp [Clarge]
    have : 0 < Real.sqrt c5 := Real.sqrt_pos.mpr hc5
    positivity
  let C : ℝ := max Csmall Clarge
  have hC_pos : 0 < C := lt_of_lt_of_le hCsmall_pos (le_max_left _ _)
  -- Lift the three design-level events to the full Gaussian model.
  let μd : ∀ k, Measure (Fin (n k) × Fin (p k) → ℝ) := fun k => designMeasure (n k) (p k)
  let μt : ∀ k, Measure ((Fin (p k) → ℝ) × (Fin (n k) → ℝ)) := fun k =>
    (priorMeasure (p k) ν).prod (noiseMeasure (n k) σ)
  let OpGood : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    {ω | |opNorm2 (Xof ω) - 2| < 1}
  let B4Good : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    {ω | ∀ S : Finset (Fin (p k)), S.card = s k → SubMatrixGood (Xof ω) S (1 / 2)}
  let YBound : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    {ω | ‖yOf ω‖ ^ 2 ≤ c5 * (p k : ℝ)}
  have hOp_design : TendstoProbOne (fun k => designMeasure (n k) (p k))
      (fun k X => |opNorm2 (matOfDesign X) - 2| < 1) := by
    have h0 := (opNorm2_design_tendstoInProb (δ := 1) zero_lt_one hnp1).tendstoProbOne_lt
      (fun k => measurable_opNorm2_matOfDesign) (by norm_num : (0 : ℝ) < 1)
    simpa [Real.sqrt_one, show (1 : ℝ) + 1 = 2 by norm_num] using h0
  have hB4_design : TendstoProbOne (fun k => designMeasure (n k) (p k))
      (fun k X => ∀ S : Finset (Fin (p k)), S.card = s k →
        SubMatrixGood (matOfDesign X) S (1 / 2)) :=
    lemma_B4 (n := n) (p := p) (s := s) hnp1 hsp hp
  have hOp_raw := TendstoProbOne.lift_fst_prod
    (Ω := fun k => Fin (n k) × Fin (p k) → ℝ) (μ := μd) (ν := μt) hOp_design
  have hB4_raw := TendstoProbOne.lift_fst_prod
    (Ω := fun k => Fin (n k) × Fin (p k) → ℝ) (μ := μd) (ν := μt) hB4_design
  have hOp : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) OpGood := by
    refine TendstoProbOne.congr_eventually ?_ hOp_raw
    exact Eventually.of_forall fun k => by ext ω; rfl
  have hB4 : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) B4Good := by
    refine TendstoProbOne.congr_eventually ?_ hB4_raw
    exact Eventually.of_forall fun k => by ext ω; rfl
  have hOpmeas : ∀ k, MeasurableSet (OpGood k) := fun k =>
    measurableSet_abs_sub_lt measurable_opNorm2_Xof 2 1
  have hB4meas : ∀ k, MeasurableSet (B4Good k) := fun k =>
    (measurableSet_B4_good (n := n k) (p := p k) (s := s k)).preimage measurable_fst
  have hYmeas : ∀ k, MeasurableSet (YBound k) := fun k =>
    measurableSet_le measurable_norm_sq_yOf measurable_const
  have hOpB4 : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k => OpGood k ∩ B4Good k) :=
    TendstoProbOne.inter_measurable_right hB4meas hOp hB4
  have hAll : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k => OpGood k ∩ B4Good k ∩ YBound k) :=
    TendstoProbOne.inter_measurable_right hYmeas hOpB4 hY
  let E : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    (OpGood k ∩ B4Good k ∩ YBound k) ∩ {_ω | 0 < p k}
  have hEmeas : ∀ k, MeasurableSet (E k) := by
    intro k
    exact ((hOpmeas k).inter (hB4meas k)).inter (hYmeas k) |>.inter
      (measurableSet_lt measurable_const measurable_const)
  have hEprob : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E := by
    refine TendstoProbOne.mono_eventually ?_ hAll
    filter_upwards [hp.eventually (Ioi_mem_atTop 0)] with k hk _ω hω
    exact ⟨hω, hk⟩
  refine Exists.intro C ?_
  refine And.intro hC_pos ?_
  refine Exists.intro E ?_
  refine And.intro hEmeas ?_
  refine And.intro hEprob ?_
  intro k ω hω lam hlam
  rcases hω with ⟨⟨⟨hOpω, hB4ω⟩, hYω⟩, hp_pos_mem⟩
  have hp_pos : 0 < p k := hp_pos_mem
  have hOpω' : |opNorm2 (Xof ω) - 2| < 1 := by simpa [OpGood] using hOpω
  have hB4ω' : ∀ S : Finset (Fin (p k)), S.card = s k → SubMatrixGood (Xof ω) S (1 / 2) := by
    simpa [B4Good] using hB4ω
  have hYω' : ‖yOf ω‖ ^ 2 ≤ c5 * (p k : ℝ) := by simpa [YBound] using hYω
  have hp_posR : (0 : ℝ) < (p k : ℝ) := by exact_mod_cast hp_pos
  have hs1 : 1 ≤ s k := by dsimp [s]; omega
  have hs_le_p : s k ≤ p k := by dsimp [s]; omega
  have hp_le_100s : p k ≤ 100 * s k := by dsimp [s]; omega
  have hs_posR : (0 : ℝ) < (s k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hs1)
  have hop_le : opNorm2 (Xof ω) ≤ 3 := by
    have hlt := (abs_lt.mp hOpω').2
    linarith
  have hlam_ge : lamMin ≤ lam := hlam.1
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlamMin hlam_ge
  let b : Vec (p k) := fam.betaHat k ω lam
  have hmin : ∀ c : Vec (p k),
      lassoObj (Xof ω) (yOf ω) lam b ≤ lassoObj (Xof ω) (yOf ω) lam c :=
    fam.isMin_betaHat k ω lam hlam_pos
  have hXb : ‖matVec (Xof ω) b‖ ^ 2 ≤ 4 * ‖yOf ω‖ ^ 2 :=
    lasso_Xb_sq_le_of_isMin (Xof ω) (yOf ω) lam b hlam_pos.le hmin
  have hXb_c5 : ‖matVec (Xof ω) b‖ ^ 2 ≤ 4 * c5 * (p k : ℝ) := by
    calc
      ‖matVec (Xof ω) b‖ ^ 2 ≤ 4 * ‖yOf ω‖ ^ 2 := hXb
      _ ≤ 4 * (c5 * (p k : ℝ)) := mul_le_mul_of_nonneg_left hYω' (by norm_num)
      _ = 4 * c5 * (p k : ℝ) := by ring
  have hl1 : l1Norm b ≤ ‖yOf ω‖ ^ 2 / (2 * lam) :=
    lasso_l1_le_of_isMin (Xof ω) (yOf ω) hlam_pos hmin
  have hl1_bound : l1Norm b ≤ L * (p k : ℝ) := by
    have hden_le : 2 * lamMin ≤ 2 * lam := by linarith
    have hstep1 : ‖yOf ω‖ ^ 2 / (2 * lam) ≤ ‖yOf ω‖ ^ 2 / (2 * lamMin) := by
      have hnum : 0 ≤ ‖yOf ω‖ ^ 2 := sq_nonneg _
      exact div_le_div_of_nonneg_left hnum (by positivity) hden_le
    have hstep2 : ‖yOf ω‖ ^ 2 / (2 * lamMin) ≤ (c5 * (p k : ℝ)) / (2 * lamMin) :=
      div_le_div_of_nonneg_right hYω' (by positivity)
    have heq : (c5 * (p k : ℝ)) / (2 * lamMin) = L * (p k : ℝ) := by
      dsimp [L]; field_simp [hlamMin.ne']
    calc
      l1Norm b ≤ ‖yOf ω‖ ^ 2 / (2 * lam) := hl1
      _ ≤ ‖yOf ω‖ ^ 2 / (2 * lamMin) := hstep1
      _ ≤ (c5 * (p k : ℝ)) / (2 * lamMin) := hstep2
      _ = L * (p k : ℝ) := heq
  by_cases hb0 : b = 0
  · have h0norm : ‖b‖ = 0 := by simp [hb0]
    have : 0 ≤ C * Real.sqrt (p k : ℝ) := mul_nonneg hC_pos.le (Real.sqrt_nonneg _)
    simpa [b, h0norm] using this
  · have hl1_pos : 0 < l1Norm b :=
      lt_of_lt_of_le (norm_pos_iff.mpr hb0) (l1Norm_le_norm b)
    have hnorm_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
    have hl1sq_pos : 0 < (l1Norm b) ^ 2 := pow_pos hl1_pos 2
    by_cases hratio : (p k : ℝ) * ‖b‖ ^ 2 / (l1Norm b) ^ 2 < Ms
    · -- Small-ratio branch: `‖b‖ ≤ √M · c5/(2λmin) · √p`.
      have hmul : (p k : ℝ) * ‖b‖ ^ 2 < Ms * (l1Norm b) ^ 2 :=
        (div_lt_iff₀ hl1sq_pos).mp hratio
      have hMs_le : Ms * (l1Norm b) ^ 2 ≤ Ms * (L * (p k : ℝ)) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hMs_pos.le
        exact pow_le_pow_left₀ (l1Norm_nonneg b) hl1_bound 2
      have hsq_raw : (p k : ℝ) * ‖b‖ ^ 2 ≤ (p k : ℝ) * (Ms * L ^ 2 * (p k : ℝ)) := by
        have htrans : (p k : ℝ) * ‖b‖ ^ 2 ≤ Ms * (L * (p k : ℝ)) ^ 2 :=
          le_of_lt (lt_of_lt_of_le hmul hMs_le)
        calc
          (p k : ℝ) * ‖b‖ ^ 2 ≤ Ms * (L * (p k : ℝ)) ^ 2 := htrans
          _ = (p k : ℝ) * (Ms * L ^ 2 * (p k : ℝ)) := by ring
      have hsq : ‖b‖ ^ 2 ≤ Ms * L ^ 2 * (p k : ℝ) :=
        le_of_mul_le_mul_left hsq_raw hp_posR
      have hnorm_le : ‖b‖ ≤ Csmall * Real.sqrt (p k : ℝ) := by
        dsimp [Csmall]
        apply norm_le_of_sq_le_mul_sq_sqrt (x := ‖b‖) (C := Real.sqrt Ms * L)
          (q := (p k : ℝ)) (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hL_pos.le) hp_posR.le
        calc
          ‖b‖ ^ 2 ≤ Ms * L ^ 2 * (p k : ℝ) := hsq
          _ = (Real.sqrt Ms) ^ 2 * L ^ 2 * (p k : ℝ) := by rw [Real.sq_sqrt hMs_pos.le]
          _ = ((Real.sqrt Ms * L) ^ 2) * (p k : ℝ) := by ring
      exact le_trans hnorm_le
        (mul_le_mul_of_nonneg_right (le_max_left Csmall Clarge) (Real.sqrt_nonneg _))
    · -- Large-ratio branch: use Lemma B.3 and the δ = 1 submatrix lower bound.
      have hratio_ge : Ms ≤ (p k : ℝ) * ‖b‖ ^ 2 / (l1Norm b) ^ 2 := le_of_not_gt hratio
      let a : Fin (p k) → ℝ := fun j => |b j|
      have ha_nonneg : ∀ j, 0 ≤ a j := fun j => abs_nonneg _
      obtain ⟨T, hTcard, hTmax⟩ := exists_top_finset (a := a)
        ha_nonneg (s := s k) hs1 (by simpa using hs_le_p)
      have hsum_sq_abs : (∑ j : Fin (p k), (a j) ^ 2) = ‖b‖ ^ 2 := by
        rw [norm_sq_eq_sum_sq]
        apply Finset.sum_congr rfl
        intro j _
        simp [a, sq_abs]
      have hsum_abs : (∑ j : Fin (p k), a j) = l1Norm b := rfl
      have hM_hyp : (Fintype.card (Fin (p k)) : ℝ) * (∑ j : Fin (p k), (a j) ^ 2) /
          (∑ j : Fin (p k), a j) ^ 2 ≥ Ms := by
        simpa [hsum_sq_abs, hsum_abs] using hratio_ge
      have hB3 := B3_finset (a := a) ha_nonneg T hTmax (by norm_num [Ms] : (1 : ℝ) < Ms)
        hM_hyp (by omega)
      have hratio_cube : (p k : ℝ) ^ 3 / (Ms * (s k : ℝ) ^ 3) ≤ 1 / 100 := by
        have hpow : (p k : ℝ) ^ 3 ≤ (100 * (s k : ℝ)) ^ 3 := by
          apply pow_le_pow_left₀ hp_posR.le
          exact_mod_cast hp_le_100s
        have hs3pos : 0 < (s k : ℝ) ^ 3 := pow_pos hs_posR 3
        have hdenpos : 0 < Ms * (s k : ℝ) ^ 3 := mul_pos hMs_pos hs3pos
        rw [div_le_iff₀ hdenpos]
        calc
          (p k : ℝ) ^ 3 ≤ (100 * (s k : ℝ)) ^ 3 := hpow
          _ = 1000000 * (s k : ℝ) ^ 3 := by norm_num; ring
          _ = (1 / 100) * (Ms * (s k : ℝ) ^ 3) := by norm_num [Ms]; ring
      have hTfrac : (99 / 100 : ℝ) ≤
          (∑ j ∈ T, (a j) ^ 2) / (∑ j : Fin (p k), (a j) ^ 2) := by
        have hB3' : 1 - (p k : ℝ) ^ 3 / (Ms * (s k : ℝ) ^ 3) ≤
            (∑ j ∈ T, (a j) ^ 2) / (∑ j : Fin (p k), (a j) ^ 2) := by
          simpa [Fintype.card_fin, hTcard] using hB3
        have hlow : (99 / 100 : ℝ) ≤ 1 - (p k : ℝ) ^ 3 / (Ms * (s k : ℝ) ^ 3) := by
          linarith
        exact le_trans hlow hB3'
      have hTsum : (∑ j ∈ T, (a j) ^ 2) = ‖restrictTo T b‖ ^ 2 := by
        rw [sum_sq_restrictTo]
        apply Finset.sum_congr rfl
        intro j _
        simp [a, sq_abs]
      have hTnorm_sq99 : (99 / 100) * ‖b‖ ^ 2 ≤ ‖restrictTo T b‖ ^ 2 := by
        have hfrac' : (99 / 100 : ℝ) ≤
            ‖restrictTo T b‖ ^ 2 / ‖b‖ ^ 2 := by
          simpa [hTsum, hsum_sq_abs] using hTfrac
        have hb2pos : 0 < ‖b‖ ^ 2 := pow_pos hnorm_pos 2
        have := (le_div_iff₀ hb2pos).mp hfrac'
        linarith
      have hTnorm_sq81 : (81 / 100) * ‖b‖ ^ 2 ≤ ‖restrictTo T b‖ ^ 2 := by
        have hmul : (81 / 100 : ℝ) * ‖b‖ ^ 2 ≤ (99 / 100) * ‖b‖ ^ 2 := by
          nlinarith [sq_nonneg ‖b‖]
        linarith
      have hT_lower : (9 / 10) * ‖b‖ ≤ ‖restrictTo T b‖ := by
        have hsq : ((9 / 10) * ‖b‖) ^ 2 ≤ ‖restrictTo T b‖ ^ 2 := by
          calc
            ((9 / 10) * ‖b‖) ^ 2 = (81 / 100) * ‖b‖ ^ 2 := by ring
            _ ≤ ‖restrictTo T b‖ ^ 2 := hTnorm_sq81
        exact (sq_le_sq₀ (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _)).mp hsq
      have hsplit := norm_sq_split_restrictTo T b
      have hcomp_sq_le : ‖restrictTo (Finset.univ \ T) b‖ ^ 2 ≤ (1 / 10 * ‖b‖) ^ 2 := by
        have hcomp_sq : ‖restrictTo (Finset.univ \ T) b‖ ^ 2 ≤ (1 / 100) * ‖b‖ ^ 2 := by
          linarith [hTnorm_sq99, hsplit]
        calc
          ‖restrictTo (Finset.univ \ T) b‖ ^ 2 ≤ (1 / 100) * ‖b‖ ^ 2 := hcomp_sq
          _ = (1 / 10 * ‖b‖) ^ 2 := by ring
      have hcomp_upper : ‖restrictTo (Finset.univ \ T) b‖ ≤ (1 / 10) * ‖b‖ := by
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp hcomp_sq_le
      have hXT_lower : (1 / 2) * ‖restrictTo T b‖ ≤ ‖matVec (Xof ω) (restrictTo T b)‖ :=
        hB4ω' T hTcard (restrictTo T b) (support_restrictTo_subset T b)
      have hXcomp_le : ‖matVec (Xof ω) (restrictTo (Finset.univ \ T) b)‖ ≤
          (3 / 10) * ‖b‖ := by
        have h1 := norm_matVec_le_opNorm2_mul (Xof ω) (restrictTo (Finset.univ \ T) b)
        have hop_nonneg : 0 ≤ opNorm2 (Xof ω) := norm_nonneg _
        calc
          ‖matVec (Xof ω) (restrictTo (Finset.univ \ T) b)‖
              ≤ opNorm2 (Xof ω) * ‖restrictTo (Finset.univ \ T) b‖ := h1
          _ ≤ 3 * ‖restrictTo (Finset.univ \ T) b‖ :=
              mul_le_mul_of_nonneg_right hop_le (norm_nonneg _)
          _ ≤ 3 * ((1 / 10) * ‖b‖) := mul_le_mul_of_nonneg_left hcomp_upper (by norm_num)
          _ = (3 / 10) * ‖b‖ := by ring
      have hmatEq : matVec (Xof ω) b =
          matVec (Xof ω) (restrictTo T b) +
            matVec (Xof ω) (restrictTo (Finset.univ \ T) b) := by
        rw [← matVec_add, restrictTo_add_compl]
      have hXb_lower : (3 / 20) * ‖b‖ ≤ ‖matVec (Xof ω) b‖ := by
        have htri := norm_sub_le (matVec (Xof ω) b)
          (matVec (Xof ω) (restrictTo (Finset.univ \ T) b))
        have hsubEq : matVec (Xof ω) b -
            matVec (Xof ω) (restrictTo (Finset.univ \ T) b) =
            matVec (Xof ω) (restrictTo T b) := by
          rw [hmatEq]
          abel
        rw [hsubEq] at htri
        have hXT_920 : (9 / 20) * ‖b‖ ≤ ‖matVec (Xof ω) (restrictTo T b)‖ := by
          calc
            (9 / 20) * ‖b‖ = (1 / 2) * ((9 / 10) * ‖b‖) := by ring
            _ ≤ (1 / 2) * ‖restrictTo T b‖ := mul_le_mul_of_nonneg_left hT_lower (by norm_num)
            _ ≤ ‖matVec (Xof ω) (restrictTo T b)‖ := hXT_lower
        linarith
      have hnorm_sq_large : ‖b‖ ^ 2 ≤ Clarge ^ 2 * (p k : ℝ) := by
        have hsq_low : (3 / 20 : ℝ) ^ 2 * ‖b‖ ^ 2 ≤ ‖matVec (Xof ω) b‖ ^ 2 := by
          have hpow := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 20) (norm_nonneg b))
            hXb_lower 2
          calc
            (3 / 20 : ℝ) ^ 2 * ‖b‖ ^ 2 = ((3 / 20) * ‖b‖) ^ 2 := by ring
            _ ≤ ‖matVec (Xof ω) b‖ ^ 2 := hpow
        have hClarge_sq : Clarge ^ 2 = (1600 / 9 : ℝ) * c5 := by
          dsimp [Clarge]
          rw [mul_pow, Real.sq_sqrt hc5.le]
          norm_num
        have hlow : (9 / 400 : ℝ) * ‖b‖ ^ 2 ≤ 4 * c5 * (p k : ℝ) := by
          calc
            (9 / 400 : ℝ) * ‖b‖ ^ 2 = (3 / 20 : ℝ) ^ 2 * ‖b‖ ^ 2 := by norm_num
            _ ≤ ‖matVec (Xof ω) b‖ ^ 2 := hsq_low
            _ ≤ 4 * c5 * (p k : ℝ) := hXb_c5
        have hb2 : ‖b‖ ^ 2 ≤ (1600 / 9 : ℝ) * c5 * (p k : ℝ) := by
          linarith
        calc
          ‖b‖ ^ 2 ≤ (1600 / 9 : ℝ) * c5 * (p k : ℝ) := hb2
          _ = Clarge ^ 2 * (p k : ℝ) := by rw [hClarge_sq]
      have hnorm_le : ‖b‖ ≤ Clarge * Real.sqrt (p k : ℝ) := by
        apply norm_le_of_sq_le_mul_sq_sqrt (norm_nonneg _) hClarge_pos.le hp_posR.le hnorm_sq_large
      exact le_trans hnorm_le
        (mul_le_mul_of_nonneg_right (le_max_right Csmall Clarge) (Real.sqrt_nonneg _))

/-! ### Lemma B.5, all cases -/

lemma lemma_B5 {n p : ℕ → ℕ} {δ ε σ : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin) (hlamLt : lamMin < lamMax) :
    ∃ C : ℝ, 0 < C ∧
      ∃ E : ∀ k, Set (Sample (n k) (p k)),
        (∀ k, MeasurableSet (E k)) ∧
        TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
        (∀ k ω, ω ∈ E k → ∀ lam ∈ Set.Icc lamMin lamMax,
          ‖fam.betaHat k ω lam‖ ≤ C * Real.sqrt (p k : ℝ)) := by
  by_cases hlt : δ < 1
  · exact lemma_B5_lt_one hδ hlt hε0 hε1 hnp hp hν fam hlamMin hlamLt
  · have hge1 : 1 ≤ δ := le_of_not_gt hlt
    by_cases hgt : 1 < δ
    · exact lemma_B5_gt_one hδ hgt hε0 hε1 hnp hp hν fam hlamMin hlamLt
    · have hle1 : δ ≤ 1 := le_of_not_gt hgt
      have hδeq : δ = 1 := le_antisymm hle1 hge1
      exact lemma_B5_eq_one hδ hδeq hε0 hε1 hnp hp hν fam hlamMin hlamLt

end
end LassoFDR
