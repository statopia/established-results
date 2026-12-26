import AppendixA
import MatrixBounds
import Mathlib.Analysis.SpecialFunctions.Stirling

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section

/-! ### Probability helpers -/

lemma TendstoInProb.tendstoProbOne_lt {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {f : ∀ k, Ω k → ℝ} {c : ℝ} (hf : ∀ k, Measurable (f k))
    (h : TendstoInProb μ f c) {ε : ℝ} (hε : 0 < ε) :
    TendstoProbOne μ (fun k => {ω : Ω k | |f k ω - c| < ε}) := by
  unfold TendstoProbOne
  have hcompl : (fun k => (μ k {ω : Ω k | |f k ω - c| < ε}).toReal) =
      fun k => 1 - (μ k {ω : Ω k | ε ≤ |f k ω - c|}).toReal := by
    funext k
    have hset : {ω : Ω k | |f k ω - c| < ε} =
        ({ω : Ω k | ε ≤ |f k ω - c|})ᶜ := by
      ext ω
      simp [not_le]
    rw [hset]
    have hmeas : MeasurableSet {ω : Ω k | ε ≤ |f k ω - c|} := by
      exact measurableSet_le measurable_const ((hf k).sub measurable_const).abs
    exact ENNReal.toReal_compl_eq_one_sub (μ k) hmeas
  rw [hcompl]
  have h0 := h ε hε
  have hlim : Tendsto (fun k => 1 - (μ k {ω : Ω k | ε ≤ |f k ω - c|}).toReal)
      atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub h0
  simpa using hlim

lemma TendstoProbOne.congr_eventually {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {A B : ∀ k, Set (Ω k)}
    (h : ∀ᶠ k in atTop, A k = B k)
    (hA : TendstoProbOne μ A) : TendstoProbOne μ B := by
  unfold TendstoProbOne at *
  refine hA.congr' ?_
  filter_upwards [h] with k hk
  rw [hk]

lemma tendstoProbOne_of_compl_tendsto_zero {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {E : ∀ k, Set (Ω k)} (hmeas : ∀ k, MeasurableSet (E k)ᶜ)
    (h : Tendsto (fun k => (μ k (E k)ᶜ).toReal) atTop (𝓝 0)) :
    TendstoProbOne μ E := by
  unfold TendstoProbOne
  have hfun : (fun k => (μ k (E k)).toReal) =
      fun k => 1 - (μ k (E k)ᶜ).toReal := by
    funext k
    have hcomp := ENNReal.toReal_compl_eq_one_sub (μ k) (hmeas k)
    simpa using hcomp
  rw [hfun]
  have hlim : Tendsto (fun k => (1 : ℝ) - (μ k (E k)ᶜ).toReal) atTop
      (𝓝 ((1 : ℝ) - 0)) := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  simpa using hlim

lemma tendstoProbOne_of_bad_le {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {E : ∀ k, Set (Ω k)} (hmeas : ∀ k, MeasurableSet (E k)ᶜ)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (hb0 : ∀ᶠ k in atTop, 0 ≤ b k)
    (hle : ∀ᶠ k in atTop, (μ k (E k)ᶜ).toReal ≤ b k) :
    TendstoProbOne μ E := by
  apply tendstoProbOne_of_compl_tendsto_zero hmeas
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun k => ENNReal.toReal_nonneg) hle

lemma TendstoProbOne.mono_eventually {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {A B : ∀ k, Set (Ω k)}
    (hAB : ∀ᶠ k in atTop, A k ⊆ B k)
    (hA : TendstoProbOne μ A) : TendstoProbOne μ B := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA
    (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
  · filter_upwards [hAB] with k hk
    exact ENNReal.toReal_mono (measure_ne_top (μ k) _) (measure_mono hk)
  · exact Eventually.of_forall fun k => ENNReal.toReal_le_one_of_prob (μ k) (B k)

/-! ### Design matrices and lower singular-value events -/

def matOfDesign {n p : ℕ} (X : Fin n × Fin p → ℝ) : Mat n p :=
  fun i j => X (i, j)

lemma continuous_matOfDesign {n p : ℕ} :
    Continuous (fun X : Fin n × Fin p → ℝ => matOfDesign (n := n) (p := p) X) := by
  rw [continuous_pi_iff]
  intro i
  rw [continuous_pi_iff]
  intro j
  exact continuous_apply (i, j)

lemma continuous_matVec_matOfDesign {n p : ℕ} (v : Vec p) :
    Continuous (fun X : Fin n × Fin p → ℝ => matVec (matOfDesign X) v) := by
  let L : Mat n p →ₗ[ℝ] Vec n :=
    { toFun := fun X => matVec X v
      map_add' := by intro X Y; simp [matVec]
      map_smul' := by intro c X; simp [matVec] }
  exact (L.continuous_of_finiteDimensional).comp continuous_matOfDesign

lemma continuous_opNorm2_matOfDesign {n p : ℕ} :
    Continuous (fun X : Fin n × Fin p → ℝ => opNorm2 (matOfDesign (n := n) (p := p) X)) := by
  let L : Mat n p →ₗ[ℝ] (Vec p →L[ℝ] Vec n) :=
    { toFun := fun X =>
        { toFun := fun v => matVec X v
          map_add' := by intro v w; exact matVec_add X v w
          map_smul' := by intro c v; exact matVec_smul X c v
          cont := (Matrix.toEuclideanLin X).toContinuousLinearMap.continuous }
      map_add' := by
        intro X Y
        ext v
        simp [matVec, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
      map_smul' := by
        intro c X
        ext v
        simp [matVec, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum] }
  have hL : Continuous L := L.continuous_of_finiteDimensional
  have hmat : Continuous fun X : Fin n × Fin p → ℝ => matOfDesign X := continuous_matOfDesign
  have hfun : (fun X : Fin n × Fin p → ℝ => opNorm2 (matOfDesign X)) =
      fun X => ‖L (matOfDesign X)‖ := by
    funext X
    rfl
  rw [hfun]
  exact continuous_norm.comp (hL.comp hmat)

lemma measurable_opNorm2_matOfDesign {n p : ℕ} :
    Measurable (fun X : Fin n × Fin p → ℝ => opNorm2 (matOfDesign (n := n) (p := p) X)) :=
  continuous_opNorm2_matOfDesign.measurable

def subMatrixBad {n p : ℕ} (X : Mat n p) (S : Finset (Fin p)) (r : ℝ) : Prop :=
  ∃ v : Vec p, ‖v‖ = 1 ∧ support v ⊆ S ∧ ‖matVec X v‖ < r

lemma isOpen_subMatrixBad_design {n p : ℕ} (S : Finset (Fin p)) (r : ℝ) :
    IsOpen {X : Fin n × Fin p → ℝ | subMatrixBad (matOfDesign X) S r} := by
  classical
  let U : Set (Vec p) := {v | ‖v‖ = 1 ∧ support v ⊆ S}
  have hset : {X : Fin n × Fin p → ℝ | subMatrixBad (matOfDesign X) S r} =
      ⋃ v ∈ U, {X : Fin n × Fin p → ℝ | ‖matVec (matOfDesign X) v‖ < r} := by
    ext X
    constructor
    · rintro ⟨v, hv1, hv2, hv3⟩
      exact Set.mem_iUnion₂.mpr ⟨v, ⟨hv1, hv2⟩, hv3⟩
    · intro hX
      rcases Set.mem_iUnion₂.mp hX with ⟨v, hvU, hv3⟩
      exact ⟨v, hvU.1, hvU.2, hv3⟩
  rw [hset]
  refine isOpen_biUnion ?_
  intro v _
  exact isOpen_lt (continuous_norm.comp (continuous_matVec_matOfDesign v)) continuous_const

lemma measurableSet_subMatrixBad_design {n p : ℕ} (S : Finset (Fin p)) (r : ℝ) :
    MeasurableSet {X : Fin n × Fin p → ℝ | subMatrixBad (matOfDesign X) S r} :=
  (isOpen_subMatrixBad_design S r).measurableSet

def SubMatrixGood {n p : ℕ} (X : Mat n p) (S : Finset (Fin p)) (c : ℝ) : Prop :=
  ∀ v : Vec p, support v ⊆ S → c * ‖v‖ ≤ ‖matVec X v‖

lemma not_subMatrixBad_iff {n p : ℕ} (X : Mat n p) (S : Finset (Fin p)) {c : ℝ} (hc : 0 < c) :
    ¬ subMatrixBad X S c ↔ SubMatrixGood X S c := by
  constructor
  · intro hbad v hv
    by_cases hv0 : v = 0
    · subst hv0
      simp
    · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : Vec p := (‖v‖ : ℝ)⁻¹ • v
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm)]
        exact inv_mul_cancel₀ hnorm.ne'
      have husupp : support u ⊆ S := by
        intro j hj
        have hju : u j ≠ 0 := by simpa [support] using hj
        have hvj : v j ≠ 0 := by
          intro h0
          simp [u, h0] at hju
        exact hv (by simpa [support] using hvj)
      have hnotlt : ¬ ‖matVec X u‖ < c := fun hlt => hbad ⟨u, hu_norm, husupp, hlt⟩
      have hge : c ≤ ‖matVec X u‖ := le_of_not_gt hnotlt
      have huscale : ‖matVec X u‖ = ‖matVec X v‖ / ‖v‖ := by
        dsimp [u]
        rw [matVec_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm)]
        ring
      rw [huscale] at hge
      have := (le_div_iff₀ hnorm).mp hge
      simpa [mul_comm] using this
  · intro hgood hbad
    rcases hbad with ⟨v, hv1, hv2, hv3⟩
    have := hgood v hv2
    rw [hv1, mul_one] at this
    linarith

/-! ### External Gaussian matrix results -/

/-- Vershynin [36]: the spectral norm of an `n × p` Gaussian design matrix
with entries `N(0, 1/n)` concentrates at `1 + 1/√δ` when `n/p → δ`. -/
axiom opNorm2_design_tendstoInProb
    {n p : ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ)) :
    TendstoInProb (fun k => designMeasure (n k) (p k))
      (fun k X => opNorm2 (matOfDesign X)) (1 + (Real.sqrt δ)⁻¹)

/-- Vershynin [36], fixed-subset smallest-singular-value tail:
`P(σ_min(X_S) < √(1 - |S|/n - t)) ≤ exp(-n t² / 2)`. -/
axiom vershynin_fixed_subset_tail
    {n p s : ℕ} (hnpos : 0 < n) (S : Finset (Fin p)) (hcard : S.card = s)
    {t : ℝ} (ht : 0 ≤ t) :
    designMeasure n p {X : Fin n × Fin p → ℝ |
      subMatrixBad (matOfDesign X) S (Real.sqrt (1 - (s : ℝ) / (n : ℝ) - t))} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) * t ^ 2 / 2))

/-! ### Lemma B.1 -/

lemma tendsto_natCast_atTop_of_ratio {n p : ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop) :
    Tendsto (fun k => (n k : ℝ)) atTop atTop := by
  have hpR : Tendsto (fun k => (p k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  have hp_pos : ∀ᶠ k in atTop, (0 : ℝ) < (p k : ℝ) :=
    hpR.eventually (Ioi_mem_atTop 0)
  have hratio : ∀ᶠ k in atTop, δ / 2 < (n k : ℝ) / (p k : ℝ) :=
    hnp.eventually (Ioi_mem_nhds (by linarith))
  have hge : ∀ᶠ k in atTop, (δ / 2) * (p k : ℝ) ≤ (n k : ℝ) := by
    filter_upwards [hp_pos, hratio] with k hp0 hrat
    have h := (le_div_iff₀ hp0).mp hrat.le
    linarith
  have hlow : Tendsto (fun k => (δ / 2) * (p k : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by linarith) hpR
  exact tendsto_atTop_mono' atTop hge hlow

lemma lemma_B1_large_inner_count {n p : ℕ → ℕ} {δ c : ℝ}
    (hδ : 0 < δ) (hc : 0 < c)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop) :
    ∃ rc : ℝ, 0 < rc ∧ ∀ r : ℝ, rc < r →
      TendstoProbOne (fun k => designMeasure (n k) (p k))
        (fun k X => ∀ u : Vec (n k), ‖u‖ = 1 →
          ((Finset.univ.filter (fun j : Fin (p k) =>
            r / Real.sqrt (n k : ℝ) <
              |(matVec (matOfDesign X).transpose u) j|)).card : ℝ)
            ≤ c * (p k : ℝ)) := by
  haveI : ∀ k, IsProbabilityMeasure (designMeasure (n k) (p k)) := fun k => by
    unfold designMeasure
    infer_instance
  let σ0 : ℝ := 1 + (Real.sqrt δ)⁻¹
  let A : ℝ := (δ + 1) * (σ0 + 1) ^ 2
  let rc : ℝ := Real.sqrt (A / c) + 1
  have hrc_pos : 0 < rc := by
    dsimp [rc]
    have hA : 0 ≤ A := by
      dsimp [A, σ0]
      positivity
    positivity
  refine ⟨rc, hrc_pos, ?_⟩
  intro r hr
  have hG : TendstoProbOne (fun k => designMeasure (n k) (p k))
      (fun k X => |opNorm2 (matOfDesign X) - σ0| < 1) :=
    (opNorm2_design_tendstoInProb hδ hnp).tendstoProbOne_lt
      (fun k => measurable_opNorm2_matOfDesign) (by norm_num)
  have hp_nat : ∀ᶠ k in atTop, 0 < p k := hp.eventually (Ioi_mem_atTop 0)
  have hnp_lt : ∀ᶠ k in atTop, (n k : ℝ) / (p k : ℝ) < δ + 1 :=
    hnp.eventually (Iio_mem_nhds (by linarith : δ < δ + 1))
  have hn_real_atTop := tendsto_natCast_atTop_of_ratio hδ hnp hp
  have hn_pos : ∀ᶠ k in atTop, 0 < (n k : ℝ) :=
    hn_real_atTop.eventually (Ioi_mem_atTop 0)
  have hsub : ∀ᶠ k in atTop,
      {X : Fin (n k) × Fin (p k) → ℝ | |opNorm2 (matOfDesign X) - σ0| < 1} ⊆
        {X : Fin (n k) × Fin (p k) → ℝ | ∀ u : Vec (n k), ‖u‖ = 1 →
          ((Finset.univ.filter (fun j : Fin (p k) =>
            r / Real.sqrt (n k : ℝ) <
              |(matVec (matOfDesign X).transpose u) j|)).card : ℝ)
            ≤ c * (p k : ℝ)} := by
    filter_upwards [hp_nat, hnp_lt, hn_pos] with k hpnat hrat hnposR
    intro X hX u hu
    have hpR : (0 : ℝ) < (p k : ℝ) := by exact_mod_cast hpnat
    have hnpos : 0 < n k := by exact_mod_cast hnposR
    have hApos : 0 < A / c := by
      dsimp [A]
      have hσ : 0 ≤ σ0 := by
        dsimp [σ0]
        have : 0 ≤ (Real.sqrt δ)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg δ)
        linarith
      have hδp : 0 < δ + 1 := by linarith
      have hsq : 0 < (σ0 + 1) ^ 2 := by positivity
      positivity
    have hr_sq : A / c < r ^ 2 := by
      have hlt : Real.sqrt (A / c) < r := by
        dsimp [rc] at hr
        linarith
      have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg (A / c)) (by norm_num : (2 : ℕ) ≠ 0)
      rwa [Real.sq_sqrt (le_of_lt hApos)] at hsq
    have hAr : A < c * r ^ 2 := by
      have := (div_lt_iff₀ hc).mp hr_sq
      simpa [mul_comm] using this
    have hr_pos : 0 < r := by
      have hrc_le : Real.sqrt (A / c) ≤ rc := by dsimp [rc]; linarith
      have hle : Real.sqrt (A / c) < r := lt_of_le_of_lt hrc_le hr
      have hnonneg : 0 ≤ Real.sqrt (A / c) := Real.sqrt_nonneg _
      linarith
    have hcount := card_large_inner_le_mul (matOfDesign X) u (le_of_eq hu) hr_pos hnpos
    have hop_le : opNorm2 (matOfDesign X) ≤ σ0 + 1 := by
      have h1 := (abs_lt.mp (by simpa using hX)).2
      have hσ : 0 ≤ σ0 := by
        dsimp [σ0]
        have : 0 ≤ (Real.sqrt δ)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg δ)
        linarith
      linarith
    have hop_sq : opNorm2 (matOfDesign X) ^ 2 ≤ (σ0 + 1) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) hop_le 2
    have hn_nonneg : 0 ≤ (n k : ℝ) := Nat.cast_nonneg _
    have hnum : (n k : ℝ) * opNorm2 (matOfDesign X) ^ 2 ≤
        (n k : ℝ) * (σ0 + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left hop_sq hn_nonneg
    have hdiv : (n k : ℝ) * opNorm2 (matOfDesign X) ^ 2 / r ^ 2 ≤
        (n k : ℝ) * (σ0 + 1) ^ 2 / r ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg r)
    have hn_le : (n k : ℝ) ≤ (δ + 1) * (p k : ℝ) := by
      have := (div_le_iff₀ hpR).mp hrat.le
      simpa [mul_comm] using this
    have hdiv2 : (n k : ℝ) * (σ0 + 1) ^ 2 / r ^ 2 ≤
        ((δ + 1) * (p k : ℝ)) * (σ0 + 1) ^ 2 / r ^ 2 := by
      have hsq : 0 ≤ (σ0 + 1) ^ 2 := sq_nonneg _
      have := mul_le_mul_of_nonneg_right hn_le hsq
      exact div_le_div_of_nonneg_right this (sq_nonneg r)
    have hAr' : A / r ^ 2 < c := by
      rw [div_lt_iff₀ (sq_pos_of_pos hr_pos)]
      linarith
    have hp_pos : 0 < (p k : ℝ) := hpR
    have hfinal : ((δ + 1) * (p k : ℝ)) * (σ0 + 1) ^ 2 / r ^ 2 ≤
        c * (p k : ℝ) := by
      have heq : ((δ + 1) * (p k : ℝ)) * (σ0 + 1) ^ 2 / r ^ 2 =
          (p k : ℝ) * (A / r ^ 2) := by
        dsimp [A]
        field_simp [hr_pos.ne']
      rw [heq]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hAr'.le hp_pos.le
    exact hcount.trans (hdiv.trans (hdiv2.trans hfinal))
  exact TendstoProbOne.mono_eventually hsub hG

/-! ### Lemma B.4 -/

lemma choose_le_exp_one_mul_div_pow {p s : ℕ} (hs : 0 < s) :
    (Nat.choose p s : ℝ) ≤ ((Real.exp 1 * (p : ℝ)) / (s : ℝ)) ^ s := by
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hchoose := Nat.choose_le_pow_div (n := p) (r := s) (α := ℝ)
  have hstir := Stirling.le_factorial_stirling s
  have hfac : ((s : ℝ) / Real.exp 1) ^ s ≤ (s.factorial : ℝ) := by
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (s : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      nlinarith [Real.pi_gt_three, hs1]
    have hpow_nonneg : 0 ≤ ((s : ℝ) / Real.exp 1) ^ s := by positivity
    have h1 : ((s : ℝ) / Real.exp 1) ^ s ≤
        Real.sqrt (2 * Real.pi * (s : ℝ)) * ((s : ℝ) / Real.exp 1) ^ s := by
      simpa using mul_le_mul_of_nonneg_right hsqrt hpow_nonneg
    exact h1.trans hstir
  have hpow_pos : 0 < ((s : ℝ) / Real.exp 1) ^ s := by positivity
  calc
    (Nat.choose p s : ℝ) ≤ (p : ℝ) ^ s / (s.factorial : ℝ) := hchoose
    _ ≤ (p : ℝ) ^ s / ((s : ℝ) / Real.exp 1) ^ s :=
      div_le_div_of_nonneg_left (by positivity : 0 ≤ (p : ℝ) ^ s) hpow_pos hfac
    _ = ((p : ℝ) / ((s : ℝ) / Real.exp 1)) ^ s := by rw [← div_pow]
    _ = ((Real.exp 1 * (p : ℝ)) / (s : ℝ)) ^ s := by
      congr 1
      field_simp [hsR.ne', (Real.exp_pos 1).ne']

/-! ### Lemma B.4 -/

lemma exp_neg_const_mul_tendsto_zero {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k => Real.exp (-(c * (p k : ℝ)))) atTop (𝓝 0) := by
  have hpR : Tendsto (fun k => (p k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  have h1 : Tendsto (fun k => c * (p k : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc hpR
  have h2 : Tendsto (fun k => -(c * (p k : ℝ))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp h1
  exact Real.tendsto_exp_atBot.comp h2

lemma lemma_B4 {n p s : ℕ → ℕ}
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 1))
    (hsp : Tendsto (fun k => (s k : ℝ) / (p k : ℝ)) atTop (𝓝 (1 / 100)))
    (hp : Tendsto p atTop atTop) :
    TendstoProbOne (fun k => designMeasure (n k) (p k))
      (fun k X => ∀ S : Finset (Fin (p k)), S.card = s k →
        SubMatrixGood (matOfDesign X) S (1 / 2)) := by
  classical
  haveI : ∀ k, IsProbabilityMeasure (designMeasure (n k) (p k)) := fun k => by
    unfold designMeasure
    infer_instance
  let t : ℝ := 2 / 5
  let E : ∀ k, Set (Fin (n k) × Fin (p k) → ℝ) := fun k =>
    {X | ∀ S : Finset (Fin (p k)), S.card = s k →
      SubMatrixGood (matOfDesign X) S (1 / 2)}
  let BadS : ∀ k, Finset (Fin (p k)) → Set (Fin (n k) × Fin (p k) → ℝ) := fun k S =>
    {X | subMatrixBad (matOfDesign X) S (1 / 2)}
  have hcompl : ∀ k, (E k)ᶜ =
      ⋃ S ∈ Finset.powersetCard (s k) (Finset.univ : Finset (Fin (p k))), BadS k S := by
    intro k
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
  have hmeas : ∀ k, MeasurableSet (E k)ᶜ := by
    intro k
    rw [hcompl k]
    exact Finset.measurableSet_biUnion _ (fun S _ => measurableSet_subMatrixBad_design S (1 / 2))
  -- Eventual numerical regime.
  have hp_pos : ∀ᶠ k in atTop, 0 < p k := hp.eventually (Ioi_mem_atTop 0)
  have hn_pos : ∀ᶠ k in atTop, 0 < n k := by
    have hnp_gt : ∀ᶠ k in atTop, (1 / 2 : ℝ) < (n k : ℝ) / (p k : ℝ) :=
      hnp.eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [hp_pos, hnp_gt] with k hp0 hrat
    have hpR : (0 : ℝ) < (p k : ℝ) := by exact_mod_cast hp0
    have hnR : (0 : ℝ) < (n k : ℝ) := by
      have := (lt_div_iff₀ hpR).mp hrat
      linarith
    exact_mod_cast hnR
  have hsp_lo : ∀ᶠ k in atTop, (99 / 10000 : ℝ) < (s k : ℝ) / (p k : ℝ) :=
    hsp.eventually (Ioi_mem_nhds (by norm_num : (99 / 10000 : ℝ) < 1 / 100))
  have hsp_hi : ∀ᶠ k in atTop, (s k : ℝ) / (p k : ℝ) < (11 / 1000 : ℝ) :=
    hsp.eventually (Iio_mem_nhds (by norm_num : (1 / 100 : ℝ) < 11 / 1000))
  have hnp_lo : ∀ᶠ k in atTop, (96 / 100 : ℝ) < (n k : ℝ) / (p k : ℝ) :=
    hnp.eventually (Ioi_mem_nhds (by norm_num : (96 / 100 : ℝ) < 1))
  have hsp_pos : ∀ᶠ k in atTop, 0 < s k := by
    filter_upwards [hp_pos, hsp_lo] with k hp0 hrat
    have hpR : (0 : ℝ) < (p k : ℝ) := by exact_mod_cast hp0
    have hposR : (0 : ℝ) < (s k : ℝ) := by
      have := (lt_div_iff₀ hpR).mp hrat
      linarith
    exact_mod_cast hposR
  have hgood_bound : ∀ᶠ k in atTop,
      (designMeasure (n k) (p k) (E k)ᶜ).toReal ≤
        Real.exp (-(27 / 2500 * (p k : ℝ))) := by
    filter_upwards [hp_pos, hn_pos, hsp_pos, hsp_lo, hsp_hi, hnp_lo] with k hp0 hn0 hs0 hslo hshi hnlo
    have hpR : (0 : ℝ) < (p k : ℝ) := by exact_mod_cast hp0
    have hnR : (0 : ℝ) < (n k : ℝ) := by exact_mod_cast hn0
    have hsR : (0 : ℝ) < (s k : ℝ) := by exact_mod_cast hs0
    have hnrat_pos : 0 < (n k : ℝ) / (p k : ℝ) := by positivity
    -- s/n bounds and sqrt threshold.
    have hs_div_n_le : (s k : ℝ) / (n k : ℝ) ≤ (11 / 1000 : ℝ) / (96 / 100) := by
      have hspR : (s k : ℝ) / (p k : ℝ) < 11 / 1000 := hshi
      have hratio_eq : (s k : ℝ) / (n k : ℝ) =
          ((s k : ℝ) / (p k : ℝ)) / ((n k : ℝ) / (p k : ℝ)) := by
        field_simp [hpR.ne']
      rw [hratio_eq]
      exact div_le_div₀ (by norm_num) hspR.le (by norm_num) hnlo.le
    have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - (s k : ℝ) / (n k : ℝ) - t) := by
      have hnum : 1 - (s k : ℝ) / (n k : ℝ) - t ≥ (1 / 4 : ℝ) := by
        have h1 : (11 / 1000 : ℝ) / (96 / 100) = 11 / 960 := by norm_num
        rw [h1] at hs_div_n_le
        dsimp [t]
        linarith
      have hnonneg : 0 ≤ 1 - (s k : ℝ) / (n k : ℝ) - t := by linarith
      have h4 : (1 / 2 : ℝ) ^ 2 ≤ 1 - (s k : ℝ) / (n k : ℝ) - t := by
        norm_num
        linarith
      exact (Real.le_sqrt (by norm_num) hnonneg).mpr h4
    have ht_nonneg : 0 ≤ t := by dsimp [t]; norm_num
    -- Each bad submatrix event has measure at most exp(-n t^2 / 2).
    have hterm : ∀ S ∈ Finset.powersetCard (s k) (Finset.univ : Finset (Fin (p k))),
        (designMeasure (n k) (p k) (BadS k S)).toReal ≤ Real.exp (-(n k : ℝ) * t ^ 2 / 2) := by
      intro S hS
      have hcard : S.card = s k := (Finset.mem_powersetCard.mp hS).2
      have hsubset : BadS k S ⊆
          {X : Fin (n k) × Fin (p k) → ℝ |
            subMatrixBad (matOfDesign X) S (Real.sqrt (1 - (s k : ℝ) / (n k : ℝ) - t))} := by
        intro X hX
        rcases hX with ⟨v, hv1, hv2, hv3⟩
        refine ⟨v, hv1, hv2, ?_⟩
        exact lt_of_lt_of_le hv3 hsqrt_ge
      have htail := vershynin_fixed_subset_tail (n := n k) (p := p k) (s := s k)
        hn0 S hcard ht_nonneg
      have hle_enn : designMeasure (n k) (p k) (BadS k S) ≤
          ENNReal.ofReal (Real.exp (-(n k : ℝ) * t ^ 2 / 2)) := by
        exact (measure_mono hsubset).trans htail
      have hfin : ENNReal.ofReal (Real.exp (-(n k : ℝ) * t ^ 2 / 2)) ≠ ⊤ :=
        ENNReal.ofReal_ne_top
      simpa [ENNReal.toReal_ofReal (Real.exp_pos _).le] using ENNReal.toReal_mono hfin hle_enn
    -- Union bound in real valued form.
    have hunion : (designMeasure (n k) (p k)).real (E k)ᶜ ≤
        ∑ S ∈ Finset.powersetCard (s k) (Finset.univ : Finset (Fin (p k))),
          (designMeasure (n k) (p k)).real (BadS k S) := by
      have h := measureReal_biUnion_finset_le (μ := designMeasure (n k) (p k))
        (Finset.powersetCard (s k) (Finset.univ : Finset (Fin (p k)))) (BadS k)
      rw [hcompl k]
      exact h
    have hsum_real : (designMeasure (n k) (p k) (E k)ᶜ).toReal ≤
        ∑ S ∈ Finset.powersetCard (s k) (Finset.univ : Finset (Fin (p k))),
          (designMeasure (n k) (p k) (BadS k S)).toReal := by
      simpa [measureReal_def] using hunion
    have hsum_le : ∑ S ∈ Finset.powersetCard (s k) (Finset.univ : Finset (Fin (p k))),
          (designMeasure (n k) (p k) (BadS k S)).toReal ≤
        (Nat.choose (p k) (s k) : ℝ) * Real.exp (-(n k : ℝ) * t ^ 2 / 2) := by
      calc
        ∑ S ∈ Finset.powersetCard (s k) (Finset.univ : Finset (Fin (p k))),
              (designMeasure (n k) (p k) (BadS k S)).toReal
            ≤ ∑ _S ∈ Finset.powersetCard (s k) (Finset.univ : Finset (Fin (p k))),
                Real.exp (-(n k : ℝ) * t ^ 2 / 2) := Finset.sum_le_sum hterm
        _ = (Finset.powersetCard (s k) (Finset.univ : Finset (Fin (p k)))).card *
              Real.exp (-(n k : ℝ) * t ^ 2 / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = (Nat.choose (p k) (s k) : ℝ) * Real.exp (-(n k : ℝ) * t ^ 2 / 2) := by
              rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    -- Bound the binomial coefficient and combine exponents.
    have hchoose_le : (Nat.choose (p k) (s k) : ℝ) ≤
        Real.exp ((s k : ℝ) * 6) := by
      have h1 := choose_le_exp_one_mul_div_pow (p := p k) (s := s k) hs0
      have hratio_le : (Real.exp 1 * (p k : ℝ)) / (s k : ℝ) ≤ 280 := by
        have hs_ge : (99 / 10000 : ℝ) * (p k : ℝ) ≤ (s k : ℝ) := by
          have := (le_div_iff₀ hpR).mp hslo.le
          simpa [mul_comm] using this
        have hp_div_s : (p k : ℝ) / (s k : ℝ) ≤ 10000 / 99 := by
          rw [div_le_iff₀ hsR]
          have hmul := mul_le_mul_of_nonneg_left hs_ge (by norm_num : (0 : ℝ) ≤ 10000 / 99)
          have hsimp : (10000 / 99 : ℝ) * ((99 / 10000 : ℝ) * (p k : ℝ)) = (p k : ℝ) := by ring
          linarith [hmul, hsimp]
        have hexp1 : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
        have h2 : (Real.exp 1 * (p k : ℝ)) / (s k : ℝ) = Real.exp 1 * ((p k : ℝ) / (s k : ℝ)) := by
          field_simp [hsR.ne']
        rw [h2]
        calc
          Real.exp 1 * ((p k : ℝ) / (s k : ℝ))
              ≤ 2.72 * (10000 / 99 : ℝ) := by
                exact mul_le_mul hexp1 hp_div_s (by positivity) (by norm_num)
          _ ≤ 280 := by norm_num
      have hratio_pos : 0 < (Real.exp 1 * (p k : ℝ)) / (s k : ℝ) := by positivity
      have hlog_le : Real.log ((Real.exp 1 * (p k : ℝ)) / (s k : ℝ)) ≤ 6 := by
        rw [Real.log_le_iff_le_exp hratio_pos]
        calc
          (Real.exp 1 * (p k : ℝ)) / (s k : ℝ) ≤ 280 := hratio_le
          _ ≤ Real.exp 6 := by
            have he6 : Real.exp 6 = (Real.exp 1) ^ 6 := by
              rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
            rw [he6]
            have h1 : (2.7 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := by
              exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 6
            norm_num at h1 ⊢
            linarith
      have hpow_le : ((Real.exp 1 * (p k : ℝ)) / (s k : ℝ)) ^ (s k) ≤
          Real.exp ((s k : ℝ) * 6) := by
        calc
          ((Real.exp 1 * (p k : ℝ)) / (s k : ℝ)) ^ (s k)
              = Real.exp ((s k : ℝ) * Real.log ((Real.exp 1 * (p k : ℝ)) / (s k : ℝ))) := by
                rw [Real.exp_nat_mul, Real.exp_log hratio_pos]
          _ ≤ Real.exp ((s k : ℝ) * 6) := by
                exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_le hsR.le)
      exact h1.trans hpow_le
    have hexp_combine :
        (Nat.choose (p k) (s k) : ℝ) * Real.exp (-(n k : ℝ) * t ^ 2 / 2) ≤
          Real.exp (-(27 / 2500 * (p k : ℝ))) := by
      have h1 : (Nat.choose (p k) (s k) : ℝ) * Real.exp (-(n k : ℝ) * t ^ 2 / 2) ≤
          Real.exp ((s k : ℝ) * 6) * Real.exp (-(n k : ℝ) * t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hchoose_le (Real.exp_pos _).le
      have h2 : Real.exp ((s k : ℝ) * 6) * Real.exp (-(n k : ℝ) * t ^ 2 / 2) =
          Real.exp ((s k : ℝ) * 6 - (n k : ℝ) * t ^ 2 / 2) := by
        rw [← Real.exp_add]; ring_nf
      have hsp_le : (s k : ℝ) ≤ (11 / 1000 : ℝ) * (p k : ℝ) := by
        have := (div_lt_iff₀ hpR).mp hshi
        linarith
      have hn_ge : (96 / 100 : ℝ) * (p k : ℝ) ≤ (n k : ℝ) := by
        have := (lt_div_iff₀ hpR).mp hnlo
        linarith
      have hexp_arg : (s k : ℝ) * 6 - (n k : ℝ) * t ^ 2 / 2 ≤ -(27 / 2500 * (p k : ℝ)) := by
        dsimp [t]
        have h1 : (s k : ℝ) * 6 ≤ (66 / 1000 : ℝ) * (p k : ℝ) := by
          have := mul_le_mul_of_nonneg_left hsp_le (by norm_num : (0 : ℝ) ≤ 6)
          linarith
        have h2 : (n k : ℝ) * (2 / 5) ^ 2 / 2 ≥ (96 / 100 : ℝ) * (p k : ℝ) * (2 / 5) ^ 2 / 2 := by
          have hpos : 0 ≤ (2 / 5 : ℝ) ^ 2 / 2 := by norm_num
          have h := mul_le_mul_of_nonneg_right hn_ge hpos
          calc
            (96 / 100 : ℝ) * (p k : ℝ) * (2 / 5) ^ 2 / 2
                = ((96 / 100 : ℝ) * (p k : ℝ)) * ((2 / 5 : ℝ) ^ 2 / 2) := by ring
            _ ≤ (n k : ℝ) * ((2 / 5 : ℝ) ^ 2 / 2) := h
            _ = (n k : ℝ) * (2 / 5) ^ 2 / 2 := by ring
        nlinarith
      calc
        (Nat.choose (p k) (s k) : ℝ) * Real.exp (-(n k : ℝ) * t ^ 2 / 2)
            ≤ Real.exp ((s k : ℝ) * 6) * Real.exp (-(n k : ℝ) * t ^ 2 / 2) := h1
        _ = Real.exp ((s k : ℝ) * 6 - (n k : ℝ) * t ^ 2 / 2) := h2
        _ ≤ Real.exp (-(27 / 2500 * (p k : ℝ))) := Real.exp_le_exp.mpr hexp_arg
    exact hsum_real.trans (hsum_le.trans hexp_combine)
  apply tendstoProbOne_of_bad_le hmeas
    (exp_neg_const_mul_tendsto_zero hp (by norm_num : (0 : ℝ) < 27 / 2500))
    (Eventually.of_forall fun k => (Real.exp_pos _).le)
    hgood_bound

end
end LassoFDR
