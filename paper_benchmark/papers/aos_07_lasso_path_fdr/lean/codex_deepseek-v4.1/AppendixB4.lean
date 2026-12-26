import AppendixB3

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section

/-! ### Lemma B.2: uniform continuity of the Lasso path -/

/-- The canonical KKT subgradient `Xᵀ(y - Xb) / λ`. -/
def lassoGrad {n p : ℕ} (X : Mat n p) (y : Vec n) (b : Vec p) (lam : ℝ) : Vec p :=
  lam⁻¹ • matVec X.transpose (y - matVec X b)

lemma norm_le_sqrt_card_of_abs_le_one {p : ℕ} (g : Vec p)
    (hg : ∀ j : Fin p, |g j| ≤ 1) : ‖g‖ ≤ Real.sqrt (p : ℝ) := by
  have hsq : ‖g‖ ^ 2 ≤ (p : ℝ) := by
    rw [norm_sq_eq_sum_sq]
    calc
      ∑ j : Fin p, (g j) ^ 2 ≤ ∑ _j : Fin p, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        have habs := hg j
        have hsqj : (g j) ^ 2 = |g j| ^ 2 := by rw [sq_abs]
        rw [hsqj]
        nlinarith [abs_nonneg (g j), habs]
      _ = (p : ℝ) := by simp
  have hnonneg : 0 ≤ ‖g‖ := norm_nonneg _
  have hsqrt_sq : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hcomp : ‖g‖ ^ 2 ≤ (Real.sqrt (p : ℝ)) ^ 2 := by simpa [hsqrt_sq] using hsq
  exact (sq_le_sq₀ hnonneg (Real.sqrt_nonneg _)).mp hcomp

/-- Proposition 3.6 of Bayati–Montanari [3], uniformly over a compact
`λ`-interval. It supplies the fourth spectral assumption used in Lemma 3.16,
with constants independent of `λ₀`. -/
axiom bayati_montanari_proposition_3_6
    {n p : ℕ → ℕ} {δ ε σ : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 ≤ σ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin) (hlamLt : lamMin < lamMax) :
    ∃ c2 c3 c4 : ℝ, 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧
      ∃ E : ∀ k, Set (Sample (n k) (p k)),
        (∀ k, MeasurableSet (E k)) ∧
        TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
        (∀ k ω, ω ∈ E k → ∀ lam0, lam0 ∈ Set.Icc lamMin lamMax →
          ∀ T' : Finset (Fin (p k)),
            (T'.card : ℝ) ≤ c3 * (p k : ℝ) →
            SubMatrixGood (Xof ω)
              ((Finset.univ.filter (fun j : Fin (p k) =>
                1 - c2 ≤ |lassoGrad (Xof ω) (yOf ω)
                  (fam.betaHat k ω lam0) lam0 j|)) ∪ T') c4)

/-- Quantitative specialization of Lemma 3.16 of Bayati–Montanari [3] to a
pair of Lasso minimizers at `λ₀ ≤ λ₁`. The first, third and fourth assumptions
are the ones listed in the paper's proof of Lemma B.2. -/
axiom bayati_montanari_lemma_3_16
    (c1 c2 c3 c4 : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3) (hc4 : 0 < c4) :
    ∃ ξ : ℝ, 0 < ξ ∧
      ∀ {n p : ℕ} (X : Mat n p) (y : Vec n)
        {lam0 lam1 : ℝ} (hlam0 : 0 < lam0) (hle : lam0 ≤ lam1)
        {b0 b1 g : Vec p},
        (∀ c : Vec p, lassoObj X y lam0 b0 ≤ lassoObj X y lam0 c) →
        (∀ c : Vec p, lassoObj X y lam1 b1 ≤ lassoObj X y lam1 c) →
        ‖b1 - b0‖ ≤ c1 * Real.sqrt (p : ℝ) →
        (∀ j, |g j| ≤ 1) →
        (∀ j, b0 j ≠ 0 → g j = if 0 < b0 j then (1 : ℝ) else -1) →
        matVec X.transpose (y - matVec X b0) = lam0 • g →
        ‖-matVec X.transpose (y - matVec X b0) + lam1 • g‖ ≤
          (lam1 - lam0) * Real.sqrt (p : ℝ) →
        (∀ T' : Finset (Fin p), (T'.card : ℝ) ≤ c3 * (p : ℝ) →
          SubMatrixGood X
            ((Finset.univ.filter (fun j : Fin p => 1 - c2 ≤ |g j|)) ∪ T') c4) →
        ‖b1 - b0‖ ≤
          (Real.sqrt (lam1 - lam0) + (lam1 - lam0) / lam0) * ξ * Real.sqrt (p : ℝ)

/- Lemma B.2: uniform continuity of the Lasso path on a compact interval. -/
set_option maxHeartbeats 1500000 in
lemma lemma_B2 {n p : ℕ → ℕ} {δ ε σ : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 ≤ σ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin) (hlamLt : lamMin < lamMax) :
    ∃ c : ℝ, 0 < c ∧
      ∃ E : ∀ k, Set (Sample (n k) (p k)),
        (∀ k, MeasurableSet (E k)) ∧
        TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
        (∀ k ω, ω ∈ E k → ∀ lam0 lam1 lam : ℝ,
          lam0 ∈ Set.Icc lamMin lamMax → lam1 ∈ Set.Icc lamMin lamMax →
          lam0 < lam1 → lam0 ≤ lam → lam ≤ lam1 →
          ‖fam.betaHat k ω lam - fam.betaHat k ω lam0‖ ≤
            c * Real.sqrt ((lam1 - lam0) * (p k : ℝ))) := by
  haveI : IsProbabilityMeasure ν := hν.1
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) σ ν) := fun k => by
    unfold modelMeasure
    infer_instance
  obtain ⟨A, hA, EB5, hEB5meas, hEB5prob, hEB5spec⟩ :=
    lemma_B5 hδ hε0 hε1 hnp hp hν fam hlamMin hlamLt
  obtain ⟨c2, c3, c4, hc2, hc3, hc4, E, hEmeas, hE, hspec⟩ :=
    bayati_montanari_proposition_3_6 hδ hε0 hε1 hσ hnp hν fam hlamMin hlamLt
  obtain ⟨ξ, hξ, h316⟩ := bayati_montanari_lemma_3_16 (2 * A) c2 c3 c4
    (by positivity) hc2 hc3 hc4
  let factor : ℝ := 1 + Real.sqrt (lamMax - lamMin) / lamMin
  have hfactor_pos : 0 < factor := by
    dsimp [factor]
    have : 0 ≤ Real.sqrt (lamMax - lamMin) / lamMin := by positivity
    linarith
  let c : ℝ := ξ * factor
  have hc_pos : 0 < c := mul_pos hξ hfactor_pos
  let E2 : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    (EB5 k ∩ E k) ∩ {_ω | 0 < p k}
  have hE2meas : ∀ k, MeasurableSet (E2 k) := by
    intro k
    exact ((hEB5meas k).inter (hEmeas k)).inter
      (measurableSet_lt measurable_const measurable_const)
  have hBoth : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k => EB5 k ∩ E k) :=
    TendstoProbOne.inter hEB5meas hEmeas hEB5prob hE
  have hE2prob : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E2 := by
    refine TendstoProbOne.mono_eventually ?_ hBoth
    filter_upwards [hp.eventually (Ioi_mem_atTop 0)] with k hk _ω hω
    exact ⟨hω, hk⟩
  refine ⟨c, hc_pos, E2, hE2meas, hE2prob, ?_⟩
  intro k ω hω
  rcases hω with ⟨⟨hB5ω, hEω⟩, hpk⟩
  have hp_posR : (0 : ℝ) < (p k : ℝ) := by exact_mod_cast hpk
  intro lam0 lam1 lam hlam0_mem hlam1_mem hlam0_lt hlam0_le hlam_le
  have hlam0_pos : 0 < lam0 := lt_of_lt_of_le hlamMin hlam0_mem.1
  have hlam_pos : 0 < lam := lt_of_lt_of_le hlam0_pos hlam0_le
  have hlam_global : lam ∈ Set.Icc lamMin lamMax :=
    ⟨le_trans hlam0_mem.1 hlam0_le, le_trans hlam_le hlam1_mem.2⟩
  let b0 : Vec (p k) := fam.betaHat k ω lam0
  let b1 : Vec (p k) := fam.betaHat k ω lam
  have hb0_min : ∀ q : Vec (p k), lassoObj (Xof ω) (yOf ω) lam0 b0 ≤
      lassoObj (Xof ω) (yOf ω) lam0 q := fam.isMin_betaHat k ω lam0 hlam0_pos
  have hb1_min : ∀ q : Vec (p k), lassoObj (Xof ω) (yOf ω) lam b1 ≤
      lassoObj (Xof ω) (yOf ω) lam q := fam.isMin_betaHat k ω lam hlam_pos
  obtain ⟨g, hgabs, hgsign, hkkt⟩ :=
    lasso_minimizer_kkt (Xof ω) (yOf ω) hlam0_pos hb0_min
  have hb0_le : ‖b0‖ ≤ A * Real.sqrt (p k : ℝ) := hEB5spec k ω hB5ω lam0 hlam0_mem
  have hb1_le : ‖b1‖ ≤ A * Real.sqrt (p k : ℝ) := hEB5spec k ω hB5ω lam hlam_global
  have hfirst : ‖b1 - b0‖ ≤ (2 * A) * Real.sqrt (p k : ℝ) := by
    have htri := norm_sub_le b1 b0
    calc
      ‖b1 - b0‖ ≤ ‖b1‖ + ‖b0‖ := htri
      _ ≤ A * Real.sqrt (p k : ℝ) + A * Real.sqrt (p k : ℝ) := add_le_add hb1_le hb0_le
      _ = (2 * A) * Real.sqrt (p k : ℝ) := by ring
  have hthird : ‖-matVec (Xof ω).transpose
        (yOf ω - matVec (Xof ω) b0) + lam • g‖ ≤
      (lam - lam0) * Real.sqrt (p k : ℝ) := by
    have hvec : -matVec (Xof ω).transpose (yOf ω - matVec (Xof ω) b0) + lam • g =
        (lam - lam0) • g := by
      rw [hkkt]
      rw [show -(lam0 • g) + lam • g = lam • g - lam0 • g by abel]
      rw [← sub_smul]
    have hd_nonneg : 0 ≤ lam - lam0 := sub_nonneg.mpr hlam0_le
    have hgnorm := norm_le_sqrt_card_of_abs_le_one g hgabs
    calc
      ‖-matVec (Xof ω).transpose (yOf ω - matVec (Xof ω) b0) + lam • g‖
          = ‖(lam - lam0) • g‖ := by rw [hvec]
      _ = |lam - lam0| * ‖g‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = (lam - lam0) * ‖g‖ := by rw [abs_of_nonneg hd_nonneg]
      _ ≤ (lam - lam0) * Real.sqrt (p k : ℝ) :=
          mul_le_mul_of_nonneg_left hgnorm hd_nonneg
  have hg_eq : lassoGrad (Xof ω) (yOf ω) b0 lam0 = g := by
    unfold lassoGrad
    rw [hkkt, smul_smul, inv_mul_cancel₀ hlam0_pos.ne', one_smul]
  have hfourth : ∀ T' : Finset (Fin (p k)), (T'.card : ℝ) ≤ c3 * (p k : ℝ) →
      SubMatrixGood (Xof ω)
        ((Finset.univ.filter (fun j : Fin (p k) => 1 - c2 ≤ |g j|)) ∪ T') c4 := by
    intro T' hT'
    have hT : SubMatrixGood (Xof ω)
        ((Finset.univ.filter (fun j : Fin (p k) =>
          1 - c2 ≤ |lassoGrad (Xof ω) (yOf ω)
            (fam.betaHat k ω lam0) lam0 j|)) ∪ T') c4 :=
      hspec k ω hEω lam0 hlam0_mem T' hT'
    rw [hg_eq] at hT
    exact hT
  have hbound := h316 (X := Xof ω) (y := yOf ω) (lam0 := lam0) (lam1 := lam)
    (b0 := b0) (b1 := b1) (g := g) hlam0_pos hlam0_le hb0_min hb1_min hfirst
    hgabs hgsign hkkt hthird hfourth
  have hd_nonneg : 0 ≤ lam - lam0 := sub_nonneg.mpr hlam0_le
  have hd_le : lam - lam0 ≤ lamMax - lamMin := by linarith [hlam_global.2, hlam0_mem.1]
  have hsqrt_le : Real.sqrt (lam - lam0) ≤ Real.sqrt (lamMax - lamMin) :=
    Real.sqrt_le_sqrt hd_le
  have hsqrt_div : Real.sqrt (lam - lam0) / lam0 ≤
      Real.sqrt (lamMax - lamMin) / lamMin := by
    rw [div_le_div_iff₀ hlam0_pos hlamMin]
    exact mul_le_mul hsqrt_le hlam0_mem.1 hlamMin.le (Real.sqrt_nonneg _)
  have hquot : (lam - lam0) / lam0 ≤
      (Real.sqrt (lamMax - lamMin) / lamMin) * Real.sqrt (lam - lam0) := by
    calc
      (lam - lam0) / lam0 = (Real.sqrt (lam - lam0) * Real.sqrt (lam - lam0)) / lam0 := by
        rw [Real.mul_self_sqrt hd_nonneg]
      _ = (Real.sqrt (lam - lam0) / lam0) * Real.sqrt (lam - lam0) := by ring
      _ ≤ (Real.sqrt (lamMax - lamMin) / lamMin) * Real.sqrt (lam - lam0) :=
          mul_le_mul_of_nonneg_right hsqrt_div (Real.sqrt_nonneg _)
  have hsum_le : Real.sqrt (lam - lam0) + (lam - lam0) / lam0 ≤
      factor * Real.sqrt (lam - lam0) := by
    dsimp [factor]
    calc
      Real.sqrt (lam - lam0) + (lam - lam0) / lam0
          ≤ Real.sqrt (lam - lam0) +
              (Real.sqrt (lamMax - lamMin) / lamMin) * Real.sqrt (lam - lam0) :=
            add_le_add le_rfl hquot
      _ = (1 + Real.sqrt (lamMax - lamMin) / lamMin) * Real.sqrt (lam - lam0) := by ring
  have hsqrt_mono : Real.sqrt (lam - lam0) ≤ Real.sqrt (lam1 - lam0) :=
    Real.sqrt_le_sqrt (by linarith [hlam_le])
  have hfactor_le : factor * Real.sqrt (lam - lam0) ≤
      factor * Real.sqrt (lam1 - lam0) :=
    mul_le_mul_of_nonneg_left hsqrt_mono hfactor_pos.le
  have hsum_le_final : Real.sqrt (lam - lam0) + (lam - lam0) / lam0 ≤
      factor * Real.sqrt (lam1 - lam0) := le_trans hsum_le hfactor_le
  have hstep : (Real.sqrt (lam - lam0) + (lam - lam0) / lam0) * ξ *
        Real.sqrt (p k : ℝ) ≤
      c * Real.sqrt ((lam1 - lam0) * (p k : ℝ)) := by
    have hmul1 : (Real.sqrt (lam - lam0) + (lam - lam0) / lam0) * ξ *
          Real.sqrt (p k : ℝ) ≤
        (factor * Real.sqrt (lam1 - lam0)) * ξ * Real.sqrt (p k : ℝ) := by
      have hξnonneg : 0 ≤ ξ := hξ.le
      have hsqrtp : 0 ≤ Real.sqrt (p k : ℝ) := Real.sqrt_nonneg _
      have h1 : (Real.sqrt (lam - lam0) + (lam - lam0) / lam0) * ξ ≤
          (factor * Real.sqrt (lam1 - lam0)) * ξ :=
        mul_le_mul_of_nonneg_right hsum_le_final hξnonneg
      exact mul_le_mul_of_nonneg_right h1 hsqrtp
    have heq : (factor * Real.sqrt (lam1 - lam0)) * ξ * Real.sqrt (p k : ℝ) =
        c * (Real.sqrt (lam1 - lam0) * Real.sqrt (p k : ℝ)) := by
      dsimp [c]
      ring
    rw [heq] at hmul1
    rw [Real.sqrt_mul (sub_nonneg.mpr hlam0_lt.le)]
    exact hmul1
  exact le_trans hbound hstep

/-- Pairwise form of Lemma B.2. -/
lemma lemma_B2_pair {n p : ℕ → ℕ} {δ ε σ : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 ≤ σ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    {lamMin lamMax : ℝ} (hlamMin : 0 < lamMin) (hlamLt : lamMin < lamMax)
    {lam0 lam1 : ℝ} (hlam0_ge : lamMin ≤ lam0) (hlam0_lt : lam0 < lam1)
    (hlam1_le : lam1 ≤ lamMax) :
    ∃ c : ℝ, 0 < c ∧
      ∃ E : ∀ k, Set (Sample (n k) (p k)),
        (∀ k, MeasurableSet (E k)) ∧
        TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
        (∀ k ω, ω ∈ E k → ∀ lam ∈ Set.Icc lam0 lam1,
          ‖fam.betaHat k ω lam - fam.betaHat k ω lam0‖ ≤
            c * Real.sqrt ((lam1 - lam0) * (p k : ℝ))) := by
  haveI : IsProbabilityMeasure ν := hν.1
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) σ ν) := fun k => by
    unfold modelMeasure
    infer_instance
  obtain ⟨c, hc, E, hEmeas, hEprob, hspec⟩ :=
    lemma_B2 hδ hε0 hε1 hσ hnp hp hν fam hlamMin hlamLt
  refine ⟨c, hc, E, hEmeas, hEprob, ?_⟩
  intro k ω hω lam hlam
  have hlam0_mem : lam0 ∈ Set.Icc lamMin lamMax := ⟨hlam0_ge, le_trans hlam0_lt.le hlam1_le⟩
  have hlam1_mem : lam1 ∈ Set.Icc lamMin lamMax := ⟨le_trans hlam0_ge hlam0_lt.le, hlam1_le⟩
  have hlam_mem : lam ∈ Set.Icc lamMin lamMax :=
    ⟨le_trans hlam0_ge hlam.1, le_trans hlam.2 hlam1_le⟩
  exact hspec k ω hω lam0 lam1 lam hlam0_mem hlam1_mem hlam0_lt hlam.1 hlam.2

end
end LassoFDR
