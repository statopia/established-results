import RidgeAsym
import RidgeOptimizer

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Matrix Uniformity MatrixOrder
open Matrix

namespace RidgeRMT

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {H : ProbabilityMeasure ℝ} {γ α2 C C12 : ℝ}

section StarParameters

noncomputable def lambdaStar (γ α2 : ℝ) : ℝ := γ / α2

noncomputable def lambdaStarP (M : HighDimModel Ω μ H γ α2 C C12) (k : ℕ) : ℝ :=
  ((M.p k : ℝ) / (M.n k : ℝ)) / α2

lemma lambdaStar_pos (hγ : 0 < γ) (hα2 : 0 < α2) : 0 < lambdaStar γ α2 :=
  div_pos hγ hα2

lemma lambdaStarP_pos (M : HighDimModel Ω μ H γ α2 C C12) (k : ℕ) :
    0 < lambdaStarP M k := by
  have hp0 : (0 : ℝ) < M.p k := Nat.cast_pos.mpr (M.hp k)
  have hn0 : (0 : ℝ) < M.n k := Nat.cast_pos.mpr (M.hn k)
  have hratio : 0 < (M.p k : ℝ) / (M.n k : ℝ) := div_pos hp0 hn0
  exact div_pos hratio M.hα2

lemma lambdaStarP_tendsto (M : HighDimModel Ω μ H γ α2 C C12) :
    Tendsto (lambdaStarP M) atTop (𝓝 (lambdaStar γ α2)) := by
  have h := M.hγp.div_const α2
  simpa [lambdaStarP, lambdaStar] using h

lemma Rlim_at_lambdaStar (M : HighDimModel Ω μ H γ α2 C C12) :
    Rlim H γ α2 (lambdaStar γ α2) =
      1 / (lambdaStar γ α2 * vNeg H γ (lambdaStar γ α2)) := by
  have hlam : 0 < lambdaStar γ α2 := lambdaStar_pos M.hγ M.hα2
  rw [Rlim_eq_paper_formula H M.supportedH M.hγ hlam]
  have hzero : lambdaStar γ α2 * α2 / γ - 1 = 0 := by
    dsimp [lambdaStar]
    field_simp [M.hγ.ne', M.hα2.ne']
    ring
  rw [hzero]
  ring

end StarParameters

section MovingParameter

lemma exists_gamma_ratio_bound (M : HighDimModel Ω μ H γ α2 C C12) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ k, |(M.p k : ℝ) / (M.n k : ℝ)| ≤ B := by
  have hclose := Metric.tendsto_atTop.mp M.hγp 1 one_pos
  rcases hclose with ⟨N, hN⟩
  let S : ℝ := (Finset.range N).sum (fun k => |(M.p k : ℝ) / (M.n k : ℝ)|)
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg (fun k _ => abs_nonneg _)
  refine ⟨|γ| + 1 + S, by positivity, ?_⟩
  intro k
  by_cases hk : k < N
  · have hkmem : k ∈ Finset.range N := Finset.mem_range.mpr hk
    have hleS : |(M.p k : ℝ) / (M.n k : ℝ)| ≤ S := by
      dsimp [S]
      exact Finset.single_le_sum (s := Finset.range N)
        (f := fun i => |(M.p i : ℝ) / (M.n i : ℝ)|)
        (fun i _ => abs_nonneg _) hkmem
    linarith [abs_nonneg γ, hS_nonneg]
  · have hkge : N ≤ k := le_of_not_gt hk
    have hdist : dist ((M.p k : ℝ) / (M.n k : ℝ)) γ < 1 := hN k hkge
    have hdiff : |(M.p k : ℝ) / (M.n k : ℝ) - γ| < 1 := by
      simpa [Real.dist_eq] using hdist
    have htri : |(M.p k : ℝ) / (M.n k : ℝ)| ≤
        |(M.p k : ℝ) / (M.n k : ℝ) - γ| + |γ| := by
      have := abs_add_le ((M.p k : ℝ) / (M.n k : ℝ) - γ) γ
      simpa [sub_add_cancel] using this
    have hlt : |(M.p k : ℝ) / (M.n k : ℝ)| < 1 + |γ| := by linarith
    have hle : 1 + |γ| ≤ |γ| + 1 + S := by linarith [hS_nonneg]
    exact le_trans hlt.le hle

lemma ridgeK_tendsto_at_lambdaStarP_ae (M : HighDimModel Ω μ H γ α2 C C12) :
    ∀ᵐ ω ∂μ, Tendsto (fun k =>
      ridgeK (M.S k) (M.X k ω) (lambdaStarP M k)) atTop
      (𝓝 (kappa γ (vNeg H γ) (lambdaStar γ α2))) := by
  have hK := ridgeK_tendsto_ae M
  filter_upwards [hK] with ω hKω
  let lam0 : ℝ := lambdaStar γ α2
  have hlam0 : 0 < lam0 := lambdaStar_pos M.hγ M.hα2
  have hu : Tendsto (lambdaStarP M) atTop (𝓝 lam0) := lambdaStarP_tendsto M
  have hKfixed : Tendsto (fun k => ridgeK (M.S k) (M.X k ω) lam0)
      atTop (𝓝 (kappa γ (vNeg H γ) lam0)) := hKω lam0 hlam0
  let δ : ℝ := lam0 / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < lam0 := by dsimp [δ]; linarith
  let U : ℝ := lam0 + 1
  have hMem : ∀ᶠ k in atTop, lambdaStarP M k ∈ Set.Icc δ U := by
    have hlow : ∀ᶠ k in atTop, δ < lambdaStarP M k :=
      hu.eventually (Ioi_mem_nhds hδ_lt)
    have hup : ∀ᶠ k in atTop, lambdaStarP M k < U :=
      hu.eventually (Iio_mem_nhds (by dsimp [U]; linarith))
    filter_upwards [hlow, hup] with k h1 h2
    exact ⟨le_of_lt h1, le_of_lt h2⟩
  have hlam_mem : lam0 ∈ Set.Icc δ U :=
    ⟨le_of_lt hδ_lt, by dsimp [U]; linarith⟩
  let L : ℝ := C * (δ⁻¹) ^ 2
  have hRhs : Tendsto (fun k => L * |lambdaStarP M k - lam0|)
      atTop (𝓝 0) := by
    have hdist : Tendsto (fun k => |lambdaStarP M k - lam0|) atTop (𝓝 0) := by
      have hsub := hu.sub_const lam0
      simpa using hsub.abs
    simpa using hdist.const_mul L
  have hLip : ∀ᶠ k in atTop,
      |ridgeK (M.S k) (M.X k ω) (lambdaStarP M k) -
        ridgeK (M.S k) (M.X k ω) lam0| ≤
        L * |lambdaStarP M k - lam0| := by
    filter_upwards [hMem] with k hk
    have hbase := ridgeK_lipschitz_on_Icc (M.S k) (M.hS k) (M.X k ω)
      hδ hlam_mem hk
    have htr : (M.p k : ℝ)⁻¹ * (M.S k).trace ≤ C :=
      trace_div_le_of_eigenvalue_le (M.hp k) (M.S k) (M.hS k) (M.hS_bound k)
    have hcoef : (M.p k : ℝ)⁻¹ * (M.S k).trace * (δ⁻¹) ^ 2 ≤
        C * (δ⁻¹) ^ 2 :=
      mul_le_mul_of_nonneg_right htr (sq_nonneg (δ⁻¹))
    have hmul := mul_le_mul_of_nonneg_right hcoef
      (abs_nonneg (lambdaStarP M k - lam0))
    exact le_trans hbase (by simpa [L, mul_assoc] using hmul)
  have hAbs : Tendsto (fun k =>
      |ridgeK (M.S k) (M.X k ω) (lambdaStarP M k) -
        ridgeK (M.S k) (M.X k ω) lam0|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun k => abs_nonneg _)) hLip hRhs
  have hDiff : Tendsto (fun k =>
      ridgeK (M.S k) (M.X k ω) (lambdaStarP M k) -
        ridgeK (M.S k) (M.X k ω) lam0) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa [Real.norm_eq_abs] using hAbs
  have hsum := hDiff.add hKfixed
  have hfun : (fun k =>
      (ridgeK (M.S k) (M.X k ω) (lambdaStarP M k) -
        ridgeK (M.S k) (M.X k ω) lam0) +
        ridgeK (M.S k) (M.X k ω) lam0) =
      fun k => ridgeK (M.S k) (M.X k ω) (lambdaStarP M k) := by
    funext k
    ring
  rw [hfun] at hsum
  simpa [lam0] using hsum

end MovingParameter

section PartOne

lemma conditionalRisk_optimum_formula_ae (M : HighDimModel Ω μ H γ α2 C C12) :
    ∀ᵐ ω ∂μ, ∀ k,
      M.conditionalRisk k (lambdaStarP M k) ω =
        1 + ((M.p k : ℝ) / (M.n k : ℝ)) / (M.p k : ℝ) *
          ((M.S k * sampleResolvent (M.X k ω) (lambdaStarP M k)).trace) := by
  refine ae_all_iff.mpr (fun k => ?_)
  have hlam : 0 < lambdaStarP M k := lambdaStarP_pos M k
  have hcond := M.conditionalRisk_eq_ridgeRiskDesign k hlam
  filter_upwards [hcond] with ω hω
  rw [hω]
  have hopt := ridgeRiskDesign_at_optimum (M.hp k) (M.hn k)
    (M.S k) (M.X k ω) M.hα2
  have hopt' : ridgeRiskDesign (M.S k) (M.X k ω) α2 (lambdaStarP M k) =
      1 + ((M.p k : ℝ) / (M.n k : ℝ)) *
        ridgeK (M.S k) (M.X k ω) (lambdaStarP M k) := by
    simpa [lambdaStarP] using hopt
  rw [hopt']
  unfold ridgeK
  have hp0 : (M.p k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (M.hp k))
  dsimp [lambdaStarP]
  field_simp [hp0]

lemma conditionalRisk_optimum_tendsto_ae (M : HighDimModel Ω μ H γ α2 C C12) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => M.conditionalRisk k (lambdaStarP M k) ω) atTop
      (𝓝 (1 / (lambdaStar γ α2 * vNeg H γ (lambdaStar γ α2)))) := by
  have hFormula := conditionalRisk_optimum_formula_ae M
  have hK := ridgeK_tendsto_at_lambdaStarP_ae M
  filter_upwards [hFormula, hK] with ω hFormulaω hKω
  have hprod : Tendsto (fun k =>
      ((M.p k : ℝ) / (M.n k : ℝ)) *
        ridgeK (M.S k) (M.X k ω) (lambdaStarP M k)) atTop
      (𝓝 (γ * kappa γ (vNeg H γ) (lambdaStar γ α2))) :=
    M.hγp.mul hKω
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds
  have hsum := hconst.add hprod
  have hseq : (fun k => M.conditionalRisk k (lambdaStarP M k) ω) =
      fun k => 1 + ((M.p k : ℝ) / (M.n k : ℝ)) *
        ridgeK (M.S k) (M.X k ω) (lambdaStarP M k) := by
    funext k
    rw [hFormulaω k]
    unfold ridgeK
    have hp0 : (M.p k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (M.hp k))
    field_simp [hp0]
  rw [hseq]
  have hlim_eq := part1_limit_eq H M.supportedH M.hγ M.hα2
  have hlim_eq' : 1 + γ * kappa γ (vNeg H γ) (lambdaStar γ α2) =
      1 / (lambdaStar γ α2 * vNeg H γ (lambdaStar γ α2)) := by
    simpa [lambdaStar] using hlim_eq
  rw [hlim_eq'] at hsum
  exact hsum

end PartOne

section LipschitzAndOptimality

lemma ridgeRiskDesign_lipschitz_on_Icc {p n : ℕ} (hp : 0 < p)
    (S0 : Matrix (Fin p) (Fin p) ℝ) (hS0 : S0.PosSemidef)
    (X : Matrix (Fin n) (Fin p) ℝ) (α2 : ℝ) {δ M : ℝ} (hδ : 0 < δ)
    {x y : ℝ} (hx : x ∈ Set.Icc δ M) (hy : y ∈ Set.Icc δ M) :
    |ridgeRiskDesign S0 X α2 y - ridgeRiskDesign S0 X α2 x| ≤
      (2 * (|α2| * M + |(p : ℝ) / (n : ℝ)|) *
          ((p : ℝ)⁻¹ * S0.trace * (δ⁻¹) ^ 2) +
        2 * M * (M * |α2| + |(p : ℝ) / (n : ℝ)|) *
          ((p : ℝ)⁻¹ * S0.trace * (δ⁻¹) ^ 3)) * |y - x| := by
  have hconv : Convex ℝ (Set.Icc δ M) := convex_Icc δ M
  have hdiff : ∀ t ∈ Set.Icc δ M,
      DifferentiableAt ℝ (fun t => ridgeRiskDesign S0 X α2 t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hδ ht.1
    exact (hasDerivAt_ridgeRiskDesign S0 X α2 ht0).differentiableAt
  have hbound : ∀ t ∈ Set.Icc δ M,
      ‖deriv (fun t => ridgeRiskDesign S0 X α2 t) t‖ ≤
        2 * (|α2| * M + |(p : ℝ) / (n : ℝ)|) *
            ((p : ℝ)⁻¹ * S0.trace * (δ⁻¹) ^ 2) +
          2 * M * (M * |α2| + |(p : ℝ) / (n : ℝ)|) *
            ((p : ℝ)⁻¹ * S0.trace * (δ⁻¹) ^ 3) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hδ ht.1
    have h := abs_deriv_ridgeRiskDesign_le_interval hp S0 hS0 X α2 hδ ht.1 ht.2
    simpa [Real.norm_eq_abs] using h
  have h := hconv.norm_image_sub_le_of_norm_deriv_le hdiff hbound hx hy
  simpa [Real.norm_eq_abs] using h

lemma ridgeRiskDesign_lipschitz_global (M : HighDimModel Ω μ H γ α2 C C12)
    (ω : Ω) {δ Mmax : ℝ} (hδ : 0 < δ) (hδM : δ ≤ Mmax) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ k x y, x ∈ Set.Icc δ Mmax → y ∈ Set.Icc δ Mmax →
      |ridgeRiskDesign (M.S k) (M.X k ω) α2 x -
        ridgeRiskDesign (M.S k) (M.X k ω) α2 y| ≤ L * |x - y| := by
  rcases exists_gamma_ratio_bound M with ⟨Bγ, hBγ, hγbound⟩
  let A1 : ℝ := |α2| * Mmax + Bγ
  let A2 : ℝ := Mmax * |α2| + Bγ
  let L : ℝ := 2 * A1 * (C * (δ⁻¹) ^ 2) + 2 * Mmax * A2 * (C * (δ⁻¹) ^ 3)
  have hMmax_nonneg : 0 ≤ Mmax := le_trans hδ.le hδM
  have hC_nonneg : 0 ≤ C := M.hC
  have hA1_nonneg : 0 ≤ A1 := by positivity
  have hA2_nonneg : 0 ≤ A2 := by positivity
  have hL : 0 ≤ L := by
    have hδ2 : 0 ≤ C * (δ⁻¹) ^ 2 := mul_nonneg hC_nonneg (sq_nonneg _)
    have hδ3 : 0 ≤ C * (δ⁻¹) ^ 3 := mul_nonneg hC_nonneg (by positivity)
    positivity
  refine ⟨L, hL, ?_⟩
  intro k x y hx hy
  have hbase := ridgeRiskDesign_lipschitz_on_Icc (M.hp k) (M.S k) (M.hS k)
    (M.X k ω) α2 hδ hy hx
  have htr : (M.p k : ℝ)⁻¹ * (M.S k).trace ≤ C :=
    trace_div_le_of_eigenvalue_le (M.hp k) (M.S k) (M.hS k) (M.hS_bound k)
  have hP1_nonneg : 0 ≤ (M.p k : ℝ)⁻¹ * (M.S k).trace * (δ⁻¹) ^ 2 := by
    have htrdiv : 0 ≤ (M.p k : ℝ)⁻¹ * (M.S k).trace :=
      trace_div_nonneg (M.S k) (M.hS k)
    positivity
  have hP2_nonneg : 0 ≤ (M.p k : ℝ)⁻¹ * (M.S k).trace * (δ⁻¹) ^ 3 := by
    have htrdiv : 0 ≤ (M.p k : ℝ)⁻¹ * (M.S k).trace :=
      trace_div_nonneg (M.S k) (M.hS k)
    positivity
  have hP1_le : (M.p k : ℝ)⁻¹ * (M.S k).trace * (δ⁻¹) ^ 2 ≤
      C * (δ⁻¹) ^ 2 :=
    mul_le_mul_of_nonneg_right htr (sq_nonneg (δ⁻¹))
  have hP2_le : (M.p k : ℝ)⁻¹ * (M.S k).trace * (δ⁻¹) ^ 3 ≤
      C * (δ⁻¹) ^ 3 :=
    mul_le_mul_of_nonneg_right htr (by positivity)
  have hγk := hγbound k
  have hA1_le : |α2| * Mmax + |(M.p k : ℝ) / (M.n k : ℝ)| ≤ A1 := by
    dsimp [A1]
    linarith
  have hA2_le : Mmax * |α2| + |(M.p k : ℝ) / (M.n k : ℝ)| ≤ A2 := by
    dsimp [A2]
    linarith
  have hprod1 : (|α2| * Mmax + |(M.p k : ℝ) / (M.n k : ℝ)|) *
      ((M.p k : ℝ)⁻¹ * (M.S k).trace * (δ⁻¹) ^ 2) ≤
      A1 * (C * (δ⁻¹) ^ 2) := by
    exact mul_le_mul hA1_le hP1_le hP1_nonneg hA1_nonneg
  have hprod2 : (Mmax * |α2| + |(M.p k : ℝ) / (M.n k : ℝ)|) *
      ((M.p k : ℝ)⁻¹ * (M.S k).trace * (δ⁻¹) ^ 3) ≤
      A2 * (C * (δ⁻¹) ^ 3) := by
    exact mul_le_mul hA2_le hP2_le hP2_nonneg hA2_nonneg
  have hterm1 : 2 * (|α2| * Mmax + |(M.p k : ℝ) / (M.n k : ℝ)|) *
      ((M.p k : ℝ)⁻¹ * (M.S k).trace * (δ⁻¹) ^ 2) ≤
      2 * A1 * (C * (δ⁻¹) ^ 2) := by
    calc
      2 * (|α2| * Mmax + |(M.p k : ℝ) / (M.n k : ℝ)|) *
          ((M.p k : ℝ)⁻¹ * (M.S k).trace * (δ⁻¹) ^ 2)
          = 2 * ((|α2| * Mmax + |(M.p k : ℝ) / (M.n k : ℝ)|) *
              ((M.p k : ℝ)⁻¹ * (M.S k).trace * (δ⁻¹) ^ 2)) := by ring
      _ ≤ 2 * (A1 * (C * (δ⁻¹) ^ 2)) :=
          mul_le_mul_of_nonneg_left hprod1 (by norm_num)
      _ = 2 * A1 * (C * (δ⁻¹) ^ 2) := by ring
  have hterm2 : 2 * Mmax *
      (Mmax * |α2| + |(M.p k : ℝ) / (M.n k : ℝ)|) *
      ((M.p k : ℝ)⁻¹ * (M.S k).trace * (δ⁻¹) ^ 3) ≤
      2 * Mmax * A2 * (C * (δ⁻¹) ^ 3) := by
    calc
      2 * Mmax * (Mmax * |α2| + |(M.p k : ℝ) / (M.n k : ℝ)|) *
          ((M.p k : ℝ)⁻¹ * (M.S k).trace * (δ⁻¹) ^ 3)
          = 2 * Mmax * ((Mmax * |α2| + |(M.p k : ℝ) / (M.n k : ℝ)|) *
              ((M.p k : ℝ)⁻¹ * (M.S k).trace * (δ⁻¹) ^ 3)) := by ring
      _ ≤ 2 * Mmax * (A2 * (C * (δ⁻¹) ^ 3)) :=
          mul_le_mul_of_nonneg_left hprod2 (by positivity)
      _ = 2 * Mmax * A2 * (C * (δ⁻¹) ^ 3) := by ring
  have hRaw_le : 2 * (|α2| * Mmax + |(M.p k : ℝ) / (M.n k : ℝ)|) *
        ((M.p k : ℝ)⁻¹ * (M.S k).trace * (δ⁻¹) ^ 2) +
      2 * Mmax * (Mmax * |α2| + |(M.p k : ℝ) / (M.n k : ℝ)|) *
        ((M.p k : ℝ)⁻¹ * (M.S k).trace * (δ⁻¹) ^ 3) ≤ L := by
    exact add_le_add hterm1 hterm2
  have hdist_nonneg : 0 ≤ |x - y| := abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hRaw_le hdist_nonneg
  exact le_trans hbase (by simpa [abs_sub_comm] using hmul)

lemma equicontinuousOn_ridgeRiskDesign (M : HighDimModel Ω μ H γ α2 C C12)
    (ω : Ω) {δ Mmax : ℝ} (hδ : 0 < δ) (hδM : δ ≤ Mmax) :
    EquicontinuousOn (fun k => fun lam =>
      ridgeRiskDesign (M.S k) (M.X k ω) α2 lam) (Set.Icc δ Mmax) := by
  rcases ridgeRiskDesign_lipschitz_global M ω hδ hδM with ⟨L, hL, hlip⟩
  exact equicontinuousOn_of_lipschitzOn hL hlip

lemma optimal_lambda_limit_ae (M : HighDimModel Ω μ H γ α2 C C12) :
    ∀ᵐ _ ∂μ, ∀ lam : ℝ, 0 < lam →
      Rlim H γ α2 (lambdaStar γ α2) ≤ Rlim H γ α2 lam := by
  have hRisk := ridgeRiskDesign_tendsto_ae M
  have hu := lambdaStarP_tendsto M
  filter_upwards [hRisk] with ω hRiskω
  intro x hx
  let y : ℝ := lambdaStar γ α2
  have hy : 0 < y := lambdaStar_pos M.hγ M.hα2
  let δ : ℝ := min (y / 2) (x / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_y : δ ≤ y := by
    calc
      δ ≤ y / 2 := min_le_left _ _
      _ ≤ y := by linarith
  have hδ_le_x : δ ≤ x := by
    calc
      δ ≤ x / 2 := min_le_right _ _
      _ ≤ x := by linarith
  have hδ_lt_y : δ < y := by
    calc
      δ ≤ y / 2 := min_le_left _ _
      _ < y := by linarith
  have hδ_lt_x : δ < x := by
    calc
      δ ≤ x / 2 := min_le_right _ _
      _ < x := by linarith
  let Mmax : ℝ := max y x + 1
  have hy_le_Mmax : y ≤ Mmax := by
    have : y ≤ max y x := le_max_left _ _
    dsimp [Mmax]
    linarith
  have hx_le_Mmax : x ≤ Mmax := by
    have : x ≤ max y x := le_max_right _ _
    dsimp [Mmax]
    linarith
  have hδM : δ ≤ Mmax := le_trans hδ_le_y hy_le_Mmax
  have hy_mem : y ∈ Set.Icc δ Mmax := ⟨le_of_lt hδ_lt_y, hy_le_Mmax⟩
  have hx_mem : x ∈ Set.Icc δ Mmax := ⟨le_of_lt hδ_lt_x, hx_le_Mmax⟩
  have hIoo_nhds : Set.Ioo δ Mmax ∈ 𝓝 y := by
    have hylt : y < Mmax := by
      have : y ≤ max y x := le_max_left _ _
      dsimp [Mmax]
      linarith
    exact Ioo_mem_nhds hδ_lt_y hylt
  have hu_mem_ev := hu.eventually hIoo_nhds
  rw [Filter.eventually_atTop] at hu_mem_ev
  rcases hu_mem_ev with ⟨N, hN⟩
  let F : ℕ → ℝ → ℝ := fun k lam =>
    ridgeRiskDesign (M.S k) (M.X k ω) α2 lam
  let Fshift : ℕ → ℝ → ℝ := fun n => F (n + N)
  let ushift : ℕ → ℝ := fun n => lambdaStarP M (n + N)
  have hequi_shift : EquicontinuousOn Fshift (Set.Icc δ Mmax) := by
    have heq := equicontinuousOn_ridgeRiskDesign M ω hδ hδM
    intro z hz V hV
    exact (heq z hz V hV).mono (fun w hw n => hw (n + N))
  have hcont : ContinuousOn (Rlim H γ α2) (Set.Icc δ Mmax) := by
    refine (continuousOn_Rlim H M.supportedH M.hγ).mono ?_
    intro z hz
    exact lt_of_lt_of_le hδ hz.1
  have hconv_shift : ∀ z ∈ Set.Icc δ Mmax,
      Tendsto (fun n => Fshift n z) atTop (𝓝 (Rlim H γ α2 z)) := by
    intro z hz
    have hzpos : 0 < z := lt_of_lt_of_le hδ hz.1
    have hzlim := hRiskω z hzpos
    exact hzlim.comp (tendsto_add_atTop_nat N)
  have hu_shift : Tendsto ushift atTop (𝓝 y) := by
    have hcomp := hu.comp (tendsto_add_atTop_nat N)
    simpa [ushift, y] using hcomp
  have hu_shift_mem : ∀ n, ushift n ∈ Set.Icc δ Mmax := by
    intro n
    have h := hN (n + N) (Nat.le_add_left N n)
    exact ⟨le_of_lt h.1, le_of_lt h.2⟩
  have hmin_shift : ∀ n z, z ∈ Set.Icc δ Mmax →
      Fshift n (ushift n) ≤ Fshift n z := by
    intro n z hz
    have hzpos : 0 < z := lt_of_lt_of_le hδ hz.1
    have hopt := ridgeRiskDesign_optimal_lam (M.hp (n + N)) (M.hn (n + N))
      (M.S (n + N)) (M.hS (n + N)) (M.X (n + N) ω) M.hα2 hzpos
    simpa [Fshift, F, ushift, lambdaStarP] using hopt
  have hres := limit_of_minimizers_is_minimizer hcont hequi_shift hconv_shift
    hy_mem hu_shift_mem hu_shift hmin_shift
  exact hres x hx_mem

end LipschitzAndOptimality

section MainTheorem

lemma optimal_lambda_limit (M : HighDimModel Ω μ H γ α2 C C12) :
    ∀ lam : ℝ, 0 < lam →
      Rlim H γ α2 (lambdaStar γ α2) ≤ Rlim H γ α2 lam := by
  rcases (optimal_lambda_limit_ae M).exists with ⟨_, hω⟩
  exact hω

/-- Theorem 2.1 of Dobriban--Wager (2018), including the finite-sample identity (6),
almost-sure convergence at the optimal regularization parameter, almost-sure convergence
for arbitrary positive regularization, and optimality of λ* = γ α⁻². -/
theorem theorem_2_1 (M : HighDimModel Ω μ H γ α2 C C12) :
    (∀ᵐ ω ∂μ, ∀ k,
      M.conditionalRisk k (lambdaStarP M k) ω =
        1 + ((M.p k : ℝ) / (M.n k : ℝ)) / (M.p k : ℝ) *
          ((M.S k * sampleResolvent (M.X k ω) (lambdaStarP M k)).trace)) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun k => M.conditionalRisk k (lambdaStarP M k) ω) atTop
      (𝓝 (1 / (lambdaStar γ α2 * vNeg H γ (lambdaStar γ α2))))) ∧
    (∀ lam : ℝ, 0 < lam → ∀ᵐ ω ∂μ,
      Tendsto (fun k => M.conditionalRisk k lam ω) atTop
        (𝓝 (Rlim H γ α2 lam))) ∧
    (∀ lam : ℝ, 0 < lam →
      Rlim H γ α2 (lambdaStar γ α2) ≤ Rlim H γ α2 lam) := by
  refine ⟨conditionalRisk_optimum_formula_ae M,
    conditionalRisk_optimum_tendsto_ae M, ?_, optimal_lambda_limit M⟩
  intro lam hlam
  exact conditionalRisk_tendsto_ae M hlam

end MainTheorem

end RidgeRMT
