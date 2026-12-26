import Scratch

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

set_option maxHeartbeats 1200000

noncomputable section

lemma combSum_univ {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (X Y : Fin n → Ω → Vec d) (z : Ω × Ω) :
    combSum X Y Finset.univ z = randomSum X z.1 := by
  unfold combSum randomSum
  simp

lemma combSum_empty {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (X Y : Fin n → Ω → Vec d) (z : Ω × Ω) :
    combSum X Y ∅ z = randomSum Y z.2 := by
  unfold combSum randomSum
  simp

lemma gaussianConv_randomSum_integral_X
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d)) :
    (∫ z : Ω × Ω,
        gaussianConv σ (borelSmoothing p η Bset) (combSum A.X A.Y Finset.univ z)
          ∂(A.μ.prod A.μ)) =
      ∫ ω, gaussianConv σ (borelSmoothing p η Bset) (randomSum A.X ω) ∂A.μ := by
  let g := borelSmoothing p η Bset
  haveI : IsProbabilityMeasure A.μ := A.prob
  have hg_meas : Measurable g := measurable_borelSmoothing p η Bset
  have hg_bound : ∀ u, |g u| ≤ 1 := by
    intro u
    rw [abs_le]
    exact ⟨by linarith [borelSmoothing_nonneg p η Bset u],
      borelSmoothing_le_one p η hη.le Bset u⟩
  have hGC : Measurable (gaussianConv σ g) := measurable_gaussianConv hσ hg_meas hg_bound
  have hXsum : Measurable (randomSum A.X) :=
    Finset.measurable_sum _ fun i _ => A.measX i
  have hpt : (fun z : Ω × Ω => gaussianConv σ g (combSum A.X A.Y Finset.univ z)) =
      fun z => gaussianConv σ g (randomSum A.X z.1) := by
    funext z
    rw [combSum_univ A.X A.Y z]
  rw [hpt]
  exact integral_prod_fst_eq (hGC.comp hXsum).aestronglyMeasurable

lemma gaussianConv_randomSum_integral_Y
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d)) :
    (∫ z : Ω × Ω,
        gaussianConv σ (borelSmoothing p η Bset) (combSum A.X A.Y ∅ z)
          ∂(A.μ.prod A.μ)) =
      ∫ ω, gaussianConv σ (borelSmoothing p η Bset) (randomSum A.Y ω) ∂A.μ := by
  let g := borelSmoothing p η Bset
  haveI : IsProbabilityMeasure A.μ := A.prob
  have hg_meas : Measurable g := measurable_borelSmoothing p η Bset
  have hg_bound : ∀ u, |g u| ≤ 1 := by
    intro u
    rw [abs_le]
    exact ⟨by linarith [borelSmoothing_nonneg p η Bset u],
      borelSmoothing_le_one p η hη.le Bset u⟩
  have hGC : Measurable (gaussianConv σ g) := measurable_gaussianConv hσ hg_meas hg_bound
  have hYsum : Measurable (randomSum A.Y) :=
    Finset.measurable_sum _ fun i _ => A.measY i
  have hpt : (fun z : Ω × Ω => gaussianConv σ g (combSum A.X A.Y ∅ z)) =
      fun z => gaussianConv σ g (randomSum A.Y z.2) := by
    funext z
    rw [combSum_empty A.X A.Y z]
  rw [hpt]
  exact integral_prod_snd_eq (hGC.comp hYsum).aestronglyMeasurable

lemma integral_combSum_telescoping
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d)) :
    (∫ ω, gaussianConv σ (borelSmoothing p η Bset) (randomSum A.X ω) ∂A.μ) -
      (∫ ω, gaussianConv σ (borelSmoothing p η Bset) (randomSum A.Y ω) ∂A.μ) =
      ∑ r ∈ Finset.Icc 1 n,
        (1 / (n : ℝ)) * ∑ i : Fin n,
          (1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)) *
            ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
              ((∫ z : Ω × Ω, gaussianConv σ (borelSmoothing p η Bset)
                  (combSum A.X A.Y (insert i S) z) ∂(A.μ.prod A.μ)) -
                (∫ z : Ω × Ω, gaussianConv σ (borelSmoothing p η Bset)
                  (combSum A.X A.Y S z) ∂(A.μ.prod A.μ))) := by
  let F : Finset (Fin n) → ℝ := fun Aset =>
    ∫ z : Ω × Ω, gaussianConv σ (borelSmoothing p η Bset)
      (combSum A.X A.Y Aset z) ∂(A.μ.prod A.μ)
  have htel := powersetCard_telescoping A.hn F
  have hX := gaussianConv_randomSum_integral_X A hσ hη Bset
  have hY := gaussianConv_randomSum_integral_Y A hσ hη Bset
  dsimp [F] at htel
  rw [hX, hY] at htel
  exact htel

/-- Finite-sum version of the averaged/pair decomposition. -/
lemma paired_sum_decomposition_finset {n : ℕ} (hn : 0 < n) {ι : Type*} (P : Finset ι)
    (δ : Fin n → ι → ℝ) (E : Fin n → ι → ℝ) :
    (∑ i : Fin n, ∑ α ∈ P, δ i α * E i α) =
      (∑ i : Fin n, ∑ α ∈ P, ((∑ i' : Fin n, δ i' α) / (n : ℝ)) * E i α) +
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, ∑ α ∈ P, δ i α * (E i α - E j α) := by
  classical
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hterm : ∀ α ∈ P,
      (∑ i : Fin n, δ i α * E i α) =
        (∑ i : Fin n, ((∑ i' : Fin n, δ i' α) / (n : ℝ)) * E i α) +
          (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, δ i α * (E i α - E j α) := by
    intro α _
    have h := deltaBar_pair_decomposition hn (fun i => δ i α) (fun i => E i α)
    have hfirst : ((∑ i : Fin n, δ i α) / (n : ℝ)) * (∑ j : Fin n, E j α) =
        ∑ i : Fin n, ((∑ i' : Fin n, δ i' α) / (n : ℝ)) * E i α := by
      rw [Finset.mul_sum]
    rw [h, hfirst]
  calc
    (∑ i : Fin n, ∑ α ∈ P, δ i α * E i α)
        = ∑ α ∈ P, ∑ i : Fin n, δ i α * E i α := Finset.sum_comm
    _ = ∑ α ∈ P, ((∑ i : Fin n, ((∑ i' : Fin n, δ i' α) / (n : ℝ)) * E i α) +
          (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, δ i α * (E i α - E j α)) :=
          Finset.sum_congr rfl fun α hα => hterm α hα
    _ = (∑ α ∈ P, ∑ i : Fin n, ((∑ i' : Fin n, δ i' α) / (n : ℝ)) * E i α) +
          ∑ α ∈ P, (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, δ i α * (E i α - E j α) :=
          Finset.sum_add_distrib
    _ = (∑ i : Fin n, ∑ α ∈ P, ((∑ i' : Fin n, δ i' α) / (n : ℝ)) * E i α) +
          (1 / (n : ℝ)) * ∑ α ∈ P, ∑ i : Fin n, ∑ j : Fin n, δ i α * (E i α - E j α) := by
          rw [Finset.sum_comm, Finset.mul_sum]
    _ = (∑ i : Fin n, ∑ α ∈ P, ((∑ i' : Fin n, δ i' α) / (n : ℝ)) * E i α) +
          (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, ∑ α ∈ P, δ i α * (E i α - E j α) := by
          congr 1
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]

lemma sum_alpha_integral_eq_integral_weightedDerivSum
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d))
    (δ : (Fin d → ℕ) → ℝ) (ℓ : ℕ) (j : Fin n) (P : Finset (Finset (Fin n))) :
    (∑ α ∈ Finset.finAntidiagonal d ℓ,
        (δ α / (alphaFactorial α : ℝ)) *
          ∑ S ∈ P, ∫ z : Ω × Ω,
            mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S j z)
              ∂(A.μ.prod A.μ)) =
      ∫ z : Ω × Ω,
        ∑ S ∈ P,
          weightedDerivSum σ (borelSmoothing p η Bset) δ ℓ (leaveOutSum A.X A.Y S j z)
          ∂(A.μ.prod A.μ) := by
  classical
  haveI : IsProbabilityMeasure A.μ := A.prob
  have hswap :
      (∑ α ∈ Finset.finAntidiagonal d ℓ,
          (δ α / (alphaFactorial α : ℝ)) *
            ∑ S ∈ P, ∫ z : Ω × Ω,
              mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S j z)
                ∂(A.μ.prod A.μ))
        = ∑ S ∈ P, ∑ α ∈ Finset.finAntidiagonal d ℓ,
            (δ α / (alphaFactorial α : ℝ)) *
              ∫ z : Ω × Ω,
                mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S j z)
                  ∂(A.μ.prod A.μ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hswap]
  have hS : ∀ S ∈ P,
      (∑ α ∈ Finset.finAntidiagonal d ℓ,
          (δ α / (alphaFactorial α : ℝ)) *
            ∫ z : Ω × Ω,
              mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S j z)
                ∂(A.μ.prod A.μ)) =
        ∫ z : Ω × Ω,
          weightedDerivSum σ (borelSmoothing p η Bset) δ ℓ (leaveOutSum A.X A.Y S j z)
            ∂(A.μ.prod A.μ) := by
    intro S _
    exact (integral_weightedDerivSum_eq_sum_integral A hσ hη Bset δ ℓ j S).symm
  rw [Finset.sum_congr rfl hS]
  rw [integral_finset_sum]
  intro S _
  exact integrable_weightedDerivSum_comp_prob hσ hη Bset δ ℓ
    (measurable_leaveOutSum A.measX A.measY S j)

lemma pair_alpha_sum_eq_integral
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d))
    (W : ℝ) (ℓ : ℕ) (i j : Fin n)
    (P_i P_j : Finset (Finset (Fin n))) :
    (∑ α ∈ Finset.finAntidiagonal d ℓ,
        delta A.μ (A.X i) (A.Y i) α *
          ((W / (alphaFactorial α : ℝ)) *
              ∑ S ∈ P_i, ∫ z : Ω × Ω,
                mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                  ∂(A.μ.prod A.μ) -
            (W / (alphaFactorial α : ℝ)) *
              ∑ B ∈ P_j, ∫ z : Ω × Ω,
                mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y B j z)
                  ∂(A.μ.prod A.μ))) =
      W * ∫ z : Ω × Ω,
        ((∑ S ∈ P_i,
            weightedDerivSum σ (borelSmoothing p η Bset)
              (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
          (∑ B ∈ P_j,
            weightedDerivSum σ (borelSmoothing p η Bset)
              (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
        ∂(A.μ.prod A.μ) := by
  classical
  haveI : IsProbabilityMeasure A.μ := A.prob
  let c : (Fin d → ℕ) → ℝ := fun α =>
    delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)
  have hterm : ∀ α ∈ Finset.finAntidiagonal d ℓ,
      delta A.μ (A.X i) (A.Y i) α *
        ((W / (alphaFactorial α : ℝ)) *
            ∑ S ∈ P_i, ∫ z : Ω × Ω,
              mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                ∂(A.μ.prod A.μ) -
          (W / (alphaFactorial α : ℝ)) *
            ∑ B ∈ P_j, ∫ z : Ω × Ω,
              mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y B j z)
                ∂(A.μ.prod A.μ))
        = W * (c α * (∑ S ∈ P_i, ∫ z : Ω × Ω,
              mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                ∂(A.μ.prod A.μ)) -
            c α * (∑ B ∈ P_j, ∫ z : Ω × Ω,
              mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y B j z)
                ∂(A.μ.prod A.μ))) := by
    intro α _
    dsimp [c]
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.mul_sum]
  have hsign : (∑ α ∈ Finset.finAntidiagonal d ℓ,
      (c α * (∑ S ∈ P_i, ∫ z : Ω × Ω,
          mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
            ∂(A.μ.prod A.μ)) -
        c α * (∑ B ∈ P_j, ∫ z : Ω × Ω,
          mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y B j z)
            ∂(A.μ.prod A.μ)))) =
      (∫ z : Ω × Ω,
          ∑ S ∈ P_i,
            weightedDerivSum σ (borelSmoothing p η Bset)
              (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)
            ∂(A.μ.prod A.μ)) -
        ∫ z : Ω × Ω,
          ∑ B ∈ P_j,
            weightedDerivSum σ (borelSmoothing p η Bset)
              (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)
            ∂(A.μ.prod A.μ) := by
    rw [Finset.sum_sub_distrib]
    have h1 := sum_alpha_integral_eq_integral_weightedDerivSum A hσ hη Bset
      (delta A.μ (A.X i) (A.Y i)) ℓ i P_i
    have h2 := sum_alpha_integral_eq_integral_weightedDerivSum A hσ hη Bset
      (delta A.μ (A.X i) (A.Y i)) ℓ j P_j
    dsimp [c] at *
    rw [h1, h2]
  rw [hsign]
  congr 1
  have hint_i : Integrable (fun z : Ω × Ω =>
      ∑ S ∈ P_i,
        weightedDerivSum σ (borelSmoothing p η Bset)
          (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z))
      (A.μ.prod A.μ) :=
    integrable_finset_sum P_i fun S _ =>
      integrable_weightedDerivSum_comp_prob hσ hη Bset
        (delta A.μ (A.X i) (A.Y i)) ℓ (measurable_leaveOutSum A.measX A.measY S i)
  have hint_j : Integrable (fun z : Ω × Ω =>
      ∑ B ∈ P_j,
        weightedDerivSum σ (borelSmoothing p η Bset)
          (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z))
      (A.μ.prod A.μ) :=
    integrable_finset_sum P_j fun B _ =>
      integrable_weightedDerivSum_comp_prob hσ hη Bset
        (delta A.μ (A.X i) (A.Y i)) ℓ (measurable_leaveOutSum A.measX A.measY B j)
  rw [integral_sub hint_i hint_j]

lemma linear_decomp_fixed_r_ell
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d))
    (r ℓ : ℕ) :
    (∑ i : Fin n,
        (1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)) *
          ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) *
                ∫ z : Ω × Ω,
                  mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                    ∂(A.μ.prod A.μ)) =
      (∑ i : Fin n,
        (1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)) *
          ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) *
                ∫ z : Ω × Ω,
                  mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                    ∂(A.μ.prod A.μ)) +
      (1 / (n : ℝ)) *
        ∑ i : Fin n, ∑ j : Fin n,
          (1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)) *
            ∫ z : Ω × Ω,
              ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                  weightedDerivSum σ (borelSmoothing p η Bset)
                    (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
                (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                  weightedDerivSum σ (borelSmoothing p η Bset)
                    (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
                ∂(A.μ.prod A.μ) := by
  classical
  let W : ℝ := 1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)
  let P : Fin n → Finset (Finset (Fin n)) :=
    fun i => (Finset.univ.erase i).powersetCard (r - 1)
  let I : Fin n → Finset (Fin n) → (Fin d → ℕ) → ℝ := fun i S α =>
    ∫ z : Ω × Ω,
      mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
        ∂(A.μ.prod A.μ)
  have hLHS :
      (∑ i : Fin n, W * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ,
          (delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) * I i S α) =
      ∑ i : Fin n, ∑ α ∈ Finset.finAntidiagonal d ℓ,
          delta A.μ (A.X i) (A.Y i) α *
            (W / (alphaFactorial α : ℝ) * ∑ S ∈ P i, I i S α) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    calc
      (∑ S ∈ P i, W * ∑ α ∈ Finset.finAntidiagonal d ℓ,
          (delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) * I i S α)
          = ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ,
              W * ((delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) * I i S α) := by
              apply Finset.sum_congr rfl
              intro S _
              rw [Finset.mul_sum]
      _ = ∑ α ∈ Finset.finAntidiagonal d ℓ, ∑ S ∈ P i,
              W * ((delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) * I i S α) := by
              rw [Finset.sum_comm]
      _ = ∑ α ∈ Finset.finAntidiagonal d ℓ,
              delta A.μ (A.X i) (A.Y i) α *
                (W / (alphaFactorial α : ℝ) * ∑ S ∈ P i, I i S α) := by
              apply Finset.sum_congr rfl
              intro α _
              calc
                (∑ S ∈ P i,
                    W * ((delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) *
                      I i S α))
                    = ∑ S ∈ P i,
                        (delta A.μ (A.X i) (A.Y i) α * (W / (alphaFactorial α : ℝ))) *
                          I i S α := by
                        apply Finset.sum_congr rfl
                        intro S _
                        ring
                _ = delta A.μ (A.X i) (A.Y i) α * (W / (alphaFactorial α : ℝ)) *
                      ∑ S ∈ P i, I i S α := by
                        rw [Finset.mul_sum]
                _ = delta A.μ (A.X i) (A.Y i) α *
                      (W / (alphaFactorial α : ℝ) * ∑ S ∈ P i, I i S α) := by ring
  rw [hLHS]
  have hdecomp := paired_sum_decomposition_finset A.hn (Finset.finAntidiagonal d ℓ)
    (fun i α => delta A.μ (A.X i) (A.Y i) α)
    (fun i α => W / (alphaFactorial α : ℝ) * ∑ S ∈ P i, I i S α)
  rw [hdecomp]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    calc
      (∑ α ∈ Finset.finAntidiagonal d ℓ,
          ((∑ i' : Fin n, delta A.μ (A.X i') (A.Y i') α) / (n : ℝ)) *
            (W / (alphaFactorial α : ℝ) * ∑ S ∈ P i, I i S α))
          = ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) *
                (W * ∑ S ∈ P i, I i S α) := by
              apply Finset.sum_congr rfl
              intro α _
              have hd : deltaBar A.μ A.X A.Y α =
                  (∑ i' : Fin n, delta A.μ (A.X i') (A.Y i') α) / (n : ℝ) := rfl
              rw [hd]
              ring
      _ = ∑ α ∈ Finset.finAntidiagonal d ℓ, ∑ S ∈ P i,
              W * ((deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) * I i S α) := by
              apply Finset.sum_congr rfl
              intro α _
              rw [Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro S _
              ring
      _ = ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ,
              W * ((deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) * I i S α) := by
              rw [Finset.sum_comm]
      _ = ∑ S ∈ P i, W * ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) * I i S α := by
              apply Finset.sum_congr rfl
              intro S _
              rw [Finset.mul_sum]
      _ = W * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) * I i S α := by
              rw [Finset.mul_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact pair_alpha_sum_eq_integral A hσ hη Bset W ℓ i j (P i) (P j)

def interpW (n r : ℕ) : ℝ := 1 / (((n - 1).choose (r - 1) : ℕ) : ℝ)

lemma linearPart_decomp
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d)) :
    (∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
        interpW n r *
          ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) *
                ∫ z : Ω × Ω,
                  mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                    ∂(A.μ.prod A.μ)) =
      (∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
        interpW n r *
          ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) *
                ∫ z : Ω × Ω,
                  mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                    ∂(A.μ.prod A.μ)) +
      ∑ ℓ ∈ Finset.Icc 1 k,
        (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.Icc 1 n,
          interpW n r *
            ∫ z : Ω × Ω,
              ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                  weightedDerivSum σ (borelSmoothing p η Bset)
                    (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
                (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                  weightedDerivSum σ (borelSmoothing p η Bset)
                    (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
                ∂(A.μ.prod A.μ) := by
  classical
  have hper_r : ∀ r ∈ Finset.Icc 1 n,
      (1 / (n : ℝ)) * ∑ i : Fin n,
          interpW n r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) *
                ∫ z : Ω × Ω,
                  mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                    ∂(A.μ.prod A.μ)
      = (1 / (n : ℝ)) * ∑ i : Fin n,
          interpW n r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) *
                ∫ z : Ω × Ω,
                  mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                    ∂(A.μ.prod A.μ)
        + (1 / (n : ℝ) ^ 2) * ∑ ℓ ∈ Finset.Icc 1 k,
            ∑ i : Fin n, ∑ j : Fin n, interpW n r *
              ∫ z : Ω × Ω,
                ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                    weightedDerivSum σ (borelSmoothing p η Bset)
                      (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
                  (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                    weightedDerivSum σ (borelSmoothing p η Bset)
                      (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
                  ∂(A.μ.prod A.μ) := by
    intro r _
    let P : Fin n → Finset (Finset (Fin n)) :=
      fun i => (Finset.univ.erase i).powersetCard (r - 1)
    let f : Fin n → Finset (Fin n) → ℕ → (Fin d → ℕ) → ℝ := fun i S ℓ α =>
      (delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) *
        ∫ z : Ω × Ω,
          mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
            ∂(A.μ.prod A.μ)
    let g : Fin n → Finset (Fin n) → ℕ → (Fin d → ℕ) → ℝ := fun i S ℓ α =>
      (deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) *
        ∫ z : Ω × Ω,
          mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
            ∂(A.μ.prod A.μ)
    have hswapL :
        (∑ i : Fin n, interpW n r * ∑ S ∈ P i,
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ, f i S ℓ α) =
          ∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n,
            interpW n r * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ, f i S ℓ α := by
      calc
        (∑ i : Fin n, interpW n r * ∑ S ∈ P i,
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ, f i S ℓ α)
            = ∑ i : Fin n, ∑ S ∈ P i,
                ∑ ℓ ∈ Finset.Icc 1 k, interpW n r *
                  ∑ α ∈ Finset.finAntidiagonal d ℓ, f i S ℓ α := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro S _
              rw [Finset.mul_sum]
        _ = ∑ i : Fin n, ∑ ℓ ∈ Finset.Icc 1 k, ∑ S ∈ P i,
                interpW n r * ∑ α ∈ Finset.finAntidiagonal d ℓ, f i S ℓ α := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_comm]
        _ = ∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n, ∑ S ∈ P i,
                interpW n r * ∑ α ∈ Finset.finAntidiagonal d ℓ, f i S ℓ α := by
              rw [Finset.sum_comm]
        _ = ∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n,
                interpW n r * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ, f i S ℓ α := by
              apply Finset.sum_congr rfl
              intro ℓ _
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
    have hswapR :
        (∑ i : Fin n, interpW n r * ∑ S ∈ P i,
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α) =
          ∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n,
            interpW n r * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α := by
      calc
        (∑ i : Fin n, interpW n r * ∑ S ∈ P i,
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α)
            = ∑ i : Fin n, ∑ S ∈ P i,
                ∑ ℓ ∈ Finset.Icc 1 k, interpW n r *
                  ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro S _
              rw [Finset.mul_sum]
        _ = ∑ i : Fin n, ∑ ℓ ∈ Finset.Icc 1 k, ∑ S ∈ P i,
                interpW n r * ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_comm]
        _ = ∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n, ∑ S ∈ P i,
                interpW n r * ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α := by
              rw [Finset.sum_comm]
        _ = ∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n,
                interpW n r * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α := by
              apply Finset.sum_congr rfl
              intro ℓ _
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
    change (1 / (n : ℝ)) * _ = (1 / (n : ℝ)) * _ + _
    rw [show (∑ i : Fin n, interpW n r * ∑ S ∈ P i,
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ, f i S ℓ α) =
          ∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n,
            interpW n r * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ, f i S ℓ α from hswapL]
    rw [show (∑ i : Fin n, interpW n r * ∑ S ∈ P i,
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α) =
          ∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n,
            interpW n r * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α from hswapR]
    have hdecomp_sum :
        (∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n,
            interpW n r * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ, f i S ℓ α)
        = (∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n,
            interpW n r * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α) +
          ∑ ℓ ∈ Finset.Icc 1 k,
            (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, interpW n r *
              ∫ z : Ω × Ω,
                ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                    weightedDerivSum σ (borelSmoothing p η Bset)
                      (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
                  (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                    weightedDerivSum σ (borelSmoothing p η Bset)
                      (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
                  ∂(A.μ.prod A.μ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ℓ _
      dsimp [P, f, g]
      exact linear_decomp_fixed_r_ell A hσ hη Bset r ℓ
    rw [hdecomp_sum]
    rw [mul_add]
    have hG : (1 / (n : ℝ)) * (∑ ℓ ∈ Finset.Icc 1 k, ∑ i : Fin n,
          interpW n r * ∑ S ∈ P i, ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α) =
        (1 / (n : ℝ)) * ∑ i : Fin n,
          interpW n r * ∑ S ∈ P i, ∑ ℓ ∈ Finset.Icc 1 k,
            ∑ α ∈ Finset.finAntidiagonal d ℓ, g i S ℓ α := by
      rw [hswapR]
    rw [hG]
    congr 1
    rw [← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl hper_r]
  rw [Finset.sum_add_distrib]
  congr 1
  calc
      (∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ) ^ 2) * ∑ ℓ ∈ Finset.Icc 1 k,
          ∑ i : Fin n, ∑ j : Fin n, interpW n r *
            ∫ z : Ω × Ω,
              ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                  weightedDerivSum σ (borelSmoothing p η Bset)
                    (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
                (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                  weightedDerivSum σ (borelSmoothing p η Bset)
                    (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
                ∂(A.μ.prod A.μ))
          = ∑ r ∈ Finset.Icc 1 n, ∑ ℓ ∈ Finset.Icc 1 k,
              (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, interpW n r *
                ∫ z : Ω × Ω,
                  ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                      weightedDerivSum σ (borelSmoothing p η Bset)
                        (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
                    (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                      weightedDerivSum σ (borelSmoothing p η Bset)
                        (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
                    ∂(A.μ.prod A.μ) := by
              apply Finset.sum_congr rfl
              intro r _
              rw [Finset.mul_sum]
      _ = ∑ ℓ ∈ Finset.Icc 1 k, ∑ r ∈ Finset.Icc 1 n,
              (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, interpW n r *
                ∫ z : Ω × Ω,
                  ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                      weightedDerivSum σ (borelSmoothing p η Bset)
                        (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
                    (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                      weightedDerivSum σ (borelSmoothing p η Bset)
                        (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
                    ∂(A.μ.prod A.μ) := by
              rw [Finset.sum_comm]
      _ = ∑ ℓ ∈ Finset.Icc 1 k, (1 / (n : ℝ) ^ 2) *
            ∑ r ∈ Finset.Icc 1 n, ∑ i : Fin n, ∑ j : Fin n, interpW n r *
              ∫ z : Ω × Ω,
                ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                    weightedDerivSum σ (borelSmoothing p η Bset)
                      (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
                  (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                    weightedDerivSum σ (borelSmoothing p η Bset)
                      (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
                  ∂(A.μ.prod A.μ) := by
              apply Finset.sum_congr rfl
              intro ℓ _
              rw [Finset.mul_sum]
      _ = ∑ ℓ ∈ Finset.Icc 1 k, (1 / (n : ℝ) ^ 2) *
            ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.Icc 1 n, interpW n r *
              ∫ z : Ω × Ω,
                ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                    weightedDerivSum σ (borelSmoothing p η Bset)
                      (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
                  (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                    weightedDerivSum σ (borelSmoothing p η Bset)
                      (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
                  ∂(A.μ.prod A.μ) := by
              apply Finset.sum_congr rfl
              intro ℓ _
              congr 1
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_comm]

lemma pairTerm_zero_of_degree_le_m
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d))
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m) :
    (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.Icc 1 n,
      interpW n r *
        ∫ z : Ω × Ω,
          ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
              weightedDerivSum σ (borelSmoothing p η Bset)
                (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
            (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
              weightedDerivSum σ (borelSmoothing p η Bset)
                (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
            ∂(A.μ.prod A.μ) = 0 := by
  classical
  let f : Fin n → Fin n → ℕ → ℝ := fun i j r =>
    interpW n r *
      ∫ z : Ω × Ω,
        ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            weightedDerivSum σ (borelSmoothing p η Bset)
              (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
          (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
            weightedDerivSum σ (borelSmoothing p η Bset)
              (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
          ∂(A.μ.prod A.μ)
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.Icc 1 n, f i j r) =
        ∑ r ∈ Finset.Icc 1 n, ∑ i : Fin n, ∑ j : Fin n, f i j r := by
    calc
      (∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.Icc 1 n, f i j r)
          = ∑ i : Fin n, ∑ r ∈ Finset.Icc 1 n, ∑ j : Fin n, f i j r := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_comm]
      _ = ∑ r ∈ Finset.Icc 1 n, ∑ i : Fin n, ∑ j : Fin n, f i j r := by
              rw [Finset.sum_comm]
  have hr : ∀ r ∈ Finset.Icc 1 n, (∑ i : Fin n, ∑ j : Fin n, f i j r) = 0 := by
    intro r _
    have hinner : ∀ i j : Fin n, f i j r =
        ∑ α ∈ Finset.finAntidiagonal d ℓ,
          delta A.μ (A.X i) (A.Y i) α *
            ((interpW n r / (alphaFactorial α : ℝ)) *
                ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                  ∫ z : Ω × Ω,
                    mdDeriv σ (borelSmoothing p η Bset) α
                      (leaveOutSum A.X A.Y S i z) ∂(A.μ.prod A.μ) -
              (interpW n r / (alphaFactorial α : ℝ)) *
                ∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                  ∫ z : Ω × Ω,
                    mdDeriv σ (borelSmoothing p η Bset) α
                      (leaveOutSum A.X A.Y B j z) ∂(A.μ.prod A.μ)) := by
      intro i j
      dsimp [f]
      exact (pair_alpha_sum_eq_integral A hσ hη Bset (interpW n r) ℓ i j
        ((Finset.univ.erase i).powersetCard (r - 1))
        ((Finset.univ.erase j).powersetCard (r - 1))).symm
    simp_rw [hinner]
    exact pair_finAntidiagonal_eq_zero_of_degree_le_m A hℓ1 hℓm
      (fun i α => (interpW n r / (alphaFactorial α : ℝ)) *
        ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
          ∫ z : Ω × Ω,
            mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
              ∂(A.μ.prod A.μ))
  have hzero :
      (∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.Icc 1 n, f i j r) = 0 := by
    rw [hswap]
    exact Finset.sum_eq_zero hr
  dsimp [f] at hzero
  rw [hzero, mul_zero]

lemma pair_high_degree_bound
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω) (kell : ℕ → ℕ)
    (hkell : ∀ ℓ, m < ℓ → ℓ ≤ k → kell ℓ ≤ m)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d)) :
    |∑ ℓ ∈ Finset.Icc (m + 1) k,
        (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.Icc 1 n,
          interpW n r *
            ∫ z : Ω × Ω,
              ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
                  weightedDerivSum σ (borelSmoothing p η Bset)
                    (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
                (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
                  weightedDerivSum σ (borelSmoothing p η Bset)
                    (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
                ∂(A.μ.prod A.μ)| ≤
      Gamma n d k m γ (1 / σ) η p A.μ A.X A.Y kell := by
  classical
  let f : ℕ → ℝ := fun ℓ =>
    (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.Icc 1 n,
      interpW n r *
        ∫ z : Ω × Ω,
          ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
              weightedDerivSum σ (borelSmoothing p η Bset)
                (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
            (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
              weightedDerivSum σ (borelSmoothing p η Bset)
                (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
            ∂(A.μ.prod A.μ)
  have hterm : ∀ ℓ ∈ Finset.Icc (m + 1) k,
      |f ℓ| ≤ ∑ i : Fin n,
        ((2 / σ) ^ (ℓ + kell ℓ) / (2 * η ^ γ)) *
          (betaBar A.μ p A.X A.Y (kell ℓ) γ +
            beta A.μ p (A.X i) (A.Y i) (kell ℓ) γ) *
          deltaL2 (delta A.μ (A.X i) (A.Y i)) ℓ := by
    intro ℓ hℓ
    have h := abs_pair_degree_part_le A kell hkell hσ hη Bset hℓ
    simpa only [f, interpW, deltaL2] using h
  calc
    |∑ ℓ ∈ Finset.Icc (m + 1) k, f ℓ|
        ≤ ∑ ℓ ∈ Finset.Icc (m + 1) k, |f ℓ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ℓ ∈ Finset.Icc (m + 1) k, ∑ i : Fin n,
          ((2 / σ) ^ (ℓ + kell ℓ) / (2 * η ^ γ)) *
            (betaBar A.μ p A.X A.Y (kell ℓ) γ +
              beta A.μ p (A.X i) (A.Y i) (kell ℓ) γ) *
            deltaL2 (delta A.μ (A.X i) (A.Y i)) ℓ :=
          Finset.sum_le_sum hterm
    _ = ∑ i : Fin n, ∑ ℓ ∈ Finset.Icc (m + 1) k,
          ((2 / σ) ^ (ℓ + kell ℓ) / (2 * η ^ γ)) *
            (betaBar A.μ p A.X A.Y (kell ℓ) γ +
              beta A.μ p (A.X i) (A.Y i) (kell ℓ) γ) *
            deltaL2 (delta A.μ (A.X i) (A.Y i)) ℓ := by
          rw [Finset.sum_comm]
    _ = Gamma n d k m γ (1 / σ) η p A.μ A.X A.Y kell := by
          unfold Gamma deltaL2
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro ℓ _
          ring

lemma integral_combSum_telescoping_split
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d)) :
    (∫ ω, gaussianConv σ (borelSmoothing p η Bset) (randomSum A.X ω) ∂A.μ) -
      (∫ ω, gaussianConv σ (borelSmoothing p η Bset) (randomSum A.Y ω) ∂A.μ) =
      (∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
        interpW n r *
          ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ((∫ z : Ω × Ω,
                linMdDeriv σ (borelSmoothing p η Bset) k
                  (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂(A.μ.prod A.μ)) -
              (∫ z : Ω × Ω,
                linMdDeriv σ (borelSmoothing p η Bset) k
                  (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂(A.μ.prod A.μ)))) +
      (∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
        interpW n r *
          ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ((∫ z : Ω × Ω,
                taylorRem σ (borelSmoothing p η Bset) k
                  (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂(A.μ.prod A.μ)) -
              (∫ z : Ω × Ω,
                taylorRem σ (borelSmoothing p η Bset) k
                  (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂(A.μ.prod A.μ)))) := by
  classical
  rw [integral_combSum_telescoping A hσ hη Bset]
  have hstep1 : ∀ r ∈ Finset.Icc 1 n,
      (1 / (n : ℝ)) * ∑ i : Fin n,
          interpW n r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ((∫ z : Ω × Ω,
                gaussianConv σ (borelSmoothing p η Bset) (combSum A.X A.Y (insert i S) z)
                  ∂(A.μ.prod A.μ)) -
              (∫ z : Ω × Ω,
                gaussianConv σ (borelSmoothing p η Bset) (combSum A.X A.Y S z)
                  ∂(A.μ.prod A.μ)))
      = (1 / (n : ℝ)) * ∑ i : Fin n,
          interpW n r * ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            (((∫ z : Ω × Ω,
                linMdDeriv σ (borelSmoothing p η Bset) k
                  (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂(A.μ.prod A.μ)) -
              (∫ z : Ω × Ω,
                linMdDeriv σ (borelSmoothing p η Bset) k
                  (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂(A.μ.prod A.μ))) +
              ((∫ z : Ω × Ω,
                taylorRem σ (borelSmoothing p η Bset) k
                  (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂(A.μ.prod A.μ)) -
              (∫ z : Ω × Ω,
                taylorRem σ (borelSmoothing p η Bset) k
                  (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂(A.μ.prod A.μ)))) := by
    intro r _
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply Finset.sum_congr rfl
    intro S hS
    have hi : i ∉ S := by
      have hsub := (Finset.mem_powersetCard.mp hS).1
      intro hiS
      exact (Finset.mem_erase.mp (hsub hiS)).1 rfl
    exact integral_combSum_insert_sub_eq_taylor A hσ hη Bset i S hi
  simp only [interpW] at hstep1 ⊢
  rw [Finset.sum_congr rfl hstep1]
  simp only [Finset.sum_add_distrib, mul_add]

lemma linearPart_deriv_rearrange
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d)) :
    (∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
      interpW n r *
        ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
          ((∫ z : Ω × Ω,
              linMdDeriv σ (borelSmoothing p η Bset) k
                (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂(A.μ.prod A.μ)) -
            (∫ z : Ω × Ω,
              linMdDeriv σ (borelSmoothing p η Bset) k
                (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂(A.μ.prod A.μ)))) =
      (∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
        interpW n r *
          ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
            ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
              (delta A.μ (A.X i) (A.Y i) α / (alphaFactorial α : ℝ)) *
                ∫ z : Ω × Ω,
                  mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                    ∂(A.μ.prod A.μ)) := by
  classical
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  have hi : i ∉ S := by
    have hsub := (Finset.mem_powersetCard.mp hS).1
    intro hiS
    exact (Finset.mem_erase.mp (hsub hiS)).1 rfl
  exact integral_linMdDeriv_X_sub_Y_leaveOut_eq A hσ hη Bset i S hi

lemma integrationByParts_bound
    {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω) (kell : ℕ → ℕ)
    (hkell : ∀ ℓ, m < ℓ → ℓ ≤ k → kell ℓ ≤ m)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) (Bset : Set (Vec d)) :
    |(∫ ω, gaussianConv σ (borelSmoothing p η Bset) (randomSum A.X ω) ∂A.μ) -
      (∫ ω, gaussianConv σ (borelSmoothing p η Bset) (randomSum A.Y ω) ∂A.μ)| ≤
      (n : ℝ) * betaBar A.μ p A.X A.Y k γ / (σ ^ k * η ^ γ) +
        Delta n d k (deltaBar A.μ A.X A.Y) (1 / σ) +
        Gamma n d k m γ (1 / σ) η p A.μ A.X A.Y kell := by
  classical
  have hsplit := integral_combSum_telescoping_split A hσ hη Bset
  have hlin := linearPart_deriv_rearrange A hσ hη Bset
  have hdecomp := linearPart_decomp A hσ hη Bset
  rw [hsplit, hlin, hdecomp]
  set Averaged : ℝ :=
    (∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
      interpW n r *
        ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
          ∑ ℓ ∈ Finset.Icc 1 k, ∑ α ∈ Finset.finAntidiagonal d ℓ,
            (deltaBar A.μ A.X A.Y α / (alphaFactorial α : ℝ)) *
              ∫ z : Ω × Ω,
                mdDeriv σ (borelSmoothing p η Bset) α (leaveOutSum A.X A.Y S i z)
                  ∂(A.μ.prod A.μ)) with hAveraged
  set PairTerm : ℕ → ℝ := fun ℓ =>
    (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.Icc 1 n,
      interpW n r *
        ∫ z : Ω × Ω,
          ((∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
              weightedDerivSum σ (borelSmoothing p η Bset)
                (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y S i z)) -
            (∑ B ∈ (Finset.univ.erase j).powersetCard (r - 1),
              weightedDerivSum σ (borelSmoothing p η Bset)
                (delta A.μ (A.X i) (A.Y i)) ℓ (leaveOutSum A.X A.Y B j z)))
            ∂(A.μ.prod A.μ) with hPairTerm
  set Rem : ℝ :=
    (∑ r ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * ∑ i : Fin n,
      interpW n r *
        ∑ S ∈ (Finset.univ.erase i).powersetCard (r - 1),
          ((∫ z : Ω × Ω,
              taylorRem σ (borelSmoothing p η Bset) k
                (leaveOutSum A.X A.Y S i z) (A.X i z.1) ∂(A.μ.prod A.μ)) -
            (∫ z : Ω × Ω,
              taylorRem σ (borelSmoothing p η Bset) k
                (leaveOutSum A.X A.Y S i z) (A.Y i z.2) ∂(A.μ.prod A.μ)))) with hRem
  rw [sum_Icc_split A.hm PairTerm]
  have hlow : (∑ ℓ ∈ Finset.Icc 1 m, PairTerm ℓ) = 0 := by
    apply Finset.sum_eq_zero
    intro ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hℓm : ℓ ≤ m := (Finset.mem_Icc.mp hℓ).2
    have h0 := pairTerm_zero_of_degree_le_m A hσ hη Bset hℓ1 hℓm
    dsimp only [PairTerm]
    exact h0
  rw [hlow, zero_add]
  have hA : |Averaged| ≤ Delta n d k (deltaBar A.μ A.X A.Y) (1 / σ) := by
    rw [hAveraged]
    simpa only [interpW] using abs_averaged_part_le A hσ hη Bset
  have hP : |∑ ℓ ∈ Finset.Icc (m + 1) k, PairTerm ℓ| ≤
      Gamma n d k m γ (1 / σ) η p A.μ A.X A.Y kell := by
    have h0 := pair_high_degree_bound A kell hkell hσ hη Bset
    rw [hPairTerm]
    exact h0
  have hR : |Rem| ≤ (n : ℝ) * betaBar A.μ p A.X A.Y k γ / (σ ^ k * η ^ γ) := by
    rw [hRem]
    simpa only [interpW] using abs_remainder_part_le A hσ hη Bset
  calc
    |(Averaged + ∑ ℓ ∈ Finset.Icc (m + 1) k, PairTerm ℓ) + Rem|
        ≤ |Averaged + ∑ ℓ ∈ Finset.Icc (m + 1) k, PairTerm ℓ| + |Rem| := abs_add_le _ _
    _ ≤ (|Averaged| + |∑ ℓ ∈ Finset.Icc (m + 1) k, PairTerm ℓ|) + |Rem| := by
          linarith [abs_add_le Averaged (∑ ℓ ∈ Finset.Icc (m + 1) k, PairTerm ℓ)]
    _ ≤ Delta n d k (deltaBar A.μ A.X A.Y) (1 / σ) +
          Gamma n d k m γ (1 / σ) η p A.μ A.X A.Y kell +
          (n : ℝ) * betaBar A.μ p A.X A.Y k γ / (σ ^ k * η ^ γ) := by
          linarith [hA, hP, hR]
    _ = (n : ℝ) * betaBar A.μ p A.X A.Y k γ / (σ ^ k * η ^ γ) +
          Delta n d k (deltaBar A.μ A.X A.Y) (1 / σ) +
          Gamma n d k m γ (1 / σ) η p A.μ A.X A.Y kell := by ring

lemma pNorm_eq_rpow_sum {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (x : Vec d) :
    pNorm p x = (∑ j : Fin d, |x j| ^ p.toReal) ^ (1 / p.toReal) := by
  have hle1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hp_ne_zero : p ≠ 0 := by
    intro hzero
    rw [hzero] at hle1
    simp at hle1
  have hr0 : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp
  unfold pNorm
  have h := PiLp.norm_eq_sum (p := p) hr0
    (WithLp.toLp p x : PiLp p (fun _ : Fin d => ℝ))
  simpa [Real.norm_eq_abs] using h

lemma pNorm_le_norm2_of_two_le {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp2 : (2 : ℝ≥0∞) ≤ p) (x : Vec d) :
    pNorm p x ≤ norm2 x := by
  by_cases hp : p = ⊤
  · subst p
    have hpin : pNorm ⊤ x = ‖x‖ := by
      simp only [pNorm]
      exact PiLp.norm_toLp x
    rw [hpin]
    rw [pi_norm_le_iff_of_nonneg (norm2_nonneg x)]
    intro j
    rw [Real.norm_eq_abs]
    exact abs_coord_le_norm2 x j
  · let r : ℝ := p.toReal
    have hle1 : (1 : ℝ≥0∞) ≤ p := Fact.out
    have hr2 : 2 ≤ r := by
      dsimp [r]
      have h := ENNReal.toReal_mono (a := (2 : ℝ≥0∞)) (b := p) hp hp2
      simpa using h
    have hr0 : 0 < r := by linarith
    have hform : pNorm p x = (∑ j : Fin d, |x j| ^ r) ^ (1 / r) := by
      simpa [r] using pNorm_eq_rpow_sum hp x
    rw [hform]
    let S : ℝ := norm2 x
    have hS0 : 0 ≤ S := norm2_nonneg x
    by_cases hS : S = 0
    · have hx0 : x = 0 := by
        have : norm2 x = 0 := hS
        exact (pNorm_eq_zero_iff (2 : ℝ≥0∞) x).mp (by simpa [norm2] using this)
      subst hx0
      have hpzero : pNorm p 0 = 0 := (pNorm_eq_zero_iff p (0 : Vec d)).mpr rfl
      have hnzero : norm2 0 = 0 := (pNorm_eq_zero_iff (2 : ℝ≥0∞) (0 : Vec d)).mpr rfl
      rw [← hform, hpzero, hnzero]
    · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
      have hSsq : S ^ 2 = ∑ j : Fin d, x j ^ 2 := by
        dsimp [S]
        rw [norm2_eq_sqrt_sum_sq]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (x j))]
      have hterm : ∀ j : Fin d, |x j| ^ r ≤ x j ^ 2 * S ^ (r - 2) := by
        intro j
        have hle : |x j| ≤ S := by
          dsimp [S]
          exact abs_coord_le_norm2 x j
        have hsplit : |x j| ^ r = x j ^ 2 * |x j| ^ (r - 2) := by
          have h2 : (2 : ℝ) + (r - 2) = r := by ring
          calc
            |x j| ^ r = |x j| ^ (2 + (r - 2)) := by rw [h2]
            _ = |x j| ^ (2 : ℝ) * |x j| ^ (r - 2) :=
                Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num) (by linarith)
            _ = x j ^ 2 * |x j| ^ (r - 2) := by
                rw [Real.rpow_two, sq_abs]
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) hle (by linarith)) (sq_nonneg _)
      have hsum : (∑ j : Fin d, |x j| ^ r) ≤ S ^ r := by
        calc
          (∑ j : Fin d, |x j| ^ r) ≤ ∑ j : Fin d, x j ^ 2 * S ^ (r - 2) :=
              Finset.sum_le_sum fun j _ => hterm j
          _ = (∑ j : Fin d, x j ^ 2) * S ^ (r - 2) := by
              rw [Finset.sum_mul]
          _ = S ^ 2 * S ^ (r - 2) := by rw [← hSsq]
          _ = S ^ (2 + (r - 2)) := by
              rw [Real.rpow_add_of_nonneg hS0 (by norm_num) (by linarith)]
              rw [Real.rpow_two]
          _ = S ^ r := by
              congr 1
              ring
      have hsum0 : 0 ≤ ∑ j : Fin d, |x j| ^ r :=
        Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
      have hpow := Real.rpow_le_rpow hsum0 hsum (one_div_pos.mpr hr0).le
      have hSrt : (S ^ r) ^ (1 / r) = S := by
        rw [← Real.rpow_mul hSpos.le]
        have hrne : r ≠ 0 := ne_of_gt hr0
        have : r * (1 / r) = 1 := by field_simp
        rw [this, Real.rpow_one]
      rwa [hSrt] at hpow

lemma pNorm_le_dim_mul_norm2_of_lt_two {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp2 : p < 2) (x : Vec d) :
    pNorm p x ≤ (d : ℝ) ^ (1 / p.toReal - 1 / 2) * norm2 x := by
  have hp_top : p ≠ ⊤ := by
    intro h
    rw [h] at hp2
    exact (not_lt_of_ge le_top) hp2
  let r : ℝ := p.toReal
  have hle1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hr1 : 1 ≤ r := by
    dsimp [r]
    have h := ENNReal.toReal_mono (a := (1 : ℝ≥0∞)) (b := p) hp_top hle1
    simpa using h
  have hr2 : r < 2 := by
    dsimp [r]
    have h := ENNReal.toReal_strict_mono (a := p) (b := (2 : ℝ≥0∞)) (by norm_num) hp2
    simpa using h
  have hr0 : 0 < r := by linarith
  have hform : pNorm p x = (∑ j : Fin d, |x j| ^ r) ^ (1 / r) := by
    simpa [r] using pNorm_eq_rpow_sum hp_top x
  rw [hform]
  let S : ℝ := norm2 x
  have hS0 : 0 ≤ S := norm2_nonneg x
  by_cases hS : S = 0
  · have hx0 : x = 0 := by
      have : norm2 x = 0 := hS
      exact (pNorm_eq_zero_iff (2 : ℝ≥0∞) x).mp (by simpa [norm2] using this)
    subst hx0
    have hpzero : pNorm p 0 = 0 := (pNorm_eq_zero_iff p (0 : Vec d)).mpr rfl
    have hnzero : norm2 0 = 0 := (pNorm_eq_zero_iff (2 : ℝ≥0∞) (0 : Vec d)).mpr rfl
    rw [← hform, hpzero, hnzero, mul_zero]
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
    let ph : ℝ := 2 / r
    let q : ℝ := 2 / (2 - r)
    have hph_gt1 : 1 < ph := by
      dsimp [ph]
      rw [one_lt_div hr0]
      linarith
    have hpq : ph.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hph_gt1, ?_⟩
      dsimp [ph, q]
      have h2r : 2 - r ≠ 0 := by linarith
      field_simp [hr0.ne', h2r]
      ring
    have hhold := Real.inner_le_Lp_mul_Lq (s := Finset.univ)
      (f := fun j : Fin d => |x j| ^ r) (g := fun _ : Fin d => (1 : ℝ)) hpq
    have hL : (∑ j : Fin d, |(|x j| ^ r)| ^ ph) ^ (1 / ph) =
        (∑ j : Fin d, |x j| ^ 2) ^ (r / 2) := by
      have h1ph : 1 / ph = r / 2 := by
        dsimp [ph]
        field_simp [hr0.ne']
      rw [h1ph]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      rw [← Real.rpow_mul (abs_nonneg _)]
      have h2 : r * ph = 2 := by
        dsimp [ph]
        field_simp [hr0.ne']
      rw [h2, Real.rpow_two, sq_abs]
    have hR : (∑ _j : Fin d, |(1 : ℝ)| ^ q) ^ (1 / q) = (d : ℝ) ^ (1 / q) := by
      simp
    rw [hL, hR] at hhold
    have hprod : (∑ j : Fin d, |x j| ^ 2) = S ^ 2 := by
      dsimp [S]
      rw [norm2_eq_sqrt_sum_sq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (x j))]
      apply Finset.sum_congr rfl
      intro j _
      rw [sq_abs]
    have hS_r : (S ^ 2) ^ (r / 2) = S ^ r := by
      rw [← Real.rpow_two S, ← Real.rpow_mul hS0]
      congr 1
      ring
    have hsum_le : (∑ j : Fin d, |x j| ^ r) ≤ S ^ r * (d : ℝ) ^ (1 / q) := by
      calc
        (∑ j : Fin d, |x j| ^ r) = ∑ j : Fin d, |x j| ^ r * 1 := by simp
        _ ≤ (∑ j : Fin d, |x j| ^ 2) ^ (r / 2) * (d : ℝ) ^ (1 / q) := hhold
        _ = (S ^ 2) ^ (r / 2) * (d : ℝ) ^ (1 / q) := by rw [hprod]
        _ = S ^ r * (d : ℝ) ^ (1 / q) := by rw [hS_r]
    have hsum0 : 0 ≤ ∑ j : Fin d, |x j| ^ r :=
      Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
    have hpow := Real.rpow_le_rpow hsum0 hsum_le (one_div_pos.mpr hr0).le
    have hright : (S ^ r * (d : ℝ) ^ (1 / q)) ^ (1 / r) =
        (d : ℝ) ^ (1 / r - 1 / 2) * S := by
      rw [Real.mul_rpow (Real.rpow_nonneg hS0 _) (Real.rpow_nonneg (Nat.cast_nonneg d) _)]
      rw [← Real.rpow_mul hS0, ← Real.rpow_mul (Nat.cast_nonneg d)]
      have h1 : r * (1 / r) = 1 := by field_simp [hr0.ne']
      have h2 : (1 / q) * (1 / r) = 1 / r - 1 / 2 := by
        dsimp [q]
        have h2r : 2 - r ≠ 0 := by linarith
        field_simp [hr0.ne', h2r]
      rw [h1, h2, Real.rpow_one, mul_comm]
    rw [hright] at hpow
    exact hpow

section GaussianTail

noncomputable section

/-- Cattaneo, Feng, and Titi (2025), Lemma SA.4: the mean of the `ℓ^p` norm of a
standard Gaussian vector is bounded by the corresponding dimension-dependent constant. -/
axiom gaussian_pNorm_mean_bound {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (∫ z : Vec d, pNorm p z ∂(stdGaussian d)) ≤
      if p = ⊤ then Real.sqrt (2 * Real.log (2 * (d : ℝ)))
      else Real.sqrt p.toReal * (d : ℝ) ^ (1 / p.toReal)

/-- Gaussian concentration for Lipschitz functions (Boucheron, Lugosi, and Massart 2013,
Theorem 5.6), in the upper-tail form used in the proof of Lemma F.3. -/
axiom gaussian_concentration_ge {d : ℕ} (F : Vec d → ℝ) (L u : ℝ)
    (hL : 0 ≤ L) (hF_cont : Continuous F)
    (hLip : ∀ x y, |F x - F y| ≤ L * norm2 (x - y))
    (hF_int : Integrable F (stdGaussian d)) (hu : 0 ≤ u) :
    (stdGaussian d).real
      {z : Vec d | (∫ w, F w ∂(stdGaussian d)) + L * u ≤ F z} ≤
        Real.exp (-(u ^ 2) / 2)

def pNormLipschitzConst (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : ℝ :=
  if (2 : ℝ≥0∞) ≤ p then 1 else (d : ℝ) ^ (1 / p.toReal - 1 / 2)

lemma pNormLipschitzConst_nonneg {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    0 ≤ pNormLipschitzConst d p := by
  unfold pNormLipschitzConst
  split_ifs
  · norm_num
  · exact Real.rpow_nonneg (Nat.cast_nonneg d) _

lemma pNorm_le_const_mul_norm2 {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Vec d) :
    pNorm p x ≤ pNormLipschitzConst d p * norm2 x := by
  unfold pNormLipschitzConst
  by_cases hp2 : (2 : ℝ≥0∞) ≤ p
  · rw [if_pos hp2, one_mul]
    exact pNorm_le_norm2_of_two_le p hp2 x
  · rw [if_neg hp2]
    have hlt : p < 2 := lt_of_not_ge hp2
    exact pNorm_le_dim_mul_norm2_of_lt_two p hlt x

lemma abs_pNorm_sub_le {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (x y : Vec d) :
    |pNorm p x - pNorm p y| ≤ pNorm p (x - y) := by
  have hxy : pNorm p x - pNorm p y ≤ pNorm p (x - y) := by
    have htri := pNorm_triangle p (x - y) y
    have hsum : (x - y) + y = x := by abel
    rw [hsum] at htri
    linarith
  have hyx : pNorm p y - pNorm p x ≤ pNorm p (x - y) := by
    have htri := pNorm_triangle p (y - x) x
    have hsum : (y - x) + x = y := by abel
    have hneg : y - x = -(x - y) := by abel
    rw [hsum, hneg, pNorm_neg] at htri
    linarith
  exact abs_sub_le_iff.mpr ⟨hxy, hyx⟩

lemma abs_pNorm_sub_le_const_mul_norm2 {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x y : Vec d) :
    |pNorm p x - pNorm p y| ≤ pNormLipschitzConst d p * norm2 (x - y) :=
  (abs_pNorm_sub_le p x y).trans (pNorm_le_const_mul_norm2 p (x - y))

lemma norm2_le_sum_abs {d : ℕ} (x : Vec d) :
    norm2 x ≤ ∑ j : Fin d, |x j| := by
  rw [norm2_eq_sqrt_sum_sq]
  set S : ℝ := ∑ j : Fin d, |x j|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => abs_nonneg _
  rw [← Real.sqrt_sq hS0]
  apply Real.sqrt_le_sqrt
  calc
    (∑ j : Fin d, x j ^ 2) = ∑ j : Fin d, |x j| ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [sq_abs]
    _ = ∑ i : Fin d, |x i| * |x i| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [sq]
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |x i| * |x j| := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.single_le_sum
        (fun j _ => mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j)))
        (Finset.mem_univ i)
    _ = S * S := by
      rw [Finset.sum_mul_sum]
    _ = S ^ 2 := (sq S).symm

lemma multHermite_basis_one {d : ℕ} (j : Fin d) (z : Vec d) :
    multHermite (Function.update (fun _ : Fin d => 0) j 1) z = z j := by
  unfold multHermite
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j)]
  · simp [Function.update, hermiteReal, Polynomial.hermite_one]
  · intro k _ hkj
    simp [Function.update, hkj, hermiteReal, Polynomial.hermite_zero]

lemma integrable_norm2_stdGaussian {d : ℕ} :
    Integrable (fun z : Vec d => norm2 z) (stdGaussian d) := by
  have hcoord : ∀ j : Fin d, Integrable (fun z : Vec d => |z j|) (stdGaussian d) := by
    intro j
    have hzj : Integrable (fun z : Vec d => z j) (stdGaussian d) := by
      have h := integrable_multHermite_stdGaussian (d := d)
        (Function.update (fun _ : Fin d => 0) j 1)
      simpa [multHermite_basis_one] using h
    exact hzj.norm
  have hsum : Integrable (fun z : Vec d => ∑ j : Fin d, |z j|) (stdGaussian d) :=
    integrable_finset_sum Finset.univ fun j _ => hcoord j
  refine hsum.mono' (continuous_pNorm (d := d) (2 : ℝ≥0∞)).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (norm2_nonneg z)]
  exact norm2_le_sum_abs z

lemma integrable_pNorm_stdGaussian {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Integrable (fun z : Vec d => pNorm p z) (stdGaussian d) := by
  have hdom := (integrable_norm2_stdGaussian (d := d)).const_mul (pNormLipschitzConst d p)
  refine hdom.mono' (continuous_pNorm p).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (pNorm_nonneg p z)]
  exact pNorm_le_const_mul_norm2 p z

lemma phi_eq_phi_zero_add {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) :
    phi p d t = phi p d 0 + pNormLipschitzConst d p * t := by
  by_cases htop : p = ⊤
  · subst p
    simp [phi, pNormLipschitzConst]
  · by_cases hlt : p < 2
    · have hnot2 : ¬ (2 : ℝ≥0∞) ≤ p := not_le.mpr hlt
      simp [phi, pNormLipschitzConst, htop, hlt, hnot2]
    · have h2 : (2 : ℝ≥0∞) ≤ p := le_of_not_gt hlt
      simp [phi, pNormLipschitzConst, htop, hlt, h2]

lemma phi_pos {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) :
    0 < phi p d t := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  by_cases hpTop : p = ⊤
  · rw [phi, if_pos hpTop]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hlog : 0 < Real.log (2 * (d : ℝ)) := by
      apply Real.log_pos
      nlinarith
    have hsqrt : 0 < Real.sqrt (2 * Real.log (2 * (d : ℝ))) :=
      Real.sqrt_pos.mpr (by positivity)
    linarith
  · by_cases hp2 : p < 2
    · rw [phi, if_neg hpTop, if_pos hp2]
      have hp_ne_zero : p ≠ 0 := by
        intro hzero
        have hle1 : (1 : ℝ≥0∞) ≤ p := Fact.out
        rw [hzero] at hle1
        simp at hle1
      have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hpTop
      have hsqrt : 0 < Real.sqrt p.toReal := Real.sqrt_pos.mpr hp0
      have hdpow : 0 < (d : ℝ) ^ (1 / p.toReal) := Real.rpow_pos_of_pos hdR _
      have hfirst : 0 < Real.sqrt p.toReal * (d : ℝ) ^ (1 / p.toReal) :=
        mul_pos hsqrt hdpow
      have hC : 0 < (d : ℝ) ^ (1 / p.toReal - 1 / 2) := Real.rpow_pos_of_pos hdR _
      nlinarith
    · rw [phi, if_neg hpTop, if_neg hp2]
      have hp_ne_zero : p ≠ 0 := by
        intro hzero
        have hle1 : (1 : ℝ≥0∞) ≤ p := Fact.out
        rw [hzero] at hle1
        simp at hle1
      have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hpTop
      have hsqrt : 0 < Real.sqrt p.toReal := Real.sqrt_pos.mpr hp0
      have hdpow : 0 < (d : ℝ) ^ (1 / p.toReal) := Real.rpow_pos_of_pos hdR _
      have hfirst : 0 < Real.sqrt p.toReal * (d : ℝ) ^ (1 / p.toReal) :=
        mul_pos hsqrt hdpow
      linarith

lemma gaussian_pNorm_tail_le {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hd : 0 < d)
    {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian d).real {z : Vec d | phi p d t ≤ pNorm p z} ≤
      Real.exp (-(t ^ 2) / 2) := by
  have hmean := gaussian_pNorm_mean_bound (d := d) p
  have hconc := gaussian_concentration_ge (d := d) (fun z => pNorm p z)
    (pNormLipschitzConst d p) t (pNormLipschitzConst_nonneg p)
    (continuous_pNorm p) (abs_pNorm_sub_le_const_mul_norm2 p)
    (integrable_pNorm_stdGaussian p) ht
  have hphi0 : phi p d 0 =
      if p = ⊤ then Real.sqrt (2 * Real.log (2 * (d : ℝ)))
      else Real.sqrt p.toReal * (d : ℝ) ^ (1 / p.toReal) := by
    unfold phi
    split_ifs <;> ring
  have hsubset : {z : Vec d | phi p d t ≤ pNorm p z} ⊆
      {z : Vec d | (∫ w, pNorm p w ∂(stdGaussian d)) +
        pNormLipschitzConst d p * t ≤ pNorm p z} := by
    intro z hz
    simp only [Set.mem_setOf_eq] at hz ⊢
    have hmean0 : (∫ w, pNorm p w ∂(stdGaussian d)) ≤ phi p d 0 := by
      rw [hphi0]
      exact hmean
    have hphi := phi_eq_phi_zero_add (d := d) p t
    nlinarith
  exact (measureReal_mono hsubset (h₂ := measure_ne_top _ _)).trans hconc

lemma lemma_F3 {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hd : 0 < d)
    {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian d).real {z : Vec d | phi p d t < pNorm p z} ≤
      Real.exp (-(t ^ 2) / 2) := by
  refine (measureReal_mono ?_ (h₂ := measure_ne_top _ _)).trans
    (gaussian_pNorm_tail_le p hd ht)
  intro z hz
  simp only [Set.mem_setOf_eq] at hz
  exact le_of_lt hz

end

end GaussianTail

section BorelApproximation

noncomputable section

lemma measurable_randomSum {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → Ω → Vec d} (hX : ∀ i, Measurable (X i)) :
    Measurable (randomSum X) := by
  unfold randomSum
  exact Finset.measurable_sum Finset.univ fun i _ => hX i

lemma integral_indicator_comp_eq_map_real {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) {f : α → β} (hf : Measurable f)
    {s : Set β} (hs : MeasurableSet s) :
    (∫ x, s.indicator (fun _ => (1 : ℝ)) (f x) ∂μ) = (μ.map f).real s := by
  calc
    (∫ x, s.indicator (fun _ => (1 : ℝ)) (f x) ∂μ)
        = ∫ x, (f ⁻¹' s).indicator (fun _ => (1 : ℝ)) x ∂μ := by
          apply integral_congr_ae
          filter_upwards with x
          by_cases hx : f x ∈ s <;> simp [Set.indicator, hx]
    _ = μ.real (f ⁻¹' s) := integral_indicator_one (hf hs)
    _ = (μ.map f).real s := (map_measureReal_apply hf hs).symm

lemma integrable_indicator_one_prob {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    Integrable (s.indicator (fun _ => (1 : ℝ))) μ := by
  refine Integrable.of_bound (measurable_const.indicator hs).aestronglyMeasurable 1 ?_
  filter_upwards with x
  by_cases hx : x ∈ s <;> simp [hx]

lemma lemma_F4 {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω) (kell : ℕ → ℕ)
    (hkell : ∀ ℓ, m < ℓ → ℓ ≤ k → kell ℓ ≤ m)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η)
    {Bset : Set (Vec d)} (hB : MeasurableSet Bset) :
    (A.μ.map (randomSum A.X)).real Bset ≤
      (A.μ.map (randomSum A.Y)).real (thickening p (3 * η) Bset) +
        2 * Real.exp (-(t ^ 2) / 2) +
        (n : ℝ) * betaBar A.μ p A.X A.Y k γ * (phi p d t) ^ k / η ^ (k + γ) +
        Delta n d k (deltaBar A.μ A.X A.Y) (phi p d t / η) +
        Gamma n d k m γ (phi p d t / η) η p A.μ A.X A.Y kell := by
  classical
  let μ := A.μ
  haveI : IsProbabilityMeasure μ := A.prob
  let φ : ℝ := phi p d t
  have hφpos : 0 < φ := phi_pos p A.hd ht.le
  let σ : ℝ := η / φ
  have hσpos : 0 < σ := div_pos hη hφpos
  let g : Vec d → ℝ := borelSmoothing p η Bset
  let ε : ℝ := gaussianEps d p η σ
  let SX : Ω → Vec d := randomSum A.X
  let SY : Ω → Vec d := randomSum A.Y
  let indX : Ω → ℝ := fun ω => Bset.indicator (fun _ => (1 : ℝ)) (SX ω)
  let indY : Ω → ℝ := fun ω =>
    (thickening p (3 * η) Bset).indicator (fun _ => (1 : ℝ)) (SY ω)
  let fX : Ω → ℝ := fun ω => gaussianConv σ g (SX ω)
  let fY : Ω → ℝ := fun ω => gaussianConv σ g (SY ω)
  have hSX : Measurable SX := measurable_randomSum A.measX
  have hSY : Measurable SY := measurable_randomSum A.measY
  have hthick : MeasurableSet (thickening p (3 * η) Bset) :=
    (isOpen_thickening p (3 * η) Bset).measurableSet
  have hfX_int : Integrable fX μ :=
    integrable_gaussianConv_borelSmoothing_comp hσpos hη.le Bset SX hSX
  have hfY_int : Integrable fY μ :=
    integrable_gaussianConv_borelSmoothing_comp hσpos hη.le Bset SY hSY
  have hIX_int : Integrable indX μ := by
    have h := integrable_indicator_one_prob (μ := μ) (s := SX ⁻¹' Bset) (hSX hB)
    simpa [indX, Set.indicator] using h
  have hIY_int : Integrable indY μ := by
    have h := integrable_indicator_one_prob (μ := μ)
      (s := SY ⁻¹' thickening p (3 * η) Bset) (hSY hthick)
    simpa [indY, Set.indicator] using h
  have hlow_int : (1 - ε) * (∫ ω, indX ω ∂μ) ≤ ∫ ω, fX ω ∂μ := by
    have h := integral_mono (hIX_int.const_mul (1 - ε)) hfX_int
      (fun ω => (gaussianConv_bounds p hσpos hη Bset (SX ω)).1)
    rw [integral_const_mul] at h
    simpa [ε, indX, fX, g] using h
  have hup_int : (∫ ω, fY ω ∂μ) ≤
      ε + (1 - ε) * (∫ ω, indY ω ∂μ) := by
    have hsum_int : Integrable (fun ω => ε + (1 - ε) * indY ω) μ :=
      (integrable_const ε).add (hIY_int.const_mul (1 - ε))
    have h := integral_mono hfY_int hsum_int
      (fun ω => (gaussianConv_bounds p hσpos hη Bset (SY ω)).2)
    calc
      (∫ ω, fY ω ∂μ) ≤ ∫ ω, (ε + (1 - ε) * indY ω) ∂μ := h
      _ = (∫ ω, ε ∂μ) + ∫ ω, (1 - ε) * indY ω ∂μ := by
            rw [integral_add (integrable_const ε) (hIY_int.const_mul (1 - ε))]
      _ = ε + (1 - ε) * (∫ ω, indY ω ∂μ) := by
            rw [integral_const_mul]
            simp [integral_const, probReal_univ]
  have hIX_eq : (∫ ω, indX ω ∂μ) = (μ.map SX).real Bset := by
    simpa [indX, SX] using integral_indicator_comp_eq_map_real μ hSX hB
  have hIY_eq : (∫ ω, indY ω ∂μ) =
      (μ.map SY).real (thickening p (3 * η) Bset) := by
    simpa [indY, SY] using integral_indicator_comp_eq_map_real μ hSY hthick
  let R : ℝ :=
    (n : ℝ) * betaBar μ p A.X A.Y k γ / (σ ^ k * η ^ γ) +
      Delta n d k (deltaBar μ A.X A.Y) (1 / σ) +
      Gamma n d k m γ (1 / σ) η p A.μ A.X A.Y kell
  have hF2 : (∫ ω, fX ω ∂μ) - (∫ ω, fY ω ∂μ) ≤ R := by
    have h := integrationByParts_bound A kell hkell hσpos hη Bset
    have hle : (∫ ω, fX ω ∂μ) - (∫ ω, fY ω ∂μ) ≤
        |(∫ ω, fX ω ∂μ) - (∫ ω, fY ω ∂μ)| := le_abs_self _
    exact hle.trans (by simpa [μ, fX, fY, SX, SY, g, R] using h)
  have hε0 : 0 ≤ ε := gaussianEps_nonneg (d := d) p η σ
  have hIX_nonneg : 0 ≤ ∫ ω, indX ω ∂μ :=
    integral_nonneg fun ω => by
      by_cases hω : SX ω ∈ Bset <;> simp [indX, Set.indicator, hω]
  have hIY_nonneg : 0 ≤ ∫ ω, indY ω ∂μ :=
    integral_nonneg fun ω => by
      by_cases hω : SY ω ∈ thickening p (3 * η) Bset <;>
        simp [indY, Set.indicator, hω]
  have hIX_le_one : (∫ ω, indX ω ∂μ) ≤ 1 := by
    rw [hIX_eq]
    exact measureReal_le_one
  have hIX_bound : (∫ ω, indX ω ∂μ) ≤ (∫ ω, fX ω ∂μ) + ε := by
    calc
      (∫ ω, indX ω ∂μ)
          = (1 - ε) * (∫ ω, indX ω ∂μ) + ε * (∫ ω, indX ω ∂μ) := by ring
      _ ≤ (∫ ω, fX ω ∂μ) + ε * 1 :=
            add_le_add hlow_int (mul_le_mul_of_nonneg_left hIX_le_one hε0)
      _ = (∫ ω, fX ω ∂μ) + ε := by ring
  have hIY_drop : (1 - ε) * (∫ ω, indY ω ∂μ) ≤ (∫ ω, indY ω ∂μ) := by
    nlinarith
  have hfY_bound : (∫ ω, fY ω ∂μ) ≤ ε + (∫ ω, indY ω ∂μ) := by
    linarith
  have hfX_bound : (∫ ω, fX ω ∂μ) ≤ (∫ ω, fY ω ∂μ) + R := by
    linarith
  have hbase : (∫ ω, indX ω ∂μ) ≤
      (∫ ω, indY ω ∂μ) + 2 * ε + R := by
    linarith
  have hratio : η / σ = φ := by
    dsimp [σ]
    field_simp [hη.ne', hφpos.ne']
  have hε_le : ε ≤ Real.exp (-(t ^ 2) / 2) := by
    unfold ε gaussianEps
    rw [hratio]
    exact gaussian_pNorm_tail_le p A.hd ht.le
  have htwo_eps : 2 * ε ≤ 2 * Real.exp (-(t ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left hε_le (by norm_num)
  have hbase' : (∫ ω, indX ω ∂μ) ≤
      (∫ ω, indY ω ∂μ) + 2 * Real.exp (-(t ^ 2) / 2) + R := by
    linarith
  have hinvσ : 1 / σ = φ / η := by
    dsimp [σ]
    field_simp [hη.ne', hφpos.ne']
  have hden : σ ^ k * η ^ γ = η ^ ((k : ℝ) + γ) / φ ^ k := by
    change (η / φ) ^ k * η ^ γ = η ^ ((k : ℝ) + γ) / φ ^ k
    rw [div_pow, div_mul_eq_mul_div, Real.rpow_add hη (k : ℝ) γ]
    simp only [Real.rpow_natCast]
  have hrpow_ne : η ^ ((k : ℝ) + γ) ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'
  have hφpow_ne : φ ^ k ≠ 0 := pow_ne_zero k hφpos.ne'
  have hterm1 :
      (n : ℝ) * betaBar μ p A.X A.Y k γ / (σ ^ k * η ^ γ) =
        (n : ℝ) * betaBar μ p A.X A.Y k γ * φ ^ k / η ^ (k + γ) := by
    rw [hden]
    field_simp [hφpow_ne, hrpow_ne]
  have hR_eq : R = (n : ℝ) * betaBar A.μ p A.X A.Y k γ * (phi p d t) ^ k /
        η ^ (k + γ) +
      Delta n d k (deltaBar A.μ A.X A.Y) (phi p d t / η) +
      Gamma n d k m γ (phi p d t / η) η p A.μ A.X A.Y kell := by
    dsimp [μ] at hterm1 ⊢
    dsimp [R]
    rw [hterm1, hinvσ]
  rw [hIX_eq, hIY_eq, hR_eq] at hbase'
  simpa [SX, SY, μ, φ, add_assoc] using hbase'

end

end BorelApproximation

section StrassenAndTheorem

noncomputable section

/-- Strassen's coupling theorem in the form of Pollard (2002), Section 10.3, Theorem 8:
uniform control by closed `ℓ^p` enlargements yields a coupling whose `ℓ^p` distance is
at most the given enlargement radius with probability at least `1 - ε`. -/
axiom strassen_enlargement_coupling {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (μ ν : Measure (Vec d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ A : Set (Vec d), MeasurableSet A →
      μ.real A ≤ ν.real {x : Vec d | ∃ y ∈ A, pNorm p (x - y) ≤ δ} + ε) :
    ∃ κ : Measure (Vec d × Vec d), IsProbabilityMeasure κ ∧
      κ.map Prod.fst = μ ∧ κ.map Prod.snd = ν ∧
      κ.real {z : Vec d × Vec d | δ ≤ pNorm p (z.2 - z.1)} ≤ ε

lemma Delta_nonneg (n d k : ℕ) (δbar : (Fin d → ℕ) → ℝ) (s : ℝ) :
    0 ≤ Delta n d k δbar s := by
  unfold Delta
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg n) (by norm_num)) (Real.sqrt_nonneg _)

lemma Gamma_nonneg {n d k m : ℕ} {γ s η : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Fin n → Ω → Vec d) (kell : ℕ → ℕ)
    (hs : 0 ≤ s) (hη : 0 < η) (hγ : 0 ≤ γ) :
    0 ≤ Gamma n d k m γ s η p μ X Y kell := by
  unfold Gamma
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro ℓ _
  have hηγ : 0 < η ^ γ := Real.rpow_pos_of_pos hη γ
  have hden : 0 < 2 * η ^ γ := by positivity
  have hpow : 0 ≤ (2 * s) ^ (ℓ + kell ℓ) :=
    pow_nonneg (by linarith) _
  have hcoef : 0 ≤ (2 * s) ^ (ℓ + kell ℓ) / (2 * η ^ γ) :=
    div_nonneg hpow hden.le
  have hbeta : 0 ≤ betaBar μ p X Y (kell ℓ) γ + beta μ p (X i) (Y i) (kell ℓ) γ :=
    add_nonneg (betaBar_nonneg μ p X Y (kell ℓ) hγ)
      (beta_nonneg μ p (X i) (Y i) (kell ℓ) hγ)
  exact mul_nonneg (mul_nonneg hcoef hbeta) (Real.sqrt_nonneg _)

lemma coupling_bound_nonneg {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω) (kell : ℕ → ℕ)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    0 ≤ 2 * Real.exp (-(t ^ 2) / 2) +
      (n : ℝ) * betaBar A.μ p A.X A.Y k γ * (phi p d t) ^ k / η ^ (k + γ) +
      Delta n d k (deltaBar A.μ A.X A.Y) (phi p d t / η) +
      Gamma n d k m γ (phi p d t / η) η p A.μ A.X A.Y kell := by
  have hφpos : 0 < phi p d t := phi_pos p A.hd ht.le
  have hφ0 : 0 ≤ phi p d t := hφpos.le
  have hηpow : 0 < η ^ (k + γ) := Real.rpow_pos_of_pos hη _
  have hbeta0 : 0 ≤ betaBar A.μ p A.X A.Y k γ :=
    betaBar_nonneg A.μ p A.X A.Y k A.hgamma0.le
  have hterm1 : 0 ≤ (n : ℝ) * betaBar A.μ p A.X A.Y k γ *
      (phi p d t) ^ k / η ^ (k + γ) := by
    have hnum : 0 ≤ (n : ℝ) * betaBar A.μ p A.X A.Y k γ * (phi p d t) ^ k :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hbeta0) (pow_nonneg hφ0 k)
    exact div_nonneg hnum hηpow.le
  have hDelta : 0 ≤ Delta n d k (deltaBar A.μ A.X A.Y) (phi p d t / η) :=
    Delta_nonneg n d k _ _
  have hGamma : 0 ≤ Gamma n d k m γ (phi p d t / η) η p A.μ A.X A.Y kell :=
    Gamma_nonneg A.μ A.X A.Y kell (div_nonneg hφ0 hη.le) hη A.hgamma0.le
  have hexp : 0 ≤ 2 * Real.exp (-(t ^ 2) / 2) := mul_nonneg (by norm_num) (Real.exp_nonneg _)
  linarith

theorem theorem_2_2 {n d k m : ℕ} {γ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Assumption21 n d k m γ p Ω) (kell : ℕ → ℕ)
    (hkell : ∀ ℓ, m < ℓ → ℓ ≤ k → kell ℓ ≤ m)
    (t η : ℝ) (ht : 0 < t) (hη : 0 < η) :
    ∃ κ : Measure (Vec d × Vec d), IsProbabilityMeasure κ ∧
      κ.map Prod.fst = A.μ.map (randomSum A.X) ∧
      κ.map Prod.snd = A.μ.map (randomSum A.Y) ∧
      κ.real {z : Vec d × Vec d | 3 * η < pNorm p (z.2 - z.1)} ≤
        2 * Real.exp (-(t ^ 2) / 2) +
          (n : ℝ) * betaBar A.μ p A.X A.Y k γ * (phi p d t) ^ k / η ^ (k + γ) +
          Delta n d k (deltaBar A.μ A.X A.Y) (phi p d t / η) +
          Gamma n d k m γ (phi p d t / η) η p A.μ A.X A.Y kell := by
  classical
  haveI : IsProbabilityMeasure A.μ := A.prob
  let μX : Measure (Vec d) := A.μ.map (randomSum A.X)
  let μY : Measure (Vec d) := A.μ.map (randomSum A.Y)
  have hSX : Measurable (randomSum A.X) := measurable_randomSum A.measX
  have hSY : Measurable (randomSum A.Y) := measurable_randomSum A.measY
  haveI : IsProbabilityMeasure μX := Measure.isProbabilityMeasure_map hSX.aemeasurable
  haveI : IsProbabilityMeasure μY := Measure.isProbabilityMeasure_map hSY.aemeasurable
  let δ : ℝ := 3 * η
  let ε : ℝ := 2 * Real.exp (-(t ^ 2) / 2) +
    (n : ℝ) * betaBar A.μ p A.X A.Y k γ * (phi p d t) ^ k / η ^ (k + γ) +
    Delta n d k (deltaBar A.μ A.X A.Y) (phi p d t / η) +
    Gamma n d k m γ (phi p d t / η) η p A.μ A.X A.Y kell
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    linarith
  have hε0 : 0 ≤ ε := coupling_bound_nonneg A kell ht hη
  have hhyp : ∀ B : Set (Vec d), MeasurableSet B →
      μX.real B ≤ μY.real {x : Vec d | ∃ y ∈ B, pNorm p (x - y) ≤ δ} + ε := by
    intro B hB
    have hF4 := lemma_F4 A kell hkell ht hη hB
    have hsubset : thickening p δ B ⊆
        {x : Vec d | ∃ y ∈ B, pNorm p (x - y) ≤ δ} := by
      intro x hx
      rcases hx with ⟨y, hy, hxy⟩
      exact ⟨y, hy, hxy.le⟩
    have hmono : μY.real (thickening p δ B) ≤
        μY.real {x : Vec d | ∃ y ∈ B, pNorm p (x - y) ≤ δ} :=
      measureReal_mono hsubset (h₂ := measure_ne_top _ _)
    have hF4' : μX.real B ≤ μY.real (thickening p δ B) + ε := by
      simpa [μX, μY, δ, ε, add_assoc] using hF4
    linarith
  have hcouple := strassen_enlargement_coupling p hδ0 hε0 μX μY hhyp
  rcases hcouple with ⟨κ, hκprob, hfst, hsnd, hdist⟩
  refine ⟨κ, hκprob, ?_, ?_, ?_⟩
  · simpa [μX] using hfst
  · simpa [μY] using hsnd
  · have hsubset : {z : Vec d × Vec d | 3 * η < pNorm p (z.2 - z.1)} ⊆
        {z : Vec d × Vec d | δ ≤ pNorm p (z.2 - z.1)} := by
      intro z hz
      simp only [Set.mem_setOf_eq] at hz ⊢
      dsimp [δ]
      exact le_of_lt hz
    have hmono := measureReal_mono (μ := κ) hsubset (h₂ := measure_ne_top _ _)
    exact hmono.trans (by simpa [ε] using hdist)

end

end StrassenAndTheorem
