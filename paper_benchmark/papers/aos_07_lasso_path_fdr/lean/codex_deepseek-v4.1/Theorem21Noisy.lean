import AppendixD1
import AppendixD2

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section

/-! ### Basic bounds for FDP and TPP -/

lemma Tof_le_support {n p : ℕ} (est : Sample n p → ℝ → Vec p)
    (ω : Sample n p) (lam : ℝ) :
    Tof est ω lam ≤ (support (est ω lam)).card := by
  classical
  rw [Tof_eq_support_filter est ω lam]
  exact Finset.card_filter_le _ _

lemma Vof_le_support {n p : ℕ} (est : Sample n p → ℝ → Vec p)
    (ω : Sample n p) (lam : ℝ) :
    Vof est ω lam ≤ (support (est ω lam)).card := by
  classical
  rw [Vof_eq_support_filter est ω lam]
  exact Finset.card_filter_le _ _

lemma FDPof_nonneg {n p : ℕ} (est : Sample n p → ℝ → Vec p)
    (ω : Sample n p) (lam : ℝ) :
    0 ≤ FDPof est ω lam := by
  unfold FDPof
  apply div_nonneg
  · exact Nat.cast_nonneg _
  · exact le_trans zero_le_one (le_max_right _ _)

lemma TPPof_nonneg {n p : ℕ} (est : Sample n p → ℝ → Vec p)
    (ω : Sample n p) (lam : ℝ) :
    0 ≤ TPPof est ω lam := by
  unfold TPPof
  apply div_nonneg
  · exact Nat.cast_nonneg _
  · exact le_trans zero_le_one (le_max_right _ _)

/-! ### Monotonicity of `qStar` on its natural domain -/

lemma qStar_nonneg_of_mem {δ ε u : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 < u) (hult : u < uStar δ ε) :
    0 ≤ qStar δ ε u := by
  rw [qStar_eq_div hε0 hu0.ne']
  have hP : 0 < Phi (-(tStar δ ε u)) := Phi_pos _
  have hnum : 0 < 2 * (1 - ε) := by linarith
  have hden : 0 < 2 * (1 - ε) + ε * (u / Phi (-(tStar δ ε u))) := by
    have : 0 < ε * (u / Phi (-(tStar δ ε u))) := by positivity
    linarith
  exact div_nonneg hnum.le hden.le

lemma qStar_mono_on_Icc {δ ε u v : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv : v < uStar δ ε) :
    qStar δ ε u ≤ qStar δ ε v := by
  by_cases hu : u = 0
  · rw [hu, qStar_zero]
    by_cases hv0 : v = 0
    · rw [hv0, qStar_zero]
    · have h0v : 0 ≤ v := by rwa [hu] at huv
      exact qStar_nonneg_of_mem hδ0 hε0 hε1 (lt_of_le_of_ne h0v (Ne.symm hv0)) hv
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
    have hu_lt : u < uStar δ ε := lt_of_le_of_lt huv hv
    by_cases hveq : u = v
    · rw [hveq]
    · have huv_lt : u < v := lt_of_le_of_ne huv hveq
      exact le_of_lt (qStar_strictMonoOn hδ0 hε0 hε1 ⟨hu_pos, hu_lt⟩
        ⟨lt_of_lt_of_le hu_pos huv, hv⟩ huv_lt)

/-! ### Theorem 2.1(b): noisy case -/

lemma theorem_2_1_noisy
    {n p : ℕ → ℕ} {δ ε σ : ℝ} {ν : Measure ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ)
    (hnp : Tendsto (fun k => (n k : ℝ) / (p k : ℝ)) atTop (𝓝 δ))
    (hp : Tendsto p atTop atTop)
    (hν : IsPriorLaw ν ε)
    (fam : LassoFamily n p σ ν)
    {lam0 η : ℝ} (hlam0 : 0 < lam0) (hη : 0 < η) :
    ∃ E : ∀ k, Set (Sample (n k) (p k)),
      (∀ k, MeasurableSet (E k)) ∧
      TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E ∧
      (∀ k ω, ω ∈ E k → ∀ lam : ℝ, lam0 ≤ lam →
        FDPof (fam.betaHat k) ω lam ≥ qStar δ ε (TPPof (fam.betaHat k) ω lam) - η) := by
  classical
  haveI : IsProbabilityMeasure ν := hν.1
  haveI : ∀ k, IsProbabilityMeasure (modelMeasure (n k) (p k) σ ν) := fun k => by
    unfold modelMeasure
    infer_instance
  have huStar_pos : 0 < uStar δ ε := uStar_pos hδ hε0 hε1
  -- Choose a small `u0` with `qStar δ ε u0 < η / 2` and `u0 < uStar`.
  have hqlim := qStar_tendsto_nhdsGT_zero hδ hε0 hε1
  have hIoo_mem : Set.Ioo (0 : ℝ) (min (uStar δ ε / 2) 1) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min (by linarith) zero_lt_one)
  have hq_ev : ∀ᶠ u in 𝓝[>] (0 : ℝ), qStar δ ε u < η / 2 :=
    hqlim.eventually (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith)))
  have hboth_ev : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      u ∈ Set.Ioo (0 : ℝ) (min (uStar δ ε / 2) 1) ∧ qStar δ ε u < η / 2 := by
    filter_upwards [hIoo_mem, hq_ev] with u hu1 hu2
    exact ⟨hu1, hu2⟩
  obtain ⟨u0, hu0_mem, hq_u0⟩ := hboth_ev.exists
  have hu0_pos : 0 < u0 := hu0_mem.1
  have hu0_lt_uStar : u0 < uStar δ ε := by
    have hlt : u0 < uStar δ ε / 2 := lt_of_lt_of_le hu0_mem.2 (min_le_left _ _)
    linarith
  let c : ℝ := ε * u0 / 2
  have hc : 0 < c := by dsimp [c]; positivity
  -- Lemma D.1 gives a large-`λ` threshold with witness event.
  obtain ⟨lamD, hlamD_pos, ED, hEDmeas, hEDprob, hEDspec⟩ :=
    lemma_D1 (n := n) (p := p) (σ := σ) (ν := ν)
      hδ hε0 hε1 hσ.le hnp hp hν fam c hc
  let lamMax : ℝ := max lam0 lamD + 1
  have hlam0_lt_lamMax : lam0 < lamMax := by
    dsimp [lamMax]
    linarith [le_max_left lam0 lamD]
  have hlamD_lt_lamMax : lamD < lamMax := by
    dsimp [lamMax]
    linarith [le_max_right lam0 lamD]
  -- Continuous AMP state and compact-interval boundary.
  obtain ⟨F, hFstate, hFcont, _hFcontσ⟩ := exists_continuous_ampState (ν := ν) hν hδ
  have hstate : ∀ lam, 0 < lam → IsAMPState ν δ σ lam (F σ lam).1 (F σ lam).2 :=
    fun lam hlam => hFstate σ lam hσ.le hlam
  have hFcontσ : ∀ lam, 0 < lam → ContinuousAt (fun l => F σ l) lam :=
    fun lam hlam => hFcont σ hσ lam hlam
  obtain ⟨Ecomp, hEcompMeas, hEcompProb, hEcompSpec⟩ :=
    uniform_compact_boundary_noisy (n := n) (p := p) (δ := δ) (ε := ε) (σ := σ)
      (lamMin := lam0) (lamMax := lamMax) (ν := ν)
      hδ hε0 hε1 hσ hnp hp hν fam F hstate hFcontσ hlam0 hlam0_lt_lamMax hη
  -- Law of large numbers for the number of true signals.
  have hklim := kOf_div_p_tendsto (n := n) (p := p) (σ := σ) (ε := ε) (ν := ν)
    hε0.le hε1 hν hp
  have hkprobMeas : ∀ k, MeasurableSet
      {_ω : Sample (n k) (p k) | |(kOf _ω : ℝ) / (p k : ℝ) - ε| < ε / 2} := by
    intro k
    exact measurableSet_abs_sub_lt measurable_kOf_div_p ε (ε / 2)
  have hkprob : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => |(kOf ω : ℝ) / (p k : ℝ) - ε| < ε / 2) :=
    hklim.tendstoProbOne_lt (fun k => measurable_kOf_div_p) (by linarith)
  let Ehalf : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    (Ecomp k ∩ ED k) ∩ {ω | |(kOf ω : ℝ) / (p k : ℝ) - ε| < ε / 2}
  have hEhalfMeas : ∀ k, MeasurableSet (Ehalf k) := fun k =>
    ((hEcompMeas k).inter (hEDmeas k)).inter (hkprobMeas k)
  have hCompD : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k => Ecomp k ∩ ED k) :=
    TendstoProbOne.inter hEcompMeas hEDmeas hEcompProb hEDprob
  have hEhalfProb : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) Ehalf :=
    TendstoProbOne.inter (fun k => (hEcompMeas k).inter (hEDmeas k)) hkprobMeas hCompD hkprob
  let E : ∀ k, Set (Sample (n k) (p k)) := fun k => Ehalf k ∩ {_ω | 0 < p k}
  have hEmeas : ∀ k, MeasurableSet (E k) := by
    intro k
    exact (hEhalfMeas k).inter (measurableSet_lt measurable_const measurable_const)
  have hEprob : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν) E := by
    refine TendstoProbOne.congr_eventually ?_ hEhalfProb
    filter_upwards [hp.eventually (Ioi_mem_atTop 0)] with k hk
    ext ω
    simp only [E, Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨h, hk⟩, fun h => h.1⟩
  refine ⟨E, hEmeas, hEprob, ?_⟩
  intro k ω hω lam hlam
  rcases hω with ⟨⟨⟨hcomp, hED⟩, hkclose⟩, hpk⟩
  change |(kOf ω : ℝ) / (p k : ℝ) - ε| < ε / 2 at hkclose
  by_cases hlam_le : lam ≤ lamMax
  · exact hEcompSpec k ω hcomp lam ⟨hlam, hlam_le⟩
  · have hlam_gt : lamMax < lam := lt_of_not_ge hlam_le
    have hlamD_lt : lamD < lam := lt_trans hlamD_lt_lamMax hlam_gt
    have hpR : (0 : ℝ) < (p k : ℝ) := by exact_mod_cast hpk
    have hsupp_div : ((support (fam.betaHat k ω lam)).card : ℝ) / (p k : ℝ) ≤ c :=
      hEDspec k ω hED lam hlamD_lt
    have hsupp_le : ((support (fam.betaHat k ω lam)).card : ℝ) ≤ c * (p k : ℝ) := by
      have := (div_le_iff₀ hpR).mp hsupp_div
      simpa [mul_comm] using this
    have hk_lower : (ε / 2) * (p k : ℝ) < (kOf ω : ℝ) := by
      have h1 : ε / 2 < (kOf ω : ℝ) / (p k : ℝ) := by
        have := (abs_lt.mp hkclose).1
        linarith
      have := (lt_div_iff₀ hpR).mp h1
      simpa [mul_comm] using this
    have hk_pos : 0 < kOf ω := by
      have hposR : (0 : ℝ) < (kOf ω : ℝ) := by
        have hpos : 0 < (ε / 2) * (p k : ℝ) := mul_pos (by linarith) hpR
        linarith
      exact_mod_cast hposR
    have hkR : (0 : ℝ) < (kOf ω : ℝ) := by exact_mod_cast hk_pos
    have hT_le_supp : (Tof (fam.betaHat k) ω lam : ℝ) ≤
        ((support (fam.betaHat k ω lam)).card : ℝ) :=
      Nat.cast_le.mpr (Tof_le_support (fam.betaHat k) ω lam)
    have hT_le_cp : (Tof (fam.betaHat k) ω lam : ℝ) ≤ c * (p k : ℝ) :=
      le_trans hT_le_supp hsupp_le
    have hk_ge_one : (1 : ℝ) ≤ (kOf ω : ℝ) := by
      have : 1 ≤ kOf ω := Nat.one_le_iff_ne_zero.mpr hk_pos.ne'
      exact_mod_cast this
    have hmax_k : max ((kOf ω : ℕ) : ℝ) 1 = (kOf ω : ℝ) := max_eq_left hk_ge_one
    have hTPP_eq : TPPof (fam.betaHat k) ω lam = (Tof (fam.betaHat k) ω lam : ℝ) / (kOf ω : ℝ) := by
      unfold TPPof
      rw [hmax_k]
    have hden_pos : 0 < (ε / 2) * (p k : ℝ) := mul_pos (by linarith) hpR
    have hTPP_le_calc : (Tof (fam.betaHat k) ω lam : ℝ) / (kOf ω : ℝ) ≤
        (c * (p k : ℝ)) / ((ε / 2) * (p k : ℝ)) := by
      rw [div_le_div_iff₀ hkR hden_pos]
      have h1 : (Tof (fam.betaHat k) ω lam : ℝ) * ((ε / 2) * (p k : ℝ)) ≤
          (c * (p k : ℝ)) * ((ε / 2) * (p k : ℝ)) :=
        mul_le_mul_of_nonneg_right hT_le_cp hden_pos.le
      have h2 : (c * (p k : ℝ)) * ((ε / 2) * (p k : ℝ)) ≤
          (c * (p k : ℝ)) * (kOf ω : ℝ) :=
        mul_le_mul_of_nonneg_left hk_lower.le (mul_nonneg hc.le hpR.le)
      exact le_trans h1 h2
    have hu0_eq : (c * (p k : ℝ)) / ((ε / 2) * (p k : ℝ)) = u0 := by
      rw [div_eq_iff hden_pos.ne']
      dsimp [c]
      ring
    have hTPP_le_u0 : TPPof (fam.betaHat k) ω lam ≤ u0 := by
      rw [hTPP_eq]
      exact hTPP_le_calc.trans_eq hu0_eq
    have hTPP_nonneg : 0 ≤ TPPof (fam.betaHat k) ω lam :=
      TPPof_nonneg (fam.betaHat k) ω lam
    have hq_le : qStar δ ε (TPPof (fam.betaHat k) ω lam) ≤ qStar δ ε u0 :=
      qStar_mono_on_Icc hδ hε0 hε1 hTPP_nonneg hTPP_le_u0 hu0_lt_uStar
    have hq_eta : qStar δ ε (TPPof (fam.betaHat k) ω lam) ≤ η / 2 :=
      le_trans hq_le hq_u0.le
    have hFDP_nonneg : 0 ≤ FDPof (fam.betaHat k) ω lam :=
      FDPof_nonneg (fam.betaHat k) ω lam
    linarith

end
end LassoFDR
