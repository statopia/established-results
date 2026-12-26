import ProverJobs.job_41e75e20_c8fe_40a3_b9e6_6f85e4c8c44f.Vocabulary
import ProverJobs.job_41e75e20_c8fe_40a3_b9e6_6f85e4c8c44f.ProvedNodes
import ProverJobs.job_41e75e20_c8fe_40a3_b9e6_6f85e4c8c44f.Base

namespace Statlib.Imported
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] theorem1RegressionMeasurableSpace
universe u

theorem Theorem_1 (sigma lam eta : ℝ) (hsigma : 0 < sigma)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (heta : eta ∈ Set.Ico (0 : ℝ) 1) :
    ∃ M0 : ℝ, 0 < M0 ∧ ∀ M : ℝ, M0 ≤ M →
      ∀ (d : ℕ) (PX : ProbabilityMeasure (Theorem1Design d))
        (F : Set (Theorem1Regression d)),
      (∀ f : F, MemLp (f.1 : Theorem1Design d → ℝ) 2 (PX : Measure (Theorem1Design d))) →
      ∀ (f0 : F) (F0 : ℝ),
      0 < F0 → (∀ x : Theorem1Design d, |f0.1 x| ≤ F0) →
      ∀ (prior : ProbabilityMeasure F) (tau eps : ℕ → ℝ) (m : ℕ → ℕ),
      (∀ n : ℕ, 0 < n → 0 < tau n ∧ 2 * sigma * Real.sqrt (Real.log (n : ℝ)) ≤ tau n) →
      (∀ n : ℕ, 0 < n → 0 < eps n) →
      Tendsto eps atTop (𝓝 (0 : ℝ)) →
      Tendsto (fun n : ℕ => (n : ℝ) * (eps n) ^ 2) atTop atTop →
      (∀ n : ℕ, 0 < n →
        ENNReal.ofReal (Real.exp (-(n : ℝ) * (eps n) ^ 2)) ≤
          (prior : Measure F) {f : F | ∀ x : Theorem1Design d, |f.1 x - f0.1 x| ≤ eps n}) →
      (∀ n : ℕ, 0 < n → (m n : ℝ) / (n : ℝ) ≤ eta) →
      Tendsto (fun n : ℕ =>
        let zetaSq : ℝ := ((m n : ℝ) / (n : ℝ)) * (tau n) ^ 2 + (eps n) ^ 2
        let bad : Set F := {f : F | M / (1 - lam) * zetaSq ≤
          theorem1Renyi lam (theorem1ObservationLaw (PX : Measure (Theorem1Design d)) sigma f.1)
            (theorem1ObservationLaw (PX : Measure (Theorem1Design d)) sigma f0.1)}
        ⨆ adversary : Theorem1Contamination.{u} d n (m n),
          ∫⁻ observed, theorem1Posterior (prior : Measure F) sigma lam (tau n) observed bad
            ∂(theorem1CorruptedLaw
              (theorem1SampleLaw (PX : Measure (Theorem1Design d)) sigma f0.1 n) adversary))
        atTop (𝓝 (0 : ℝ≥0∞))
:= by
  /- @proof-region region.root.9909617fe6ed begin -/
  classical
  have hlam0 : 0 < lam := hlam.1
  have hlam1 : lam < 1 := hlam.2
  have heta1 : eta < 1 := heta.2
  have hη : 0 < 1 - eta := sub_pos.mpr heta1
  have hlamGap : 0 < 1 - lam := sub_pos.mpr hlam1
  let c : ℝ := lam * (1 + lam) / (2 * sigma ^ 2)
  have hc : 0 < c := by dsimp [c]; positivity
  let C : ℝ := max ((1 + 2 * lam) / sigma ^ 2) (1 + 2 * c)
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < 1 + 2 * c) (le_max_right _ _)
  refine ⟨(C + 1) / (1 - eta), div_pos (by positivity) hη, ?_⟩
  intro M hM d PX F hF f0 F0 hF0 hf0 prior tau eps m htau heps heps0 hr hprior hfrac
  let a : ℝ := (1 - eta) * M
  have ha : C + 1 ≤ a := by
    have hh := (div_le_iff₀ hη).mp hM
    simpa [a, mul_comm] using hh
  have ha0 : 0 ≤ a := by linarith
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hsqrtlog : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog
  have hthree : Real.sqrt (3 : ℝ) < 2 := by
    have hh := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  have hgap : 0 < (2 - Real.sqrt 3) * sigma := mul_pos (sub_pos.mpr hthree) hsigma
  have hlarge : ∀ᶠ n : ℕ in atTop,
      2 * F0 ≤ ((2 - Real.sqrt 3) * sigma) * Real.sqrt (Real.log (n : ℝ)) :=
    (tendsto_atTop.1 (hsqrtlog.const_mul_atTop hgap)) (2 * F0)
  have hsmall : ∀ᶠ n : ℕ in atTop, eps n ≤ F0 :=
    (heps0.eventually (gt_mem_nhds hF0)).mono fun _ h => le_of_lt h
  let beta : ℕ → ℝ := fun n => Real.sqrt (2 / Real.pi) *
    (n : ℝ) ^ (-(1 : ℝ) / 2) / Real.sqrt (3 * Real.log (n : ℝ))
  let r : ℕ → ℝ := fun n => (n : ℝ) * (eps n) ^ 2
  have hbeta : Tendsto beta atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
      simpa only [neg_div] using
        (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hcast
    have hd : Tendsto (fun n : ℕ => Real.sqrt (3 * Real.log (n : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (hlog.const_mul_atTop (by norm_num : (0 : ℝ) < 3))
    have hi := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hd
    simpa [beta, div_eq_mul_inv, Function.comp_def] using (tendsto_const_nhds.mul hp).mul hi
  have hexp : Tendsto (fun n => Real.exp (-r n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hr)
  have hexpc : Tendsto (fun n => Real.exp (-(c * r n))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hr.const_mul_atTop hc))
  have hlim : Tendsto (fun n => ENNReal.ofReal (Real.exp (-r n)) +
      ENNReal.ofReal (beta n) + ENNReal.ofReal (Real.exp (-(c * r n)))) atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_ofReal hexp).add (ENNReal.tendsto_ofReal hbeta)).add
      (ENNReal.tendsto_ofReal hexpc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ), hsmall, hlarge] with n hn hεF hFn
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hfracn := hfrac n hn0
  have hm : m n < n := by
    have ht := (div_lt_iff₀ hnR).mp (lt_of_le_of_lt hfracn heta1)
    have ht' : (m n : ℝ) < n := lt_of_lt_of_le ht (by nlinarith)
    exact_mod_cast ht'
  have hτ := (htau n hn0).1
  have hτlog := (htau n hn0).2
  have hε := heps n hn0
  let D : Finset (Finset (Fin n)) := Finset.univ.filter (fun J => J.card ≤ m n)
  have hcard : (D.card : ℝ) ≤ Real.exp (2 * (m n : ℝ) * Real.log (n : ℝ)) := by
    have hsub : D ⊆ (Finset.range (m n + 1)).biUnion
        (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin n))) := by
      intro J hJ
      have hj : J.card ≤ m n := (Finset.mem_filter.mp hJ).2
      exact Finset.mem_biUnion.mpr ⟨J.card, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    have hpow2 : ∀ k : ℕ, k + 1 ≤ 2 ^ k := by
      intro k
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    have hnat : D.card ≤ n ^ (2 * m n) := calc
      D.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.range (m n + 1),
          (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ Finset.range (m n + 1), n ^ (m n) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.card_powersetCard]
        simp only [Finset.card_univ, Fintype.card_fin]
        exact (Nat.choose_le_pow n k).trans
          (pow_le_pow_right₀ (by omega) (by have := Finset.mem_range.mp hk; omega))
      _ = (m n + 1) * n ^ (m n) := by simp
      _ ≤ n ^ (m n) * n ^ (m n) :=
        Nat.mul_le_mul_right _ ((hpow2 _).trans (Nat.pow_le_pow_left hn _))
      _ = n ^ (2 * m n) := by rw [← pow_add, two_mul]
    have hreal : (D.card : ℝ) ≤ (n : ℝ) ^ (2 * m n) := by exact_mod_cast hnat
    rw [show 2 * (m n : ℝ) * Real.log (n : ℝ) =
      ((2 * m n : ℕ) : ℝ) * Real.log (n : ℝ) by push_cast; rfl,
      Real.exp_nat_mul, Real.exp_log hnR]
    exact hreal
  letI : BorelSpace (Theorem1Regression d) := ⟨rfl⟩
  let μ : Measure (Theorem1Sample d n) := theorem1SampleLaw (PX : Measure _) sigma f0.1 n
  have hμ : IsProbabilityMeasure μ := by
    letI : IsProbabilityMeasure (theorem1ObservationLaw (PX : Measure _) sigma f0.1) := by
      unfold theorem1ObservationLaw
      apply Measure.isProbabilityMeasure_map
      have hh : Continuous (fun z : Theorem1Observation d => (z.1, f0.1 z.1 + sigma * z.2)) := by
        fun_prop
      exact hh.measurable.aemeasurable
    unfold μ theorem1SampleLaw
    infer_instance
  let μp : ProbabilityMeasure (Theorem1Sample d n) := ⟨μ, hμ⟩
  let B : Set F := {f : F | ∀ x : Theorem1Design d, |f.1 x - f0.1 x| ≤ eps n}
  let G : Set (Theorem1Sample d n) := {z | ∀ i : Fin n,
    |((z i).2 - f0.1 (z i).1) / sigma| ≤ Real.sqrt (3 * Real.log (n : ℝ))}
  let ell : ℝ := 2 * (m n : ℝ) * Real.log (n : ℝ)
  let gam : ℝ := ell + (1 + 2 * c) * r n
  let K : ℝ := (m n : ℝ) * lam * ((tau n) ^ 2 + 4 * F0 ^ 2) / sigma ^ 2
  let ζ : ℝ := ((m n : ℝ) / (n : ℝ)) * (tau n) ^ 2 + (eps n) ^ 2
  let b : ℝ := a * ζ
  have hb : 0 ≤ b := by dsimp [b, ζ]; positivity
  let R (f : F) : ℝ := theorem1Renyi lam (theorem1ObservationLaw (PX : Measure _) sigma f.1)
    (theorem1ObservationLaw (PX : Measure _) sigma f0.1)
  let S : Set F := {f | b ≤ (1 - eta) * (1 - lam) * R f}
  have hS_eq : S = {f : F | M / (1 - lam) * ζ ≤ R f} := by
    ext f
    change b ≤ (1 - eta) * (1 - lam) * R f ↔ M / (1 - lam) * ζ ≤ R f
    rw [show M / (1 - lam) * ζ = (M * ζ) / (1 - lam) by ring, div_le_iff₀ hlamGap]
    dsimp [b, a]
    rw [mul_assoc, mul_assoc, mul_le_mul_iff_right₀ hη, mul_comm (1 - lam) (R f)]
  let L (H : Finset (Fin n)) (z : Theorem1Sample d n) (f : F) : ℝ :=
    (lam / (2 * sigma ^ 2)) * ∑ i ∈ H, (f.1 (z i).1 - (z i).2) ^ 2
  let I (H : Finset (Fin n)) (z : Theorem1Sample d n) (E : Set F) : ℝ≥0∞ :=
    ∫⁻ f in E, ENNReal.ofReal (Real.exp (L H z f0 - L H z f)) ∂(prior : Measure F)
  let U (z : Theorem1Sample d n) : ℝ≥0∞ := ⨆ J : ↥D, I J.1ᶜ z S
  let fail : Set (Theorem1Sample d n) := {z | ∃ J : Finset (Fin n), J ∈ D ∧
    I Jᶜ z B ≤ ENNReal.ofReal (Real.exp (-gam))}
  let A := G ∩ failᶜ
  have hprior_n : ENNReal.ofReal (Real.exp (-r n)) ≤ (prior : Measure F) B := by
    simpa only [r, neg_mul] using hprior n hn0
  have hprior_pos : 0 < (prior : Measure F) B :=
    lt_of_lt_of_le (by positivity) hprior_n
  have hfail : μ fail ≤ ENNReal.ofReal (Real.exp (-(c * r n))) :=
    clean_denominator_floor_1e3e227f d PX sigma hsigma F hF f0 F0 hF0 hf0 prior n (m n)
      hn hm lam (eps n) hlam hε hprior_n hcard
  have hGbad : μ Gᶜ ≤ ENNReal.ofReal (beta n) :=
    clean_gaussian_noise_event_8d62f9ee d PX f0.1 sigma hsigma n hn
  have hAbad : μ Aᶜ ≤ ENNReal.ofReal (beta n) + ENNReal.ofReal (Real.exp (-(c * r n))) := by
    change μ (G ∩ failᶜ)ᶜ ≤ _
    rw [Set.compl_inter, compl_compl]
    exact (measure_union_le _ _).trans (add_le_add hGbad hfail)
  have hnum : MeasurableSet S ∧ (∫⁻ z, U z ∂μ) ≤
      ENNReal.ofReal (Real.exp (ell - (n : ℝ) * b)) :=
    clean_renyi_numerator_2a2bdc90 d PX sigma hsigma F f0 prior n (m n) hn hm eta heta
      hfracn lam hlam b hb hcard
  have hG : MeasurableSet G := by
    change MeasurableSet {z : Theorem1Sample d n | ∀ i : Fin n,
      |((z i).2 - f0.1 (z i).1) / sigma| ≤ Real.sqrt (3 * Real.log (n : ℝ))}
    rw [show {z : Theorem1Sample d n | ∀ i : Fin n,
      |((z i).2 - f0.1 (z i).1) / sigma| ≤ Real.sqrt (3 * Real.log (n : ℝ))} =
      ⋂ i : Fin n, {z : Theorem1Sample d n |
        |((z i).2 - f0.1 (z i).1) / sigma| ≤ Real.sqrt (3 * Real.log (n : ℝ))} by ext; simp]
    apply MeasurableSet.iInter
    intro i
    exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hLI (H : Finset (Fin n)) (E : Set F) : Measurable (fun z => I H z E) := by
    have hLc : Continuous (fun p : Theorem1Sample d n × F => L H p.1 p.2) := by
      have he (i : Fin n) : Continuous (fun p : Theorem1Sample d n × F => p.1 i) := by fun_prop
      have hf (i : Fin n) : Continuous (fun p : Theorem1Sample d n × F => p.2.1 (p.1 i).1) :=
        (by fun_prop : Continuous (fun p : Theorem1Sample d n × F => p.2.1)).eval (he i).fst
      dsimp [L]
      fun_prop
    have hconst : Continuous (fun p : Theorem1Sample d n × F => L H p.1 f0) :=
      hLc.comp (by fun_prop : Continuous (fun p : Theorem1Sample d n × F => (p.1, f0)))
    exact ((Real.continuous_exp.comp (hconst.sub hLc)).measurable.ennreal_ofReal).lintegral_prod_right'
  have hA : MeasurableSet A := by
    apply hG.inter
    apply MeasurableSet.compl
    have hfeq : fail = ⋃ J : ↥D, {z | I J.1ᶜ z B ≤ ENNReal.ofReal (Real.exp (-gam))} := by
      ext z
      simp only [fail, Set.mem_setOf_eq, Set.mem_iUnion, Subtype.exists]
      tauto
    rw [hfeq]
    exact MeasurableSet.iUnion (fun J => measurableSet_le (hLI J.1ᶜ B) measurable_const)
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hscaled : F0 + sigma * Real.sqrt (3 * Real.log (n : ℝ)) ≤ tau n := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    calc
      _ ≤ 2 * sigma * Real.sqrt (Real.log (n : ℝ)) := by nlinarith only [hFn, hF0]
      _ ≤ _ := hτlog
  have hresponse (z : Theorem1Sample d n) (hz : z ∈ G) (i : Fin n) : |(z i).2| ≤ tau n := by
    have hh := hz i
    rw [abs_div, abs_of_pos hsigma] at hh
    have hres := (div_le_iff₀ hsigma).mp hh
    have htriangle := abs_add_le ((z i).2 - f0.1 (z i).1) (f0.1 (z i).1)
    rw [sub_add_cancel] at htriangle
    nlinarith only [hres, htriangle, hf0 (z i).1, hscaled]
  have hweight (z : Theorem1Sample d n) (hz : z ∈ G) (i : Fin n) :
      theorem1ThresholdWeight lam (tau n) (z i).2 = lam := by
    have hdiv : |(z i).2 / tau n| ≤ 1 := by
      rw [abs_div, abs_of_pos hτ, div_le_iff₀ hτ, one_mul]
      exact hresponse z hz i
    have hsq : ((z i).2 / tau n) ^ 2 ≤ (1 : ℝ) ^ 2 :=
      sq_le_sq.mpr (by simpa using hdiv)
    simp [theorem1ThresholdWeight, max_eq_left (show ((z i).2 / tau n) ^ 2 ≤ 1 by simpa using hsq)]
  let Jtype := {J : Finset (Fin n) // J.card ≤ m n}
  let LW (z : Theorem1Sample d n) (H : Finset (Fin n)) (f : F) : ℝ :=
    (1 / (2 * sigma ^ 2)) * ∑ i ∈ H,
      theorem1ThresholdWeight lam (tau n) (z i).2 * (f.1 (z i).1 - (z i).2) ^ 2
  let IW (z : Theorem1Sample d n) (J : Jtype) (E : Set F) : ℝ≥0∞ :=
    ∫⁻ f in E, ENNReal.ofReal (Real.exp (LW z (Finset.univ \ J.1) f0 -
      LW z (Finset.univ \ J.1) f)) ∂(prior : Measure F)
  have hIW (z : Theorem1Sample d n) (hz : z ∈ G) (J : Jtype) (E : Set F) :
      IW z J E = I J.1ᶜ z E := by
    have hLW (f : F) : LW z (Finset.univ \ J.1) f = L J.1ᶜ z f := by
      simp only [LW, L, Finset.compl_eq_univ_sdiff, hweight z hz, ← Finset.mul_sum]
      ring
    simp only [IW, I, hLW]
  let Q (z : Theorem1Sample d n) : ℝ≥0∞ :=
    (⨆ J : Jtype, IW z J S) / (⨅ J : Jtype, IW z J B)
  have hpoint (z : Theorem1Sample d n) (hz : z ∈ A) :
      Q z ≤ ENNReal.ofReal (Real.exp gam) * U z := by
    have hzG : z ∈ G := hz.1
    have hzfail : z ∉ fail := hz.2
    have hJ (J : Jtype) : J.1 ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, J.2⟩
    have hN : (⨆ J : Jtype, IW z J S) ≤ U z := by
      apply iSup_le
      intro J
      rw [hIW z hzG]
      exact le_iSup (fun J : ↥D => I J.1ᶜ z S) ⟨J.1, hJ J⟩
    have hD : ENNReal.ofReal (Real.exp (-gam)) ≤ ⨅ J : Jtype, IW z J B := by
      apply le_iInf
      intro J
      rw [hIW z hzG]
      exact le_of_lt (lt_of_not_ge fun h => hzfail ⟨J.1, hJ J, h⟩)
    have hinv : ENNReal.ofReal (Real.exp (-gam)) = (ENNReal.ofReal (Real.exp gam))⁻¹ := by
      rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
    rw [hinv] at hD
    dsimp only [Q]
    rw [ENNReal.div_eq_inv_mul]
    have hi : (⨅ J : Jtype, IW z J B)⁻¹ ≤ ENNReal.ofReal (Real.exp gam) := by
      simpa using ENNReal.inv_le_inv.mpr hD
    exact mul_le_mul' hi hN
  have hU : Measurable U := Measurable.iSup (fun J : ↥D => hLI J.1ᶜ S)
  have hQ : (∫⁻ z in A, Q z ∂μ) ≤ ENNReal.ofReal (Real.exp gam) *
      ENNReal.ofReal (Real.exp (ell - (n : ℝ) * b)) := calc
    _ ≤ ∫⁻ z in A, ENNReal.ofReal (Real.exp gam) * U z ∂μ :=
      lintegral_mono_ae ((ae_restrict_mem hA).mono hpoint)
    _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp gam) * U z ∂μ := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (Real.exp gam) * (∫⁻ z, U z ∂μ) := lintegral_const_mul _ hU
    _ ≤ _ := mul_le_mul' le_rfl hnum.2
  have htauSq : 4 * Real.log (n : ℝ) ≤ (tau n) ^ 2 / sigma ^ 2 := by
    apply (le_div_iff₀ (by positivity : 0 < sigma ^ 2)).2
    have hsq : (2 * sigma * Real.sqrt (Real.log (n : ℝ))) ^ 2 ≤ (tau n) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity), abs_of_pos hτ])
    rw [mul_pow, Real.sq_sqrt hlog0] at hsq
    nlinarith only [hsq]
  have hF0Sq : 4 * F0 ^ 2 ≤ (tau n) ^ 2 := by
    have hle : 2 * F0 ≤ tau n := hFn.trans ((by
      nlinarith only [mul_nonneg (show 0 ≤ sigma * Real.sqrt (Real.log (n : ℝ)) by positivity)
        (Real.sqrt_nonneg (3 : ℝ))] : _ ≤ 2 * sigma * Real.sqrt (Real.log (n : ℝ))).trans hτlog)
    have hsq : (2 * F0) ^ 2 ≤ (tau n) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity), abs_of_pos hτ])
    nlinarith only [hsq]
  let v : ℝ := (m n : ℝ) * (tau n) ^ 2
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hr0 : 0 ≤ r n := by dsimp [r]; positivity
  have hKv : K ≤ (2 * lam / sigma ^ 2) * v := by
    calc
      K ≤ (m n : ℝ) * lam * ((tau n) ^ 2 + (tau n) ^ 2) / sigma ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg sigma)
        exact mul_le_mul_of_nonneg_left (add_le_add_right hF0Sq _) (by positivity)
      _ = _ := by dsimp [v]; ring
  have hellv : ell + ell ≤ (1 / sigma ^ 2) * v := calc
    ell + ell = (m n : ℝ) * (4 * Real.log (n : ℝ)) := by dsimp [ell]; ring
    _ ≤ (m n : ℝ) * ((tau n) ^ 2 / sigma ^ 2) := mul_le_mul_of_nonneg_left htauSq (by positivity)
    _ = _ := by dsimp [v]; ring
  have hnb : (n : ℝ) * b = a * (v + r n) := by
    dsimp [b, ζ, v, r]
    field_simp [ne_of_gt hnR]
    <;> ring
  have henergy : K + gam + (ell - (n : ℝ) * b) ≤ -r n := calc
    _ = K + (ell + ell) + (1 + 2 * c) * r n - a * (v + r n) := by rw [hnb]; dsimp [gam]; ring
    _ ≤ ((1 + 2 * lam) / sigma ^ 2) * v + (1 + 2 * c) * r n - a * (v + r n) := by
      linarith only [hKv, hellv, show (2 * lam / sigma ^ 2) * v + (1 / sigma ^ 2) * v =
        ((1 + 2 * lam) / sigma ^ 2) * v by ring]
    _ ≤ C * v + C * r n - a * (v + r n) := by
      exact sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hv)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hr0)) _
    _ ≤ -r n := by
      have hh := mul_le_mul_of_nonneg_right ha (add_nonneg hv hr0)
      linarith only [hh, hv]
  change (⨆ adversary : Theorem1Contamination.{u} d n (m n),
    ∫⁻ observed, theorem1Posterior (prior : Measure F) sigma lam (tau n) observed
      {f : F | M / (1 - lam) * ζ ≤ R f} ∂(theorem1CorruptedLaw μ adversary)) ≤ _
  rw [← hS_eq]
  apply iSup_le
  intro adversary
  have hcompare : (∫⁻ observed, theorem1Posterior (prior : Measure F) sigma lam (tau n) observed S
      ∂(theorem1CorruptedLaw μ adversary)) ≤ ENNReal.ofReal (Real.exp K) *
        (∫⁻ z in A, Q z ∂μ) + μ Aᶜ :=
    threshold_posterior_comparison_c50f9602 (by omega) prior f0 F0 sigma lam (tau n) (eps n)
      hF0 hf0 hsigma hlam hτ hε hεF hprior_pos μp adversary S hnum.1 A hA
  refine hcompare.trans ((add_le_add (mul_le_mul' le_rfl hQ) hAbad).trans ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← add_assoc]
  exact add_le_add (add_le_add (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr henergy)) le_rfl) le_rfl
  /- @proof-region region.root.9909617fe6ed end -/

end

end Statlib.Imported
