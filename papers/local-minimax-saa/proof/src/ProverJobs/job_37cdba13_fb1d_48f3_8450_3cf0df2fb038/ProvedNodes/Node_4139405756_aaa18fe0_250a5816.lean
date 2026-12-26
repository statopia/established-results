import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Vocabulary
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Base
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.ProvedNodes.Node_2016718267_bb87e3cf_66a6a697
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.ProvedNodes.Node_2894582587_ef7c9b12_3a4e2d7c
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.ProvedNodes.Node_3106655522_70def463_e6da2fdb
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.ProvedNodes.Node_48287852_f8812a51_4c84c926



open Filter MeasureTheory Topology
open scoped BigOperators
open Statlib.Imported
open Statlib.Imported.LocalGaussianRegret
open LocalGaussianRegret

open Filter MeasureTheory Topology
open scoped BigOperators
namespace Statlib.Imported
open LocalGaussianRegret

set_option autoImplicit false in
theorem expanding_bayes_radius_aaa18fe0 : ∀ (d : ℕ) (lower upper : ℝ) (hLower : 0 < lower) (hBounds : lower ≤ upper)
    (A : Mat d) (hA : A ∈ covClass d lower upper)
    (H : Mat d) (hH : H.PosSemidef),
    Tendsto (fun M : ℝ => bayesBenchmark M A H) atTop (𝓝 (Matrix.trace (A * H))) := by
  /- @proof-region region.target-node.session.ea8bc2a475399a78 begin -/
  intro d lower upper hLower hBounds A hA H hH
  have hquad (C : Mat d) (x : Vec d) :
      quadratic C x = dotProduct x.ofLp (C.mulVec x.ofLp) := by
    simp only [quadratic, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  have hApsd : A.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · change A.conjTranspose = A
      simpa [Matrix.conjTranspose] using hA.1
    · intro x
      have hx := (hA.2 (WithLp.toLp 2 x : Vec d)).1
      rw [hquad] at hx
      simpa using le_trans (by positivity : 0 ≤ lower * ‖(WithLp.toLp 2 x : Vec d)‖ ^ 2) hx
  have hnH (x : Vec d) : 0 ≤ quadratic H x := by
    rw [hquad]
    simpa using hH.dotProduct_mulVec_nonneg x.ofLp
  have hsH : H.transpose = H := by
    have hh := hH.isHermitian
    change H.conjTranspose = H at hh
    simpa [Matrix.conjTranspose] using hh
  let G := gaussianLaw (0 : Vec d) A
  let R := Matrix.trace (A * H)
  let B (p : ProbabilityMeasure (Vec d)) : ℝ :=
    ∫ q, quadratic H (q.1 - posteriorMean p A q) ∂(shiftLaw p A)
  have hG : IsProbabilityMeasure G := by
    obtain ⟨p, hp, _, _⟩ := diffuse_gaussian_bayes_risk_f8812a51 d A H hApsd 1 zero_lt_one
    rw [one_smul] at hp
    change IsProbabilityMeasure (gaussianLaw (0 : Vec d) A)
    rw [← hp]
    infer_instance
  letI : IsProbabilityMeasure G := hG
  letI (p : ProbabilityMeasure (Vec d)) : IsProbabilityMeasure (shiftLaw p A) := by
    change IsProbabilityMeasure ((p : Measure (Vec d)).prod G)
    infer_instance
  have hZ (p : ProbabilityMeasure (Vec d)) :
      MemLp (Prod.snd : Vec d × Vec d → Vec d) 2 (shiftLaw p A) ∧
      (∫ q : Vec d × Vec d, quadratic H q.2 ∂(shiftLaw p A)) = R := by
    have hmp : MeasurePreserving (Prod.snd : Vec d × Vec d → Vec d) (shiftLaw p A) G :=
      measurePreserving_snd
    have hLaw : ProbabilityTheory.HasLaw (Prod.snd : Vec d × Vec d → Vec d) G (shiftLaw p A) :=
      ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
    exact (gaussian_linear_blocks_bb87e3cf d Empty Empty (shiftLaw p A)
      (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
      (fun i => i.elim) (fun i => i.elim) (by simp [ProbabilityTheory.iIndepFun])
      (fun j => j.elim) (fun j => j.elim)).2.2.2 A H hApsd _ _ hLaw
  have hPrior (M : ℝ) (p : Prior d M) :
      ∀ᵐ q : Vec d × Vec d ∂(shiftLaw p.val A), ‖q.1‖ ≤ M := by
    have hmp : MeasurePreserving (Prod.fst : Vec d × Vec d → Vec d)
        (shiftLaw p.val A) (p.val : Measure (Vec d)) := measurePreserving_fst
    rw [ae_iff]
    have he : {q : Vec d × Vec d | ¬ ‖q.1‖ ≤ M} =
        Prod.fst ⁻¹' {t : Vec d | ¬ ‖t‖ ≤ M} := rfl
    have hm : MeasurableSet {t : Vec d | ¬ ‖t‖ ≤ M} :=
      (measurableSet_le measurable_norm measurable_const).compl
    rw [he, ← Measure.map_apply hmp.measurable hm, hmp.map_eq]
    exact p.property
  have hb0 (p : ProbabilityMeasure (Vec d)) : 0 ≤ B p :=
    integral_nonneg (fun q => hnH _)
  have hBound (M : ℝ) (p : Prior d M) : B p.val ≤ R := by
    have hT : MemLp (Prod.fst : Vec d × Vec d → Vec d) 2 (shiftLaw p.val A) :=
      MemLp.of_bound measurable_fst.aestronglyMeasurable M (hPrior M p)
    have hY : MemLp (fun q : Vec d × Vec d => q.1 + q.2) 2 (shiftLaw p.val A) :=
      hT.add (hZ p.val).1
    have he := (posterior_quadratic_projection_70def463 d (shiftLaw p.val A) hT).2.2.2.2.2
      H id hsH measurable_id hY
    change (∫ q : Vec d × Vec d, quadratic H (q.1 - (q.1 + q.2)) ∂(shiftLaw p.val A)) =
      B p.val + (∫ q : Vec d × Vec d, quadratic H (posteriorMean p.val A q - (q.1 + q.2)) ∂(shiftLaw p.val A)) at he
    have hneg (x : Vec d) : quadratic H (-x) = quadratic H x := by
      simp [quadratic, mul_assoc]
    simp only [sub_add_eq_sub_sub, sub_self, zero_sub, hneg, (hZ p.val).2] at he
    exact he ▸ le_add_of_nonneg_right (integral_nonneg (fun q => hnH _))
  have hBdd (M : ℝ) : BddAbove (Set.range (fun p : Prior d M => B p.val)) :=
    ⟨R, by rintro _ ⟨p, rfl⟩; exact hBound M p⟩
  have hUpper (M : ℝ) (hM : 0 ≤ M) : bayesBenchmark M A H ≤ R := by
    let p0 : ProbabilityMeasure (Vec d) := ⟨Measure.dirac 0, inferInstance⟩
    have hp0 : (p0 : Measure (Vec d)) {t : Vec d | ¬ ‖t‖ ≤ M} = 0 := by
      have hm : MeasurableSet {t : Vec d | ¬ ‖t‖ ≤ M} :=
        (measurableSet_le measurable_norm measurable_const).compl
      change Measure.dirac (0 : Vec d) _ = 0
      simp [Measure.dirac_apply, hM]
    letI : Nonempty (Prior d M) := ⟨⟨p0, hp0⟩⟩
    exact ciSup_le (hBound M)
  have hMono : Monotone (fun M : ℝ => bayesBenchmark M A H) := by
    intro m n hmn
    by_cases hem : Nonempty (Prior d m)
    · letI := hem
      apply ciSup_le
      intro p
      let pn : Prior d n := ⟨p.val, by
        apply le_antisymm _ bot_le
        calc
          (p.val : Measure (Vec d)) {t | ¬ ‖t‖ ≤ n} ≤
            (p.val : Measure (Vec d)) {t | ¬ ‖t‖ ≤ m} :=
            measure_mono (fun _ ht hm => ht (hm.trans hmn))
          _ = 0 := p.property⟩
      exact le_ciSup (hBdd n) pn
    · letI : IsEmpty (Prior d m) := ⟨fun p => hem ⟨p⟩⟩
      change (⨆ p : Prior d m, B p.val) ≤ ⨆ p : Prior d n, B p.val
      by_cases hen : Nonempty (Prior d n)
      · obtain ⟨p⟩ := hen
        simpa using (hb0 p.val).trans (le_ciSup (hBdd n) p)
      · letI : IsEmpty (Prior d n) := ⟨fun p => hen ⟨p⟩⟩
        simp
  let K : ℝ := ∑ i : Fin d, ∑ j : Fin d, |H i j|
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hQle (x : Vec d) : quadratic H x ≤ K * ‖x‖ ^ 2 := by
    unfold quadratic K
    simp only [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    calc
      x.ofLp i * H i j * x.ofLp j ≤ |x.ofLp i * H i j * x.ofLp j| := le_abs_self _
      _ = |H i j| * (|x.ofLp i| * |x.ofLp j|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ |H i j| * ‖x‖ ^ 2 := by
        rw [pow_two]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul (PiLp.norm_apply_le x i) (PiLp.norm_apply_le x j)
          (abs_nonneg _) (norm_nonneg _)
  have hQc : Continuous (quadratic H) := by
    unfold quadratic
    apply continuous_finset_sum
    intro i hi
    apply continuous_finset_sum
    intro j hj
    exact (((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).mul continuous_const).mul
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j))
  have hQi {nu : Measure (Vec d × Vec d)} {f : Vec d × Vec d → Vec d}
      (hf : MemLp f 2 nu) : Integrable (fun q => quadratic H (f q)) nu := by
    have hn : Integrable (fun q => ‖f q‖ ^ (2 : ℕ)) nu :=
      hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    apply (hn.const_mul K).mono' (hQc.measurable.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
    exact Eventually.of_forall (fun q => by simpa [Real.norm_eq_abs, abs_of_nonneg (hnH _)] using hQle (f q))
  have hCompare (p : ProbabilityMeasure (Vec d))
      (hp : MemLp (Prod.fst : Vec d × Vec d → Vec d) 2 (shiftLaw p A))
      (M : ℝ) (hM : 0 ≤ M) (hmass : (p : Measure (Vec d)) {t | ‖t‖ ≤ M} ≠ 0) :
      B p ≤ bayesBenchmark M A H +
        ∫ q : Vec d × Vec d in {q : Vec d × Vec d | ‖q.1‖ ≤ M}ᶜ,
          (4 * K) * ‖q.1‖ ^ 2 ∂(shiftLaw p A) := by
    let S : Set (Vec d) := {t | ‖t‖ ≤ M}
    let E : Set (Vec d × Vec d) := {q | ‖q.1‖ ≤ M}
    let c := (p : Measure (Vec d)) S
    have hc0 : c ≠ 0 := hmass
    have hc1 : c ≤ 1 := by
      change (p : Measure (Vec d)) S ≤ 1
      calc
        _ ≤ (p : Measure (Vec d)) Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := by simp
    have hct : c ≠ ⊤ := ne_of_lt (hc1.trans_lt (by simp))
    have hSc : MeasurableSet Sᶜ := (measurableSet_le measurable_norm measurable_const).compl
    have hE : MeasurableSet E := measurableSet_le measurable_fst.norm measurable_const
    let mu : Measure (Vec d) := c⁻¹ • (p : Measure (Vec d)).restrict S
    have hmu : IsProbabilityMeasure mu := by
      rw [isProbabilityMeasure_iff]
      change (c⁻¹ • (p : Measure (Vec d)).restrict S) Set.univ = 1
      rw [Measure.smul_apply, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel hc0 hct
    let pM : ProbabilityMeasure (Vec d) := ⟨mu, hmu⟩
    have hpM : (pM : Measure (Vec d)) {t | ¬ ‖t‖ ≤ M} = 0 := by
      change (c⁻¹ • (p : Measure (Vec d)).restrict S) Sᶜ = 0
      rw [Measure.smul_apply, Measure.restrict_apply hSc]
      simp
    have hrestr : (shiftLaw p A).restrict E = c • shiftLaw pM A := by
      have hprod : E = S ×ˢ Set.univ := by ext q; simp [E, S]
      change ((p : Measure (Vec d)).prod G).restrict E = c • (mu.prod G)
      rw [hprod, ← Measure.restrict_prod_eq_prod_univ]
      dsimp only [mu]
      rw [Measure.prod_smul_left, smul_smul, ENNReal.mul_inv_cancel hc0 hct, one_smul]
    let p' : Prior d M := ⟨pM, hpM⟩
    have hTM : MemLp (Prod.fst : Vec d × Vec d → Vec d) 2 (shiftLaw pM A) :=
      MemLp.of_bound measurable_fst.aestronglyMeasurable M (hPrior M p')
    obtain ⟨a, ha, ham, hab⟩ :=
      (posterior_quadratic_projection_70def463 d (shiftLaw pM A) hTM).2.2.2.1 M hM (hPrior M p')
    let g (q : Vec d × Vec d) := a (q.1 + q.2)
    have hg : MemLp g 2 (shiftLaw p A) :=
      MemLp.of_bound (ha.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
        M (Eventually.of_forall (fun q => hab (q.1 + q.2)))
    let f (q : Vec d × Vec d) := quadratic H (q.1 - g q)
    have hf : Integrable f (shiftLaw p A) := hQi (hp.sub hg)
    have hmin : B p ≤ ∫ q, f q ∂(shiftLaw p A) := by
      have he := (posterior_quadratic_projection_70def463 d (shiftLaw p A) hp).2.2.2.2.2
        H a hsH ha hg
      change (∫ q, f q ∂(shiftLaw p A)) = B p + _ at he
      rw [he]
      exact le_add_of_nonneg_right (integral_nonneg (fun q => hnH _))
    have hgood : (∫ q in E, f q ∂(shiftLaw p A)) ≤ bayesBenchmark M A H := by
      have hEq : (∫ q, f q ∂(shiftLaw pM A)) = B pM := by
        apply integral_congr_ae
        filter_upwards [ham] with q hq
        change posteriorMean pM A q = g q at hq
        change quadratic H (q.1 - g q) = quadratic H (q.1 - posteriorMean pM A q)
        rw [hq]
      rw [hrestr, integral_smul_measure, hEq]
      have hcR : c.toReal ≤ 1 := by simpa using (ENNReal.toReal_le_toReal hct (by simp : (1 : ENNReal) ≠ ⊤)).2 hc1
      calc
        c.toReal • B pM = c.toReal * B pM := rfl
        _ ≤ B pM := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcR (hb0 pM)
        _ ≤ bayesBenchmark M A H := le_ciSup (hBdd M) p'
    have hn : Integrable (fun q : Vec d × Vec d => ‖q.1‖ ^ (2 : ℕ)) (shiftLaw p A) :=
      hp.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    have hbad : (∫ q in Eᶜ, f q ∂(shiftLaw p A)) ≤
        ∫ q in Eᶜ, (4 * K) * ‖q.1‖ ^ 2 ∂(shiftLaw p A) := by
      apply setIntegral_mono_on hf.restrict (hn.const_mul (4 * K)).restrict hE.compl
      intro q hq
      change ¬ ‖q.1‖ ≤ M at hq
      have hMq : M ≤ ‖q.1‖ := le_of_not_ge hq
      have hgq : ‖g q‖ ≤ M := hab (q.1 + q.2)
      have hnorm : ‖q.1 - g q‖ ≤ 2 * ‖q.1‖ := by
        calc
          _ ≤ ‖q.1‖ + ‖g q‖ := norm_sub_le _ _
          _ ≤ ‖q.1‖ + M := by linarith
          _ ≤ 2 * ‖q.1‖ := by linarith
      calc
        f q ≤ K * ‖q.1 - g q‖ ^ 2 := hQle _
        _ ≤ K * (2 * ‖q.1‖) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hK
          gcongr
        _ = (4 * K) * ‖q.1‖ ^ 2 := by ring
    rw [← integral_add_compl hE hf] at hmin
    exact hmin.trans (add_le_add hgood hbad)
  change Tendsto (fun M : ℝ => bayesBenchmark M A H) atTop (𝓝 R)
  apply tendsto_order.2
  constructor
  · intro r hr
    let s := (|r| + 1) / (R - r)
    have hs : 0 < s := div_pos (by positivity) (sub_pos.mpr hr)
    have hsr : (R - r) * s = |r| + 1 :=
      mul_div_cancel₀ _ (sub_ne_zero.mpr hr.ne')
    have hnear : r < (s / (1 + s)) * R := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < 1 + s)]
      nlinarith [le_abs_self r]
    obtain ⟨p, _, hp, hBp⟩ := diffuse_gaussian_bayes_risk_f8812a51 d A H hApsd s hs
    change B p = _ at hBp
    have hrB : r < B p := hBp ▸ hnear
    let S (n : ℕ) : Set (Vec d) := {t | ‖t‖ ≤ (n : ℝ)}
    obtain ⟨n₀, hn₀⟩ : ∃ n, (p : Measure (Vec d)) (S n) ≠ 0 := by
      by_contra! hall
      have hS : (⋃ n, S n) = Set.univ := by
        ext t
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        exact exists_nat_ge ‖t‖
      have hz := measure_iUnion_null hall
      rw [hS] at hz
      simpa using hz
    let E (n : ℕ) : Set (Vec d × Vec d) := {q | ‖q.1‖ ≤ (n : ℝ)}
    have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_le measurable_fst.norm measurable_const
    let F (q : Vec d × Vec d) := (4 * K) * ‖q.1‖ ^ (2 : ℕ)
    have hF0 (q : Vec d × Vec d) : 0 ≤ F q := by
      dsimp [F]
      positivity
    have hFm : Measurable F := measurable_const.mul (measurable_fst.norm.pow_const _)
    have hFi : Integrable F (shiftLaw p A) :=
      (hp.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul (4 * K)
    let f (n : ℕ) := (E n)ᶜ.indicator F
    have hfc : ∀ᵐ q ∂(shiftLaw p A), Tendsto (fun n => f n q) atTop (𝓝 0) := by
      apply Eventually.of_forall
      intro q
      obtain ⟨j, hj⟩ := exists_nat_ge ‖q.1‖
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [eventually_ge_atTop j] with n hjn
      have hqn : q ∈ E n := hj.trans (by exact_mod_cast hjn)
      simp [f, hqn]
    have hfd (n : ℕ) : ∀ᵐ q ∂(shiftLaw p A), |f n q| ≤ F q := by
      apply Eventually.of_forall
      intro q
      by_cases hq : q ∈ E n
      · simpa [f, hq] using hF0 q
      · simp [f, hq, abs_of_nonneg (hF0 q)]
    have hlim := (statopia_math_node_2894582587_ef7c9b12 (shiftLaw p A) f (fun _ => 0) F
      (fun n => hFm.indicator (hE n).compl) hfc hF0 hFi hfd).2
    have hlim' : Tendsto (fun n => ∫ q, f n q ∂(shiftLaw p A)) atTop (𝓝 0) := by simpa using hlim
    have hsmall : ∀ᶠ n in atTop, (∫ q, f n q ∂(shiftLaw p A)) < B p - r :=
      hlim'.eventually_lt tendsto_const_nhds (sub_pos.mpr hrB)
    obtain ⟨n, hn, htail⟩ := ((eventually_ge_atTop n₀).and hsmall).exists
    have hmass : (p : Measure (Vec d)) (S n) ≠ 0 := by
      intro hzero
      apply hn₀
      have hsub : S n₀ ⊆ S n := by
        intro t ht
        change ‖t‖ ≤ (n₀ : ℝ) at ht
        change ‖t‖ ≤ (n : ℝ)
        exact ht.trans (by exact_mod_cast hn)
      exact le_antisymm ((measure_mono hsub).trans_eq hzero) bot_le
    have hclose := hCompare p hp (n : ℝ) (by positivity) hmass
    change B p ≤ bayesBenchmark (n : ℝ) A H + ∫ q in (E n)ᶜ, F q ∂(shiftLaw p A) at hclose
    rw [← integral_indicator (hE n).compl] at hclose
    change B p ≤ bayesBenchmark (n : ℝ) A H + (∫ q, f n q ∂(shiftLaw p A)) at hclose
    have hlt : r < bayesBenchmark (n : ℝ) A H := by linarith
    filter_upwards [eventually_ge_atTop (n : ℝ)] with M hM
    exact hlt.trans_le (hMono hM)
  · intro r hr
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
    exact (hUpper M hM).trans_lt hr
  /- @proof-region region.target-node.session.ea8bc2a475399a78 end -/

end Statlib.Imported
