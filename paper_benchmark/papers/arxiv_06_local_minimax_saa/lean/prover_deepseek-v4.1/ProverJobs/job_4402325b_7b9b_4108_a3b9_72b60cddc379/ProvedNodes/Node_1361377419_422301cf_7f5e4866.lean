import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem local_minimax_finite_support_bound_422301cf : ∀ (d : ℕ)
    (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (mu : Vec d)
    (n : ℕ)
    (hn : 1 ≤ n)
    (M : ℝ)
    (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_pd : Sigma.PosDef)
    (F : Finset (Vec d))
    (hF_nonempty : F.Nonempty)
    (hF_sub : ∀ t ∈ F, t ∈ localBall M),
    let q : Policy d n Omega → Vec d → ℝ := fun pi t =>
      ∫ x : Fin n → Vec d,
        (supportFunction Omega (localMean n mu t) -
          eucDot (pi.1 x).1 (localMean n mu t))
        ∂(sampleMeasure n (localMean n mu t) Sigma)
    let B : Measure (Vec d) → ℝ := fun tau =>
      sInf { r : ℝ | ∃ pi : Policy d n Omega,
        r = ∫ t : Vec d, q pi t ∂tau }
    sInf { r : ℝ | ∃ pi : Policy d n Omega,
      r = F.sup' hF_nonempty (fun t => q pi t) }
      ≤ sSup { r : ℝ | ∃ tau : Measure (Vec d),
          Prior M tau ∧ r = B tau } := by
  /- @proof-region region.target-node.session.0ee35f8f4a922ba4 begin -/
  intro d Omega hOmega_compact hOmega_convex hOmega_zero mu n hn M hM Sigma hSigma_symm hSigma_pd F hF_nonempty hF_sub q B
  classical
  let ι := {t : Vec d // t ∈ F}
  let val : Policy d n Omega → ι → ℝ := fun pi i => q pi i.1
  let pi0 : Policy d n Omega :=
    ⟨fun _ => ⟨(0 : Vec d), hOmega_zero⟩, measurable_const⟩
  have hInt : ∀ (pi : Policy d n Omega) (z : Vec d),
      Integrable (fun x : Fin n → Vec d =>
        supportFunction Omega z - eucDot (pi.1 x).1 z)
        (sampleMeasure n z Sigma) := by
    intro pi z
    have hmat : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) = Sigma := by
      ext i j
      simp [Matrix.add_apply, Matrix.smul_apply, hSigma_symm]
      ring
    have hPS : (((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef) := by
      rw [hmat]
      exact hSigma_pd.posSemidef
    haveI : IsProbabilityMeasure (sampleMeasure n z Sigma) := by
      unfold sampleMeasure
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      simp only [dif_pos hPS]
      have hcont_aff : Continuous (fun y : Vec d => z + hPS.sqrt *ᵥ y) := by
        fun_prop
      haveI hmap_prob : IsProbabilityMeasure
          (Measure.map (fun y : Vec d => z + hPS.sqrt *ᵥ y)
            (Measure.pi fun _ : Fin d => gaussianReal (0 : ℝ) (1 : NNReal))) :=
        Measure.isProbabilityMeasure_map hcont_aff.measurable.aemeasurable
      infer_instance
    have hcont_dot : Continuous (fun w : Vec d => eucDot w z) := by
      unfold eucDot
      continuity
    obtain ⟨Mup, hMup⟩ := (hOmega_compact.image hcont_dot).bddAbove
    obtain ⟨Mlo, hMlo⟩ := (hOmega_compact.image hcont_dot).bddBelow
    let C := max Mup (-Mlo)
    have h0mem : eucDot (0 : Vec d) z ∈
        (fun w : Vec d => eucDot w z) '' Omega := by
      refine ⟨(0 : Vec d), hOmega_zero, ?_⟩
      simp [eucDot]
    have hzero_le : 0 ≤ C := by
      have h1 : 0 ≤ Mup := by
        have := hMup h0mem
        simpa [eucDot] using this
      exact le_trans h1 (le_max_left _ _)
    have hbound_w : ∀ w ∈ Omega, |eucDot w z| ≤ C := by
      intro w hw
      have hgw : eucDot w z ∈ (fun w : Vec d => eucDot w z) '' Omega :=
        ⟨w, hw, rfl⟩
      have hle : eucDot w z ≤ C :=
        le_trans (hMup hgw) (le_max_left _ _)
      have hge : -C ≤ eucDot w z := by
        have hlow := hMlo hgw
        have hneg : -eucDot w z ≤ -Mlo := neg_le_neg hlow
        have hle2 : -Mlo ≤ C := le_max_right _ _
        linarith
      exact abs_le.mpr ⟨hge, hle⟩
    let Srange : Set ℝ :=
      Set.range (fun w : Omega => eucDot (w : Vec d) z)
    have hS_bdd : BddAbove Srange := by
      refine ⟨Mup, ?_⟩
      rintro y ⟨w, rfl⟩
      exact hMup ⟨w.1, w.2, rfl⟩
    have hS_ne : Srange.Nonempty :=
      ⟨eucDot ((⟨(0 : Vec d), hOmega_zero⟩ : Omega)) z, ⟨_, rfl⟩⟩
    have hS_le_C : supportFunction Omega z ≤ C := by
      change sSup Srange ≤ C
      refine csSup_le hS_ne ?_
      rintro y ⟨w, rfl⟩
      exact le_trans (hMup ⟨w.1, w.2, rfl⟩) (le_max_left _ _)
    have hdot_le_support : ∀ x : Fin n → Vec d,
        eucDot (pi.1 x).1 z ≤ supportFunction Omega z := by
      intro x
      change eucDot (pi.1 x).1 z ≤ sSup Srange
      exact le_csSup hS_bdd ⟨⟨(pi.1 x).1, (pi.1 x).2⟩, rfl⟩
    have hmeas_pi : Measurable (fun x : Fin n → Vec d => (pi.1 x).1) :=
      measurable_subtype_coe.comp pi.2
    have hmeas_f : Measurable (fun x : Fin n → Vec d =>
        supportFunction Omega z - eucDot (pi.1 x).1 z) :=
      measurable_const.sub (hcont_dot.measurable.comp hmeas_pi)
    refine Integrable.of_bound hmeas_f.aestronglyMeasurable (2 * C) ?_
    filter_upwards with x
    have hnonneg : 0 ≤ supportFunction Omega z - eucDot (pi.1 x).1 z :=
      sub_nonneg.mpr (hdot_le_support x)
    have hdot_ge : -C ≤ eucDot (pi.1 x).1 z :=
      (abs_le.mp (hbound_w (pi.1 x).1 (pi.1 x).2)).1
    have hle : supportFunction Omega z - eucDot (pi.1 x).1 z ≤ 2 * C := by
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact hle
  have hconv : Convex ℝ (Set.range val) := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨pi, rfl⟩
    rcases hy with ⟨pi', rfl⟩
    have h1meas : Measurable (fun z : Fin n → Vec d => (pi.1 z).1) :=
      continuous_subtype_val.measurable.comp pi.2
    have h2meas : Measurable (fun z : Fin n → Vec d => (pi'.1 z).1) :=
      continuous_subtype_val.measurable.comp pi'.2
    have hmeas_under : Measurable (fun z : Fin n → Vec d =>
        a • (pi.1 z).1 + b • (pi'.1 z).1) :=
      (measurable_const.smul h1meas).add (measurable_const.smul h2meas)
    have hpic_meas : Measurable (fun z : Fin n → Vec d =>
        (⟨a • (pi.1 z).1 + b • (pi'.1 z).1,
          hOmega_convex (pi.1 z).2 (pi'.1 z).2 ha hb hab⟩ : Omega)) :=
      hmeas_under.subtype_mk
    let pic : Policy d n Omega :=
      ⟨fun z => ⟨a • (pi.1 z).1 + b • (pi'.1 z).1,
        hOmega_convex (pi.1 z).2 (pi'.1 z).2 ha hb hab⟩, hpic_meas⟩
    have hq : ∀ i : ι, val pic i = a * val pi i + b * val pi' i := by
      intro i
      let z := localMean n mu i.1
      have hint1 := hInt pi z
      have hint2 := hInt pi' z
      have hdot : ∀ x : Fin n → Vec d,
          eucDot (a • (pi.1 x).1 + b • (pi'.1 x).1) z =
            a * eucDot (pi.1 x).1 z + b * eucDot (pi'.1 x).1 z := by
        intro x
        simp only [eucDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro j _
        ring
      have hpoint : ∀ x : Fin n → Vec d,
          (supportFunction Omega z - eucDot (pic.1 x).1 z) =
            a * (supportFunction Omega z - eucDot (pi.1 x).1 z) +
              b * (supportFunction Omega z - eucDot (pi'.1 x).1 z) := by
        intro x
        change supportFunction Omega z -
            eucDot (a • (pi.1 x).1 + b • (pi'.1 x).1) z = _
        rw [hdot x]
        calc
          supportFunction Omega z -
              (a * eucDot (pi.1 x).1 z + b * eucDot (pi'.1 x).1 z)
              = (a + b) * supportFunction Omega z -
                  (a * eucDot (pi.1 x).1 z + b * eucDot (pi'.1 x).1 z) := by
                    rw [hab, one_mul]
          _ = a * (supportFunction Omega z - eucDot (pi.1 x).1 z) +
                b * (supportFunction Omega z - eucDot (pi'.1 x).1 z) := by ring
      calc
        val pic i = ∫ x : Fin n → Vec d,
            (supportFunction Omega z - eucDot (pic.1 x).1 z)
            ∂(sampleMeasure n z Sigma) := rfl
        _ = ∫ x : Fin n → Vec d,
            (a * (supportFunction Omega z - eucDot (pi.1 x).1 z) +
              b * (supportFunction Omega z - eucDot (pi'.1 x).1 z))
            ∂(sampleMeasure n z Sigma) := by
              refine integral_congr_ae (Filter.Eventually.of_forall ?_)
              intro x
              exact hpoint x
        _ = (∫ x : Fin n → Vec d,
              a * (supportFunction Omega z - eucDot (pi.1 x).1 z)
              ∂(sampleMeasure n z Sigma)) +
            (∫ x : Fin n → Vec d,
              b * (supportFunction Omega z - eucDot (pi'.1 x).1 z)
              ∂(sampleMeasure n z Sigma)) :=
              integral_add (hint1.const_mul a) (hint2.const_mul b)
        _ = a * val pi i + b * val pi' i := by
              rw [integral_const_mul, integral_const_mul]
    refine ⟨pic, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact hq i
  have hCne : (Set.range val).Nonempty := ⟨val pi0, ⟨pi0, rfl⟩⟩
  have hdot_le_support : ∀ (z : Vec d) {w : Vec d}, w ∈ Omega →
      eucDot w z ≤ supportFunction Omega z := by
    intro z w hw
    have hcont_dot : Continuous (fun v : Vec d => eucDot v z) := by
      unfold eucDot
      continuity
    obtain ⟨Mup, hMup⟩ := (hOmega_compact.image hcont_dot).bddAbove
    let Srange : Set ℝ :=
      Set.range (fun v : Omega => eucDot (v : Vec d) z)
    have hS_bdd : BddAbove Srange := by
      refine ⟨Mup, ?_⟩
      rintro y ⟨v, rfl⟩
      exact hMup ⟨v.1, v.2, rfl⟩
    change eucDot w z ≤ sSup Srange
    exact le_csSup hS_bdd ⟨⟨w, hw⟩, rfl⟩
  have hq_nonneg : ∀ (pi : Policy d n Omega) (t : Vec d), 0 ≤ q pi t := by
    intro pi t
    let z := localMean n mu t
    have hnn : 0 ≤ fun x : Fin n → Vec d =>
        supportFunction Omega z - eucDot (pi.1 x).1 z := by
      intro x
      exact sub_nonneg.mpr (hdot_le_support z (pi.1 x).2)
    exact integral_nonneg hnn
  let A : Set ℝ :=
    { r : ℝ | ∃ pi : Policy d n Omega,
        r = F.sup' hF_nonempty (fun t => q pi t) }
  have hA_ne : A.Nonempty :=
    ⟨F.sup' hF_nonempty (fun t => q pi0 t), pi0, rfl⟩
  have hA_bdd : BddBelow A := by
    refine ⟨0, ?_⟩
    rintro r ⟨pi, rfl⟩
    have hFne_copy := hF_nonempty
    rcases hFne_copy with ⟨t0, ht0⟩
    have h0 : 0 ≤ q pi t0 := hq_nonneg pi t0
    have hle : q pi t0 ≤ F.sup' hF_nonempty (fun t => q pi t) :=
      Finset.le_sup' (fun t => q pi t) ht0
    linarith
  let a0 := sInf A
  let U : Set (ι → ℝ) := { y | ∀ i, y i < a0 }
  have hU_nonempty : U.Nonempty := by
    refine ⟨fun _ => a0 - 1, ?_⟩
    intro i
    dsimp [U]
    linarith
  have hU_disjoint : Disjoint U (Set.range val) := by
    rw [Set.disjoint_left]
    intro y hyU hyC
    rcases hyC with ⟨pi, rfl⟩
    have hlt : F.sup' hF_nonempty (fun t => q pi t) < a0 := by
      rw [Finset.sup'_lt_iff hF_nonempty]
      intro t ht
      exact hyU ⟨t, ht⟩
    have hmemA : F.sup' hF_nonempty (fun t => q pi t) ∈ A := ⟨pi, rfl⟩
    have ha_le : a0 ≤ F.sup' hF_nonempty (fun t => q pi t) :=
      csInf_le hA_bdd hmemA
    linarith
  have hU_open : IsOpen U := by
    change IsOpen { y : ι → ℝ | ∀ i, y i < a0 }
    have hset : { y : ι → ℝ | ∀ i, y i < a0 } =
        ⋂ i, { y : ι → ℝ | y i < a0 } := by
      ext y
      simp
    rw [hset]
    refine isOpen_iInter_of_finite ?_
    intro i
    exact isOpen_lt (continuous_apply i) continuous_const
  have hU_convex : Convex ℝ U := by
    intro x hx y hy a b ha hb hab i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hxi := hx i
    have hyi := hy i
    by_cases hzero : a = 0
    · have hb1 : b = 1 := by linarith
      rw [hzero, hb1]
      simpa using hyi
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hzero)
      have h1 : a * x i < a * a0 := mul_lt_mul_of_pos_left hxi hapos
      have h2 : b * y i ≤ b * a0 := mul_le_mul_of_nonneg_left hyi.le hb
      have hsum : a * x i + b * y i < a * a0 + b * a0 :=
        add_lt_add_of_lt_of_le h1 h2
      have hR : a * a0 + b * a0 = a0 := by
        rw [← add_mul, hab, one_mul]
      linarith
  obtain ⟨f, kappa, hfU_raw, hfC_raw⟩ :=
    RCLike.geometric_hahn_banach_open (𝕜 := ℝ)
      hU_convex hU_open hconv hU_disjoint
  have hfU : ∀ y ∈ U, f y < kappa := by
    intro y hy
    simpa using hfU_raw y hy
  have hfC : ∀ y ∈ Set.range val, kappa ≤ f y := by
    intro y hy
    simpa using hfC_raw y hy
  let unit : ι → (ι → ℝ) := fun i => Pi.single i (1 : ℝ)
  let coef : ι → ℝ := fun i => f (unit i)
  have hf_eq : ∀ y : ι → ℝ, f y = ∑ i, y i * coef i := by
    intro y
    have hy : y = ∑ i, y i • unit i := by
      funext j
      rw [Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp [unit]
      · intro i _ hij
        simp [unit, Pi.single_apply, hij, Ne.symm hij]
      · intro hnot
        exact absurd (Finset.mem_univ j) hnot
    conv_lhs => rw [hy]
    simp only [map_sum, map_smul, smul_eq_mul, coef]
  have hcoef_nonneg : ∀ i : ι, 0 ≤ coef i := by
    intro i
    by_contra hnonneg
    have hci_neg : coef i < 0 := lt_of_not_ge hnonneg
    have hnegpos : 0 < -coef i := by linarith
    let y0 : ι → ℝ := fun _ => a0 - 1
    have hy0U : y0 ∈ U := by
      intro j
      dsimp [U, y0]
      linarith
    have hfy0_lt : f y0 < kappa := hfU y0 hy0U
    have hDpos : 0 < kappa - f y0 := sub_pos.mpr hfy0_lt
    let R := (kappa - f y0) / (-coef i) + 1
    have hRpos : 0 < R := by
      dsimp [R]
      positivity
    let yneg : ι → ℝ := y0 - R • unit i
    have hynegU : yneg ∈ U := by
      intro j
      dsimp [U, yneg, y0]
      by_cases hji : j = i
      · simp [unit, hji]
        linarith
      · simp [unit, hji]
    have hf_yneg : f yneg = f y0 - R * coef i := by
      dsimp [yneg, coef, unit]
      simp [map_sub, map_smul]
    have hRp : R * (-coef i) = (kappa - f y0) + (-coef i) := by
      dsimp [R]
      rw [add_mul, div_mul_cancel₀ _ hnegpos.ne', one_mul]
    have hgt : kappa < f yneg := by
      rw [hf_yneg]
      have : f y0 - R * coef i = f y0 + R * (-coef i) := by ring
      rw [this, hRp]
      linarith
    have hlt : f yneg < kappa := hfU yneg hynegU
    linarith
  let W := ∑ i : ι, coef i
  have hW_nonneg : 0 ≤ W :=
    Finset.sum_nonneg (fun i _ => hcoef_nonneg i)
  have hW_pos : 0 < W := by
    by_contra hnotpos
    have hWzero : W = 0 := le_antisymm (le_of_not_gt hnotpos) hW_nonneg
    have hcoef_zero : ∀ i : ι, coef i = 0 := by
      intro i
      have hle : coef i ≤ W :=
        Finset.single_le_sum (fun j _ => hcoef_nonneg j) (Finset.mem_univ i)
      have hle0 : coef i ≤ 0 := by linarith
      exact le_antisymm hle0 (hcoef_nonneg i)
    let y0 : ι → ℝ := fun _ => a0 - 1
    have hy0U : y0 ∈ U := by
      intro j
      dsimp [U, y0]
      linarith
    have hfy0_lt : f y0 < kappa := hfU y0 hy0U
    have hfy0_zero : f y0 = 0 := by
      rw [hf_eq]
      simp [hcoef_zero]
    have hkappa_pos : 0 < kappa := by linarith
    have hvalC : val pi0 ∈ Set.range val := ⟨pi0, rfl⟩
    have hk_le : kappa ≤ f (val pi0) := hfC _ hvalC
    have hfval_zero : f (val pi0) = 0 := by
      rw [hf_eq]
      simp [hcoef_zero]
    linarith
  have ha0W_le_kappa : a0 * W ≤ kappa := by
    by_contra hnotle
    have hlt : kappa < a0 * W := lt_of_not_ge hnotle
    let delta := (a0 * W - kappa) / (2 * W)
    have hnum_delta : 0 < a0 * W - kappa := sub_pos.mpr hlt
    have hden_delta : 0 < 2 * W := by positivity
    have hdelta_pos : 0 < delta := by
      dsimp [delta]
      exact div_pos hnum_delta hden_delta
    let yc : ι → ℝ := fun _ => a0 - delta
    have hycU : yc ∈ U := by
      intro i
      dsimp [U, yc]
      linarith
    have hfyc_lt : f yc < kappa := hfU yc hycU
    have hfyc : f yc = (a0 - delta) * W := by
      rw [hf_eq]
      dsimp [yc, W]
      rw [← Finset.mul_sum]
    have hcalc : kappa < (a0 - delta) * W := by
      dsimp [delta]
      have h2Wpos : 0 < 2 * W := by positivity
      field_simp [h2Wpos.ne']
      nlinarith
    linarith
  let lam : ι → ℝ := fun i => coef i / W
  have hlam_nonneg : ∀ i : ι, 0 ≤ lam i := by
    intro i
    exact div_nonneg (hcoef_nonneg i) hW_pos.le
  have hlam_sum : ∑ i : ι, lam i = 1 := by
    dsimp [lam]
    rw [← Finset.sum_div]
    change W / W = 1
    exact div_self hW_pos.ne'
  have hweighted_eq : ∀ y : ι → ℝ,
      (∑ i : ι, lam i * y i) = f y / W := by
    intro y
    rw [hf_eq y, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp [lam]
    ring
  have hlam_lower : ∀ y ∈ Set.range val, a0 ≤ ∑ i : ι, lam i * y i := by
    intro y hy
    rw [hweighted_eq]
    rw [le_div_iff₀ hW_pos]
    exact le_trans ha0W_le_kappa (hfC y hy)
  have hlam_upper : ∀ (pi : Policy d n Omega),
      (∑ i : ι, lam i * val pi i) ≤
        F.sup' hF_nonempty (fun t => q pi t) := by
    intro pi
    let Mval := F.sup' hF_nonempty (fun t => q pi t)
    calc
      (∑ i : ι, lam i * val pi i) ≤ ∑ i : ι, lam i * Mval := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun t => q pi t) i.2) (hlam_nonneg i)
      _ = Mval := by
        rw [← Finset.sum_mul, hlam_sum]
        ring
  have hsum_enn : (∑ i : ι, ENNReal.ofReal (lam i)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := lam)
      (fun i _ => hlam_nonneg i)]
    rw [hlam_sum]
    simp
  let tau : Measure (Vec d) :=
    ∑ i : ι, ENNReal.ofReal (lam i) • Measure.dirac i.1
  have htau_prob : IsProbabilityMeasure tau := by
    constructor
    dsimp [tau]
    rw [Measure.finset_sum_apply]
    simpa [Measure.smul_apply, Measure.dirac_apply] using hsum_enn
  have htau_ball : tau (localBall M) = 1 := by
    dsimp [tau]
    rw [Measure.finset_sum_apply]
    calc
      (∑ i ∈ Finset.univ,
          ((ENNReal.ofReal (lam i)) • Measure.dirac i.1) (localBall M))
          = ∑ i ∈ Finset.univ, ENNReal.ofReal (lam i) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [Measure.smul_apply, Measure.dirac_apply]
            simp [hF_sub i.1 i.2]
      _ = 1 := by simpa using hsum_enn
  have htau_prior : Prior M tau := ⟨htau_prob, htau_ball⟩
  have hint_dirac : ∀ (pi : Policy d n Omega) (i : ι),
      Integrable (q pi) (Measure.dirac i.1) := by
    intro pi i
    exact MeasureTheory.integrable_dirac enorm_lt_top
  have hint_tau : ∀ (pi : Policy d n Omega),
      ∫ t : Vec d, q pi t ∂tau = ∑ i : ι, lam i * q pi i.1 := by
    intro pi
    dsimp [tau]
    rw [MeasureTheory.integral_finset_sum_measure
      (fun i _ => (hint_dirac pi i).smul_measure
        (c := ENNReal.ofReal (lam i)) (by simp))]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac]
    simp [ENNReal.toReal_ofReal (hlam_nonneg i)]
  have hB_lower : a0 ≤ B tau := by
    have hSne : { r : ℝ | ∃ pi : Policy d n Omega,
        r = ∫ t : Vec d, q pi t ∂tau }.Nonempty :=
      ⟨∫ t : Vec d, q pi0 t ∂tau, pi0, rfl⟩
    dsimp [B]
    refine le_csInf hSne ?_
    intro r hr
    rcases hr with ⟨pi, rfl⟩
    rw [hint_tau pi]
    have hlow := hlam_lower (val pi) ⟨pi, rfl⟩
    simpa [val] using hlow
  have hB_upper : B tau ≤ a0 := by
    refine le_of_forall_pos_le_add ?_
    intro eps heps
    have hlt : sInf A < a0 + eps := by
      change a0 < a0 + eps
      linarith
    obtain ⟨rA, hrA, hrA_lt⟩ := exists_lt_of_csInf_lt hA_ne hlt
    rcases hrA with ⟨pi, rfl⟩
    have hS_bdd : BddBelow { r : ℝ | ∃ pi : Policy d n Omega,
        r = ∫ t : Vec d, q pi t ∂tau } := by
      refine ⟨0, ?_⟩
      rintro r ⟨pi', rfl⟩
      exact integral_nonneg (fun t => hq_nonneg pi' t)
    have hB_le_int : B tau ≤ ∫ t : Vec d, q pi t ∂tau := by
      dsimp [B]
      exact csInf_le hS_bdd ⟨pi, rfl⟩
    have hint_le : ∫ t : Vec d, q pi t ∂tau ≤
        F.sup' hF_nonempty (fun t => q pi t) := by
      rw [hint_tau pi]
      simpa [val] using hlam_upper pi
    linarith
  have hB_eq : B tau = a0 := le_antisymm hB_upper hB_lower
  let Pset : Set ℝ :=
    { r : ℝ | ∃ tau' : Measure (Vec d), Prior M tau' ∧ r = B tau' }
  have hmemP : a0 ∈ Pset := ⟨tau, htau_prior, hB_eq.symm⟩
  have hsupport_convex : ConvexOn ℝ Set.univ (supportFunction Omega) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    change supportFunction Omega (a • x + b • y) ≤
      a * supportFunction Omega x + b * supportFunction Omega y
    let Srange2 : Set ℝ := Set.range fun w : Omega =>
      eucDot (w : Vec d) (a • x + b • y)
    change sSup Srange2 ≤ _
    refine csSup_le ?_ ?_
    · refine ⟨eucDot ((⟨(0 : Vec d), hOmega_zero⟩ : Omega) : Vec d)
          (a • x + b • y), ?_⟩
      exact ⟨⟨(0 : Vec d), hOmega_zero⟩, rfl⟩
    · rintro z ⟨w, rfl⟩
      change eucDot (w : Vec d) (a • x + b • y) ≤
        a * supportFunction Omega x + b * supportFunction Omega y
      have hlin : eucDot (w : Vec d) (a • x + b • y) =
          a * eucDot (w : Vec d) x + b * eucDot (w : Vec d) y := by
        simp only [eucDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro j _
        ring
      rw [hlin]
      have hxle : eucDot (w : Vec d) x ≤ supportFunction Omega x :=
        hdot_le_support x w.2
      have hyle : eucDot (w : Vec d) y ≤ supportFunction Omega y :=
        hdot_le_support y w.2
      exact add_le_add
        (mul_le_mul_of_nonneg_left hxle ha)
        (mul_le_mul_of_nonneg_left hyle hb)
  have hsupport_cont : Continuous (supportFunction Omega) := by
    have hc : ContinuousOn (supportFunction Omega) Set.univ :=
      ConvexOn.continuousOn isOpen_univ hsupport_convex
    exact continuousOn_univ.mp hc
  have hmean_cont : Continuous (fun t : Vec d => localMean n mu t) := by
    unfold localMean
    exact continuous_const.add (continuous_const.smul continuous_id)
  let g : Vec d → ℝ := fun t => supportFunction Omega (localMean n mu t)
  have hg_cont : Continuous g := hsupport_cont.comp hmean_cont
  have hsample_prob : ∀ z : Vec d,
      IsProbabilityMeasure (sampleMeasure n z Sigma) := by
    intro z
    have hmat : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) = Sigma := by
      ext i j
      simp [Matrix.add_apply, Matrix.smul_apply, hSigma_symm]
      ring
    have hPS : (((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef) := by
      rw [hmat]
      exact hSigma_pd.posSemidef
    unfold sampleMeasure
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    simp only [dif_pos hPS]
    have hcont_aff : Continuous (fun y : Vec d => z + hPS.sqrt *ᵥ y) := by
      fun_prop
    haveI hmap_prob : IsProbabilityMeasure
        (Measure.map (fun y : Vec d => z + hPS.sqrt *ᵥ y)
          (Measure.pi fun _ : Fin d => gaussianReal (0 : ℝ) (1 : NNReal))) :=
      Measure.isProbabilityMeasure_map hcont_aff.measurable.aemeasurable
    infer_instance
  have hq_pi0 : ∀ t : Vec d, q pi0 t = g t := by
    intro t
    let z := localMean n mu t
    haveI : IsProbabilityMeasure (sampleMeasure n z Sigma) := hsample_prob z
    have hzero_dot : eucDot (0 : Vec d) z = 0 := by simp [eucDot]
    have hfun : (fun x : Fin n → Vec d =>
        supportFunction Omega z - eucDot (pi0.1 x).1 z) =
        fun _ => supportFunction Omega z := by
      funext x
      simp [pi0, hzero_dot]
    calc
      q pi0 t = ∫ x : Fin n → Vec d,
          (supportFunction Omega z - eucDot (pi0.1 x).1 z)
          ∂(sampleMeasure n z Sigma) := rfl
      _ = ∫ _x : Fin n → Vec d, supportFunction Omega z
          ∂(sampleMeasure n z Sigma) := by rw [hfun]
      _ = (sampleMeasure n z Sigma).real Set.univ * supportFunction Omega z :=
          MeasureTheory.integral_const _
      _ = supportFunction Omega z := by
          simp [Measure.real, measure_univ]
      _ = g t := rfl
  have heucNorm_cont : Continuous (fun t : Vec d => eucNorm t) := by
    have hsq_cont : Continuous (fun t : Vec d => eucDot t t) := by
      unfold eucDot
      exact continuous_finset_sum Finset.univ
        (fun i _ => (continuous_apply i).mul (continuous_apply i))
    unfold eucNorm
    exact Real.continuous_sqrt.comp hsq_cont
  have hlocal_closed : IsClosed (localBall (d := d) M) := by
    change IsClosed { t : Vec d | eucNorm t ≤ M }
    exact isClosed_le heucNorm_cont continuous_const
  have hcoord_bound : ∀ t ∈ localBall (d := d) M, ∀ j : Fin d, |t j| ≤ M := by
    intro t ht j
    have hsingle_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        0 ≤ t i * t i := by
      intro i _
      exact mul_self_nonneg (t i)
    have hle_sum : t j * t j ≤ eucDot t t := by
      dsimp [eucDot]
      exact Finset.single_le_sum (fun i _ => mul_self_nonneg (t i))
        (Finset.mem_univ j)
    have hdot_nonneg : 0 ≤ eucDot t t := by
      dsimp [eucDot]
      exact Finset.sum_nonneg hsingle_nonneg
    have hdot_le_M2 : eucDot t t ≤ M * M := by
      have hpow : (Real.sqrt (eucDot t t)) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
      rw [Real.sq_sqrt hdot_nonneg] at hpow
      simpa [sq] using hpow
    have hsq_le : t j ^ 2 ≤ M * M := by
      rw [sq]
      exact le_trans hle_sum hdot_le_M2
    have hsqrt_le : Real.sqrt (t j ^ 2) ≤ Real.sqrt (M * M) :=
      Real.sqrt_le_sqrt hsq_le
    have hMsqrt : Real.sqrt (M * M) = M := Real.sqrt_mul_self hM.le
    rw [Real.sqrt_sq_eq_abs, hMsqrt] at hsqrt_le
    exact hsqrt_le
  have hlocal_subset_ball :
      localBall (d := d) M ⊆ Metric.closedBall (0 : Vec d) M := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg hM.le]
    intro j
    have hj := hcoord_bound t ht j
    simpa [Real.norm_eq_abs] using hj
  have hlocal_compact : IsCompact (localBall (d := d) M) := by
    have hball_compact : IsCompact (Metric.closedBall (0 : Vec d) M) :=
      ProperSpace.isCompact_closedBall (0 : Vec d) M
    exact hball_compact.of_isClosed_subset hlocal_closed hlocal_subset_ball
  have hg_nonneg : ∀ t : Vec d, 0 ≤ g t := by
    intro t
    have h := hdot_le_support (localMean n mu t) hOmega_zero
    simpa [g, eucDot] using h
  have hzero_ball : (0 : Vec d) ∈ localBall (d := d) M := by
    dsimp [localBall, eucNorm, eucDot]
    simp [hM.le]
  have himg_compact : IsCompact (g '' localBall (d := d) M) :=
    hlocal_compact.image hg_cont
  obtain ⟨C, hC⟩ := himg_compact.bddAbove
  have hC_nonneg : 0 ≤ C := by
    have hmem : g 0 ∈ g '' localBall (d := d) M := ⟨0, hzero_ball, rfl⟩
    exact le_trans (hg_nonneg 0) (hC hmem)
  have hg_bound_ball : ∀ t ∈ localBall (d := d) M, ‖g t‖ ≤ C := by
    intro t ht
    have hmem : g t ∈ g '' localBall (d := d) M := ⟨t, ht, rfl⟩
    have hle : g t ≤ C := hC hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg t)]
    exact hle
  have hPrior_bound : ∀ tau' : Measure (Vec d), Prior M tau' → B tau' ≤ C := by
    intro tau' hprior'
    rcases hprior' with ⟨hprob', hball'⟩
    haveI : IsProbabilityMeasure tau' := hprob'
    have hmeas_ball : MeasurableSet (localBall (d := d) M) :=
      hlocal_closed.measurableSet
    have hcompl_zero : tau' (localBall (d := d) M)ᶜ = 0 := by
      rw [MeasureTheory.measure_compl hmeas_ball (by simp)]
      rw [measure_univ, hball']
      simp
    have hae_mem : ∀ᵐ t ∂tau', t ∈ localBall (d := d) M := by
      rw [MeasureTheory.ae_iff]
      simpa using hcompl_zero
    have hae_bound : ∀ᵐ t ∂tau', ‖g t‖ ≤ C :=
      hae_mem.mono (fun t ht => hg_bound_ball t ht)
    have hae_leC : ∀ᵐ t ∂tau', g t ≤ C :=
      hae_mem.mono (fun t ht => hC ⟨t, ht, rfl⟩)
    have hint_g : Integrable g tau' :=
      Integrable.of_bound hg_cont.measurable.aestronglyMeasurable C hae_bound
    have hintegral_g_le : ∫ t : Vec d, g t ∂tau' ≤ C := by
      have hmono :=
        MeasureTheory.integral_mono_ae (f := g) (g := fun _ : Vec d => C)
          hint_g (integrable_const C) hae_leC
      have hconstval : ∫ _t : Vec d, C ∂tau' = C := by
        rw [MeasureTheory.integral_const]
        simp [Measure.real, measure_univ, smul_eq_mul]
      linarith
    have hS_bdd : BddBelow { r : ℝ | ∃ pi : Policy d n Omega,
        r = ∫ t : Vec d, q pi t ∂tau' } := by
      refine ⟨0, ?_⟩
      rintro r ⟨pi, rfl⟩
      exact integral_nonneg (fun t => hq_nonneg pi t)
    have hB_le_q0 : B tau' ≤ ∫ t : Vec d, q pi0 t ∂tau' := by
      dsimp [B]
      exact csInf_le hS_bdd ⟨pi0, rfl⟩
    have hq0_eq : ∫ t : Vec d, q pi0 t ∂tau' = ∫ t : Vec d, g t ∂tau' :=
      integral_congr_ae (Filter.Eventually.of_forall hq_pi0)
    linarith
  have hP_bdd : BddAbove Pset := by
    refine ⟨C, ?_⟩
    rintro r ⟨tau', hprior', rfl⟩
    exact hPrior_bound tau' hprior'
  change a0 ≤ sSup Pset
  exact le_csSup hP_bdd hmemP
  /- @proof-region region.target-node.session.0ee35f8f4a922ba4 end -/

end Statlib.Imported

