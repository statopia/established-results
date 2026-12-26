import Lean
import ProverJobs.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Vocabulary
import ProverJobs.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Base

namespace PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_40346c31fe1d4f39ad2e6f20307469ed.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section

set_option autoImplicit false in
theorem restricted_prior_gaussian_expectation_7f8bcb02 : ∀ {d : ℕ} (P_X : Measure (Fin d → ℝ)) [IsProbabilityMeasure P_X]
    (sigma : ℝ) (hsigma : 0 < sigma)
    (F : Set ((Fin d → ℝ) → ℝ))
    (hF : ∀ f ∈ F, Continuous f ∧ MemLp f 2 P_X)
    (f0 : ↥F)
    (F0 : ℝ) (hF0_pos : 0 < F0)
    (hF0 : supNorm (f0 : (Fin d → ℝ) → ℝ) ≤ ENNReal.ofReal F0)
    (prior : Measure ↥F) [IsProbabilityMeasure prior]
    (lam : ℝ) (hlam_pos : 0 < lam)
    (n : ℕ) (hn : 1 ≤ n)
    (eps : ℝ)
    (hprior :
      ENNReal.ofReal (Real.exp (-(n : ℝ) * eps ^ 2)) ≤
        prior (supCloseSet F f0 eps))
    (K : Finset (Fin n)),
    let S : Set ↥F := supCloseSet F f0 eps
    let Q : Measure (SampleSpace d n) :=
      cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n
    let Z : SampleSpace d n → ℝ := fun omega =>
      (∫ f : ↥F, Real.exp
        (cleanLoss sigma lam omega K (f : (Fin d → ℝ) → ℝ) -
          cleanLoss sigma lam omega K (f0 : (Fin d → ℝ) → ℝ))
        ∂(prior.restrict S)) / (prior S).toReal
    Measurable Z ∧ (∀ omega, 0 ≤ Z omega) ∧ Integrable Z Q ∧
      (∫ omega, Z omega ∂Q ≤
          Real.exp ((lam * (1 + lam) / (2 * sigma ^ 2)) * (K.card : ℝ) * eps ^ 2) ∧
        Real.exp ((lam * (1 + lam) / (2 * sigma ^ 2)) * (K.card : ℝ) * eps ^ 2) ≤
          Real.exp ((lam * (1 + lam) / (2 * sigma ^ 2)) * (n : ℝ) * eps ^ 2)) := by
  /- @proof-region region.target-node.session.bcd6491a3e3be8ee begin -/
  intro d P_X _ sigma hsigma F hF f0 F0 hF0_pos hF0 prior _ lam hlam_pos n hn eps hprior K
  let S : Set ↥F := supCloseSet F f0 eps
  let Q : Measure (SampleSpace d n) :=
    cleanSampleLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma n
  let Z : SampleSpace d n → ℝ := fun omega =>
    (∫ f : ↥F, Real.exp
      (cleanLoss sigma lam omega K (f : (Fin d → ℝ) → ℝ) -
        cleanLoss sigma lam omega K (f0 : (Fin d → ℝ) → ℝ))
      ∂(prior.restrict S)) / (prior S).toReal
  change Measurable Z ∧ (∀ omega, 0 ≤ Z omega) ∧ Integrable Z Q ∧
    (∫ omega, Z omega ∂Q ≤
        Real.exp ((lam * (1 + lam) / (2 * sigma ^ 2)) * (K.card : ℝ) * eps ^ 2) ∧
      Real.exp ((lam * (1 + lam) / (2 * sigma ^ 2)) * (K.card : ℝ) * eps ^ 2) ≤
        Real.exp ((lam * (1 + lam) / (2 * sigma ^ 2)) * (n : ℝ) * eps ^ 2))
  have hexp_pos : 0 < Real.exp (-(n : ℝ) * eps ^ 2) := Real.exp_pos _
  have hSpos : 0 < prior S :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hexp_pos) (by simpa [S] using hprior)
  have hSne_top : prior S ≠ ⊤ := by
    have hle : prior S ≤ prior (Set.univ : Set ↥F) :=
      measure_mono (Set.subset_univ S)
    have hle' : prior S ≤ 1 := by simpa using hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle'
  have hSreal_pos : 0 < (prior S).toReal := ENNReal.toReal_pos hSpos.ne' hSne_top
  have hcont : ∀ f : ↥F, Continuous (f : (Fin d → ℝ) → ℝ) :=
    fun f => (hF f f.property).1
  have hf0_bound : ∀ x : Fin d → ℝ, |(f0 : (Fin d → ℝ) → ℝ) x| ≤ F0 := by
    intro x
    have hx : ENNReal.ofReal |(f0 : (Fin d → ℝ) → ℝ) x| ≤ ENNReal.ofReal F0 :=
      le_trans (le_iSup (fun y : Fin d → ℝ =>
        ENNReal.ofReal |(f0 : (Fin d → ℝ) → ℝ) y|) x) hF0
    exact (ENNReal.ofReal_le_ofReal_iff hF0_pos.le).mp hx
  have hdelta_bound : ∀ (f : ↥F), f ∈ S → ∀ x : Fin d → ℝ,
      |(f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x| ≤ |eps| := by
    intro f hf x
    have hx : ENNReal.ofReal
        |(f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x| ≤
        ENNReal.ofReal eps := by
      have hle : ENNReal.ofReal
          |(f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x| ≤
          supNorm (fun y => (f : (Fin d → ℝ) → ℝ) y - (f0 : (Fin d → ℝ) → ℝ) y) :=
        le_iSup (fun y : Fin d → ℝ =>
          ENNReal.ofReal |(f : (Fin d → ℝ) → ℝ) y - (f0 : (Fin d → ℝ) → ℝ) y|) x
      exact le_trans hle hf
    by_cases heps : 0 ≤ eps
    · simpa [abs_of_nonneg heps] using (ENNReal.ofReal_le_ofReal_iff heps).mp hx
    · have hepsneg : eps ≤ 0 := (not_le.mp heps).le
      have heps0 : ENNReal.ofReal eps = 0 := ENNReal.ofReal_of_nonpos hepsneg
      have hx0 : ENNReal.ofReal
          |(f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x| = 0 :=
        le_antisymm (by simpa [heps0] using hx) (zero_le _)
      have hreal0 : |(f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x| ≤ 0 :=
        (ENNReal.ofReal_eq_zero).mp hx0
      exact le_trans hreal0 (abs_nonneg eps)
  have hf_abs_bound : ∀ (f : ↥F), f ∈ S → ∀ x : Fin d → ℝ,
      |(f : (Fin d → ℝ) → ℝ) x| ≤ F0 + |eps| := by
    intro f hf x
    calc
      |(f : (Fin d → ℝ) → ℝ) x|
          = |((f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x) +
              (f0 : (Fin d → ℝ) → ℝ) x| := by ring_nf
      _ ≤ |(f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x| +
            |(f0 : (Fin d → ℝ) → ℝ) x| := abs_add_le _ _
      _ ≤ |eps| + F0 := add_le_add (hdelta_bound f hf x) (hf0_bound x)
      _ = F0 + |eps| := by ring
  have measurable_eval_fixed : ∀ x : Fin d → ℝ,
      Measurable fun f : ↥F => (f : (Fin d → ℝ) → ℝ) x := by
    intro x
    exact (measurable_pi_apply x).comp measurable_subtype_coe
  have measurable_cleanLoss_fixed : ∀ omega : SampleSpace d n,
      Measurable fun f : ↥F =>
        cleanLoss sigma lam omega K (f : (Fin d → ℝ) → ℝ) := by
    intro omega
    simp only [cleanLoss]
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum K ?_
    intro i _
    exact ((measurable_eval_fixed (omega i).1).sub measurable_const).pow_const 2
  let approx : ℕ → (Fin d → ℝ) → (Fin d → ℝ) := fun k x j =>
    ((Int.floor (((k : ℝ) + 1) * x j) : ℤ) : ℝ) / ((k : ℝ) + 1)
  have happrox_meas : ∀ k : ℕ, Measurable (approx k) := by
    intro k
    rw [measurable_pi_iff]
    intro j
    dsimp only [approx]
    have h1 : Measurable fun x : Fin d → ℝ => ((k : ℝ) + 1) * x j :=
      measurable_const.mul (measurable_pi_apply j)
    have h2 : Measurable fun x : Fin d → ℝ =>
        (Int.floor (((k : ℝ) + 1) * x j) : ℝ) :=
      (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
        (Int.measurable_floor.comp h1)
    exact h2.div_const ((k : ℝ) + 1)
  have happrox_coord_tendsto : ∀ (x : Fin d → ℝ) (j : Fin d),
      Tendsto (fun k : ℕ => approx k x j) atTop (nhds (x j)) := by
    intro x j
    have hbound : ∀ k : ℕ, |approx k x j - x j| ≤ 1 / ((k : ℝ) + 1) := by
      intro k
      have hdpos : 0 < (k : ℝ) + 1 := by positivity
      have hfloor_le : (Int.floor (((k : ℝ) + 1) * x j) : ℝ) ≤
          ((k : ℝ) + 1) * x j := Int.floor_le _
      have hlt : ((k : ℝ) + 1) * x j <
          (Int.floor (((k : ℝ) + 1) * x j) : ℝ) + 1 :=
        Int.lt_floor_add_one _
      have hdiff : |(Int.floor (((k : ℝ) + 1) * x j) : ℝ) -
          ((k : ℝ) + 1) * x j| ≤ 1 := by
        rw [abs_of_nonpos (sub_nonpos.mpr hfloor_le)]
        linarith
      have hrewrite :
          approx k x j - x j =
            ((Int.floor (((k : ℝ) + 1) * x j) : ℝ) -
              ((k : ℝ) + 1) * x j) / ((k : ℝ) + 1) := by
        dsimp only [approx]
        field_simp [ne_of_gt hdpos]
      rw [hrewrite, abs_div, abs_of_pos hdpos]
      exact div_le_div_of_nonneg_right hdiff hdpos.le
    have hlim_abs : Tendsto (fun k : ℕ => |approx k x j - x j|) atTop (nhds 0) :=
      squeeze_zero (fun k => abs_nonneg _) hbound
        (tendsto_one_div_add_atTop_nhds_zero_nat)
    have hlim_dist : Tendsto (fun k : ℕ => dist (approx k x j) (x j)) atTop (nhds 0) := by
      simpa [Real.dist_eq] using hlim_abs
    exact (tendsto_iff_dist_tendsto_zero).mpr hlim_dist
  have happrox_tendsto : ∀ x : Fin d → ℝ,
      Tendsto (fun k : ℕ => approx k x) atTop (nhds x) := by
    intro x
    exact tendsto_pi_nhds.mpr (fun j => happrox_coord_tendsto x j)
  have hran_countable : ∀ k : ℕ, (Set.range (approx k)).Countable := by
    intro k
    let toVec : (Fin d → ℤ) → (Fin d → ℝ) := fun z j =>
      (z j : ℝ) / ((k : ℝ) + 1)
    have hsub : Set.range (approx k) ⊆ toVec '' Set.univ := by
      rintro y ⟨x, rfl⟩
      refine ⟨fun j => Int.floor (((k : ℝ) + 1) * x j), Set.mem_univ _, ?_⟩
      ext j
      dsimp only [approx, toVec]
    exact (Set.Countable.mono hsub ((Set.countable_univ : (Set.univ : Set (Fin d → ℤ)).Countable).image toVec))
  have happrox_eval_meas : ∀ k : ℕ,
      Measurable fun p : ↥F × (Fin d → ℝ) =>
        (p.1 : (Fin d → ℝ) → ℝ) (approx k p.2) := by
    intro k
    refine measurable_of_Iic ?_
    intro t
    let R : Set (Fin d → ℝ) := Set.range (approx k)
    have hRc : R.Countable := hran_countable k
    haveI : Countable R := hRc.to_subtype
    have hset : (fun p : ↥F × (Fin d → ℝ) =>
        (p.1 : (Fin d → ℝ) → ℝ) (approx k p.2)) ⁻¹' Set.Iic t =
        ⋃ y : R,
          ({f : ↥F | (f : (Fin d → ℝ) → ℝ) y.val ≤ t} ×ˢ
            {x : Fin d → ℝ | approx k x = y.val}) := by
      ext ⟨f, x⟩
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, Set.mem_prod]
      constructor
      · intro h
        exact ⟨⟨approx k x, Set.mem_range_self x⟩, h, rfl⟩
      · rintro ⟨y, hy, hxy⟩
        rw [hxy]
        exact hy
    rw [hset]
    refine MeasurableSet.iUnion ?_
    intro y
    have hA : MeasurableSet {f : ↥F | (f : (Fin d → ℝ) → ℝ) y.val ≤ t} :=
      measurable_eval_fixed y.val measurableSet_Iic
    have hB : MeasurableSet {x : Fin d → ℝ | approx k x = y.val} :=
      happrox_meas k (measurableSet_singleton y.val)
    exact hA.prod hB
  have hjoint_eval : Measurable fun p : ↥F × (Fin d → ℝ) =>
      (p.1 : (Fin d → ℝ) → ℝ) p.2 := by
    refine measurable_of_tendsto_metrizable (fun k => happrox_eval_meas k) ?_
    rw [tendsto_pi_nhds]
    intro p
    exact (hcont p.1).continuousAt.tendsto.comp (happrox_tendsto p.2)
  have hjoint_eval_sample : ∀ i : Fin n,
      Measurable fun p : ↥F × SampleSpace d n =>
        (p.1 : (Fin d → ℝ) → ℝ) ((p.2 i).1) := by
    intro i
    have hp_data : Measurable fun p : ↥F × SampleSpace d n => p.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    have hp_x : Measurable fun p : ↥F × SampleSpace d n => (p.2 i).1 :=
      measurable_fst.comp hp_data
    exact hjoint_eval.comp (Measurable.prodMk measurable_fst hp_x)
  have hcleanLoss_pair : Measurable fun p : ↥F × SampleSpace d n =>
      cleanLoss sigma lam p.2 K (p.1 : (Fin d → ℝ) → ℝ) := by
    simp only [cleanLoss]
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum K ?_
    intro i _
    have hp_y : Measurable fun p : ↥F × SampleSpace d n => (p.2 i).2 :=
      measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)
    exact ((hjoint_eval_sample i).sub hp_y).pow_const 2
  have hcleanLoss_f0_pair : Measurable fun p : ↥F × SampleSpace d n =>
      cleanLoss sigma lam p.2 K (f0 : (Fin d → ℝ) → ℝ) :=
    hcleanLoss_pair.comp (Measurable.prodMk measurable_const measurable_snd)
  have hY_pair_meas : Measurable fun p : ↥F × SampleSpace d n =>
      Real.exp
        (cleanLoss sigma lam p.2 K (p.1 : (Fin d → ℝ) → ℝ) -
          cleanLoss sigma lam p.2 K (f0 : (Fin d → ℝ) → ℝ)) :=
    Real.continuous_exp.measurable.comp (hcleanLoss_pair.sub hcleanLoss_f0_pair)
  let D : Set (Fin d → ℝ) := ⋃ k : ℕ, Set.range (approx k)
  have hD_countable : D.Countable := by
    dsimp only [D]
    exact Set.countable_iUnion (fun k : ℕ => hran_countable k)
  haveI : Countable D := hD_countable.to_subtype
  have h_ofReal_bound_iff : ∀ (a b : ℝ),
      (ENNReal.ofReal a ≤ ENNReal.ofReal b ↔ a ≤ max b 0) := by
    intro a b
    constructor
    · intro h
      by_cases hb : 0 ≤ b
      · have hle := (ENNReal.ofReal_le_ofReal_iff hb).mp h
        exact le_trans hle (le_max_left b 0)
      · have hbneg : b ≤ 0 := (not_le.mp hb).le
        have hb0 : ENNReal.ofReal b = 0 := ENNReal.ofReal_of_nonpos hbneg
        have ha0 : ENNReal.ofReal a = 0 :=
          le_antisymm (by simpa [hb0] using h) (zero_le _)
        have ha' : a ≤ 0 := (ENNReal.ofReal_eq_zero).mp ha0
        exact le_trans ha' (le_max_right b 0)
    · intro h
      have hmax0 : 0 ≤ max b 0 := le_max_right b 0
      have hof := (ENNReal.ofReal_le_ofReal_iff hmax0).mpr h
      have hmaxeq : ENNReal.ofReal (max b 0) = ENNReal.ofReal b := by
        by_cases hb : 0 ≤ b <;> simp [hb]
      rwa [hmaxeq] at hof
  have hS_eq : S = ⋂ y : D, {f : ↥F |
      |(f : (Fin d → ℝ) → ℝ) y.val - (f0 : (Fin d → ℝ) → ℝ) y.val| ≤
        max eps 0} := by
    ext f
    simp only [S, supCloseSet, Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro hf y
      have h1 : ENNReal.ofReal
          |(f : (Fin d → ℝ) → ℝ) y.val - (f0 : (Fin d → ℝ) → ℝ) y.val| ≤
          supNorm (fun x => (f : (Fin d → ℝ) → ℝ) x -
            (f0 : (Fin d → ℝ) → ℝ) x) :=
        le_iSup (fun x : Fin d → ℝ => ENNReal.ofReal
          |(f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x|) y.val
      exact (h_ofReal_bound_iff _ _).mp (le_trans h1 hf)
    · intro hf
      refine iSup_le ?_
      intro x
      have hbound : ∀ k : ℕ,
          |(f : (Fin d → ℝ) → ℝ) (approx k x) -
              (f0 : (Fin d → ℝ) → ℝ) (approx k x)| ≤ max eps 0 := by
        intro k
        exact hf ⟨approx k x, Set.mem_iUnion.mpr ⟨k, Set.mem_range_self x⟩⟩
      let g : (Fin d → ℝ) → ℝ := fun y =>
        (f : (Fin d → ℝ) → ℝ) y - (f0 : (Fin d → ℝ) → ℝ) y
      have hcontg : Continuous g := (hcont f).sub (hcont f0)
      have hlim : Tendsto (fun k : ℕ => |g (approx k x)|) atTop (nhds |g x|) :=
        ((continuous_abs.comp hcontg).continuousAt.tendsto).comp (happrox_tendsto x)
      have hxbound : |g x| ≤ max eps 0 :=
        le_of_tendsto hlim (Filter.Eventually.of_forall hbound)
      have hmax0 : 0 ≤ max eps 0 := le_max_right eps 0
      have hof := (ENNReal.ofReal_le_ofReal_iff hmax0).mpr hxbound
      have hmaxeq : ENNReal.ofReal (max eps 0) = ENNReal.ofReal eps := by
        by_cases heps : 0 ≤ eps <;> simp [heps]
      simpa [hmaxeq] using hof
  have hSmeas : MeasurableSet S := by
    rw [hS_eq]
    refine MeasurableSet.iInter ?_
    intro y
    have heval : Measurable fun f : ↥F =>
        |(f : (Fin d → ℝ) → ℝ) y.val - (f0 : (Fin d → ℝ) → ℝ) y.val| :=
      continuous_abs.measurable.comp
        ((measurable_eval_fixed y.val).sub measurable_const)
    exact heval measurableSet_Iic
  have hY_pos : ∀ (f : ↥F) (omega : SampleSpace d n),
      0 < Real.exp
        (cleanLoss sigma lam omega K (f : (Fin d → ℝ) → ℝ) -
          cleanLoss sigma lam omega K (f0 : (Fin d → ℝ) → ℝ)) := by
    intro f omega
    exact Real.exp_pos _
  have hsigma2_pos : 0 < sigma ^ 2 := sq_pos_of_ne_zero (ne_of_gt hsigma)
  have hcoef_pos : 0 < lam / (2 * sigma ^ 2) := by positivity
  have hcoef_ne_zero : lam / (2 * sigma ^ 2) ≠ 0 := ne_of_gt hcoef_pos
  have hcleanLoss_nonneg : ∀ (omega : SampleSpace d n)
      (g : (Fin d → ℝ) → ℝ), 0 ≤ cleanLoss sigma lam omega K g := by
    intro omega g
    simp only [cleanLoss]
    exact mul_nonneg hcoef_pos.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
  let Aomega : SampleSpace d n → ℝ := fun omega =>
    (lam / (2 * sigma ^ 2)) *
      ∑ i ∈ K, (F0 + |eps| + |(omega i).2|) ^ 2
  have hcleanLoss_bound : ∀ (omega : SampleSpace d n) (f : ↥F), f ∈ S →
      cleanLoss sigma lam omega K (f : (Fin d → ℝ) → ℝ) ≤ Aomega omega := by
    intro omega f hf
    simp only [cleanLoss, Aomega]
    refine mul_le_mul_of_nonneg_left ?_ hcoef_pos.le
    refine Finset.sum_le_sum ?_
    intro i _
    have hfx := hf_abs_bound f hf (omega i).1
    have hdiff : |(f : (Fin d → ℝ) → ℝ) (omega i).1 - (omega i).2| ≤
        F0 + |eps| + |(omega i).2| := by
      calc
        |(f : (Fin d → ℝ) → ℝ) (omega i).1 - (omega i).2|
            = |(f : (Fin d → ℝ) → ℝ) (omega i).1 + (-(omega i).2)| := by ring_nf
        _ ≤ |(f : (Fin d → ℝ) → ℝ) (omega i).1| + |-(omega i).2| := abs_add_le _ _
        _ = |(f : (Fin d → ℝ) → ℝ) (omega i).1| + |(omega i).2| := by simp
        _ ≤ F0 + |eps| + |(omega i).2| := by linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    simpa [sq_abs] using hsq
  have hY_bound_on_S : ∀ (omega : SampleSpace d n) (f : ↥F), f ∈ S →
      Real.exp
        (cleanLoss sigma lam omega K (f : (Fin d → ℝ) → ℝ) -
          cleanLoss sigma lam omega K (f0 : (Fin d → ℝ) → ℝ)) ≤
        Real.exp (Aomega omega) := by
    intro omega f hf
    apply Real.exp_le_exp.mpr
    have h1 := hcleanLoss_bound omega f hf
    have h0 := hcleanLoss_nonneg omega (f0 : (Fin d → ℝ) → ℝ)
    linarith
  have hY_fixed_meas : ∀ omega : SampleSpace d n,
      Measurable fun f : ↥F => Real.exp
        (cleanLoss sigma lam omega K (f : (Fin d → ℝ) → ℝ) -
          cleanLoss sigma lam omega K (f0 : (Fin d → ℝ) → ℝ)) := by
    intro omega
    exact Real.continuous_exp.measurable.comp
      ((measurable_cleanLoss_fixed omega).sub measurable_const)
  let c : ℝ := lam * (1 + lam) / (2 * sigma ^ 2)
  have hc_pos : 0 < c := by
    dsimp only [c]
    have h1 : 0 < 1 + lam := by linarith
    positivity
  have hY_fixed_integrable : ∀ omega : SampleSpace d n,
      Integrable (fun f : ↥F => Real.exp
        (cleanLoss sigma lam omega K (f : (Fin d → ℝ) → ℝ) -
          cleanLoss sigma lam omega K (f0 : (Fin d → ℝ) → ℝ)))
        (prior.restrict S) := by
    intro omega
    have hae : ∀ᵐ f : ↥F ∂(prior.restrict S),
        ‖Real.exp
          (cleanLoss sigma lam omega K (f : (Fin d → ℝ) → ℝ) -
            cleanLoss sigma lam omega K (f0 : (Fin d → ℝ) → ℝ))‖ ≤
          Real.exp (Aomega omega) := by
      refine ae_restrict_of_forall_mem hSmeas ?_
      intro f hf
      rw [Real.norm_eq_abs, abs_of_pos (hY_pos f omega)]
      exact hY_bound_on_S omega f hf
    exact Integrable.of_bound (hY_fixed_meas omega).aestronglyMeasurable _
      hae
  have hcoord_lintegral_bound : ∀ f : ↥F, f ∈ S →
      ∫⁻ z : (Fin d → ℝ) × ℝ,
        ENNReal.ofReal
          (Real.exp ((lam / (2 * sigma ^ 2)) *
            (((f : (Fin d → ℝ) → ℝ) z.1 - z.2) ^ 2 -
              (((f0 : (Fin d → ℝ) → ℝ) z.1 - z.2) ^ 2))))
        ∂(observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma) ≤
        ENNReal.ofReal (Real.exp (c * eps ^ 2)) := by
    intro f hf
    let Δ : (Fin d → ℝ) → ℝ := fun x =>
      (f : (Fin d → ℝ) → ℝ) x - (f0 : (Fin d → ℝ) → ℝ) x
    let A : (Fin d → ℝ) → ℝ := fun x =>
      (lam / (2 * sigma ^ 2)) * (Δ x) ^ 2
    let H : (Fin d → ℝ) → ℝ := fun x => -(lam * Δ x / sigma)
    let gcoord : (Fin d → ℝ) × ℝ → ℝ := fun z =>
      Real.exp ((lam / (2 * sigma ^ 2)) *
        (((f : (Fin d → ℝ) → ℝ) z.1 - z.2) ^ 2 -
          (((f0 : (Fin d → ℝ) → ℝ) z.1 - z.2) ^ 2)))
    have hgcoord_cont : Continuous gcoord := by
      have h1 : Continuous fun z : (Fin d → ℝ) × ℝ =>
          (f : (Fin d → ℝ) → ℝ) z.1 - z.2 :=
        ((hcont f).comp continuous_fst).sub continuous_snd
      have h0 : Continuous fun z : (Fin d → ℝ) × ℝ =>
          (f0 : (Fin d → ℝ) → ℝ) z.1 - z.2 :=
        ((hcont f0).comp continuous_fst).sub continuous_snd
      have hdiff : Continuous fun z : (Fin d → ℝ) × ℝ =>
          ((f : (Fin d → ℝ) → ℝ) z.1 - z.2) ^ 2 -
            (((f0 : (Fin d → ℝ) → ℝ) z.1 - z.2) ^ 2) :=
        (h1.pow 2).sub (h0.pow 2)
      exact Real.continuous_exp.comp (continuous_const.mul hdiff)
    have hgcoord_meas : Measurable fun z : (Fin d → ℝ) × ℝ =>
        ENNReal.ofReal (gcoord z) :=
      ENNReal.measurable_ofReal.comp hgcoord_cont.measurable
    let T : (Fin d → ℝ) × ℝ → (Fin d → ℝ) × ℝ := fun p =>
      (p.1, (f0 : (Fin d → ℝ) → ℝ) p.1 + sigma * p.2)
    have hT_meas : Measurable T := by
      refine Measurable.prodMk measurable_fst ?_
      exact ((hcont f0).measurable.comp measurable_fst).add
        (measurable_const.mul measurable_snd)
    have hgauss_int : ∀ h : ℝ,
        Integrable (fun ξ : ℝ => Real.exp (h * ξ))
          (gaussianReal (0 : ℝ) (1 : ℝ≥0)) := by
      intro h
      have hdom : Integrable (fun ξ : ℝ => Real.exp (|h| * |ξ|))
          (gaussianReal (0 : ℝ) (1 : ℝ≥0)) :=
        Statlib.StatFoundation.RandomVariable.Gaussian.integrable_exp_abs_gaussianReal
          (0 : ℝ) (1 : ℝ≥0) |h|
      have hmeas : Measurable fun ξ : ℝ => Real.exp (h * ξ) :=
        Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
      refine Integrable.mono' hdom hmeas.aestronglyMeasurable ?_
      filter_upwards with ξ
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      calc
        h * ξ ≤ |h * ξ| := le_abs_self _
        _ = |h| * |ξ| := abs_mul h ξ
    have hgauss_formula : ∀ h : ℝ,
        ∫ ξ : ℝ, Real.exp (h * ξ) ∂(gaussianReal (0 : ℝ) (1 : ℝ≥0)) =
          Real.exp (h ^ 2 / 2) := by
      intro h
      simpa using
        Statlib.StatFoundation.Statistics.Asymptotic.gaussianReal_integral_exp
          h 1 zero_le_one
    have hpoint : ∀ (x : Fin d → ℝ) (ξ : ℝ),
        gcoord (x, (f0 : (Fin d → ℝ) → ℝ) x + sigma * ξ) =
          Real.exp (A x) * Real.exp (H x * ξ) := by
      intro x ξ
      dsimp only [gcoord, A, H, Δ]
      rw [← Real.exp_add]
      congr 1
      field_simp [ne_of_gt hsigma]
      ring
    have hinner_eq : ∀ x : Fin d → ℝ,
        ∫⁻ ξ : ℝ, ENNReal.ofReal
            (gcoord (x, (f0 : (Fin d → ℝ) → ℝ) x + sigma * ξ))
          ∂(gaussianReal (0 : ℝ) (1 : ℝ≥0)) =
          ENNReal.ofReal (Real.exp (c * (Δ x) ^ 2)) := by
      intro x
      have hint : Integrable
          (fun ξ : ℝ => Real.exp (A x) * Real.exp (H x * ξ))
          (gaussianReal (0 : ℝ) (1 : ℝ≥0)) :=
        (hgauss_int (H x)).const_mul (Real.exp (A x))
      have hnonneg : 0 ≤ᶠ[ae (gaussianReal (0 : ℝ) (1 : ℝ≥0))]
          fun ξ : ℝ => Real.exp (A x) * Real.exp (H x * ξ) :=
        Filter.Eventually.of_forall (fun ξ =>
          mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      have hconv := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnonneg
      calc
        ∫⁻ ξ : ℝ, ENNReal.ofReal
            (gcoord (x, (f0 : (Fin d → ℝ) → ℝ) x + sigma * ξ))
            ∂(gaussianReal (0 : ℝ) (1 : ℝ≥0))
            = ∫⁻ ξ : ℝ, ENNReal.ofReal
              (Real.exp (A x) * Real.exp (H x * ξ))
              ∂(gaussianReal (0 : ℝ) (1 : ℝ≥0)) := by
                apply lintegral_congr
                intro ξ
                rw [hpoint x ξ]
        _ = ENNReal.ofReal
              (∫ ξ : ℝ, Real.exp (A x) * Real.exp (H x * ξ)
                ∂(gaussianReal (0 : ℝ) (1 : ℝ≥0))) := hconv.symm
        _ = ENNReal.ofReal (Real.exp (c * (Δ x) ^ 2)) := by
              congr 1
              rw [MeasureTheory.integral_const_mul, hgauss_formula,
                ← Real.exp_add]
              congr 1
              dsimp only [A, H, Δ, c]
              field_simp [ne_of_gt hsigma]
    calc
      ∫⁻ z : (Fin d → ℝ) × ℝ,
          ENNReal.ofReal
            (Real.exp ((lam / (2 * sigma ^ 2)) *
              (((f : (Fin d → ℝ) → ℝ) z.1 - z.2) ^ 2 -
                (((f0 : (Fin d → ℝ) → ℝ) z.1 - z.2) ^ 2))))
          ∂(observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma)
          = ∫⁻ p : (Fin d → ℝ) × ℝ,
              ENNReal.ofReal (gcoord (T p))
              ∂(P_X.prod (gaussianReal (0 : ℝ) (1 : ℝ≥0))) := by
                dsimp only [observationLaw, T, gcoord]
                rw [lintegral_map hgcoord_meas hT_meas]
      _ = ∫⁻ x : Fin d → ℝ,
            ∫⁻ ξ : ℝ, ENNReal.ofReal
              (gcoord (x, (f0 : (Fin d → ℝ) → ℝ) x + sigma * ξ))
              ∂(gaussianReal (0 : ℝ) (1 : ℝ≥0))
            ∂P_X := by
              rw [lintegral_prod]
              exact (hgcoord_meas.comp hT_meas).aemeasurable
      _ = ∫⁻ x : Fin d → ℝ,
            ENNReal.ofReal (Real.exp (c * (Δ x) ^ 2)) ∂P_X := by
              simp_rw [hinner_eq]
      _ ≤ ∫⁻ _x : Fin d → ℝ,
            ENNReal.ofReal (Real.exp (c * eps ^ 2)) ∂P_X := by
              refine lintegral_mono ?_
              intro x
              apply ENNReal.ofReal_le_ofReal
              apply Real.exp_le_exp.mpr
              have hxle := hdelta_bound f hf x
              have hsq : (Δ x) ^ 2 ≤ eps ^ 2 := by
                calc
                  (Δ x) ^ 2 = |Δ x| ^ 2 := by rw [sq_abs]
                  _ ≤ |eps| ^ 2 := by
                    exact pow_le_pow_left₀ (abs_nonneg _) hxle 2
                  _ = eps ^ 2 := by rw [sq_abs]
              exact mul_le_mul_of_nonneg_left hsq hc_pos.le
      _ = ENNReal.ofReal (Real.exp (c * eps ^ 2)) := by
            simp [lintegral_const]
  let Ycur : ↥F → SampleSpace d n → ℝ := fun f omega => Real.exp
    (cleanLoss sigma lam omega K (f : (Fin d → ℝ) → ℝ) -
      cleanLoss sigma lam omega K (f0 : (Fin d → ℝ) → ℝ))
  haveI hObsLaw : IsProbabilityMeasure
      (observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma) := by
    constructor
    dsimp only [observationLaw]
    have hT : Measurable fun p : (Fin d → ℝ) × ℝ =>
        (p.1, (f0 : (Fin d → ℝ) → ℝ) p.1 + sigma * p.2) :=
      Measurable.prodMk measurable_fst
        (((hcont f0).measurable.comp measurable_fst).add
          (measurable_const.mul measurable_snd))
    rw [Measure.map_apply hT MeasurableSet.univ]
    simp
  haveI hQprob : IsProbabilityMeasure Q := by
    dsimp only [Q, cleanSampleLaw]
    infer_instance
  have hY_lintegral_Q_bound : ∀ f : ↥F, f ∈ S →
      ∫⁻ omega : SampleSpace d n, ENNReal.ofReal (Ycur f omega) ∂Q ≤
        ENNReal.ofReal (Real.exp (c * (K.card : ℝ) * eps ^ 2)) := by
    intro f hf
    let Xi : Fin n → (Fin d → ℝ) × ℝ → ENNReal := fun _ z =>
      ENNReal.ofReal
        (Real.exp ((lam / (2 * sigma ^ 2)) *
          (((f : (Fin d → ℝ) → ℝ) z.1 - z.2) ^ 2 -
            (((f0 : (Fin d → ℝ) → ℝ) z.1 - z.2) ^ 2))))
    have hXi_meas : ∀ i : Fin n, Measurable (Xi i) := by
      intro i
      dsimp only [Xi]
      have h1 : Continuous fun z : (Fin d → ℝ) × ℝ =>
          (f : (Fin d → ℝ) → ℝ) z.1 - z.2 :=
        ((hcont f).comp continuous_fst).sub continuous_snd
      have h0 : Continuous fun z : (Fin d → ℝ) × ℝ =>
          (f0 : (Fin d → ℝ) → ℝ) z.1 - z.2 :=
        ((hcont f0).comp continuous_fst).sub continuous_snd
      have hcont' : Continuous fun z : (Fin d → ℝ) × ℝ =>
          Real.exp ((lam / (2 * sigma ^ 2)) *
            (((f : (Fin d → ℝ) → ℝ) z.1 - z.2) ^ 2 -
              (((f0 : (Fin d → ℝ) → ℝ) z.1 - z.2) ^ 2))) :=
        Real.continuous_exp.comp
          (continuous_const.mul ((h1.pow 2).sub (h0.pow 2)))
      exact ENNReal.measurable_ofReal.comp hcont'.measurable
    have hindep : iIndepFun
        (fun i : Fin n => fun omega : SampleSpace d n => Xi i (omega i)) Q := by
      dsimp only [Q, cleanSampleLaw]
      exact ProbabilityTheory.iIndepFun_pi
        (μ := fun _ : Fin n =>
          observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma)
        (X := Xi) (fun i => (hXi_meas i).aemeasurable)
    have hprod_lin :=
      ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun
        (μ := Q) K (fun (i : Fin n) (omega : SampleSpace d n) => Xi i (omega i))
        hindep (fun i => (hXi_meas i).comp (measurable_pi_apply i))
    have hprod_point : ∀ omega : SampleSpace d n,
        ENNReal.ofReal (Ycur f omega) = ∏ i ∈ K, Xi i (omega i) := by
      intro omega
      have hreal : Ycur f omega =
          ∏ i ∈ K, Real.exp ((lam / (2 * sigma ^ 2)) *
            (((f : (Fin d → ℝ) → ℝ) (omega i).1 - (omega i).2) ^ 2 -
              (((f0 : (Fin d → ℝ) → ℝ) (omega i).1 - (omega i).2) ^ 2))) := by
        dsimp only [Ycur, cleanLoss]
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Real.exp_sum]
      calc
        ENNReal.ofReal (Ycur f omega)
            = ENNReal.ofReal
              (∏ i ∈ K, Real.exp ((lam / (2 * sigma ^ 2)) *
                (((f : (Fin d → ℝ) → ℝ) (omega i).1 - (omega i).2) ^ 2 -
                  (((f0 : (Fin d → ℝ) → ℝ) (omega i).1 - (omega i).2) ^ 2)))) := by
                rw [hreal]
        _ = ∏ i ∈ K, ENNReal.ofReal
              (Real.exp ((lam / (2 * sigma ^ 2)) *
                (((f : (Fin d → ℝ) → ℝ) (omega i).1 - (omega i).2) ^ 2 -
                  (((f0 : (Fin d → ℝ) → ℝ) (omega i).1 - (omega i).2) ^ 2)))) := by
                exact ENNReal.ofReal_prod_of_nonneg
                  (fun i _ => (Real.exp_pos _).le)
        _ = ∏ i ∈ K, Xi i (omega i) := by
                rfl
    have hmarg : ∀ i : Fin n,
        ∫⁻ omega : SampleSpace d n, Xi i (omega i) ∂Q =
          ∫⁻ z : (Fin d → ℝ) × ℝ, Xi i z
            ∂(observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma) := by
      intro i
      have hp := MeasureTheory.measurePreserving_eval
        (fun _ : Fin n => observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma) i
      have h := hp.lintegral_comp (hXi_meas i)
      simpa only [Q, cleanSampleLaw] using h
    calc
      ∫⁻ omega : SampleSpace d n, ENNReal.ofReal (Ycur f omega) ∂Q
          = ∫⁻ omega : SampleSpace d n,
              ∏ i ∈ K, Xi i (omega i) ∂Q := by
                apply lintegral_congr
                intro omega
                exact hprod_point omega
      _ = ∏ i ∈ K, ∫⁻ omega : SampleSpace d n, Xi i (omega i) ∂Q := hprod_lin
      _ = ∏ i ∈ K, ∫⁻ z : (Fin d → ℝ) × ℝ, Xi i z
            ∂(observationLaw P_X (f0 : (Fin d → ℝ) → ℝ) sigma) := by
              refine Finset.prod_congr rfl ?_
              intro i _
              exact hmarg i
      _ ≤ ∏ _i ∈ K, ENNReal.ofReal (Real.exp (c * eps ^ 2)) := by
              refine Finset.prod_le_prod' ?_
              intro i _
              exact hcoord_lintegral_bound f hf
      _ = ENNReal.ofReal (Real.exp (c * (K.card : ℝ) * eps ^ 2)) := by
              rw [Finset.prod_const, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
                ← Real.exp_nat_mul]
              congr 1
              ring
  have hY_cur : StronglyMeasurable (Function.uncurry Ycur) :=
    hY_pair_meas.stronglyMeasurable
  have hN_strong : StronglyMeasurable fun omega : SampleSpace d n =>
      ∫ f : ↥F, Ycur f omega ∂(prior.restrict S) :=
    StronglyMeasurable.integral_prod_left (μ := prior.restrict S) hY_cur
  have hZmeas : Measurable Z := by
    dsimp only [Z, Ycur]
    exact hN_strong.measurable.div_const _
  let N : SampleSpace d n → ℝ := fun omega =>
    ∫ f : ↥F, Ycur f omega ∂(prior.restrict S)
  have hNmeas : Measurable N := by
    dsimp only [N]
    exact hN_strong.measurable
  have hnum_lin : ∀ omega : SampleSpace d n,
      ENNReal.ofReal (N omega) =
        ∫⁻ f : ↥F, ENNReal.ofReal (Ycur f omega) ∂(prior.restrict S) := by
    intro omega
    have h := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (hY_fixed_integrable omega)
      (Filter.Eventually.of_forall (fun f : ↥F => (hY_pos f omega).le))
    simpa only [N, Ycur] using h
  have hpairENN : Measurable fun p : ↥F × SampleSpace d n =>
      ENNReal.ofReal (Ycur p.1 p.2) := by
    simpa only [Ycur] using ENNReal.measurable_ofReal.comp hY_pair_meas
  have hpair_ae : AEMeasurable
      (Function.uncurry fun (f : ↥F) (omega : SampleSpace d n) =>
        ENNReal.ofReal (Ycur f omega))
      ((prior.restrict S).prod Q) := by
    simpa only [Function.uncurry] using hpairENN.aemeasurable
  have hswap :
      ∫⁻ omega : SampleSpace d n,
          (∫⁻ f : ↥F, ENNReal.ofReal (Ycur f omega) ∂(prior.restrict S)) ∂Q =
        ∫⁻ f : ↥F,
          (∫⁻ omega : SampleSpace d n, ENNReal.ofReal (Ycur f omega) ∂Q)
          ∂(prior.restrict S) := by
    exact (MeasureTheory.lintegral_lintegral_swap
      (μ := prior.restrict S) (ν := Q)
      (f := fun (f : ↥F) (omega : SampleSpace d n) =>
        ENNReal.ofReal (Ycur f omega)) hpair_ae).symm
  have hN_lin_eq :
      ∫⁻ omega : SampleSpace d n, ENNReal.ofReal (N omega) ∂Q =
        ∫⁻ f : ↥F,
          (∫⁻ omega : SampleSpace d n, ENNReal.ofReal (Ycur f omega) ∂Q)
          ∂(prior.restrict S) := by
    calc
      ∫⁻ omega : SampleSpace d n, ENNReal.ofReal (N omega) ∂Q
          = ∫⁻ omega : SampleSpace d n,
              (∫⁻ f : ↥F, ENNReal.ofReal (Ycur f omega) ∂(prior.restrict S))
              ∂Q := by
                apply lintegral_congr
                intro omega
                exact hnum_lin omega
      _ = ∫⁻ f : ↥F,
            (∫⁻ omega : SampleSpace d n, ENNReal.ofReal (Ycur f omega) ∂Q)
            ∂(prior.restrict S) := hswap
  let Ccard : ENNReal := ENNReal.ofReal (Real.exp (c * (K.card : ℝ) * eps ^ 2))
  have hCcard_ne_top : Ccard ≠ ⊤ := by
    simpa only [Ccard] using ENNReal.ofReal_ne_top
  have hCcard_lt_top : Ccard < ⊤ := by
    simpa only [Ccard] using ENNReal.ofReal_lt_top
  have hinner_ae : ∀ᵐ f : ↥F ∂(prior.restrict S),
      (∫⁻ omega : SampleSpace d n, ENNReal.ofReal (Ycur f omega) ∂Q) ≤ Ccard := by
    exact ae_restrict_of_forall_mem hSmeas
      (fun f hf => hY_lintegral_Q_bound f hf)
  have hN_lin_le :
      ∫⁻ omega : SampleSpace d n, ENNReal.ofReal (N omega) ∂Q ≤
        Ccard * prior S := by
    rw [hN_lin_eq]
    calc
      ∫⁻ f : ↥F,
          (∫⁻ omega : SampleSpace d n, ENNReal.ofReal (Ycur f omega) ∂Q)
          ∂(prior.restrict S)
          ≤ ∫⁻ _f : ↥F, Ccard ∂(prior.restrict S) :=
            MeasureTheory.lintegral_mono_ae hinner_ae
      _ = Ccard * (prior.restrict S) Set.univ :=
            MeasureTheory.lintegral_const Ccard
      _ = Ccard * prior S := by simp
  have hprior_lt_top : prior S < ⊤ := lt_of_le_of_ne le_top hSne_top
  have hprod_lt_top : Ccard * prior S < ⊤ :=
    ENNReal.mul_lt_top hCcard_lt_top hprior_lt_top
  have hN_lin_top :
      ∫⁻ omega : SampleSpace d n, ENNReal.ofReal (N omega) ∂Q < ⊤ :=
    lt_of_le_of_lt hN_lin_le hprod_lt_top
  have hN_nonneg : ∀ omega : SampleSpace d n, 0 ≤ N omega := by
    intro omega
    exact integral_nonneg (fun f : ↥F => (hY_pos f omega).le)
  have hN_int : Integrable N Q := by
    refine ⟨hNmeas.aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_norm]
    have hnorm_eq :
        (∫⁻ a : SampleSpace d n, ENNReal.ofReal ‖N a‖ ∂Q) =
          ∫⁻ a : SampleSpace d n, ENNReal.ofReal (N a) ∂Q := by
      apply lintegral_congr
      intro a
      rw [Real.norm_eq_abs, abs_of_nonneg (hN_nonneg a)]
    rw [hnorm_eq]
    exact hN_lin_top
  have hN_integral_nonneg : 0 ≤ ∫ omega : SampleSpace d n, N omega ∂Q :=
    integral_nonneg hN_nonneg
  have hN_reallin_eq : ENNReal.ofReal (∫ omega : SampleSpace d n, N omega ∂Q) =
      ∫⁻ omega : SampleSpace d n, ENNReal.ofReal (N omega) ∂Q :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hN_int
      (Filter.Eventually.of_forall hN_nonneg)
  have hN_integral_le_ENN :
      ENNReal.ofReal (∫ omega : SampleSpace d n, N omega ∂Q) ≤
        Ccard * prior S := by
    rw [hN_reallin_eq]
    exact hN_lin_le
  have hprod_ne_top : Ccard * prior S ≠ ⊤ := by
    exact ENNReal.mul_ne_top hCcard_ne_top hSne_top
  have hN_real_bound :
      (∫ omega : SampleSpace d n, N omega ∂Q) ≤
        Real.exp (c * (K.card : ℝ) * eps ^ 2) * (prior S).toReal := by
    have ht := ENNReal.toReal_mono hprod_ne_top hN_integral_le_ENN
    have hleft : (ENNReal.ofReal (∫ omega : SampleSpace d n, N omega ∂Q)).toReal =
        ∫ omega : SampleSpace d n, N omega ∂Q :=
      ENNReal.toReal_ofReal hN_integral_nonneg
    have hright : (Ccard * prior S).toReal =
        Real.exp (c * (K.card : ℝ) * eps ^ 2) * (prior S).toReal := by
      rw [ENNReal.toReal_mul]
      congr 1
      simp only [Ccard]
      exact ENNReal.toReal_ofReal (Real.exp_pos _).le
    rwa [hleft, hright] at ht
  have hZ_int : Integrable Z Q := by
    have h := hN_int.mul_const ((prior S).toReal)⁻¹
    simpa only [Z, N, div_eq_mul_inv] using h
  have hZ_integral : ∫ omega : SampleSpace d n, Z omega ∂Q =
      (∫ omega : SampleSpace d n, N omega ∂Q) / (prior S).toReal := by
    simpa only [Z, N] using
      (MeasureTheory.integral_div (μ := Q) (f := N) ((prior S).toReal))
  have hZ_integral_bound :
      ∫ omega : SampleSpace d n, Z omega ∂Q ≤
        Real.exp (c * (K.card : ℝ) * eps ^ 2) := by
    rw [hZ_integral]
    exact (div_le_iff₀ hSreal_pos).mpr hN_real_bound
  have hcard_le : (K.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by
      have h := Finset.card_le_univ K
      simpa using h : K.card ≤ n)
  have hsecond_exp :
      Real.exp (c * (K.card : ℝ) * eps ^ 2) ≤
        Real.exp (c * (n : ℝ) * eps ^ 2) := by
    apply Real.exp_le_exp.mpr
    have h1 : c * (K.card : ℝ) ≤ c * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hcard_le hc_pos.le
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg eps)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hZmeas
  · intro omega
    dsimp only [Z]
    exact div_nonneg
      (integral_nonneg (fun f : ↥F =>
        (Real.exp_pos (cleanLoss sigma lam omega K (f : (Fin d → ℝ) → ℝ) -
          cleanLoss sigma lam omega K (f0 : (Fin d → ℝ) → ℝ))).le))
      hSreal_pos.le
  · exact hZ_int
  · exact ⟨by simpa only [c] using hZ_integral_bound, by simpa only [c] using hsecond_exp⟩
  /- @proof-region region.target-node.session.bcd6491a3e3be8ee end -/

end

end Statlib.Imported

