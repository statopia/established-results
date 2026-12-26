import Lean
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Vocabulary
import ProverJobs.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Base

namespace PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_b5b8bef8_3fe3_4caf_8845_694f7d1ae946.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem p_ge_two_remainder_integral_bound_628710c4 : ∀ {d : ℕ} (hd : 0 < d)
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    (ν : Measure 𝒳) [IsProbabilityMeasure ν]
    (p : ℝ) (hp : 2 ≤ p)
    (a : ℝ) (ha : 0 ≤ a)
    (L : ℝ) (hL : 0 < L)
    (γ : ℝ) (hγ : 0 < γ)
    (Z : 𝒳 → Vec d)
    (hZ_meas : Measurable Z)
    (hZ_moment : Integrable (fun x : 𝒳 => ‖Z x‖ ^ p) ν ∧
      ∫ x : 𝒳, ‖Z x‖ ^ p ∂ν ≤ (L * a) ^ p),
    (∀ x : 𝒳,
      0 ≤ (a + γ * ‖Z x‖) ^ p - a ^ p - p * a ^ (p - 1) * (γ * ‖Z x‖)) ∧
    Measurable (fun x : 𝒳 =>
      (a + γ * ‖Z x‖) ^ p - a ^ p - p * a ^ (p - 1) * (γ * ‖Z x‖)) ∧
    Integrable (fun x : 𝒳 =>
      (a + γ * ‖Z x‖) ^ p - a ^ p - p * a ^ (p - 1) * (γ * ‖Z x‖)) ν ∧
    ∫ x : 𝒳,
        ((a + γ * ‖Z x‖) ^ p - a ^ p - p * a ^ (p - 1) * (γ * ‖Z x‖)) ∂ν
      ≤ a ^ p * ((1 + γ * L) ^ p - 1 - p * γ * L) := by
  /- @proof-region region.target-node.session.904825b99766605a begin -/
  intro d hd 𝒳 _ ν _ p hp a ha L hL γ hγ Z hZ_meas hZ_moment
  have hnorm : Measurable (fun x : 𝒳 => ‖Z x‖) :=
    continuous_norm.measurable.comp hZ_meas
  have hpow_meas : Measurable (fun x : 𝒳 => (a + γ * ‖Z x‖) ^ p) := by
    measurability
  have hR_nonneg : ∀ x : 𝒳,
      0 ≤ (a + γ * ‖Z x‖) ^ p - a ^ p - p * a ^ (p - 1) * (γ * ‖Z x‖) := by
    intro x
    set b : ℝ := γ * ‖Z x‖ with hbdef
    have hb0 : 0 ≤ b := mul_nonneg (le_of_lt hγ) (norm_nonneg _)
    by_cases hb : b = 0
    · simp [hb]
    · have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
      have h1p : (1 : ℝ) ≤ p := by linarith
      have hderiv : HasDerivAt (fun u : ℝ => u ^ p) (p * a ^ (p - 1)) a :=
        Real.hasDerivAt_rpow_const (Or.inr h1p)
      have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ => u ^ p) :=
        convexOn_rpow h1p
      have hslope := hconv.le_slope_of_hasDerivAt (x := a) (y := a + b)
        (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (by linarith [ha, hb0])) (by linarith) hderiv
      rw [slope_def_field, show a + b - a = b by ring] at hslope
      have hmul := (le_div_iff₀ hbpos).mp hslope
      rw [hbdef] at hmul
      linarith
  have hR_meas : Measurable (fun x : 𝒳 =>
      (a + γ * ‖Z x‖) ^ p - a ^ p - p * a ^ (p - 1) * (γ * ‖Z x‖)) := by
    measurability
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hCp : (0 : ℝ) ≤ (2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
  have hγp : 0 ≤ γ ^ p := Real.rpow_nonneg (le_of_lt hγ) p
  have hmajor : Integrable (fun x : 𝒳 =>
      (2 : ℝ) ^ p * a ^ p + ((2 : ℝ) ^ p * γ ^ p) * ‖Z x‖ ^ p) ν := by
    have hconst : Integrable (fun _ : 𝒳 => (2 : ℝ) ^ p * a ^ p) ν := integrable_const _
    have hvar : Integrable (fun x : 𝒳 =>
        ((2 : ℝ) ^ p * γ ^ p) * ‖Z x‖ ^ p) ν :=
      hZ_moment.1.const_mul ((2 : ℝ) ^ p * γ ^ p)
    exact hconst.add hvar
  have hpow_int : Integrable (fun x : 𝒳 => (a + γ * ‖Z x‖) ^ p) ν := by
    apply Integrable.mono' hmajor hpow_meas.aestronglyMeasurable
    filter_upwards with x
    have hq0 : 0 ≤ γ * ‖Z x‖ := mul_nonneg (le_of_lt hγ) (norm_nonneg _)
    have hbase0 : 0 ≤ a + γ * ‖Z x‖ := by linarith
    have hfirst0 : 0 ≤ (2 : ℝ) ^ p * a ^ p :=
      mul_nonneg hCp (Real.rpow_nonneg ha p)
    have hvar0 : 0 ≤ ((2 : ℝ) ^ p * γ ^ p) * ‖Z x‖ ^ p :=
      mul_nonneg (mul_nonneg hCp hγp) (Real.rpow_nonneg (norm_nonneg _) p)
    have hbnd : (a + γ * ‖Z x‖) ^ p ≤
        (2 : ℝ) ^ p * a ^ p + ((2 : ℝ) ^ p * γ ^ p) * ‖Z x‖ ^ p := by
      by_cases hle : a ≤ γ * ‖Z x‖
      · have hsum : a + γ * ‖Z x‖ ≤ 2 * (γ * ‖Z x‖) := by linarith
        have hle1 := Real.rpow_le_rpow hbase0 hsum hp0
        have hmul1 : (2 * (γ * ‖Z x‖)) ^ p =
            (2 : ℝ) ^ p * (γ * ‖Z x‖) ^ p :=
          Real.mul_rpow (by norm_num) hq0
        have hmul2 : (γ * ‖Z x‖) ^ p = γ ^ p * ‖Z x‖ ^ p :=
          Real.mul_rpow (le_of_lt hγ) (norm_nonneg _)
        have hle2 : (a + γ * ‖Z x‖) ^ p ≤
            ((2 : ℝ) ^ p * γ ^ p) * ‖Z x‖ ^ p := by
          calc
            (a + γ * ‖Z x‖) ^ p ≤ (2 * (γ * ‖Z x‖)) ^ p := hle1
            _ = (2 : ℝ) ^ p * (γ * ‖Z x‖) ^ p := hmul1
            _ = (2 : ℝ) ^ p * (γ ^ p * ‖Z x‖ ^ p) := by rw [hmul2]
            _ = ((2 : ℝ) ^ p * γ ^ p) * ‖Z x‖ ^ p := by ring
        linarith
      · have hqa : γ * ‖Z x‖ ≤ a := le_of_not_ge hle
        have hsum : a + γ * ‖Z x‖ ≤ 2 * a := by linarith
        have hle1 := Real.rpow_le_rpow hbase0 hsum hp0
        have hmul1 : (2 * a) ^ p = (2 : ℝ) ^ p * a ^ p :=
          Real.mul_rpow (by norm_num) ha
        have hle2 : (a + γ * ‖Z x‖) ^ p ≤ (2 : ℝ) ^ p * a ^ p := by
          calc
            (a + γ * ‖Z x‖) ^ p ≤ (2 * a) ^ p := hle1
            _ = (2 : ℝ) ^ p * a ^ p := hmul1
        linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hbase0 p)]
    exact hbnd
  have hR_upper : ∀ x : 𝒳,
      (a + γ * ‖Z x‖) ^ p - a ^ p - p * a ^ (p - 1) * (γ * ‖Z x‖)
        ≤ (a + γ * ‖Z x‖) ^ p := by
    intro x
    have hap0 : 0 ≤ a ^ p := Real.rpow_nonneg ha p
    have htip0 : 0 ≤ p * a ^ (p - 1) * (γ * ‖Z x‖) :=
      mul_nonneg (mul_nonneg hp0 (Real.rpow_nonneg ha (p - 1)))
        (mul_nonneg (le_of_lt hγ) (norm_nonneg _))
    linarith
  have hR_int : Integrable (fun x : 𝒳 =>
      (a + γ * ‖Z x‖) ^ p - a ^ p - p * a ^ (p - 1) * (γ * ‖Z x‖)) ν := by
    exact integrable_of_le_of_le hR_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hR_nonneg)
      (Filter.Eventually.of_forall hR_upper)
      (integrable_const (0 : ℝ)) hpow_int
  refine ⟨hR_nonneg, hR_meas, hR_int, ?_⟩
  · by_cases ha0 : a = 0
    · subst a
      have hpne : p ≠ 0 := by linarith
      have hpm1ne : p - 1 ≠ 0 := by linarith
      have hRzero : ∫ x : 𝒳,
          ((0 + γ * ‖Z x‖) ^ p - 0 ^ p - p * 0 ^ (p - 1) * (γ * ‖Z x‖)) ∂ν
            = ∫ x : 𝒳, (γ * ‖Z x‖) ^ p ∂ν := by
        apply integral_congr_ae
        filter_upwards with x
        rw [Real.zero_rpow hpne, Real.zero_rpow hpm1ne]
        ring
      rw [hRzero]
      have hEq : ∫ x : 𝒳, (γ * ‖Z x‖) ^ p ∂ν
          = γ ^ p * ∫ x : 𝒳, ‖Z x‖ ^ p ∂ν := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        exact Real.mul_rpow (le_of_lt hγ) (norm_nonneg _)
      rw [hEq]
      have hγp0 : 0 ≤ γ ^ p := Real.rpow_nonneg (le_of_lt hγ) p
      have hmom0 : ∫ x : 𝒳, ‖Z x‖ ^ p ∂ν ≤ 0 := by
        simpa [Real.zero_rpow hpne] using hZ_moment.2
      have hprod : γ ^ p * ∫ x : 𝒳, ‖Z x‖ ^ p ∂ν ≤ 0 := by
        simpa using mul_le_mul_of_nonneg_left hmom0 hγp0
      simpa [Real.zero_rpow hpne, Real.zero_rpow hpm1ne] using hprod
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      let g : ℝ → ℝ := fun u => (1 + u ^ (1 / p)) ^ p - 1 - p * u ^ (1 / p)
      let f : 𝒳 → ℝ := fun x => (γ * ‖Z x‖) ^ p / a ^ p
      have hf_nonneg : ∀ x : 𝒳, 0 ≤ f x := by
        intro x
        exact div_nonneg
          (Real.rpow_nonneg (mul_nonneg (le_of_lt hγ) (norm_nonneg _)) p)
          (Real.rpow_nonneg ha p)
      have hf_eq : f = fun x : 𝒳 => (γ ^ p / a ^ p) * ‖Z x‖ ^ p := by
        funext x
        simp only [f]
        rw [Real.mul_rpow (le_of_lt hγ) (norm_nonneg _)]
        ring
      have hf_int : Integrable f ν := by
        rw [hf_eq]
        exact hZ_moment.1.const_mul (γ ^ p / a ^ p)
      have hR_eq : ∀ x : 𝒳,
          (a + γ * ‖Z x‖) ^ p - a ^ p - p * a ^ (p - 1) * (γ * ‖Z x‖)
            = a ^ p * g (f x) := by
        intro x
        set q : ℝ := γ * ‖Z x‖ with hq
        have hq0 : 0 ≤ q := by
          rw [hq]
          exact mul_nonneg (le_of_lt hγ) (norm_nonneg _)
        have hpne : p ≠ 0 := by linarith
        have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos hapos p
        have hfx_div : f x = q ^ p / a ^ p := by
          simp only [f, hq]
        have hfx : f x = (q / a) ^ p := by
          rw [hfx_div, Real.div_rpow hq0 ha p]
        have hf_root : (f x) ^ (1 / p) = q / a := by
          rw [hfx]
          rw [← Real.rpow_mul (div_nonneg hq0 ha) p (1 / p)]
          have hmul : p * (1 / p) = 1 := by
            field_simp [hpne]
          rw [hmul, Real.rpow_one]
        have hbase_eq : 1 + q / a = (a + q) / a := by
          field_simp [ne_of_gt hapos]
        have hpow_eq : (1 + (f x) ^ (1 / p)) ^ p = (a + q) ^ p / a ^ p := by
          rw [hf_root, hbase_eq]
          exact Real.div_rpow (by linarith [ha, hq0]) ha p
        have hg_eval_x : g (f x) = (a + q) ^ p / a ^ p - 1 - p * (q / a) := by
          simp only [g]
          rw [hpow_eq, hf_root]
        rw [hg_eval_x]
        have hsubpow : a ^ (p - 1) = a ^ p / a := by
          rw [Real.rpow_sub hapos p 1, Real.rpow_one]
        rw [hsubpow]
        field_simp [ne_of_gt hapos, ne_of_gt hap_pos]
      have hgf_int : Integrable (fun x : 𝒳 => g (f x)) ν := by
        have hap_pos0 : 0 < a ^ p := Real.rpow_pos_of_pos hapos p
        have hEq : (fun x : 𝒳 => g (f x)) = fun x : 𝒳 =>
            (a ^ p)⁻¹ *
              ((a + γ * ‖Z x‖) ^ p - a ^ p - p * a ^ (p - 1) * (γ * ‖Z x‖)) := by
          funext x
          rw [hR_eq x]
          field_simp [ne_of_gt hap_pos0]
        rw [hEq]
        exact hR_int.const_mul ((a ^ p)⁻¹)
      have hg_cont : ContinuousOn g (Set.Ici (0 : ℝ)) := by
        have hppos : 0 < p := by linarith
        have hinv0 : 0 ≤ 1 / p := div_nonneg zero_le_one (le_of_lt hppos)
        have hroot_cont : ContinuousOn (fun u : ℝ => u ^ (1 / p)) (Set.Ici (0 : ℝ)) :=
          continuousOn_id.rpow_const (fun u _ => Or.inr hinv0)
        have hbase_cont : ContinuousOn (fun u : ℝ => 1 + u ^ (1 / p)) (Set.Ici (0 : ℝ)) :=
          continuousOn_const.add hroot_cont
        have hbase_ne : ∀ u ∈ Set.Ici (0 : ℝ), 1 + u ^ (1 / p) ≠ 0 := by
          intro u hu
          have hu0 : 0 ≤ u := hu
          have hroot0 : 0 ≤ u ^ (1 / p) := Real.rpow_nonneg hu0 _
          linarith
        have hpow_cont : ContinuousOn (fun u : ℝ => (1 + u ^ (1 / p)) ^ p)
            (Set.Ici (0 : ℝ)) :=
          hbase_cont.rpow_const (fun u hu => Or.inl (hbase_ne u hu))
        have hlin_cont : ContinuousOn (fun u : ℝ => p * u ^ (1 / p)) (Set.Ici (0 : ℝ)) :=
          continuousOn_const.mul hroot_cont
        have hres : ContinuousOn
            (fun u : ℝ => (1 + u ^ (1 / p)) ^ p - 1 - p * u ^ (1 / p))
            (Set.Ici (0 : ℝ)) :=
          (hpow_cont.sub continuousOn_const).sub hlin_cont
        simpa [g] using hres
      have hg_concave : ConcaveOn ℝ (Set.Ici (0 : ℝ)) g := by
        let hfun : ℝ → ℝ := fun u => u ^ (1 / p - 1) * ((1 + u ^ (1 / p)) ^ (p - 1) - 1)
        let hfun' : ℝ → ℝ := fun u =>
          (1 / p - 1) * u ^ (1 / p - 2) * ((1 + u ^ (1 / p)) ^ (p - 1) - 1)
            + u ^ (1 / p - 1) *
              ((p - 1) * (1 + u ^ (1 / p)) ^ (p - 2) * ((1 / p) * u ^ (1 / p - 1)))
        have hg_hasDeriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt g (hfun u) u := by
          intro u hu
          have hu0 : 0 < u := hu
          have hpne : p ≠ 0 := by linarith
          have hroot : HasDerivAt (fun z : ℝ => z ^ (1 / p))
              ((1 / p) * u ^ (1 / p - 1)) u :=
            Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu0))
          have hbase : HasDerivAt (fun z : ℝ => 1 + z ^ (1 / p))
              ((1 / p) * u ^ (1 / p - 1)) u :=
            hroot.const_add 1
          have hpow : HasDerivAt (fun z : ℝ => (1 + z ^ (1 / p)) ^ p)
              (((1 / p) * u ^ (1 / p - 1)) * p * (1 + u ^ (1 / p)) ^ (p - 1)) u :=
            hbase.rpow_const (Or.inr hp1)
          have hlin : HasDerivAt (fun z : ℝ => p * z ^ (1 / p))
              (p * ((1 / p) * u ^ (1 / p - 1))) u :=
            hroot.const_mul p
          have hraw : HasDerivAt
              (fun z : ℝ => (1 + z ^ (1 / p)) ^ p - 1 - p * z ^ (1 / p))
              ((((1 / p) * u ^ (1 / p - 1)) * p * (1 + u ^ (1 / p)) ^ (p - 1))
                - p * ((1 / p) * u ^ (1 / p - 1))) u :=
            (hpow.sub_const 1).sub hlin
          convert hraw using 1
          simp only [hfun]
          field_simp [hpne]
        have hhfun_hasDeriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt hfun (hfun' u) u := by
          intro u hu
          have hu0 : 0 < u := hu
          have hA : HasDerivAt (fun z : ℝ => z ^ (1 / p - 1))
              ((1 / p - 1) * u ^ (1 / p - 2)) u := by
            convert Real.hasDerivAt_rpow_const (x := u) (p := 1 / p - 1)
              (Or.inl (ne_of_gt hu0)) using 1
            congr 1
            ring
          have hroot : HasDerivAt (fun z : ℝ => z ^ (1 / p))
              ((1 / p) * u ^ (1 / p - 1)) u :=
            Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu0))
          have hbase : HasDerivAt (fun z : ℝ => 1 + z ^ (1 / p))
              ((1 / p) * u ^ (1 / p - 1)) u :=
            hroot.const_add 1
          have hBpow : HasDerivAt (fun z : ℝ => (1 + z ^ (1 / p)) ^ (p - 1))
              (((1 / p) * u ^ (1 / p - 1)) * (p - 1) *
                (1 + u ^ (1 / p)) ^ (p - 2)) u := by
            convert hbase.rpow_const (Or.inr (by linarith : (1 : ℝ) ≤ p - 1)) using 1
            congr 1
            ring
          have hB : HasDerivAt (fun z : ℝ => (1 + z ^ (1 / p)) ^ (p - 1) - 1)
              (((1 / p) * u ^ (1 / p - 1)) * (p - 1) *
                (1 + u ^ (1 / p)) ^ (p - 2)) u :=
            hBpow.sub_const 1
          have hprod := hA.mul hB
          change HasDerivAt
            (fun z : ℝ => z ^ (1 / p - 1) * ((1 + z ^ (1 / p)) ^ (p - 1) - 1))
            (hfun' u) u
          convert hprod using 1
          simp only [hfun']
          ring
        have hderiv_nonpos : ∀ u ∈ Set.Ioi (0 : ℝ), hfun' u ≤ 0 := by
          intro u hu
          have hu0 : 0 < u := hu
          have hpne : p ≠ 0 := by linarith
          set t : ℝ := u ^ (1 / p) with ht
          set s : ℝ := 1 + t with hs
          set A1 : ℝ := u ^ (1 / p - 1) with hA1
          set A2 : ℝ := u ^ (1 / p - 2) with hA2
          set S2 : ℝ := s ^ (p - 2) with hS2
          have ht0 : 0 ≤ t := by
            rw [ht]
            exact Real.rpow_nonneg (le_of_lt hu0) _
          have hspos : 0 < s := by
            rw [hs]
            linarith
          have hA12 : A1 * A1 = A2 * t := by
            calc
              A1 * A1 = u ^ (1 / p - 1) * u ^ (1 / p - 1) := by rw [hA1]
              _ = u ^ ((1 / p - 1) + (1 / p - 1)) := by
                rw [← Real.rpow_add hu0]
              _ = u ^ ((1 / p - 2) + (1 / p)) := by
                congr 1
                ring
              _ = u ^ (1 / p - 2) * u ^ (1 / p) := by rw [Real.rpow_add hu0]
              _ = A2 * t := by rw [hA2, ht]
          have hS1 : s ^ (p - 1) = S2 * s := by
            calc
              s ^ (p - 1) = s ^ ((p - 2) + 1) := by
                congr 1
                ring
              _ = s ^ (p - 2) * s ^ (1 : ℝ) := by rw [Real.rpow_add hspos]
              _ = S2 * s := by rw [Real.rpow_one, ← hS2]
          have hS2pos : 0 < S2 := by
            rw [hS2]
            exact Real.rpow_pos_of_pos hspos _
          have hS2ne : S2 ≠ 0 := ne_of_gt hS2pos
          have hfactor : hfun' u =
              (p - 1) * (1 / p) * A2 * S2 * (s ^ (-(p - 2)) - 1) := by
            simp only [hfun']
            rw [← ht, ← hs, ← hA1, ← hA2, ← hS2]
            rw [show 1 / p - 1 = -((p - 1) * (1 / p)) by
              field_simp [hpne]
              ring]
            rw [hS1]
            rw [Real.rpow_neg (le_of_lt hspos) (p - 2), ← hS2]
            ring_nf
            rw [show A1 ^ 2 = A2 * t by rw [sq, hA12]]
            rw [hs]
            field_simp [hS2ne]
            ring
          have hαpos : 0 < 1 / p := one_div_pos.mpr (by linarith)
          have hpm1 : 0 ≤ p - 1 := by linarith
          have hA2pos : 0 < A2 := by
            rw [hA2]
            exact Real.rpow_pos_of_pos hu0 _
          have hC0 : 0 ≤ (p - 1) * (1 / p) * A2 * S2 :=
            mul_nonneg (mul_nonneg (mul_nonneg hpm1 (le_of_lt hαpos)) (le_of_lt hA2pos))
              (le_of_lt hS2pos)
          have hsge1 : 1 ≤ s := by
            rw [hs]
            linarith
          have hexp : -(p - 2) ≤ 0 := by linarith
          have hsinvle : s ^ (-(p - 2)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hsge1 hexp
          have hdiffle : s ^ (-(p - 2)) - 1 ≤ 0 := by linarith
          have hmul := mul_le_mul_of_nonneg_left hdiffle hC0
          rw [hfactor]
          simpa using hmul
        have hdiff_g : DifferentiableOn ℝ g (Set.Ioi (0 : ℝ)) := by
          intro u hu
          exact (hg_hasDeriv u hu).differentiableAt.differentiableWithinAt
        have hdiff_deriv : DifferentiableOn ℝ (deriv g) (Set.Ioi (0 : ℝ)) := by
          intro u hu
          have heq : deriv g =ᶠ[𝓝 u] hfun := by
            filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
            exact (hg_hasDeriv v hv).deriv
          exact ((hhfun_hasDeriv u hu).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
        have hsecond : ∀ u ∈ Set.Ioi (0 : ℝ), deriv^[2] g u ≤ 0 := by
          intro u hu
          have heq : deriv g =ᶠ[𝓝 u] hfun := by
            filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
            exact (hg_hasDeriv v hv).deriv
          have hd := (hhfun_hasDeriv u hu).congr_of_eventuallyEq heq
          change deriv (deriv g) u ≤ 0
          rw [hd.deriv]
          exact hderiv_nonpos u hu
        exact concaveOn_of_deriv2_nonpos (convex_Ici (0 : ℝ)) hg_cont
          (by simpa [interior_Ici] using hdiff_g)
          (by simpa [interior_Ici] using hdiff_deriv)
          (by simpa [interior_Ici] using hsecond)
      have hg_mono : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → g u ≤ g v := by
        intro u v hu huv
        have hppos : 0 < p := by linarith
        have hinv0 : 0 ≤ 1 / p := div_nonneg zero_le_one (le_of_lt hppos)
        let t1 : ℝ := u ^ (1 / p)
        let t2 : ℝ := v ^ (1 / p)
        have hv0 : 0 ≤ v := le_trans hu huv
        have ht1 : 0 ≤ t1 := Real.rpow_nonneg hu _
        have ht2 : 0 ≤ t2 := Real.rpow_nonneg hv0 _
        have htle : t1 ≤ t2 := Real.rpow_le_rpow hu huv hinv0
        have hphi : (1 + t1) ^ p - 1 - p * t1 ≤
            (1 + t2) ^ p - 1 - p * t2 := by
          by_cases heq : t1 = t2
          · simp [heq]
          · have htlt : t1 < t2 := lt_of_le_of_ne htle heq
            let x1 : ℝ := 1 + t1
            let x2 : ℝ := 1 + t2
            have hx10 : 0 ≤ x1 := by simp [x1]; linarith
            have hx20 : 0 ≤ x2 := by simp [x2]; linarith
            have hxlt : x1 < x2 := by simp [x1, x2]; linarith
            have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun z : ℝ => z ^ p) :=
              convexOn_rpow hp1
            have hderiv : HasDerivAt (fun z : ℝ => z ^ p) (p * x1 ^ (p - 1)) x1 :=
              Real.hasDerivAt_rpow_const (Or.inr hp1)
            have hslope := hconv.le_slope_of_hasDerivAt (x := x1) (y := x2)
              (Set.mem_Ici.mpr hx10) (Set.mem_Ici.mpr hx20) hxlt hderiv
            have hdx : x2 - x1 = t2 - t1 := by simp [x1, x2]
            have hdxpos : 0 < t2 - t1 := by linarith
            rw [slope_def_field, hdx] at hslope
            have hmul := (le_div_iff₀ hdxpos).mp hslope
            have hx1ge1 : 1 ≤ x1 := by simp [x1]; linarith
            have hpm1 : 0 ≤ p - 1 := by linarith
            have hx1pow : 1 ≤ x1 ^ (p - 1) := by
              have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hx1ge1 hpm1
              simpa using h
            have hp_le : p ≤ p * x1 ^ (p - 1) := by
              nlinarith [hppos, hx1pow]
            have hstep1 : p * (t2 - t1) ≤ (p * x1 ^ (p - 1)) * (t2 - t1) :=
              mul_le_mul_of_nonneg_right hp_le (by linarith)
            have hstep2 : p * (t2 - t1) ≤ x2 ^ p - x1 ^ p :=
              le_trans hstep1 hmul
            have hdiff : (1 + t2) ^ p - (1 + t1) ^ p ≥ p * (t2 - t1) := by
              simpa [x1, x2] using hstep2
            linarith
        simpa [g, t1, t2] using hphi
      have hf_int_eq : ∫ x : 𝒳, f x ∂ν
          = (γ ^ p / a ^ p) * ∫ x : 𝒳, ‖Z x‖ ^ p ∂ν := by
        rw [hf_eq]
        exact integral_const_mul _ _
      have hγp0 : 0 ≤ γ ^ p := Real.rpow_nonneg (le_of_lt hγ) p
      have hap0 : 0 ≤ a ^ p := Real.rpow_nonneg ha p
      have hf_mean_nonneg : 0 ≤ ∫ x : 𝒳, f x ∂ν := by
        rw [hf_int_eq]
        exact mul_nonneg (div_nonneg hγp0 hap0)
          (integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) p))
      have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos hapos p
      have hmean_le : ∫ x : 𝒳, f x ∂ν ≤ (γ * L) ^ p := by
        rw [hf_int_eq]
        have hcoef0 : 0 ≤ γ ^ p / a ^ p := div_nonneg hγp0 hap0
        have hmul := mul_le_mul_of_nonneg_left hZ_moment.2 hcoef0
        calc
          (γ ^ p / a ^ p) * ∫ x : 𝒳, ‖Z x‖ ^ p ∂ν
              ≤ (γ ^ p / a ^ p) * (L * a) ^ p := hmul
          _ = (γ ^ p / a ^ p) * (L ^ p * a ^ p) := by
            rw [Real.mul_rpow (le_of_lt hL) ha]
          _ = γ ^ p * L ^ p := by
            field_simp [ne_of_gt hap_pos]
          _ = (γ * L) ^ p := (Real.mul_rpow (le_of_lt hγ) (le_of_lt hL)).symm
      have hJ := hg_concave.le_map_integral hg_cont isClosed_Ici
        (Filter.Eventually.of_forall fun x => Set.mem_Ici.mpr (hf_nonneg x))
        hf_int hgf_int
      have hJ2 : ∫ x : 𝒳, g (f x) ∂ν
          ≤ (1 + γ * L) ^ p - 1 - p * γ * L := by
        refine le_trans hJ ?_
        have hmono := hg_mono hf_mean_nonneg hmean_le
        have hbase : 0 ≤ γ * L := mul_nonneg (le_of_lt hγ) (le_of_lt hL)
        have hpne : p ≠ 0 := by linarith
        have hroot : ((γ * L) ^ p) ^ (1 / p) = γ * L := by
          rw [← Real.rpow_mul hbase p (1 / p)]
          have hmul : p * (1 / p) = 1 := by
            field_simp [hpne]
          rw [hmul, Real.rpow_one]
        have hg_eval : g ((γ * L) ^ p) =
            (1 + γ * L) ^ p - 1 - p * (γ * L) := by
          simp only [g, hroot]
        simpa [hg_eval, mul_assoc] using hmono
      have hIntegral_eq : ∫ x : 𝒳,
          ((a + γ * ‖Z x‖) ^ p - a ^ p - p * a ^ (p - 1) * (γ * ‖Z x‖)) ∂ν
            = a ^ p * ∫ x : 𝒳, g (f x) ∂ν := by
        have hpoint : (fun x : 𝒳 =>
            (a + γ * ‖Z x‖) ^ p - a ^ p - p * a ^ (p - 1) * (γ * ‖Z x‖))
              = fun x : 𝒳 => a ^ p * g (f x) := funext hR_eq
        rw [hpoint, integral_const_mul]
      rw [hIntegral_eq]
      exact mul_le_mul_of_nonneg_left hJ2 hap0
  /- @proof-region region.target-node.session.904825b99766605a end -/

end Statlib.Imported

