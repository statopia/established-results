import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base

namespace PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem uniform_interval_chernoff_a0fd43ef : ∀ {Omega : Type*} [MeasurableSpace Omega]
    (P : ProbabilityMeasure Omega)
    (X : (n : ℕ) → Fin n → Omega → ℝ)
    (hXMeas : ∀ (n : ℕ) (i : Fin n), Measurable (X n i))
    (hXIndep : ∀ n : ℕ, 0 < n → iIndepFun (X n) (P : Measure Omega))
    (c : ℕ → ℝ)
    (hcPos : ∀ n : ℕ, 0 < n → 0 < c n)
    (hcRate : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ (3 : ℕ) / c n)
      atTop (𝓝 0))
    (T : (n : ℕ) → Set (Fin n × Fin n))
    (hT : ∀ (n : ℕ) (i j : Fin n), 0 < n → (i, j) ∈ T n →
      i ≤ j ∧ c n ≤ ((j.val - i.val + 1 : ℕ) : ℝ) / (n : ℝ))
    (b : ℝ) (hb : 0 < b)
    (hMgf : ∀ (n : ℕ) (i j l : Fin n) (t : ℝ),
      0 < n → (i, j) ∈ T n → i ≤ l → l ≤ j → |t| ≤ b →
      Integrable (fun w : Omega => Real.exp (t * X n l w)) (P : Measure Omega) ∧
      (∫ w, Real.exp (t * X n l w) ∂(P : Measure Omega)) ≤ Real.exp (t ^ (2 : ℕ))),
    let E : ℕ → Set Omega := fun n : ℕ =>
      if n = 0 then ∅ else
        {w : Omega | ∃ i j : Fin n, (i, j) ∈ T n ∧
          4 * Real.sqrt (Real.log (n : ℝ)) * Real.sqrt ((j.val - i.val + 1 : ℕ) : ℝ) <
            |(Finset.Icc i j).sum (fun l : Fin n => X n l w)|}
    (∀ n : ℕ, MeasurableSet (E n)) ∧
      Tendsto (fun n : ℕ => (P : Measure Omega) (E n)) atTop (𝓝 (0 : ℝ≥0∞)) ∧
      (∀ᶠ n : ℕ in atTop,
        (P : Measure Omega) (E n) ≤ (2 : ℝ≥0∞) / (n : ℝ≥0∞) ^ (2 : ℕ)) := by
  /- @proof-region region.target-node.session.7b4ccc4f0656b8a2 begin -/
  classical
  intro Omega _ P X hXMeas hXIndep c hcPos hcRate T hT b hb hMgf
  dsimp only
  let μ : Measure Omega := P
  let S (n : ℕ) (p : Fin n × Fin n) (w : Omega) : ℝ :=
    ∑ l ∈ Finset.Icc p.1 p.2, X n l w
  let H (n : ℕ) (p : Fin n × Fin n) : ℝ :=
    4 * Real.sqrt (Real.log (n : ℝ)) * Real.sqrt ((p.2.val - p.1.val + 1 : ℕ) : ℝ)
  let A (n : ℕ) (p : Fin n × Fin n) : Set Omega :=
    if p ∈ T n then {w | H n p < |S n p w|} else ∅
  have hS (n : ℕ) (p : Fin n × Fin n) : Measurable (S n p) :=
    Finset.measurable_sum _ (fun l _ => hXMeas n l)
  have hA (n : ℕ) (p : Fin n × Fin n) : MeasurableSet (A n p) := by
    by_cases hp : p ∈ T n
    · simpa only [A, if_pos hp] using measurableSet_lt measurable_const (hS n p).abs
    · simp [A, hp]
  have hUnion (n : ℕ) : {w : Omega | ∃ i j : Fin n, (i, j) ∈ T n ∧
        4 * Real.sqrt (Real.log (n : ℝ)) * Real.sqrt ((j.val - i.val + 1 : ℕ) : ℝ) <
          |(Finset.Icc i j).sum (fun l : Fin n => X n l w)|} = ⋃ p, A n p := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨i, j, hp, hw⟩
      exact ⟨(i,j), by simpa only [A, if_pos hp] using hw⟩
    · rintro ⟨⟨i,j⟩, hw⟩
      by_cases hp : (i,j) ∈ T n
      · exact ⟨i,j,hp, by simpa only [A, if_pos hp] using hw⟩
      · simp [A, hp] at hw
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (tendsto_atTop.1 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) 1
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ 3 / c n < b ^ 2 / 4 :=
    (tendsto_order.1 hcRate).2 _ (by positivity)
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < n := by
    exact eventually_gt_atTop 0
  have hmom (n : ℕ) (hn : 0 < n) (p : Fin n × Fin n) (hp : p ∈ T n)
      (u : ℝ) (hu : |u| ≤ b) :
      Integrable (fun w => Real.exp (u * S n p w)) μ ∧
      (∫ w, Real.exp (u * S n p w) ∂μ) ≤
        Real.exp (((p.2.val - p.1.val + 1 : ℕ) : ℝ) * u ^ 2) := by
    let s := Finset.Icc p.1 p.2
    have hcoord (l : Fin n) (hl : l ∈ s) :=
      hMgf n p.1 p.2 l u hn hp (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2 hu
    have hsum : (∑ l ∈ s, X n l) = S n p := by
      funext w
      simp [S, s, Finset.sum_apply]
    refine ⟨?_, ?_⟩
    · rw [← hsum]
      exact (hXIndep n hn).integrable_exp_mul_sum (hXMeas n) (fun l hl => (hcoord l hl).1)
    · change mgf (S n p) μ u ≤ _
      rw [← hsum, (hXIndep n hn).mgf_sum (hXMeas n) s]
      have hcard : s.card = p.2.val - p.1.val + 1 := by
        have hle : p.1.val ≤ p.2.val := (hT n p.1 p.2 hn hp).1
        dsimp [s]
        rw [Fin.card_Icc]
        omega
      calc
        _ ≤ ∏ l ∈ s, Real.exp (u ^ 2) := by
          apply Finset.prod_le_prod
          · intro l _
            exact integral_nonneg (fun w => (Real.exp_pos (u * X n l w)).le)
          · exact fun l hl => (hcoord l hl).2
        _ = _ := by
          rw [← Real.exp_sum]
          simp [hcard]
  have hchoose (n : ℕ) (hn : 0 < n) (hnlog : 1 ≤ Real.log (n : ℝ))
      (hnsmall : (n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ 3 / c n < b ^ 2 / 4)
      (p : Fin n × Fin n) (hp : p ∈ T n) :
      ∃ t : ℝ, 0 < t ∧ t ≤ b ∧
        ((p.2.val - p.1.val + 1 : ℕ) : ℝ) * t ^ 2 - t * H n p =
          -(4 * Real.log (n : ℝ)) := by
    let r : ℝ := ((p.2.val - p.1.val + 1 : ℕ) : ℝ)
    let L := Real.log (n : ℝ)
    have hr : 0 < r := by dsimp [r]; positivity
    have hL : 0 < L := lt_of_lt_of_le zero_lt_one hnlog
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hnc : 0 < (n : ℝ) * c n := mul_pos hnR (hcPos n hn)
    have hlen : (n : ℝ) * c n ≤ r := by
      have he := (le_div_iff₀ hnR).1 (hT n p.1 p.2 hn hp).2
      simpa only [mul_comm (c n) (n : ℝ)] using he
    have hLcube : L ≤ L ^ 3 := by
      have hL1 : 0 ≤ L - 1 := sub_nonneg.mpr hnlog
      have hLs : 1 ≤ L ^ 2 := by nlinarith only [sq_nonneg (L - 1), hL1]
      calc
        L = L * 1 := by ring
        _ ≤ L * L ^ 2 := mul_le_mul_of_nonneg_left hLs hL.le
        _ = L ^ 3 := by ring
    let t := 2 * Real.sqrt L / Real.sqrt r
    have ht : 0 < t := div_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 hL)) (Real.sqrt_pos.2 hr)
    have htprod : t * Real.sqrt r = 2 * Real.sqrt L :=
      div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 hr))
    have htsq : t ^ 2 = 4 * L / r := by
      dsimp only [t]
      rw [div_pow, mul_pow, Real.sq_sqrt hL.le, Real.sq_sqrt hr.le]
      norm_num
    have htsmall : t ^ 2 < b ^ 2 := by
      rw [htsq]
      calc
        4 * L / r ≤ 4 * L / ((n : ℝ) * c n) := by
          exact div_le_div_of_nonneg_left (by positivity) hnc hlen
        _ ≤ 4 * L ^ 3 / ((n : ℝ) * c n) := by gcongr
        _ = 4 * ((n : ℝ)⁻¹ * L ^ 3 / c n) := by
          field_simp [ne_of_gt hnR, ne_of_gt (hcPos n hn)]
          <;> ring
        _ < b ^ 2 := by linarith only [hnsmall]
    have htb : t ≤ b := by
      by_contra! h
      have hmul := mul_pos (sub_pos.mpr h) (add_pos ht hb)
      nlinarith only [hmul, htsmall]
    refine ⟨t, ht, htb, ?_⟩
    change r * t ^ 2 - t * H n p = -(4 * L)
    have hs1 : r * t ^ 2 = 4 * L := by rw [htsq]; field_simp [ne_of_gt hr]
    have hs2 : t * H n p = 8 * L := by
      change t * (4 * Real.sqrt L * Real.sqrt r) = 8 * L
      calc
        _ = 4 * Real.sqrt L * (t * Real.sqrt r) := by ring
        _ = _ := by rw [htprod]; nlinarith only [Real.sq_sqrt hL.le]
    rw [hs1, hs2]
    change 4 * L - 8 * L = -(4 * L)
    ring
  have htail : ∀ᶠ n : ℕ in atTop, μ (⋃ p, A n p) ≤ (2 : ℝ≥0∞) / (n : ℝ≥0∞) ^ 2 := by
    filter_upwards [hlog, hsmall, hpos] with n hnlog hnsmall hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hexp : ENNReal.ofReal (Real.exp (-(4 * Real.log (n : ℝ)))) =
        ((n : ℝ≥0∞) ^ 4)⁻¹ := by
      rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hnR,
        ENNReal.ofReal_pow hnR.le, ENNReal.ofReal_natCast]
    have hpbound (p : Fin n × Fin n) :
        μ (A n p) ≤ ((n : ℝ≥0∞) ^ 4)⁻¹ + ((n : ℝ≥0∞) ^ 4)⁻¹ := by
      by_cases hp : p ∈ T n
      · obtain ⟨t, ht, htb, hid⟩ := hchoose n hn hnlog hnsmall p hp
        let r : ℝ := ((p.2.val - p.1.val + 1 : ℕ) : ℝ)
        have hchern (Y : Omega → ℝ)
            (hi : Integrable (fun w => Real.exp (t * Y w)) μ)
            (hm : (∫ w, Real.exp (t * Y w) ∂μ) ≤ Real.exp (r * t ^ 2)) :
            μ {w | H n p ≤ Y w} ≤ ((n : ℝ≥0∞) ^ 4)⁻¹ := by
          have hh := measure_ge_le_exp_mul_mgf (H n p) ht.le hi
          have hh' : μ.real {w | H n p ≤ Y w} ≤ Real.exp (r * t ^ 2 - t * H n p) := by
            calc
              _ ≤ Real.exp (-t * H n p) * mgf Y μ t := hh
              _ ≤ Real.exp (-t * H n p) * Real.exp (r * t ^ 2) :=
                mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
              _ = _ := by rw [← Real.exp_add]; congr 1; ring
          rw [show r * t ^ 2 - t * H n p = -(4 * Real.log (n : ℝ)) from hid] at hh'
          simpa only [ofReal_measureReal (measure_ne_top μ _), hexp] using ENNReal.ofReal_le_ofReal hh'
        have hmpos := hmom n hn p hp t (by rwa [abs_of_pos ht])
        have hmneg := hmom n hn p hp (-t) (by rwa [abs_neg, abs_of_pos ht])
        have hnegfun : (fun w => Real.exp (t * (-S n p w))) =
            (fun w => Real.exp ((-t) * S n p w)) := by
          funext w
          congr 1
          ring
        have hposTail := hchern (S n p) hmpos.1 hmpos.2
        have hnegTail := hchern (fun w => -S n p w) (by rw [hnegfun]; exact hmneg.1)
          (by rw [hnegfun]; simpa [r] using hmneg.2)
        have hsub : A n p ⊆ {w | H n p ≤ S n p w} ∪ {w | H n p ≤ -S n p w} := by
          intro w hw
          have hw' : H n p < |S n p w| := by simpa only [A, if_pos hp] using hw
          rcases lt_abs.mp hw' with hw' | hw'
          · exact Or.inl hw'.le
          · exact Or.inr hw'.le
        exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hposTail hnegTail))
      · simp [A, hp]
    have hn0 : (n : ℝ≥0∞) ^ 2 ≠ 0 := by positivity
    have hnTop : (n : ℝ≥0∞) ^ 2 ≠ ⊤ := by simp
    let q : ℝ≥0∞ := (n : ℝ≥0∞) ^ 2
    have hpow : (n : ℝ≥0∞) ^ 4 = q * q := by ring
    calc
      _ ≤ ∑' p, μ (A n p) := measure_iUnion_le _
      _ ≤ ∑ _p : Fin n × Fin n, (((n : ℝ≥0∞) ^ 4)⁻¹ + ((n : ℝ≥0∞) ^ 4)⁻¹) := by
        rw [tsum_fintype]
        exact Finset.sum_le_sum (fun p _ => hpbound p)
      _ = q * (((n : ℝ≥0∞) ^ 4)⁻¹ + ((n : ℝ≥0∞) ^ 4)⁻¹) := by
        simp [Finset.sum_const, Fintype.card_prod, q, pow_two, nsmul_eq_mul, mul_add]
      _ = 2 / q := by
        apply (ENNReal.eq_div_iff hn0 hnTop).2
        have hqTop : q * q ≠ ⊤ := by rw [← hpow]; simp
        rw [hpow, ← mul_assoc, mul_add, ENNReal.mul_inv_cancel (by positivity) hqTop]
        norm_num
  have hbound : ∀ᶠ n : ℕ in atTop,
      μ (if n = 0 then ∅ else {w : Omega | ∃ i j : Fin n, (i, j) ∈ T n ∧
        4 * Real.sqrt (Real.log (n : ℝ)) * Real.sqrt ((j.val - i.val + 1 : ℕ) : ℝ) <
          |(Finset.Icc i j).sum (fun l : Fin n => X n l w)|}) ≤
        (2 : ℝ≥0∞) / (n : ℝ≥0∞) ^ 2 := by
    filter_upwards [htail, hpos] with n h hn
    simpa only [if_neg (ne_of_gt hn), hUnion] using h
  refine ⟨?_, ?_, hbound⟩
  · intro n
    by_cases hn : n = 0
    · simp [hn]
    · rw [if_neg hn, hUnion]
      exact MeasurableSet.iUnion (hA n)
  · have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hsq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop := by
      refine tendsto_atTop.2 (fun a => ?_)
      filter_upwards [tendsto_atTop.1 hnat (max a 1)] with n hn
      have ha : a ≤ (n : ℝ) := (le_max_left _ _).trans hn
      have h1 : 1 ≤ (n : ℝ) := (le_max_right _ _).trans hn
      have hm := mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr h1)
      nlinarith only [ha, hm]
    have hd : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsq
    have hlim : Tendsto (fun n : ℕ => (2 : ℝ≥0∞) / (n : ℝ≥0∞) ^ 2) atTop (𝓝 0) := by
      have hh := ENNReal.tendsto_ofReal hd
      simp only [ENNReal.ofReal_zero] at hh
      apply hh.congr'
      filter_upwards [hpos] with n hn
      have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_inv_of_pos (pow_pos hnR _), ENNReal.ofReal_pow hnR.le,
        ENNReal.ofReal_natCast]
      norm_num [div_eq_mul_inv]
    refine tendsto_order.2 ⟨fun a ha => (not_lt_of_ge (zero_le a) ha).elim, fun a ha => ?_⟩
    filter_upwards [hbound, (tendsto_order.1 hlim).2 a ha] with n hbnd hlt
    exact hbnd.trans_lt hlt
  /- @proof-region region.target-node.session.7b4ccc4f0656b8a2 end -/

end Statlib.Imported

