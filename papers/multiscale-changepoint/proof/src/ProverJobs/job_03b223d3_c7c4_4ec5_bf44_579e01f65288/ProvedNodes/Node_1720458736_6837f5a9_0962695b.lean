import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_1915144525_29f317f9_0ebdbd3e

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
theorem short_scale_band_bound_6837f5a9 : ∀ {Omega : Type*} [MeasurableSpace Omega]
    (P : ProbabilityMeasure Omega)
    (X : (n : ℕ) → Fin n → Omega → ℝ)
    (hMeas : ∀ (n : ℕ) (i : Fin n), Measurable (X n i))
    (hIndep : ∀ n : ℕ, 0 < n → iIndepFun (X n) (P : Measure Omega))
    (t0 C : ℝ) (ht0 : 0 < t0) (hC : 0 ≤ C)
    (hMgf : ∀ (n : ℕ) (i : Fin n) (t : ℝ), |t| ≤ t0 →
      Integrable (fun w : Omega => Real.exp (t * X n i w)) (P : Measure Omega) ∧
      (∫ w, Real.exp (t * X n i w) ∂(P : Measure Omega)) ≤
        Real.exp (t ^ (2 : ℕ) / 2 + C * |t| ^ (3 : ℕ)))
    (c : ℕ → ℝ) (hcPos : ∀ n : ℕ, 0 < n → 0 < c n)
    (hcRate : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ (3 : ℕ) / c n)
      atTop (𝓝 0))
    (eps eta : ℝ) (hEps : 0 < eps) (hEta : 0 < eta),
    ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
      ∀ᶠ n in (atTop : Filter ℕ),
        (P : Measure Omega) {w : Omega | ∃ i j : Fin n, i ≤ j ∧
          let r : ℕ := j.val - i.val + 1
          let u : ℝ := (r : ℝ) / (n : ℝ)
          c n ≤ u ∧ u ≤ delta ∧
            eps < |(Finset.Icc i j).sum (fun l : Fin n => X n l w)| / Real.sqrt (r : ℝ) -
              Real.sqrt (2 * Real.log (Real.exp 1 / u))} ≤ ENNReal.ofReal eta := by
  /- @proof-region region.target-node.session.feacd7a7efc2209d begin -/
  classical
  intro Omega _ P X hMeas hIndep t0 C ht0 hC hMgf c hcPos hcRate eps eta hEps hEta
  let μ : Measure Omega := P
  let S : (n : ℕ) → ℕ → Omega → ℝ :=
    fun n k w => ∑ i : Fin n, if i.val < k then X n i w else 0
  have hS : ∀ n (i j : Fin n), i ≤ j → ∀ w,
      S n (j.val + 1) w - S n i.val w = (Finset.Icc i j).sum (fun l => X n l w) := by
    intro n i j hij w
    dsimp [S]
    have heq : (Finset.univ.filter fun l : Fin n => i.val ≤ l.val ∧ l.val ≤ j.val) =
        Finset.Icc i j := by
      ext l
      simp only [Finset.mem_univ, Finset.mem_filter, true_and, Finset.mem_Icc]
      rfl
    rw [← Finset.sum_sub_distrib, ← heq, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro l _
    change i.val ≤ j.val at hij
    change (if l.val < j.val + 1 then X n l w else 0) -
      (if l.val < i.val then X n l w else 0) =
        if i.val ≤ l.val ∧ l.val ≤ j.val then X n l w else 0
    by_cases h : i.val ≤ l.val ∧ l.val ≤ j.val
    · have h₁ : l.val < j.val + 1 := by omega
      have h₂ : ¬ l.val < i.val := by omega
      simp only [if_pos h₁, if_neg h₂, if_pos h, sub_zero]
    · rw [if_neg h]
      by_cases h₂ : l.val < i.val
      · have h₁ : l.val < j.val + 1 := by omega
        rw [if_pos h₁, if_pos h₂, sub_self]
      · have h₁ : ¬ l.val < j.val + 1 := by omega
        rw [if_neg h₁, if_neg h₂, sub_zero]
  have hwindow (n a k : ℕ) (w : Omega) :
      (∑ i : Fin n, if a ≤ i.val ∧ i.val < a + k then X n i w else 0) =
        S n (a + k) w - S n a w := by
    dsimp [S]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : a ≤ i.val ∧ i.val < a + k
    · have h₁ : i.val < a + k := h.2
      have h₂ : ¬ i.val < a := by omega
      simp only [if_pos h, if_pos h₁, if_neg h₂, sub_zero]
    · rw [if_neg h]
      by_cases h₂ : i.val < a
      · have h₁ : i.val < a + k := by omega
        rw [if_pos h₁, if_pos h₂, sub_self]
      · have h₁ : ¬ i.val < a + k := by omega
        rw [if_neg h₁, if_neg h₂, sub_zero]
  have hmax (n a h : ℕ) (hn : 0 < n) (hw : a + h ≤ n)
      (t q x : ℝ) (ht : 0 < t) (ht' : t ≤ t0)
      (hq : t ^ 2 / 2 + C * t ^ 3 ≤ q) :
      μ {w | ∃ k : ℕ, k ≤ h ∧ x < |S n (a+k) w - S n a w|} ≤
        ENNReal.ofReal (2 * Real.exp ((h : ℝ) * q - t * x)) ∧
      μ {w | x < |S n (a+h) w - S n a w|} ≤
        ENNReal.ofReal (2 * Real.exp ((h : ℝ) * q - t * x)) := by
    have hq0 : 0 ≤ q := le_trans (by positivity) hq
    have hm (i : Fin n) (s : ℝ) (hs : s = -1 ∨ s = 1) :
        Integrable (fun w => Real.exp (s * t * X n i w)) μ ∧
        (∫ w, Real.exp (s * t * X n i w) ∂μ) ≤ Real.exp q := by
      have ha : |s * t| = t := by
        rcases hs with rfl | rfl <;> simp [abs_of_pos ht]
      have hsquare : (s * t) ^ 2 = t ^ 2 := by
        rcases hs with rfl | rfl <;> ring
      have hst : |s * t| ≤ t0 := by rwa [ha]
      obtain ⟨hi, hb⟩ := hMgf n i (s * t) hst
      refine ⟨hi, hb.trans (Real.exp_le_exp.mpr ?_)⟩
      rwa [ha, hsquare]
    have H := finite_window_mgf_maximal_29f317f9 μ n (X n) (hMeas n) (hIndep n hn)
      a h hw t q x ht hq0 hm
    dsimp only at H
    simpa only [hwindow] using H.2
  have hpair (n a m : ℕ) (hn : 0 < n) (hm : 0 < m) (hw : a + m ≤ n)
      (u : ℝ) (hu : 0 < u) (ht : u / Real.sqrt (m : ℝ) ≤ t0) :
      μ {w | u * Real.sqrt (m : ℝ) < |S n (a+m) w - S n a w|} ≤
        ENNReal.ofReal (2 * Real.exp (-(u ^ 2) / 2 + C * u ^ 3 / Real.sqrt (m : ℝ))) := by
    let s := Real.sqrt (m : ℝ)
    have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hm)
    have hs2 : s ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
    let t := u / s
    have H := (hmax n a m hn hw t (t ^ 2 / 2 + C * t ^ 3) (u * s)
      (div_pos hu hs) ht le_rfl).2
    change μ _ ≤ ENNReal.ofReal (2 * Real.exp (-(u ^ 2) / 2 + C * u ^ 3 / s))
    convert H using 4
    change -(u ^ 2) / 2 + C * u ^ 3 / s = (m : ℝ) * (t ^ 2 / 2 + C * t ^ 3) - t * (u * s)
    rw [← hs2]
    dsimp [t]
    field_simp
    <;> ring
  let A : ℝ := 1/2 + C * t0
  have hA : 0 < A := by dsimp [A]; positivity
  have hcell (n a h H : ℕ) (hn : 0 < n) (hw : a+h ≤ n) (hh : h ≤ H)
      (hH : 0 < H) (x : ℝ) (hx : 0 < x) :
      μ {w | ∃ k : ℕ, k ≤ h ∧ x < |S n (a+k) w - S n a w|} ≤
        ENNReal.ofReal (2 * Real.exp (-min (t0*x/2) (x^2/(4*A*(H : ℝ))))) := by
    let t := min t0 (x/(2*A*(H : ℝ)))
    have hHR : 0 < (H : ℝ) := by exact_mod_cast hH
    have hden : 0 < 2*A*(H : ℝ) := by positivity
    have ht : 0 < t := lt_min ht0 (div_pos hx hden)
    have ht0' : t ≤ t0 := min_le_left _ _
    have ht' : t ≤ x/(2*A*(H : ℝ)) := min_le_right _ _
    have hq : t ^ 2 / 2 + C * t ^ 3 ≤ A*t^2 := by
      dsimp [A]
      have hterm := mul_nonneg (mul_nonneg hC (sq_nonneg t)) (sub_nonneg.mpr ht0')
      nlinarith only [hterm]
    refine (hmax n a h hn hw t (A*t^2) x ht ht0' hq).1.trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hHT : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hh
    have hmul := (le_div_iff₀ hden).mp ht'
    have hmh := mul_le_mul_of_nonneg_right hHT (show 0 ≤ A*t^2 by positivity)
    have hmt := mul_le_mul_of_nonneg_right hmul ht.le
    have hxmul : t*x/2 = min (t0*x/2) (x^2/(4*A*(H : ℝ))) := by
      dsimp [t]
      rcases le_total t0 (x/(2*A*(H : ℝ))) with hle | hle
      · rw [min_eq_left hle]
        have hh' := mul_le_mul_of_nonneg_right hle hx.le
        have hle' : t0*x/2 ≤ x^2/(4*A*(H : ℝ)) := calc
          t0*x/2 ≤ (x/(2*A*(H : ℝ)))*x/2 := by linarith
          _ = _ := by field_simp; ring
        rw [min_eq_left hle']
      · rw [min_eq_right hle]
        have hh' := mul_le_mul_of_nonneg_right hle hx.le
        have heq : x^2/(4*A*(H : ℝ)) = (x/(2*A*(H : ℝ)))*x/2 := by field_simp; ring
        have hle' : x^2/(4*A*(H : ℝ)) ≤ t0*x/2 := by rw [heq]; linarith
        rw [min_eq_right hle', heq]
    rw [← hxmul]
    nlinarith only [hmh, hmt]
  let J : ℕ → ℝ := fun b => (b : ℝ) + 1
  let L : ℝ := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hJ (b : ℕ) : 1 ≤ J b := by dsimp [J]; linarith [show 0 ≤ (b : ℝ) by positivity]
  let R : ℕ → ℕ → ℝ := fun n b => (n : ℝ) / (2 : ℝ) ^ (b+1)
  let p : ℕ → ℝ := fun b => Real.sqrt (2 * (1 + (b : ℝ)*L))
  have hp0 (b : ℕ) : 0 < p b := by dsimp [p]; positivity
  have hp2 (b : ℕ) : (p b)^2 = 2 * (1 + (b : ℝ)*L) := Real.sq_sqrt (by positivity)
  have hband (n r : ℕ) (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n) :
      ∃ b : ℕ, (2 : ℝ)^b ≤ n ∧ R n b < r ∧ (r : ℝ) ≤ 2 * R n b := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    have hnr : (r : ℝ) ≤ n := by exact_mod_cast hrn
    obtain ⟨b, hb, hb'⟩ := exists_nat_pow_near
      (show 1 ≤ (n : ℝ)/(r : ℝ) by apply (le_div_iff₀ hr').mpr; simpa using hnr)
      (show 1 < (2 : ℝ) by norm_num)
    have hbr := (le_div_iff₀ hr').mp hb
    have hbr' := (div_lt_iff₀ hr').mp hb'
    have hbR : 0 < (2 : ℝ)^b := by positivity
    refine ⟨b, ?_, (div_lt_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hbr'), ?_⟩
    · have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      exact (by simpa using mul_le_mul_of_nonneg_left h1 hbR.le :
        (2 : ℝ)^b ≤ (2 : ℝ)^b * r).trans hbr
    · have heq : 2 * R n b = (n : ℝ)/(2 : ℝ)^b := by
        dsimp [R]
        rw [pow_succ]
        field_simp
      rw [heq, le_div_iff₀ hbR]
      simpa [mul_comm] using hbr
  have hpen (n r b : ℕ) (hn : 0 < n) (hr : 0 < r) (hb : (r : ℝ) ≤ 2*R n b) :
      p b ≤ Real.sqrt (2 * Real.log (Real.exp 1 / ((r : ℝ)/(n : ℝ)))) := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    have hb' : (r : ℝ)/(n : ℝ) ≤ 1/(2 : ℝ)^b := by
      have heq : 2 * R n b = (n : ℝ)/(2 : ℝ)^b := by
        dsimp [R]
        rw [pow_succ]
        field_simp
      have hp : 0 < (2 : ℝ)^b := by positivity
      rw [div_le_div_iff₀ hn' hp]
      rw [heq, le_div_iff₀ hp] at hb
      simpa using hb
    have hlog := Real.log_le_log (div_pos hr' hn') hb'
    rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by positivity), Real.log_one, Real.log_pow] at hlog
    dsimp [p, L]
    apply Real.sqrt_le_sqrt
    rw [Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp]
    linarith
  have hrate (M : ℝ) (hM : 0 < M) : ∀ᶠ n in (atTop : Filter ℕ),
      (0 : ℕ) < n ∧ ∀ b : ℕ, (2 : ℝ)^b ≤ (n : ℝ) → M * (J b)^3 ≤ (n : ℝ) * c n := by
    let K := (2/L)^3 * M
    have hK : 0 < K := by dsimp [K]; positivity
    filter_upwards [eventually_ge_atTop (2 : ℕ), hcRate.eventually_lt_const (show 0 < K⁻¹ by positivity)]
      with n hn hrate'
    have hn0 : 0 < n := by omega
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
    have hc' : 0 < c n := hcPos n hn0
    have hr' : Real.log (n : ℝ)^3 / ((n : ℝ) * c n) < 1/K := by
      convert hrate' using 1 <;> field_simp
    have hr'' : K * Real.log (n : ℝ)^3 ≤ (n : ℝ)*c n := by
      have H := (div_lt_div_iff₀ (mul_pos hn' hc') hK).mp hr'
      linarith
    refine ⟨hn0, ?_⟩
    intro b hb
    have H := Real.log_le_log (show 0 < (2 : ℝ)^b by positivity) hb
    rw [Real.log_pow] at H
    have H' := Real.log_le_log (show 0 < (2 : ℝ) by norm_num) (show (2 : ℝ) ≤ n by exact_mod_cast hn)
    have hJb : J b ≤ (2/L) * Real.log (n : ℝ) := by
      have hm : J b * L ≤ 2 * Real.log (n : ℝ) := by dsimp [J, L] at *; linarith
      calc
        J b ≤ (2 * Real.log (n : ℝ))/L := (le_div_iff₀ hL).mpr hm
        _ = _ := by ring
    calc
      M * (J b)^3 ≤ M * ((2/L) * Real.log (n : ℝ))^3 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [J]; positivity) hJb 3) hM.le
      _ = K * Real.log (n : ℝ)^3 := by dsimp [K]; ring
      _ ≤ _ := hr''
  let H : ℕ → ℕ → ℕ := fun n b => ⌈R n b / (J b)^4⌉₊
  have hR (n b : ℕ) (hn : 0 < n) : 0 < R n b := by dsimp [R]; positivity
  have hJ0 (b : ℕ) : 0 < J b := lt_of_lt_of_le zero_lt_one (hJ b)
  have hJ4 (b : ℕ) : 1 ≤ (J b)^4 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (hJ b) 4
  have hgrid (n b : ℕ) (hn : 0 < n) :
      0 < H n b ∧ H n b ≤ n ∧ R n b / (J b)^4 ≤ (H n b : ℝ) ∧
      (1 < H n b → (H n b : ℝ) ≤ 2 * R n b / (J b)^4) := by
    have hR0 := hR n b hn
    have hRle : R n b ≤ (n : ℝ) := by
      dsimp [R]
      have htwo : (1 : ℝ) ≤ 2^(b+1) := one_le_pow₀ (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      simpa using mul_le_mul_of_nonneg_left htwo (show 0 ≤ (n : ℝ) by positivity)
    refine ⟨Nat.ceil_pos.mpr (by positivity), Nat.ceil_le.mpr ?_, Nat.le_ceil _, ?_⟩
    · calc
        R n b / (J b)^4 ≤ R n b := by
          rw [div_le_iff₀ (by positivity)]
          simpa using mul_le_mul_of_nonneg_left (hJ4 b) hR0.le
        _ ≤ _ := hRle
    · intro hh
      have hlt : 1 < R n b / (J b)^4 := by
        by_contra! hle
        exact (not_le_of_gt hh) (Nat.ceil_le.mpr (by simpa using hle))
      have ht := Nat.ceil_lt_add_one (show 0 ≤ R n b/(J b)^4 by positivity)
      change (H n b : ℝ) < R n b/(J b)^4 + 1 at ht
      rw [mul_div_assoc]
      linarith
  let K : ℕ → ℕ → ℕ := fun n b => n / H n b + 1
  let Dmax : ℕ → ℕ := fun b => 3 * (b+1)^4 + 1
  have hcount (n b : ℕ) (hn : 0 < n) :
      (K n b : ℝ) ≤ 4 * (2 : ℝ)^b * (J b)^4 ∧ (Dmax b : ℝ) ≤ 4 * (J b)^4 := by
    obtain ⟨hh, hhn, hlow, _⟩ := hgrid n b hn
    have hh' : 0 < (H n b : ℝ) := by exact_mod_cast hh
    have hhd : (((n / H n b : ℕ) : ℝ) * (H n b : ℝ)) ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n (H n b)
    have hhn' : (H n b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhn
    have hdiv : (1:ℝ) ≤ (n : ℝ)/(H n b : ℝ) := by simpa using (le_div_iff₀ hh').mpr (by simpa using hhn')
    have hdiv' := (le_div_iff₀ hh').mpr hhd
    have hKle : (K n b : ℝ) ≤ 2 * ((n : ℝ)/(H n b : ℝ)) := by
      push_cast [K]
      linarith
    have hlow' := (div_le_iff₀ (show 0 < (J b)^4 by positivity)).mp hlow
    have hprod := mul_le_mul_of_nonneg_left hlow' (show 0 ≤ (2 : ℝ)^(b+1) by positivity)
    have hRprod : (2 : ℝ)^(b+1) * R n b = (n : ℝ) := by dsimp [R]; field_simp
    rw [hRprod] at hprod
    have hdiv'' : (n : ℝ)/(H n b : ℝ) ≤ (2 : ℝ)^(b+1) * (J b)^4 :=
      (div_le_iff₀ hh').mpr (by simpa only [mul_left_comm, mul_comm, mul_assoc] using hprod)
    constructor
    · calc
        (K n b : ℝ) ≤ 2 * ((n : ℝ)/(H n b : ℝ)) := hKle
        _ ≤ 2 * ((2 : ℝ)^(b+1) * (J b)^4) := by gcongr
        _ = _ := by rw [pow_succ]; ring
    · push_cast [Dmax, J]
      have Hj := hJ4 b
      dsimp [J] at Hj
      linarith
  have hround (n b a z : ℕ) (hn : 0 < n) (hb : 1 ≤ b) (haz : a ≤ z) (hzn : z ≤ n)
      (hr : R n b < (z-a : ℕ)) (hr' : ((z-a : ℕ) : ℝ) ≤ 2 * R n b) :
      let h := H n b
      let m := (z / h - a / h) * h
      a / h < K n b ∧ z / h < K n b ∧ 0 < m ∧
      R n b / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ ((z-a : ℕ) : ℝ) * (1 + 2 / (J b)^4) ∧
      z / h - a / h < Dmax b := by
    dsimp only
    let h := H n b
    let r := z-a
    let d := z/h - a/h
    let m := d*h
    change _ ∧ _ ∧ 0 < m ∧ _ ≤ (m : ℝ) ∧ (m : ℝ) ≤ (r : ℝ) * _ ∧ d < _
    obtain ⟨hh, hhn, hlow, hupper⟩ := hgrid n b hn
    change 0 < h at hh
    have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
    have ha : a/h ≤ n/h := Nat.div_le_div_right (haz.trans hzn)
    have hz : z/h ≤ n/h := Nat.div_le_div_right hzn
    have ha' : a/h ≤ z/h := Nat.div_le_div_right haz
    have hsplit : z/h*h = a/h*h + m := by
      dsimp [m, d]
      rw [← Nat.add_mul, Nat.add_sub_of_le ha']
    have haM := Nat.mod_add_div a h
    have hzM := Nat.mod_add_div z h
    rw [mul_comm h (z/h), hsplit] at hzM
    rw [mul_comm h (a/h)] at haM
    have hre : r + a%h = m + z%h := by dsimp [r]; omega
    have hre' : (r : ℝ) + (a%h : ℕ) = (m : ℝ) + (z%h : ℕ) := by exact_mod_cast hre
    have ham := Nat.mod_lt a hh
    have hzm := Nat.mod_lt z hh
    have ham' : ((a%h : ℕ) : ℝ) < h := by exact_mod_cast ham
    have hzm' : ((z%h : ℕ) : ℝ) < h := by exact_mod_cast hzm
    have hr0 := hR n b hn
    have hJ2 : 2 ≤ J b := by
      have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
      dsimp [J]; linarith
    have hjfour : 4 ≤ (J b)^4 := by
      have Hp := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) hJ2 4
      norm_num at Hp
      linarith
    have hmlohi : R n b / 2 ≤ (m : ℝ) ∧ (m : ℝ) ≤ (r : ℝ) * (1 + 2/(J b)^4) ∧ (m : ℝ) ≤ 3*R n b := by
      by_cases h1 : h = 1
      · have heq : r = m := by
          have ha0 : a%h = 0 := by omega
          have hz0 : z%h = 0 := by omega
          omega
        have heq' : (r : ℝ) = (m : ℝ) := by exact_mod_cast heq
        have hrR : R n b < (r : ℝ) := hr
        refine ⟨by linarith, ?_, by linarith⟩
        rw [← heq']
        have hpos : 0 ≤ 2/(J b)^4 := by positivity
        simpa using mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 1 + 2/(J b)^4 by linarith) (show 0 ≤ (r : ℝ) by positivity)
      · have hh2 : 1 < h := by omega
        have ht : (h : ℝ) ≤ 2*R n b/(J b)^4 := hupper hh2
        have hhR : (h : ℝ) ≤ R n b/2 := by
          refine ht.trans ((div_le_iff₀ (show 0 < (J b)^4 by positivity)).mpr ?_)
          have := mul_le_mul_of_nonneg_right hjfour (show 0 ≤ R n b/2 by positivity)
          nlinarith only [this]
        have hhR' : (h : ℝ) ≤ (r : ℝ)*(2/(J b)^4) := by
          refine ht.trans ?_
          calc
            2 * R n b / (J b)^4 = R n b * (2/(J b)^4) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hr.le (by positivity)
        have hz0 : 0 ≤ ((z%h : ℕ) : ℝ) := by positivity
        have ha0 : 0 ≤ ((a%h : ℕ) : ℝ) := by positivity
        have hrR : R n b < (r : ℝ) := hr
        refine ⟨by linarith, ?_, by linarith⟩
        rw [mul_add, mul_one]
        linarith
    obtain ⟨hml, hmu, hm3⟩ := hmlohi
    have hm : 0 < m := by
      have : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hml
      exact_mod_cast this
    have hdlt : d < Dmax b := by
      have hhprod := (div_le_iff₀ (show 0 < (J b)^4 by positivity)).mp hlow
      have hhprod' : 3*R n b ≤ (3*(J b)^4)*(h : ℝ) := by
        have := mul_le_mul_of_nonneg_left hhprod (show (0:ℝ) ≤ 3 by norm_num)
        nlinarith only [this]
      have hmeq : (m : ℝ) = (d : ℝ)*(h : ℝ) := by dsimp [m]; push_cast; rfl
      rw [hmeq] at hm3
      have hdl := (le_div_iff₀ hh').mpr (hm3.trans hhprod')
      have hdl' : (d : ℝ) ≤ 3*(J b)^4 := by
        calc
          (d : ℝ) ≤ 3*(J b)^4*(h : ℝ)/(h : ℝ) := hdl
          _ = _ := by field_simp
      dsimp [J] at hdl'
      have hdn : d ≤ 3*(b+1)^4 := by exact_mod_cast hdl'
      dsimp [Dmax]; omega
    have hKa : a/h < n/h + 1 := by omega
    have hKz : z/h < n/h + 1 := by omega
    exact ⟨hKa, hKz, hm, hml, hmu, hdlt⟩
  let v : ℕ → ℝ := fun b => Real.sqrt (J b)
  have hv2 (b : ℕ) : (v b)^2 = J b := Real.sq_sqrt (hJ0 b).le
  have hv1 (b : ℕ) : 1 ≤ v b := by
    simpa [v] using Real.sqrt_le_sqrt (hJ b)
  have hv0 (b : ℕ) : 0 < v b := lt_of_lt_of_le zero_lt_one (hv1 b)
  have hvJ (b : ℕ) : v b ≤ J b := by
    have hh := mul_le_mul_of_nonneg_right (hv1 b) (hv0 b).le
    rw [← hv2 b]
    nlinarith only [hh]
  let u : ℕ → ℝ := fun b => p b + eps/2
  let D : ℝ := Real.sqrt (2*(1+L)) + eps/2
  have hD : 0 < D := by dsimp [D]; positivity
  have hu0 (b : ℕ) : 0 < u b := by dsimp [u]; linarith [hp0 b]
  have huD (b : ℕ) : u b ≤ D * v b := by
    let Q := Real.sqrt (2*(1+L))
    have hQ : 0 ≤ Q := Real.sqrt_nonneg _
    have hQ2 : Q^2 = 2*(1+L) := Real.sq_sqrt (by positivity)
    have hpQ : p b ≤ Q * v b := by
      by_contra! hlt
      have hs := mul_self_lt_mul_self (mul_nonneg hQ (hv0 b).le) hlt
      have he : (Q * v b)^2 = (2*(1+L)) * J b := by rw [mul_pow, hQ2, hv2]
      have hn : 0 ≤ (b : ℝ) := by positivity
      have H' := mul_nonneg hn hL.le
      nlinarith only [hs, he, hp2 b, hn, hL, H', show J b = (b : ℝ)+1 from rfl]
    have he := mul_le_mul_of_nonneg_left (hv1 b) (show 0 ≤ eps/2 by positivity)
    change p b + eps/2 ≤ (Q + eps/2) * v b
    linarith only [hpQ, he]
  have hL1 : L ≤ 1 := by
    dsimp [L]
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1)]
  let d : ℝ := eps/2 * Real.sqrt (2*L)
  have hd : 0 < d := by dsimp [d]; positivity
  have hsharp (b : ℕ) : -(u b)^2 / 2 + 1 ≤ -(b : ℝ)*L - d*v b := by
    let q := Real.sqrt (2*L)
    have hq : 0 ≤ q := Real.sqrt_nonneg _
    have hq2 : q^2 = 2*L := Real.sq_sqrt (by positivity)
    have hqv : q*v b ≤ p b := by
      by_contra! hlt
      have hs := mul_self_lt_mul_self (hp0 b).le hlt
      have he : (q*v b)^2 = 2*L*J b := by rw [mul_pow, hq2, hv2]
      nlinarith only [hs, he, hp2 b, hL1, show J b = (b : ℝ)+1 from rfl]
    have hpq := mul_le_mul_of_nonneg_left hqv (show 0 ≤ eps/2 by positivity)
    dsimp [u, d]
    change -((p b + eps/2)^2) / 2 + 1 ≤ -(b : ℝ)*L - (eps/2*q)*v b
    nlinarith only [hpq, hp2 b, sq_nonneg eps]
  let B : ℝ := 1 + D/t0 + C*D^3 + 16*(L+1)/(t0*eps)
  have hB : 0 < B := by dsimp [B]; positivity
  have hBt : D ≤ t0 * B := by
    have h : D/t0 ≤ B := by
      dsimp [B]
      linarith [show 0 ≤ C*D^3 by positivity, show 0 ≤ 16*(L+1)/(t0*eps) by positivity]
    simpa only [mul_comm] using (div_le_iff₀ ht0).mp h
  have hBC : C*D^3 ≤ B := by
    dsimp [B]
    linarith [show 0 ≤ D/t0 by positivity, show 0 ≤ 16*(L+1)/(t0*eps) by positivity]
  have hBx : L+1 ≤ t0*eps*B/16 := by
    have h : 16*(L+1)/(t0*eps) ≤ B := by
      dsimp [B]
      linarith [show 0 ≤ D/t0 by positivity, show 0 ≤ C*D^3 by positivity]
    have hh := (div_le_iff₀ (mul_pos ht0 hEps)).mp h
    nlinarith only [hh]
  have hrateB : ∀ᶠ n in (atTop : Filter ℕ), (0:ℕ) < n ∧ ∀ b : ℕ,
      (2:ℝ)^b ≤ (n:ℝ) → (n:ℝ)*c n ≤ 2*R n b → B*J b*v b ≤ Real.sqrt (R n b/2) := by
    filter_upwards [hrate (4*B^2) (by positivity)] with n hn
    refine ⟨hn.1, ?_⟩
    intro b hb hocc
    have hR' := hR n b hn.1
    have hs := Real.sq_sqrt (show 0 ≤ R n b/2 by positivity)
    have hbb : (B*J b*v b)^2 = B^2*(J b)^3 := by rw [mul_pow, mul_pow, hv2]; ring
    by_contra! hh
    have H' := mul_self_lt_mul_self (Real.sqrt_nonneg _) hh
    nlinarith only [H', hbb, hs, hn.2 b hb, hocc]
  have htilt (b : ℕ) (s : ℝ) (hs : 0 < s) (hsB : B*J b*v b ≤ s) :
      u b/s ≤ t0 ∧ C*(u b)^3/s ≤ 1 := by
    have hjv : v b ≤ J b*v b := by
      simpa using mul_le_mul_of_nonneg_right (hJ b) (hv0 b).le
    have hbv := mul_le_mul_of_nonneg_left hjv hB.le
    have hs' : B*v b ≤ s := by linarith only [hbv, hsB]
    have hdt := mul_le_mul_of_nonneg_right hBt (hv0 b).le
    have hts := mul_le_mul_of_nonneg_left hs' ht0.le
    have hcube := pow_le_pow_left₀ (hu0 b).le (huD b) 3
    have hcube' := mul_le_mul_of_nonneg_left hcube hC
    have hBC' := mul_le_mul_of_nonneg_right hBC (show 0 ≤ J b*v b by positivity)
    have hvc : (v b)^3 = J b*v b := by rw [pow_succ, hv2]
    rw [mul_pow, hvc] at hcube'
    constructor
    · apply (div_le_iff₀ hs).mpr
      nlinarith only [huD b, hdt, hts]
    · apply (div_le_iff₀ hs).mpr
      nlinarith only [hcube', hBC', hsB]
  let x : ℕ → ℕ → ℝ := fun n b => eps*Real.sqrt (R n b)/8
  have hx (n b : ℕ) (hn : 0 < n) : 0 < x n b := by dsimp [x]; positivity
  have hcellDecay (n b : ℕ) (hn : 0 < n) (hh : 1 < H n b)
      (hbig : 512*A*(L+1)/eps^2 ≤ J b) (hsB : B*J b*v b ≤ Real.sqrt (R n b/2)) :
      (L+1)*J b ≤ min (t0*x n b/2) ((x n b)^2/(4*A*(H n b : ℝ))) := by
    have hs : B*J b*v b ≤ Real.sqrt (R n b) :=
      hsB.trans (Real.sqrt_le_sqrt (by linarith [hR n b hn]))
    have hj := mul_le_mul_of_nonneg_left (hv1 b) (show 0 ≤ B*J b by positivity)
    have hsj : B*J b ≤ Real.sqrt (R n b) := by linarith only [hj, hs]
    have h := mul_le_mul_of_nonneg_left hsj (show 0 ≤ t0*eps by positivity)
    have hb' := mul_le_mul_of_nonneg_right hBx (hJ0 b).le
    apply le_min
    · dsimp [x]; nlinarith only [h, hb']
    · have hR0 := hR n b hn
      have hs2 := Real.sq_sqrt hR0.le
      have hH : 0 < (H n b : ℝ) := by exact_mod_cast (hgrid n b hn).1
      have hup := (hgrid n b hn).2.2.2 hh
      have hup' := (le_div_iff₀ (show 0 < (J b)^4 by positivity)).mp hup
      have hj4 : J b ≤ (J b)^4 := by
        have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (hJ b) 3
        simp only [one_pow] at this
        have h := mul_le_mul_of_nonneg_left this (hJ0 b).le
        nlinarith only [h]
      have hbig' := (div_le_iff₀ (show 0 < eps^2 by positivity)).mp hbig
      have hjp := mul_le_mul_of_nonneg_right hj4 (show 0 ≤ eps^2 by positivity)
      have hp : 512*A*(L+1) ≤ (J b)^4*eps^2 := hbig'.trans hjp
      have hj3 : J b ≤ (J b)^3 := by
        have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (hJ b) 2
        simp only [one_pow] at this
        have h := mul_le_mul_of_nonneg_left this (hJ0 b).le
        nlinarith only [h]
      have hp' : 512*A*(L+1) ≤ (J b)^3*eps^2 := hbig'.trans (mul_le_mul_of_nonneg_right hj3 (by positivity))
      have hp'' := mul_le_mul_of_nonneg_right hp' (show 0 ≤ J b*(H n b : ℝ) by positivity)
      have hpr := mul_le_mul_of_nonneg_right hup' (show 0 ≤ eps^2 by positivity)
      apply (le_div_iff₀ (show 0 < 4*A*(H n b : ℝ) by positivity)).mpr
      have heq : (x n b)^2 = eps^2*R n b/64 := by dsimp [x]; rw [div_pow, mul_pow, hs2]; ring
      rw [heq]
      nlinarith only [hp'', hpr]
  have hrounding (b : ℕ) (hbig : 4*D/eps ≤ J b) (r m : ℕ)
      (hm : (m:ℝ) ≤ (r:ℝ)*(1+2/(J b)^4)) :
      u b*Real.sqrt (m:ℝ) ≤ (p b+3*eps/4)*Real.sqrt (r:ℝ) := by
    let f := 1+1/(J b)^4
    have hf : 0 ≤ f := by dsimp [f]; positivity
    have hle : (m:ℝ) ≤ (Real.sqrt (r:ℝ)*f)^2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      dsimp [f]
      rw [show 2/(J b)^4 = 2*(1/(J b)^4) by ring]
      nlinarith only [sq_nonneg (1/(J b)^4)]
    have hsm : Real.sqrt (m:ℝ) ≤ Real.sqrt (r:ℝ)*f := by
      have H' := Real.sqrt_le_sqrt hle
      simpa [show 0 ≤ Real.sqrt (r:ℝ)*f from by positivity] using H'
    have hJ4' : J b ≤ (J b)^4 := by
      have hj := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (hJ b) 3
      simp only [one_pow] at hj
      have hh := mul_le_mul_of_nonneg_left hj (hJ0 b).le
      nlinarith only [hh]
    have huJ := (huD b).trans (mul_le_mul_of_nonneg_left (hvJ b) hD.le)
    have hbig' := (div_le_iff₀ hEps).mp hbig
    have hprod := mul_le_mul_of_nonneg_right hbig' (hJ0 b).le
    have hJ2 : J b ≤ (J b)^2 := by
      have := mul_le_mul_of_nonneg_right (hJ b) (hJ0 b).le
      nlinarith only [this]
    have hJ24 : (J b)^2 ≤ (J b)^4 := by
      have := mul_le_mul_of_nonneg_right hJ2 (hJ0 b).le
      have H' := mul_le_mul_of_nonneg_right hJ4' (show 0 ≤ eps/4 by positivity)
      have HH := pow_le_pow_left₀ (hJ0 b).le hJ2 2
      rwa [← pow_mul] at HH
    have hcorr : u b / (J b)^4 ≤ eps/4 := by
      apply (div_le_iff₀ (show 0 < (J b)^4 by positivity)).mpr
      have H' := mul_le_mul_of_nonneg_right hJ24 (show 0 ≤ eps/4 by positivity)
      nlinarith only [huJ, hprod, H']
    have huf : u b*f ≤ p b+3*eps/4 := by
      dsimp [f]
      rw [mul_add, mul_one, show u b * (1 / (J b)^4) = u b / (J b)^4 by ring]
      dsimp only [u] at hcorr ⊢
      linarith only [hcorr]
    calc
      u b*Real.sqrt (m:ℝ) ≤ u b*(Real.sqrt (r:ℝ)*f) := mul_le_mul_of_nonneg_left hsm (hu0 b).le
      _ = (u b*f)*Real.sqrt (r:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right huf (Real.sqrt_nonneg _)
  have hfinite (N : ℕ) (F : ℕ → Set Omega) (z : ℝ) (hz : 0 ≤ z)
      (hF : ∀ k < N, μ (F k) ≤ ENNReal.ofReal z) :
      μ (⋃ k ∈ Finset.range N, F k) ≤ ENNReal.ofReal ((N : ℝ)*z) := by
    refine (measure_biUnion_finset_le (Finset.range N) F).trans ?_
    calc
      (∑ k ∈ Finset.range N, μ (F k)) ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal z := by
        exact Finset.sum_le_sum (fun k hk => hF k (Finset.mem_range.mp hk))
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hz), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  let FP : ℕ → ℕ → ℕ → ℕ → Set Omega := fun n b k l =>
    let a := k*H n b
    let m := l*H n b
    {w | 0 < m ∧ a+m ≤ n ∧ R n b/2 ≤ (m:ℝ) ∧
      u b*Real.sqrt (m:ℝ) < |S n (a+m) w - S n a w|}
  let FC : ℕ → ℕ → ℕ → Set Omega := fun n b k =>
    let a := k*H n b
    {w | 1 < H n b ∧ a ≤ n ∧ ∃ l : ℕ, l ≤ min (H n b) (n-a) ∧
      x n b < |S n (a+l) w - S n a w|}
  let G : ℕ → ℕ → Set Omega := fun n b =>
    (⋃ k ∈ Finset.range (K n b), ⋃ l ∈ Finset.range (Dmax b), FP n b k l) ∪
      (⋃ k ∈ Finset.range (K n b), FC n b k)
  let g : ℕ → ℝ := fun b => 32*(J b)^8*Real.exp (-d*v b) + 8*(J b)^4*Real.exp (-J b)
  have hg0 (b : ℕ) : 0 ≤ g b := by dsimp [g]; positivity
  have hG (n b : ℕ) (hn : 0 < n) (hbig : 512*A*(L+1)/eps^2 ≤ J b)
      (hsB : B*J b*v b ≤ Real.sqrt (R n b/2)) : μ (G n b) ≤ ENNReal.ofReal (g b) := by
    let zp := 2*Real.exp (-(b:ℝ)*L-d*v b)
    let zc := 2*Real.exp (-(L+1)*J b)
    have hzp : 0 ≤ zp := by dsimp [zp]; positivity
    have hzc : 0 ≤ zc := by dsimp [zc]; positivity
    have hFP (k l : ℕ) : μ (FP n b k l) ≤ ENNReal.ofReal zp := by
      let a := k*H n b
      let m := l*H n b
      by_cases hh : 0 < m ∧ a+m ≤ n ∧ R n b/2 ≤ (m:ℝ)
      · have hm0 : 0 < (m:ℝ) := by exact_mod_cast hh.1
        obtain ⟨ht, hc⟩ := htilt b _ (Real.sqrt_pos.2 hm0) (hsB.trans (Real.sqrt_le_sqrt hh.2.2))
        have HP := hpair n a m hn hh.1 hh.2.1 (u b) (hu0 b) ht
        refine ((measure_mono ?_).trans HP).trans ?_
        · intro w hw
          exact hw.2.2.2
        · apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.mpr
          change -(u b)^2/2 + C*(u b)^3/Real.sqrt (m:ℝ) ≤ -(b:ℝ)*L-d*v b
          linarith only [hc, hsharp b]
      · have he : FP n b k l = ∅ := by
          ext w
          constructor
          · intro hw
            exact (hh ⟨hw.1, hw.2.1, hw.2.2.1⟩).elim
          · simp
        rw [he, measure_empty]
        exact zero_le _
    have hFC (k : ℕ) : μ (FC n b k) ≤ ENNReal.ofReal zc := by
      let a := k*H n b
      by_cases hh : 1 < H n b ∧ a ≤ n
      · let h := min (H n b) (n-a)
        have hh' : h ≤ H n b := min_le_left _ _
        have hhn : h ≤ n-a := min_le_right _ _
        have hw : a+h ≤ n := by have := hh.2; omega
        have HC := hcell n a h (H n b) hn hw hh' (hgrid n b hn).1 (x n b) (hx n b hn)
        refine ((measure_mono ?_).trans HC).trans ?_
        · intro w hw'
          exact hw'.2.2
        · apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.mpr
          have hcd := hcellDecay n b hn hh.1 hbig hsB
          nlinarith only [hcd]
      · have he : FC n b k = ∅ := by
          ext w
          constructor
          · intro hw
            exact (hh ⟨hw.1, hw.2.1⟩).elim
          · simp
        rw [he, measure_empty]
        exact zero_le _
    have hp' := hfinite (K n b) (fun k => ⋃ l ∈ Finset.range (Dmax b), FP n b k l)
      ((Dmax b : ℝ)*zp) (by positivity)
      (fun k _ => hfinite (Dmax b) (FP n b k) zp hzp (fun l _ => hFP k l))
    have hc' := hfinite (K n b) (FC n b) zc hzc (fun k _ => hFC k)
    refine (measure_union_le _ _).trans ((add_le_add hp' hc').trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hExp : Real.exp ((b:ℝ)*L) = (2:ℝ)^b := by
      dsimp [L]; rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hCanc : (2:ℝ)^b * Real.exp (-(b:ℝ)*L) = 1 := by
      rw [← hExp, ← Real.exp_add]
      convert Real.exp_zero using 2 <;> ring
    obtain ⟨hKle, hDle⟩ := hcount n b hn
    have hp'' : (K n b : ℝ)*((Dmax b : ℝ)*zp) ≤ 32*(J b)^8*Real.exp (-d*v b) := calc
      (K n b : ℝ)*((Dmax b : ℝ)*zp) ≤ (4*(2:ℝ)^b*(J b)^4)*(4*(J b)^4*zp) := by gcongr
      _ = _ := by
        dsimp [zp]
        rw [show -(b:ℝ)*L-d*v b = (-(b:ℝ)*L)+(-d*v b) by ring, Real.exp_add]
        calc
          _ = ((2:ℝ)^b * Real.exp (-(b:ℝ)*L)) * (32*(J b)^8*Real.exp (-d*v b)) := by ring
          _ = _ := by rw [hCanc, one_mul]
    have hce : zc ≤ 2 * (Real.exp (-(b:ℝ)*L) * Real.exp (-J b)) := by
      dsimp [zc]
      rw [← Real.exp_add]
      gcongr
      have heq : J b = (b:ℝ)+1 := rfl
      nlinarith only [heq, hL]
    have hc'' : (K n b : ℝ)*zc ≤ 8*(J b)^4*Real.exp (-J b) := calc
      (K n b : ℝ)*zc ≤ (4*(2:ℝ)^b*(J b)^4)*(2 * (Real.exp (-(b:ℝ)*L) * Real.exp (-J b))) := by gcongr
      _ = ((2:ℝ)^b * Real.exp (-(b:ℝ)*L)) * (8*(J b)^4*Real.exp (-J b)) := by ring
      _ = _ := by rw [hCanc, one_mul]
    exact add_le_add hp'' hc''
  have hcover (n b a z : ℕ) (hn : 0 < n) (hb : 1 ≤ b) (haz : a ≤ z) (hzn : z ≤ n)
      (hr : R n b < (z-a : ℕ)) (hr' : ((z-a : ℕ) : ℝ) ≤ 2*R n b)
      (hbig : 4*D/eps ≤ J b) (w : Omega)
      (hscore : (p b+eps)*Real.sqrt ((z-a : ℕ) : ℝ) < |S n z w-S n a w|) :
      w ∈ G n b := by
    let h := H n b
    let r := z-a
    let ka := a/h
    let kz := z/h
    let l := kz-ka
    let m := l*h
    obtain ⟨hka, hkz, hm, hml, hmu, hl⟩ := hround n b a z hn hb haz hzn hr hr'
    have hh : 0 < h := (hgrid n b hn).1
    by_contra! hw
    have hres (y : ℕ) (hyn : y ≤ n) (hky : y/h < K n b) :
        |S n y w - S n (y/h*h) w| ≤ x n b := by
      have hq : y/h*h ≤ y := Nat.div_mul_le_self y h
      have hdecomp : y % h + y/h*h = y := by simpa only [mul_comm h (y/h)] using Nat.mod_add_div y h
      have hsum : y/h*h + y%h = y := by omega
      by_cases hh' : 1 < h
      · by_contra! hhx
        have hrem : y%h ≤ min h (n-y/h*h) := by
          exact le_min (Nat.mod_lt y hh).le (by omega)
        have hCmem : w ∈ FC n b (y/h) := by
          refine ⟨hh', hq.trans hyn, y%h, hrem, ?_⟩
          change x n b < |S n (y/h*h+y%h) w-S n (y/h*h) w|
          rwa [hsum]
        apply hw
        exact Set.mem_union_right _ (Set.mem_iUnion.2 ⟨y/h, Set.mem_iUnion.2 ⟨Finset.mem_range.mpr hky, hCmem⟩⟩)
      · have heq : y/h*h = y := by have := Nat.mod_lt y hh; omega
        rw [heq, sub_self, abs_zero]
        exact (hx n b hn).le
    have haRes := hres a (haz.trans hzn) hka
    have hzRes := hres z hzn hkz
    have hle : ka ≤ kz := Nat.div_le_div_right haz
    have heq : ka*h + m = kz*h := by
      dsimp [m, l]
      rw [← Nat.add_mul, Nat.add_sub_of_le hle]
    have hwindow' : ka*h+m ≤ n := by rw [heq]; exact (Nat.div_mul_le_self z h).trans hzn
    have hp' : |S n (kz*h) w-S n (ka*h) w| ≤ u b*Real.sqrt (m:ℝ) := by
      by_contra! hbad
      have hPmem : w ∈ FP n b ka l := by
        refine ⟨hm, hwindow', hml, ?_⟩
        change u b*Real.sqrt (m:ℝ) < |S n (ka*h+m) w-S n (ka*h) w|
        rwa [heq]
      apply hw
      exact Set.mem_union_left _ (Set.mem_iUnion.2 ⟨ka, Set.mem_iUnion.2 ⟨Finset.mem_range.mpr hka,
        Set.mem_iUnion.2 ⟨l, Set.mem_iUnion.2 ⟨Finset.mem_range.mpr hl, hPmem⟩⟩⟩⟩)
    have ht := abs_sub_le (S n z w) (S n (kz*h) w) (S n a w)
    have ht' := abs_sub_le (S n (kz*h) w) (S n (ka*h) w) (S n a w)
    rw [abs_sub_comm (S n (ka*h) w) (S n a w)] at ht'
    have hround' := hrounding b hbig r m hmu
    have hsR := Real.sqrt_le_sqrt hr.le
    have hsmall := mul_le_mul_of_nonneg_left hsR (show 0 ≤ eps/8 by positivity)
    change eps/8*Real.sqrt (R n b) ≤ eps/8*Real.sqrt (r:ℝ) at hsmall
    have hsmall' : x n b ≤ eps/8*Real.sqrt (r:ℝ) := by dsimp [x]; linarith only [hsmall]
    change (p b+eps)*Real.sqrt (r:ℝ) < _ at hscore
    change |S n a w - S n (ka*h) w| ≤ x n b at haRes
    change |S n z w - S n (kz*h) w| ≤ x n b at hzRes
    linarith only [hscore, haRes, hzRes, ht, ht', hp', hround', hsmall']
  have hJTop : Tendsto J atTop atTop := by
    apply tendsto_atTop.2
    intro s
    filter_upwards [tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ)) s] with b hb
    dsimp [J]
    linarith
  have hvTop : Tendsto v atTop atTop := Real.tendsto_sqrt_atTop.comp hJTop
  have hPairLim : Tendsto (fun b : ℕ => (v b)^20*Real.exp (-d*v b)) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (20:ℝ) d hd).comp hvTop
    change Tendsto (fun b : ℕ => (v b)^(20:ℝ)*Real.exp (-d*v b)) atTop (𝓝 0) at ht
    rw [show (20:ℝ) = ((20:ℕ):ℝ) by norm_num] at ht
    simpa only [Real.rpow_natCast] using ht
  have hCellLim : Tendsto (fun b : ℕ => (J b)^6*Real.exp (-J b)) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp hJTop
  have hgLim : Tendsto (fun b : ℕ => g b * (J b)^2) atTop (𝓝 0) := by
    have hlim := (hPairLim.const_mul (32:ℝ)).add (hCellLim.const_mul (8:ℝ))
    simp only [mul_zero, add_zero] at hlim
    convert hlim using 1
    ext b
    dsimp only [g]
    have he : (v b)^20 = (J b)^10 := by rw [← hv2 b]; ring
    rw [he]
    ring
  let f : ℕ → ℝ := fun b => 1/(J b)^2
  have hf0 (b : ℕ) : 0 ≤ f b := by dsimp [f]; positivity
  have hfSum : Summable f := by
    have ht := (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
    have ht' := (summable_nat_add_iff 1).2 ht
    simpa [f, J, Nat.cast_add] using ht'
  let T := ∑' b : ℕ, f b
  have hT : 0 ≤ T := tsum_nonneg hf0
  let α := eta/(T+1)
  have hα : 0 < α := by dsimp [α]; positivity
  have hαT : α*T ≤ eta := by
    dsimp [α]
    have hpos : 0 < T+1 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith only [hEta]
  let W : ℕ → ℝ := fun b => α*f b
  have hW0 (b : ℕ) : 0 ≤ W b := mul_nonneg hα.le (hf0 b)
  have hWSum : Summable W := hfSum.mul_left α
  have hW : (∑' b : ℕ, ENNReal.ofReal (W b)) ≤ ENNReal.ofReal eta := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hW0 hWSum]
    apply ENNReal.ofReal_le_ofReal
    dsimp [W]
    rw [tsum_mul_left]
    exact hαT
  have hlarge : ∀ᶠ b : ℕ in atTop, 1 ≤ b ∧ 4*D/eps ≤ J b ∧
      512*A*(L+1)/eps^2 ≤ J b ∧ g b ≤ W b := by
    filter_upwards [eventually_ge_atTop (1:ℕ), tendsto_atTop.1 hJTop (4*D/eps),
      tendsto_atTop.1 hJTop (512*A*(L+1)/eps^2), hgLim.eventually_lt_const hα]
      with b hb hb' hb'' hg
    refine ⟨hb, hb', hb'', ?_⟩
    change g b ≤ α*(1/(J b)^2)
    rw [← mul_div_assoc, mul_one]
    exact (le_div_iff₀ (by positivity)).mpr hg.le
  obtain ⟨b0, hb0⟩ := eventually_atTop.1 hlarge
  have hb01 : 1 ≤ b0 := (hb0 b0 le_rfl).1
  let δ : ℝ := 1/(2:ℝ)^b0
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by
    have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hb01
    dsimp [δ]
    apply (div_lt_iff₀ (by positivity)).mpr
    norm_num at hp ⊢
    linarith
  refine ⟨δ, hδ0, hδ1, ?_⟩
  filter_upwards [hrateB] with n hnB
  have hn := hnB.1
  let U : ℕ → Set Omega := fun b =>
    if b0 ≤ b ∧ (2:ℝ)^b ≤ (n:ℝ) ∧ (n:ℝ)*c n ≤ 2*R n b then G n b else ∅
  have hU (b : ℕ) : μ (U b) ≤ ENNReal.ofReal (W b) := by
    dsimp only [U]
    split_ifs with hb
    · exact (hG n b hn (hb0 b hb.1).2.2.1 (hnB.2 b hb.2.1 hb.2.2)).trans
        (ENNReal.ofReal_le_ofReal ((hb0 b hb.1).2.2.2))
    · rw [measure_empty]
      exact zero_le _
  change μ _ ≤ ENNReal.ofReal eta
  refine ((measure_mono (t := ⋃ b, U b) ?_).trans (measure_iUnion_le U)).trans
    ((ENNReal.tsum_le_tsum hU).trans hW)
  intro w hw
  rcases hw with ⟨i, j, hij, hc, hδ, hscore⟩
  let a := i.val
  let z := j.val+1
  let r := j.val-i.val+1
  have hia : i.val ≤ j.val := hij
  have haz : a ≤ z := by dsimp [a,z]; omega
  have hzn : z ≤ n := by dsimp [z]; have := j.isLt; omega
  have hrr : r = z-a := by dsimp [r,z,a]; omega
  have hr : 0 < r := by dsimp [r]; omega
  have hrn : r ≤ n := by rw [hrr]; omega
  obtain ⟨b, hbn, hrl, hru⟩ := hband n r hn hr hrn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hocc : (n:ℝ)*c n ≤ 2*R n b := by
    change c n ≤ (r:ℝ)/(n:ℝ) at hc
    have hh := (le_div_iff₀ hn').mp hc
    rw [mul_comm] at hh
    exact hh.trans hru
  have hb : b0 ≤ b := by
    by_contra! hlt
    have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show b+1 ≤ b0 by omega)
    have hδ' : δ ≤ 1/(2:ℝ)^(b+1) := by
      dsimp [δ]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      simpa using hp
    have hrlt : 1/(2:ℝ)^(b+1) < (r:ℝ)/(n:ℝ) := by
      have hrlt' := (div_lt_iff₀ (show 0 < (2:ℝ)^(b+1) by positivity)).mp hrl
      apply (div_lt_div_iff₀ (by positivity) hn').mpr
      simpa using hrlt'
    exact (not_lt_of_ge hδ) (hδ'.trans_lt hrlt)
  have hpen' := hpen n r b hn hr hru
  have hscore' : (p b+eps)*Real.sqrt (r:ℝ) < |S n z w-S n a w| := by
    have hsR : 0 < Real.sqrt (r:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hr)
    have hsc : p b+eps < |S n z w-S n a w|/Real.sqrt (r:ℝ) := by
      dsimp only [z,a]
      rw [hS n i j hij w]
      change eps < |(Finset.Icc i j).sum (fun l => X n l w)| / Real.sqrt (r:ℝ) -
        Real.sqrt (2*Real.log (Real.exp 1 / ((r:ℝ)/(n:ℝ)))) at hscore
      linarith only [hscore, hpen']
    exact (lt_div_iff₀ hsR).mp hsc
  apply Set.mem_iUnion.2
  refine ⟨b, ?_⟩
  dsimp only [U]
  rw [if_pos ⟨hb, hbn, hocc⟩]
  rw [hrr] at hrl hru hscore'
  exact hcover n b a z hn ((hb0 b hb).1) haz hzn hrl hru (hb0 b hb).2.1 w hscore'
  /- @proof-region region.target-node.session.feacd7a7efc2209d end -/

end Statlib.Imported

