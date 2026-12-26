import Lean
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Vocabulary
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Base
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.ProvedNodes.Node_1690399380_c35ea60f_7adc1aa8
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.ExternalNodes.Node_d0399619313e45819125

namespace PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Mediation31 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Mediation31))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Mediation31
open Mediation31

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Mediation31 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Mediation31))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Mediation31

set_option autoImplicit false in
theorem finite_center_stability_e7dc8d24 : ∀ (kappa c : ℝ) (p r : ℕ → ℕ)
    (hkappa : 0 < kappa) (hc : 0 < c)
    (hp_pos : ∀ k : ℕ, 0 < p k) (hr_pos : ∀ k : ℕ, 0 < r k)
    (hp_lim : Tendsto p atTop atTop)
    (h_ratio : Tendsto (fun k : ℕ => (p k : ℝ) / (r k : ℝ)) atTop (𝓝 c)),
    let center : ℕ → ℝ := fun k => Mediation31.finiteF1 (p k) (r k) kappa
    let limit : ℝ := Mediation31.f1 kappa c
    (∀ k : ℕ,
      center k = PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.Statlib.Imported.GaussianWishartD2.finiteF1 (p k) (r k) kappa ∧
      0 < center k ∧ center k < kappa⁻¹ ∧
      (∀ y : ℝ, (0 < y ∧ y⁻¹ = kappa +
        (∫ x : ℝ, x / (1 + ((p k : ℝ) / (r k : ℝ)) * y * x)
          ∂(Mediation31.radialLaw (p k)))) ↔ y = center k) ∧
      1 - kappa * center k ≠ 0) ∧
    Tendsto center atTop (𝓝 limit) ∧
    (0 < limit ∧ limit < kappa⁻¹ ∧ 1 - kappa * limit ≠ 0) ∧
    Tendsto (fun k : ℕ => (1 - kappa * center k)⁻¹) atTop (𝓝 ((1 - kappa * limit)⁻¹)) := by
  /- @proof-region region.target-node.session.92caf5e998c354ed begin -/
  intro kappa c p r hkappa hc hp_pos hr_pos hp_lim h_ratio center limit
  have hden (y : ℝ) (hy : y < kappa⁻¹) : 1 - kappa * y ≠ 0 := by
    have hh := mul_lt_mul_of_pos_left hy hkappa
    rw [mul_inv_cancel₀ hkappa.ne'] at hh
    linarith
  have hroot : 0 < limit ∧ kappa * limit + limit / (1 + c * limit) = 1 := by
    let b : ℝ := 1 - c + kappa
    let d : ℝ := Real.sqrt (b ^ 2 + 4 * c * kappa)
    have hd : 0 ≤ d := Real.sqrt_nonneg _
    have hd2 : d ^ 2 = b ^ 2 + 4 * c * kappa := Real.sq_sqrt (by positivity)
    have hb : b < d := by
      by_contra! hh
      have h₁ := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ b + d by linarith)
      have h₂ : 0 < c * kappa := mul_pos hc hkappa
      nlinarith
    have hL : limit = (d - b) / (2 * c * kappa) := by
      change (-b + d) / (2 * c * kappa) = _
      rw [sub_eq_add_neg, add_comm d]
    have hpos : 0 < limit := by
      rw [hL]
      exact div_pos (sub_pos.mpr hb) (by positivity)
    refine ⟨hpos, ?_⟩
    have hquad : c * kappa * limit ^ 2 + b * limit - 1 = 0 := by
      rw [hL]
      field_simp [hc.ne', hkappa.ne']
      nlinarith only [hd2]
    have hz : 0 < 1 + c * limit := by positivity
    field_simp [hz.ne']
    dsimp [b] at hquad
    nlinarith only [hquad]
  have hlimlt : limit < kappa⁻¹ := by
    have hs : 0 < limit / (1 + c * limit) := by have := hroot.1; positivity
    have hh : kappa * limit < 1 := by linarith [hroot.2]
    rw [← one_div, lt_div_iff₀ hkappa]
    simpa [mul_comm] using hh
  let a (k : ℕ) : ℝ := (p k : ℝ) / (r k : ℝ)
  let μ (k : ℕ) := Mediation31.radialLaw (p k)
  let Q (k : ℕ) (y x : ℝ) := y * x / (1 + a k * y * x)
  let A (k : ℕ) (y : ℝ) := kappa * y + ∫ x, Q k y x ∂μ k
  have ha (k : ℕ) : 0 ≤ a k := by dsimp [a]; positivity
  have hμ (k : ℕ) : IsProbabilityMeasure (μ k) := (radial_law_concentration_c35ea60f.1 _ (hp_pos k)).1
  have hxpos (k : ℕ) : ∀ᵐ x ∂μ k, 0 < x := (radial_law_concentration_c35ea60f.1 _ (hp_pos k)).2.1
  have hxint (k : ℕ) : Integrable (fun x : ℝ => x) (μ k) := (radial_law_concentration_c35ea60f.1 _ (hp_pos k)).2.2.1
  have hdenQ (k : ℕ) {y x : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) : 1 ≤ 1 + a k * y * x := by
    linarith [mul_nonneg (mul_nonneg (ha k) hy) hx]
  have hQint (k : ℕ) {y : ℝ} (hy : 0 ≤ y) : Integrable (Q k y) (μ k) := by
    apply ((hxint k).const_mul y).mono'
    · apply Measurable.aestronglyMeasurable
      dsimp [Q]
      fun_prop
    · filter_upwards [hxpos k] with x hx
      change ‖Q k y x‖ ≤ y * x
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact div_le_self (mul_nonneg hy hx.le) (hdenQ k hy hx.le)
      · exact div_nonneg (mul_nonneg hy hx.le) (le_trans zero_le_one (hdenQ k hy hx.le))
  have hQsub (k : ℕ) {y z x t : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hx : 0 ≤ x) (ht : 0 ≤ t) :
      Q k y x - Q k z t = (y * x - z * t) / ((1 + a k * y * x) * (1 + a k * z * t)) := by
    have h₁ : 0 < 1 + a k * y * x := zero_lt_one.trans_le (hdenQ k hy hx)
    have h₂ : 0 < 1 + a k * z * t := zero_lt_one.trans_le (hdenQ k hz ht)
    dsimp [Q]
    let B := 1 + a k * y * x
    let C := 1 + a k * z * t
    change y * x / B - z * t / C = (y * x - z * t) / (B * C)
    have hB : B ≠ 0 := h₁.ne'
    have hC : C ≠ 0 := h₂.ne'
    field_simp [hB, hC]
    dsimp [B, C]
    ring
  have hAorder (k : ℕ) {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) :
      kappa * (z - y) ≤ A k z - A k y := by
    have hz := hy.trans hyz
    have hI := integral_mono_ae (hQint k hy) (hQint k hz) (by
      filter_upwards [hxpos k] with x hx
      change Q k y x ≤ Q k z x
      apply sub_nonneg.mp
      rw [hQsub k hz hy hx.le hx.le]
      exact div_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hyz hx.le))
        (mul_nonneg (zero_le_one.trans (hdenQ k hz hx.le)) (zero_le_one.trans (hdenQ k hy hx.le))))
    dsimp [A]
    linarith
  have hAbsBound (k : ℕ) (f g b : ℝ → ℝ) (hf : Integrable f (μ k)) (hg : Integrable g (μ k))
      (hb : Integrable b (μ k)) (hle : ∀ᵐ x ∂μ k, |f x - g x| ≤ b x) :
      |(∫ x, f x ∂μ k) - ∫ x, g x ∂μ k| ≤ ∫ x, b x ∂μ k := by
    rw [← integral_sub hf hg]
    exact abs_integral_le_integral_abs.trans (integral_mono_ae (hf.sub hg).abs hb hle)
  have hAlip (k : ℕ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
      |A k y - A k z| ≤ (kappa + ∫ x, x ∂μ k) * |y - z| := by
    have hI := hAbsBound k (Q k y) (Q k z) (fun x => |y-z| * x)
      (hQint k hy) (hQint k hz) ((hxint k).const_mul _) (by
        filter_upwards [hxpos k] with x hx
        rw [hQsub k hy hz hx.le hx.le, abs_div]
        have hd : 1 ≤ (1 + a k * y * x) * (1 + a k * z * x) :=
          one_le_mul_of_one_le_of_one_le (hdenQ k hy hx.le) (hdenQ k hz hx.le)
        rw [abs_of_nonneg (zero_le_one.trans hd), ← sub_mul, abs_mul, abs_of_pos hx]
        exact div_le_self (mul_nonneg (abs_nonneg _) hx.le) hd)
    rw [integral_const_mul] at hI
    calc
      _ = |kappa * (y-z) + ((∫ x, Q k y x ∂μ k) - ∫ x, Q k z x ∂μ k)| := by dsimp [A]; ring_nf
      _ ≤ |kappa * (y-z)| + |(∫ x, Q k y x ∂μ k) - ∫ x, Q k z x ∂μ k| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_of_pos hkappa, add_mul]; linarith
  have hAiff (k : ℕ) (y : ℝ) (hy : 0 < y) :
      (y⁻¹ = kappa + ∫ x : ℝ, x / (1 + a k * y * x) ∂μ k) ↔ A k y = 1 := by
    have hQeq (x : ℝ) : Q k y x = y * (x / (1 + a k * y * x)) := by
      dsimp [Q]
      ring
    simp only [A, hQeq, integral_const_mul]
    let I := ∫ x : ℝ, x / (1 + a k * y * x) ∂μ k
    change (y⁻¹ = kappa + I) ↔ kappa * y + y * I = 1
    have he : kappa * y + y * I = y * (kappa + I) := by ring
    rw [he]
    constructor
    · intro h
      rw [← h, mul_inv_cancel₀ hy.ne']
    · intro h
      apply mul_left_cancel₀ hy.ne'
      rw [mul_inv_cancel₀ hy.ne', h]
  have hexists (k : ℕ) : ∃ y : ℝ, 0 < y ∧ y < kappa⁻¹ ∧ A k y = 1 := by
    letI := hμ k
    have hi : 0 < kappa⁻¹ := inv_pos.mpr hkappa
    have h0 : A k 0 = 0 := by simp [A, Q]
    have hL : 1 < A k kappa⁻¹ := by
      have hpos : ∀ᵐ x ∂μ k, 0 < Q k kappa⁻¹ x := by
        filter_upwards [hxpos k] with x hx
        exact div_pos (mul_pos hi hx) (zero_lt_one.trans_le (hdenQ k hi.le hx.le))
      have hs : (μ k) (Function.support (Q k kappa⁻¹)) = (μ k) Set.univ := by
        apply measure_congr
        filter_upwards [hpos] with x hx
        apply propext
        change x ∈ Function.support (Q k kappa⁻¹) ↔ x ∈ Set.univ
        simp [Function.mem_support, hx.ne']
      have hI := (integral_pos_iff_support_of_nonneg_ae (hpos.mono fun x hx => hx.le) (hQint k hi.le)).2
        (by rw [hs]; simp)
      dsimp [A]
      rw [mul_inv_cancel₀ hkappa.ne']
      linarith
    have hcont : ContinuousOn (A k) (Set.Icc 0 kappa⁻¹) := by
      rw [Metric.continuousOn_iff]
      intro z hz ε hε
      let C := kappa + ∫ x, x ∂μ k
      have hC : 0 < C := add_pos_of_pos_of_nonneg hkappa (integral_nonneg_of_ae ((hxpos k).mono fun x hx => hx.le))
      refine ⟨ε / C, div_pos hε hC, ?_⟩
      intro y hy hd
      rw [Real.dist_eq] at hd ⊢
      have h := (lt_div_iff₀ hC).mp hd
      exact (hAlip k hy.1 hz.1).trans_lt (by simpa [mul_comm, C] using h)
    have hone : (1 : ℝ) ∈ Set.Icc (A k 0) (A k kappa⁻¹) := ⟨by rw [h0]; norm_num, hL.le⟩
    obtain ⟨y, hy, hyA⟩ := intermediate_value_Icc hi.le hcont hone
    refine ⟨y, lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_, hyA⟩
    · intro he
      rw [← he, h0] at hyA
      norm_num at hyA
    · intro he
      rw [← he, hyA] at hL
      exact (lt_irrefl _) hL
  have hunique (k : ℕ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hyA : A k y = 1) (hzA : A k z = 1) : y = z := by
    have aux (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) (hsA : A k s = 1) (htA : A k t = 1) : False := by
      have h := hAorder k hs hst.le
      rw [hsA, htA, sub_self] at h
      exact (not_lt_of_ge h) (mul_pos hkappa (sub_pos.mpr hst))
    rcases lt_trichotomy y z with h | h | h
    · exact (aux y z hy h hyA hzA).elim
    · exact h
    · exact (aux z y hz h hzA hyA).elim
  have hfinite (k : ℕ) : 0 < center k ∧ center k < kappa⁻¹ ∧
      (∀ y : ℝ, (0 < y ∧ y⁻¹ = kappa + (∫ x : ℝ, x / (1 + a k * y * x) ∂μ k)) ↔ y = center k) := by
    obtain ⟨y, hy, hylt, hyA⟩ := hexists k
    let I (s : ℝ) := ∫ x : ℝ, x / (1 + a k * s * x) ∂μ k
    let v := y⁻¹ / kappa - 1
    have hyinv : kappa < y⁻¹ := (lt_inv_comm₀ hy hkappa).mp hylt
    have hv : 0 < v := sub_pos.mpr ((lt_div_iff₀ hkappa).2 (by simpa using hyinv))
    have hve : kappa * (1 + v) = y⁻¹ := by
      dsimp [v]
      field_simp [hkappa.ne']
      <;> ring
    have hcanon : Mediation31.finiteG2 (p k) (r k) kappa = v := by
      unfold Mediation31.finiteG2
      suffices hset : {w : ℝ | 0 < w ∧ kappa * w =
          ∫ x : ℝ, x / (1 + (a k / (kappa * (1 + w))) * x) ∂μ k} = {v} by
        change sInf {w : ℝ | 0 < w ∧ kappa * w =
          ∫ x : ℝ, x / (1 + (a k / (kappa * (1 + w))) * x) ∂μ k} = v
        rw [hset, csInf_singleton]
      ext w
      change (0 < w ∧ kappa * w = I ((kappa * (1 + w))⁻¹)) ↔ w ∈ ({v} : Set ℝ)
      rw [Set.mem_singleton_iff]
      constructor
      · rintro ⟨hw, hwI⟩
        let s := (kappa * (1 + w))⁻¹
        have hs : 0 < s := by dsimp [s]; positivity
        have hsI : s⁻¹ = kappa + I s := by
          change ((kappa * (1 + w))⁻¹)⁻¹ = kappa + I s
          rw [inv_inv, ← hwI]
          ring
        have he : s = y := hunique k hs.le hy.le ((hAiff k s hs).mp hsI) hyA
        have he' := congrArg (fun t : ℝ => t⁻¹) he
        change ((kappa * (1 + w))⁻¹)⁻¹ = y⁻¹ at he'
        rw [inv_inv, ← hve] at he'
        have hh := mul_left_cancel₀ hkappa.ne' he'
        linarith
      · rintro rfl
        refine ⟨hv, ?_⟩
        rw [hve, inv_inv]
        have hyi : y⁻¹ = kappa + I y := (hAiff k y hy).mpr hyA
        linarith
    have hcenter : center k = y := by
      simp only [center, Mediation31.finiteF1, if_neg (Nat.ne_of_gt (hp_pos k)), hcanon, hve, inv_inv]
    rw [hcenter]
    refine ⟨hy, hylt, fun s => ?_⟩
    constructor
    · rintro ⟨hs, hsI⟩
      exact hunique k hs.le hy.le ((hAiff k s hs).mp hsI) hyA
    · rintro rfl
      exact ⟨hy, (hAiff k _ hy).mpr hyA⟩
  have hident (k : ℕ) : center k = PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.Statlib.Imported.GaussianWishartD2.finiteF1 (p k) (r k) kappa := by
    unfold PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.Statlib.Imported.GaussianWishartD2.finiteF1
    have heq : PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.Statlib.Imported.GaussianWishartD2.radialLaw (p k) = μ k := by rfl
    rw [heq]
    change center k = sInf {f : ℝ | 0 < f ∧ f < kappa⁻¹ ∧
      f⁻¹ = kappa + ∫ x : ℝ, x / (1 + a k * f * x) ∂μ k}
    have he : {f : ℝ | 0 < f ∧ f < kappa⁻¹ ∧ f⁻¹ = kappa + ∫ x : ℝ, x / (1 + a k * f * x) ∂μ k} = {center k} := by
      ext f
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hf, _, hfI⟩
        exact ((hfinite k).2.2 f).mp ⟨hf, hfI⟩
      · rintro rfl
        exact ⟨(hfinite k).1, (hfinite k).2.1, (((hfinite k).2.2 _).mpr rfl).2⟩
    rw [he, csInf_singleton]
  have hconv : Tendsto center atTop (𝓝 limit) := by
    let B (k : ℕ) := ∫ x : ℝ, |x - 1| ∂μ k
    have hB : Tendsto B atTop (𝓝 0) := radial_law_concentration_c35ea60f.2 p hp_pos hp_lim
    have hL := hroot.1
    have hErr (k : ℕ) : |(∫ x, Q k limit x ∂μ k) - Q k limit 1| ≤ limit * B k := by
      letI := hμ k
      have hBint : Integrable (fun x : ℝ => |x - 1|) (μ k) := (radial_law_concentration_c35ea60f.1 _ (hp_pos k)).2.2.2
      have hh := hAbsBound k (Q k limit) (fun _ => Q k limit 1) (fun x => limit * |x - 1|)
        (hQint k hL.le) (integrable_const _) (hBint.const_mul _) (by
          filter_upwards [hxpos k] with x hx
          rw [hQsub k hL.le hL.le hx.le zero_le_one, abs_div]
          have hd : 1 ≤ (1 + a k * limit * x) * (1 + a k * limit * 1) :=
            one_le_mul_of_one_le_of_one_le (hdenQ k hL.le hx.le) (hdenQ k hL.le zero_le_one)
          rw [abs_of_nonneg (zero_le_one.trans hd), ← mul_sub, abs_mul, abs_of_pos hL]
          exact div_le_self (mul_nonneg hL.le (abs_nonneg _)) hd)
      rw [integral_const_mul, integral_const] at hh
      simpa [B] using hh
    have hQt : Tendsto (fun k => Q k limit 1) atTop (𝓝 (limit / (1 + c * limit))) := by
      have hdenlim : 1 + c * limit ≠ 0 := by positivity
      have ha' : Tendsto a atTop (𝓝 c) := h_ratio
      simpa [Q] using (tendsto_const_nhds (x := limit)).div
        (tendsto_const_nhds.add (ha'.mul (tendsto_const_nhds (x := limit)))) hdenlim
    have hAt : Tendsto (fun k => A k limit) atTop (𝓝 1) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h₁ := (Metric.tendsto_nhds.mp (tendsto_const_nhds.mul hB :
        Tendsto (fun k => limit * B k) atTop (𝓝 (limit * 0)))) (ε / 2) (by positivity)
      have h₂ := Metric.tendsto_nhds.mp hQt (ε / 2) (by positivity)
      filter_upwards [h₁, h₂] with k hk₁ hk₂
      rw [Real.dist_eq, mul_zero, sub_zero] at hk₁
      rw [Real.dist_eq] at hk₂ ⊢
      let J := ∫ x, Q k limit x ∂μ k
      have he : A k limit - 1 = (J - Q k limit 1) + (Q k limit 1 - limit / (1 + c * limit)) := by
        change kappa * limit + J - 1 = _
        linarith [hroot.2]
      rw [he]
      refine (abs_add_le _ _).trans_lt ?_
      have h₃ : |J - Q k limit 1| < ε / 2 := (hErr k).trans_lt ((le_abs_self _).trans_lt hk₁)
      linarith
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hAt (kappa * ε) (mul_pos hkappa hε)] with k hk
    rw [Real.dist_eq] at hk ⊢
    have hck := (hfinite k).1
    have hAc := (hAiff k _ hck).mp (((hfinite k).2.2 _).mpr rfl).2
    have hbound : kappa * |center k - limit| ≤ |A k limit - 1| := by
      rcases le_total (center k) limit with h | h
      · have hh := hAorder k hck.le h
        rw [hAc] at hh
        rw [abs_sub_comm (center k), abs_of_nonneg (sub_nonneg.mpr h)]
        exact hh.trans (le_abs_self _)
      · have hh := hAorder k hL.le h
        rw [hAc] at hh
        rw [abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm (A k limit)]
        exact hh.trans (le_abs_self _)
    exact (lt_of_mul_lt_mul_left (hbound.trans_lt hk) hkappa.le)
  refine ⟨fun k => ⟨hident k, (hfinite k).1, (hfinite k).2.1, (hfinite k).2.2, hden _ (hfinite k).2.1⟩,
    hconv, ⟨hroot.1, hlimlt, hden _ hlimlt⟩, ?_⟩
  exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul hconv)).inv₀ (hden _ hlimlt)
  /- @proof-region region.target-node.session.92caf5e998c354ed end -/

end Statlib.Imported

