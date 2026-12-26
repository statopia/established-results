import Lean
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Vocabulary
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Base
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ProvedNodes.Node_1017230548_7a6abac5_6de9325d
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ProvedNodes.Node_1267813493_e6ceca3f_40031978
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ExternalNodes.Node_c83676ebf49d8404681a
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ExternalNodes.Node_d7613c4983579c33b2c2

namespace PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9



open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem expected_maximum_chaining_b1cca575 : ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} {ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
        (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
        (n p : ℕ) (delta : ℝ) (xi : Fin n → Ω → Fin p → ℝ)
        (W : Ω → Fin p → ℝ) (Z : ΩG → Fin p → ℝ) (Sigma : Matrix (Fin p) (Fin p) ℝ),
        0 < n → 0 < p → 0 ≤ delta →
        (∀ i : Fin n, Measurable (xi i)) →
        iIndepFun xi P →
        (∀ i : Fin n, (∫ (ω : Ω), xi i ω ∂P) = 0) →
        (∀ i : Fin n, ∀ᵐ (ω : Ω) ∂P, ‖xi i ω‖ ≤ delta) →
        Measurable W →
        (W =ᵐ[P] (fun ω : Ω => ∑ i : Fin n, xi i ω)) →
        (∀ j k : Fin p, Sigma j k = covariance (fun ω => W ω j) (fun ω => W ω k) P) →
        (∀ j : Fin p, Sigma j j = 1) →
        Measurable Z →
        IsGaussian (Measure.map Z Q) →
        (∫ (ω : ΩG), Z ω ∂Q) = 0 →
        (∀ j k : Fin p, covariance (fun ω => Z ω j) (fun ω => Z ω k) Q = Sigma j k) →
        let L : ℝ := Real.log (Real.exp 1 * (p : ℝ))
        let g : ℝ := ∫ (ω : ΩG), ‖Z ω‖ ∂Q
        (∫ (ω : Ω), ‖W ω‖ ∂P) ≤ C * (g + delta * L) := by
  /- @proof-region region.target-node.session.9e552ced45980889 begin -/
  classical
  obtain ⟨B, hB, bernstein⟩ := statopia_math_node_1267813493_e6ceca3f.{u_1}
  obtain ⟨C, hC, chain⟩ := ext_dirksen_s_mixed_tail_chaining_bound_21_theorem_3_d7613c49.{u_1, 0} B hB
  obtain ⟨A, hA, majorizing⟩ := ext_gaussian_majorizing_measure_theorem_as_recalled_c83676eb.{u_2, 0}
  let g0 : ℝ := ∫ x : ℝ, |x| ∂(gaussianReal 0 1)
  have hg0 : 0 < g0 := by
    have hi : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
      (IsGaussian.integrable_id (μ := gaussianReal 0 1)).abs
    have hnon : 0 ≤ᵐ[gaussianReal 0 1] (fun x : ℝ => |x|) :=
      Filter.Eventually.of_forall fun x => abs_nonneg x
    have hnon' : 0 ≤ g0 := integral_nonneg fun x => abs_nonneg x
    by_contra! h
    have hz : g0 = 0 := le_antisymm h hnon'
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnon hi).mp hz
    have he : (id : ℝ → ℝ) =ᵐ[gaussianReal 0 1] 0 := by
      filter_upwards [hae] with x hx
      change |x| = 0 at hx
      exact abs_eq_zero.mp hx
    have hv := variance_congr he
    rw [variance_id_gaussianReal, variance_zero] at hv
    norm_num at hv
  refine ⟨C * (2 * A + 4 / Real.log 2) + 5 / g0, by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity, ?_⟩
  intro Ω ΩG _ _ P Q _ _ n p delta xi W Z Sigma hn hp hd hxi hind hxi0 hbound
    hW hsum hcov hdiag hZ hgauss hZ0 hZcov
  dsimp only
  let j0 : Fin p := ⟨0, hp⟩
  let d1 : Fin p → Fin p → ℝ := fun s t => if s = t then 0 else 2 * delta
  let d2 : Fin p → Fin p → ℝ := fun s t =>
    Real.sqrt (∫ w, |Z w s - Z w t| ^ (2 : ℕ) ∂Q)
  have hd1 : (∀ s t, 0 ≤ d1 s t) ∧ (∀ t, d1 t t = 0) ∧
      (∀ s t, d1 s t = d1 t s) ∧ (∀ s t r, d1 s r ≤ d1 s t + d1 t r) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s t
      unfold d1
      split <;> positivity
    · intro t
      simp [d1]
    · intro s t
      simp [d1, eq_comm]
    · intro s t r
      by_cases hst : s = t
      · subst t
        simp [d1]
      by_cases htr : t = r
      · subst r
        simp [d1]
      by_cases hsr : s = r
      · simp only [d1, hsr, if_true]
        split <;> positivity
      · simp [d1, hst, htr, hsr]
        <;> linarith
  let E := Fin p → ℝ
  let pr (j : Fin p) : E →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have pr_apply (j : Fin p) (x : E) : pr j x = x j := rfl
  have hW2 (j : Fin p) : MemLp (fun w => W w j) 2 P :=
    (independent_linear_contrast_moments_7a6abac5 P n p delta xi W (pr j)
      hd hxi hind hxi0 hbound hW hsum).2.2.2.1
  have hW0 (j : Fin p) : (∫ w, W w j ∂P) = 0 :=
    (independent_linear_contrast_moments_7a6abac5 P n p delta xi W (pr j)
      hd hxi hind hxi0 hbound hW hsum).2.2.2.2.2.2.1
  letI : IsGaussian (Measure.map Z Q) := hgauss
  have hZ2v : MemLp Z 2 Q :=
    (IsGaussian.memLp_id (Measure.map Z Q) 2 (by norm_num)).comp_of_map hZ.aemeasurable
  have hZ2 (j : Fin p) : MemLp (fun w => Z w j) 2 Q :=
    (IsGaussian.memLp_dual (Measure.map Z Q) (pr j) 2 (by norm_num)).comp_of_map hZ.aemeasurable
  have hZm (j : Fin p) : (∫ w, Z w j ∂Q) = 0 := by
    change (∫ w, pr j (Z w) ∂Q) = 0
    rw [(pr j).integral_comp_comm (hZ2v.integrable (by norm_num)), hZ0]
    simp
  have hWprod (j k : Fin p) : (∫ w, W w j * W w k ∂P) = Sigma j k := by
    rw [hcov, covariance_eq_sub (hW2 j) (hW2 k), hW0 j, zero_mul, sub_zero]
    rfl
  have hZprod (j k : Fin p) : (∫ w, Z w j * Z w k ∂Q) = Sigma j k := by
    rw [← hZcov, covariance_eq_sub (hZ2 j) (hZ2 k), hZm j, zero_mul, sub_zero]
    rfl
  have expandSq :
      (∀ (f g : Ω → ℝ), MemLp f 2 P → MemLp g 2 P →
        (∫ w, (f w - g w)^2 ∂P) =
          (∫ w, f w * f w ∂P) + (∫ w, g w * g w ∂P) - 2 * (∫ w, f w * g w ∂P)) ∧
      (∀ (f g : ΩG → ℝ), MemLp f 2 Q → MemLp g 2 Q →
        (∫ w, (f w - g w)^2 ∂Q) =
          (∫ w, f w * f w ∂Q) + (∫ w, g w * g w ∂Q) - 2 * (∫ w, f w * g w ∂Q)) := by
    constructor <;> intro f g hf hg
    all_goals
      have hff : Integrable (fun w => f w * f w) _ := hf.integrable_mul hf
      have hgg : Integrable (fun w => g w * g w) _ := hg.integrable_mul hg
      have hfg : Integrable (fun w => f w * g w) _ := hf.integrable_mul hg
      calc
        _ = ∫ w, (f w * f w + g w * g w) - 2 * (f w * g w) ∂ _ := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun w => by ring)
        _ = _ := by
          have hh : Integrable (fun w => f w * f w + g w * g w) _ := hff.add hgg
          rw [integral_sub hh (hfg.const_mul 2), integral_add hff hgg, integral_const_mul]
  have hsq (s t : Fin p) : (∫ w, (W w t - W w s)^2 ∂P) =
      (∫ w, |Z w s - Z w t|^2 ∂Q) := by
    have hfun : (fun w => |Z w s - Z w t|^2) = fun w => (Z w t - Z w s)^2 := by
      funext w
      rw [abs_sub_comm, sq_abs]
    rw [hfun]
    rw [expandSq.1 _ _ (hW2 t) (hW2 s), expandSq.2 _ _ (hZ2 t) (hZ2 s)]
    simp only [hWprod, hZprod]
  have htail (s t : Fin p) (u : ℝ) (hu : 0 < u) :
      P.real {w | |W w t - W w s| > B * (Real.sqrt u * d2 s t + u * d1 s t)} ≤
        2 * Real.exp (-u) := by
    by_cases he : s = t
    · subst t
      simp [d1, d2]
      positivity
    obtain ⟨hm, _, _, _, hi, hzero, _, hae, hvar⟩ :=
      independent_linear_contrast_moments_7a6abac5 P n p delta xi W (pr t - pr s)
        hd hxi hind hxi0 hbound hW hsum
    let D : Fin n → Ω → ℝ := fun i w => xi i w t - xi i w s
    have hDb (i : Fin n) : ∀ᵐ w ∂P, |D i w| ≤ 2 * delta := by
      filter_upwards [hbound i] with w hw
      have ht : |xi i w t| ≤ delta := (norm_le_pi_norm (xi i w) t).trans hw
      have hs : |xi i w s| ≤ delta := (norm_le_pi_norm (xi i w) s).trans hw
      exact (abs_sub _ _).trans (by linarith)
    have ht := bernstein P n D (2 * delta) (by positivity) hm hi hzero hDb u hu
    change (∑ i, ∫ w, (D i w)^2 ∂P) = (∫ w, (W w t - W w s)^2 ∂P) at hvar
    rw [hvar, hsq] at ht
    have heq : ({w | B * (d2 s t * Real.sqrt u + (2 * delta) * u) < |∑ i, D i w|} : Set Ω)
        =ᵐ[P] {w | |W w t - W w s| > B * (Real.sqrt u * d2 s t + u * d1 s t)} := by
      filter_upwards [hae] with w hw
      change W w t - W w s = ∑ i, D i w at hw
      change (B * (d2 s t * Real.sqrt u + (2 * delta) * u) < |∑ i, D i w|) =
        (B * (Real.sqrt u * d2 s t + u * d1 s t) < |W w t - W w s|)
      simp only [hw, d1, if_neg he, mul_comm (d2 s t) (Real.sqrt u), mul_comm (2 * delta) u]
    rw [Measure.real, ← measure_congr heq]
    exact ht
  have e2 (f : ΩG → ℝ) (hf : MemLp f 2 Q) :
      eLpNorm f 2 Q = ENNReal.ofReal (Real.sqrt (∫ w, |f w|^2 ∂Q)) := by
    rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
    have htwo : (2 : ENNReal).toReal = 2 := by norm_num
    rw [htwo]
    simp only [Real.norm_eq_abs]
    congr 1
    norm_num [one_div]
  have hd2 : (∀ s t, 0 ≤ d2 s t) ∧ (∀ t, d2 t t = 0) ∧
      (∀ s t, d2 s t = d2 t s) ∧ (∀ s t r, d2 s r ≤ d2 s t + d2 t r) := by
    refine ⟨fun _ _ => Real.sqrt_nonneg _, fun t => by simp [d2], ?_, ?_⟩
    · intro s t
      simp only [d2]
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun w => by simp only [abs_sub_comm (Z w s) (Z w t)]
    · intro s t r
      let f : ΩG → ℝ := fun w => Z w s - Z w t
      let g : ΩG → ℝ := fun w => Z w t - Z w r
      have hf : MemLp f 2 Q := (hZ2 s).sub (hZ2 t)
      have hg : MemLp g 2 Q := (hZ2 t).sub (hZ2 r)
      have hfg : f + g = fun w => Z w s - Z w r := by
        funext w
        change (Z w s - Z w t) + (Z w t - Z w r) = _
        ring
      have h := eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable (by norm_num : (1 : ENNReal) ≤ 2)
      have h₁ : eLpNorm f 2 Q = ENNReal.ofReal (d2 s t) := e2 f hf
      have h₂ : eLpNorm g 2 Q = ENNReal.ofReal (d2 t r) := e2 g hg
      have h₃ : eLpNorm (f + g) 2 Q = ENNReal.ofReal (d2 s r) := by
        rw [hfg]
        exact e2 _ ((hZ2 s).sub (hZ2 r))
      rw [h₁, h₂, h₃, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] at h
      exact (ENNReal.ofReal_le_ofReal_iff (by unfold d2; positivity)).mp h
  have hWi (j : Fin p) : Integrable (fun w => W w j) P := (hW2 j).integrable (by norm_num)
  have hZi (j : Fin p) : Integrable (fun w => Z w j) Q := (hZ2 j).integrable (by norm_num)
  have hchain := chain P j0 (fun t w => W w t) d1 d2 hWi
    (fun d hd' => hd'.elim (fun h => h ▸ hd1) (fun h => h ▸ hd2)) htail
  have hg2 := majorizing Q (fun t w => Z w t) j0
    (fun t => (pr t).continuous.measurable.comp hZ) hgauss hZm
  let L : ℝ := Real.log (Real.exp 1 * (p : ℝ))
  let g : ℝ := ∫ w, ‖Z w‖ ∂Q
  let netsTy := {N : ℕ → Finset (Fin p) // (N 0).card = 1 ∧
      ∀ k : ℕ, 1 ≤ k → (N k).card ≤ 2 ^ (2 ^ k)}
  let value (a : ℝ) (d : Fin p → Fin p → ℝ) (N : ℕ → Finset (Fin p)) : ENNReal :=
    ⨆ t : Fin p, ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / a)) *
      (⨅ s : {x : Fin p // x ∈ N k}, ENNReal.ofReal (d t s.val))
  let G (a : ℝ) (d : Fin p → Fin p → ℝ) : ENNReal := ⨅ N : netsTy, value a d N.val
  have g2le : G 2 d2 ≤ ENNReal.ofReal (A * (∫ w, ⨆ t : Fin p, |Z w t - Z w j0| ∂Q)) := by
    dsimp only at hg2
    refine le_trans ?_ hg2
    apply le_sInf
    rintro a ⟨N, hN, h0, hk, rfl⟩
    exact iInf_le (fun M : netsTy => value 2 d2 M.val) ⟨N, h0, hk⟩
  let m := Nat.log 2 p + 1
  let K := Nat.log 2 m + 1
  have hm : 0 < m := by dsimp [m]; omega
  have hK : 0 < K := by dsimp [K]; omega
  have hpK : p ≤ 2 ^ (2 ^ K) := by
    have hp' : p < 2 ^ m := Nat.lt_pow_succ_log_self (by decide) p
    have hm' : m < 2 ^ K := Nat.lt_pow_succ_log_self (by decide) m
    exact hp'.le.trans (by gcongr <;> omega)
  let N (k : ℕ) : Finset (Fin p) := if k < K then {j0} else Finset.univ
  let N' : netsTy := ⟨N, by
    constructor
    · simp [N, hK]
    · intro k hk
      by_cases h : k < K
      · simp only [N, if_pos h, Finset.card_singleton]
        have hpos : 0 < (2 : ℕ) ^ (2 ^ k) := by positivity
        omega
      · simp only [N, if_neg h, Finset.card_univ, Fintype.card_fin]
        exact hpK.trans (by gcongr <;> omega)⟩
  have g1pre : G 1 d1 ≤ ENNReal.ofReal ((2 : ℝ)^K * (2 * delta)) := by
    refine (iInf_le (fun M : netsTy => value 1 d1 M.val) N').trans ?_
    apply iSup_le
    intro t
    let a (k : ℕ) : ENNReal := ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 1)) *
      (⨅ s : {x : Fin p // x ∈ N k}, ENNReal.ofReal (d1 t s.val))
    change (∑' k, a k) ≤ _
    have ahigh (k : ℕ) (hk : ¬ k < K) : a k = 0 := by
      have ht : t ∈ N k := by simp [N, hk]
      have hh := iInf_le (fun s : {x : Fin p // x ∈ N k} => ENNReal.ofReal (d1 t s.val)) ⟨t, ht⟩
      have hzero : (⨅ s : {x : Fin p // x ∈ N k}, ENNReal.ofReal (d1 t s.val)) = 0 := by
        apply le_antisymm _ bot_le
        simpa only [hd1.2.1, ENNReal.ofReal_zero] using hh
      simp [a, hzero]
    have alow (k : ℕ) (hk : k < K) : a k ≤ ENNReal.ofReal ((2 : ℝ)^k * (2 * delta)) := by
      have hj : j0 ∈ N k := by simp [N, hk]
      unfold a
      rw [div_one, Real.rpow_natCast, ENNReal.ofReal_mul (by positivity)]
      gcongr
      refine (iInf_le (fun s : {x : Fin p // x ∈ N k} => ENNReal.ofReal (d1 t s.val)) ⟨j0, hj⟩).trans ?_
      apply ENNReal.ofReal_le_ofReal
      by_cases h : t = j0 <;> simp [d1, h, hd]
    rw [tsum_eq_sum (s := Finset.range K) (fun k hk => ahigh k (by simpa using hk))]
    calc
      _ ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal ((2 : ℝ)^k * (2 * delta)) :=
        Finset.sum_le_sum (fun k hk => alow k (Finset.mem_range.mp hk))
      _ ≤ _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity), ← Finset.sum_mul]
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h := geom_sum_mul_add (1 : ℝ) K
        norm_num at h
        linarith
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hL : L = 1 + Real.log (p : ℝ) := by
    simp [L, Real.log_mul (Real.exp_pos _).ne' hpR.ne']
  have hL0 : 0 ≤ L := by
    have hpp : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1) hpp
    rw [Real.log_one] at h
    linarith
  have hmR : (m : ℝ) ≤ L / Real.log 2 := by
    have hpLogN := Nat.pow_log_le_self 2 hp.ne'
    have hpLog : (2 : ℝ) ^ Nat.log 2 p ≤ p := by exact_mod_cast hpLogN
    have h := Real.log_le_log (by positivity) hpLog
    rw [Real.log_pow] at h
    apply (le_div_iff₀ hlog2).mpr
    simp only [m, Nat.cast_add, Nat.cast_one]
    rw [add_mul, one_mul, hL]
    linarith
  have hKR : (2 : ℝ)^K ≤ 2 * (m : ℝ) := by
    have hh := Nat.pow_log_le_self 2 hm.ne'
    have hh' : (2 : ℝ) ^ Nat.log 2 m ≤ m := by exact_mod_cast hh
    dsimp only [K]
    rw [pow_succ, mul_comm]
    gcongr
  let D : ℝ := 4 / Real.log 2
  have hD : 0 < D := by unfold D; positivity
  have g1le : (G 1 d1).toReal ≤ D * (delta * L) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top g1pre
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    refine h.trans ?_
    calc
      (2 : ℝ)^K * (2 * delta) ≤ (2 * (m : ℝ)) * (2 * delta) := by gcongr
      _ ≤ (2 * (L / Real.log 2)) * (2 * delta) := by gcongr
      _ = _ := by dsimp only [D]; ring
  have hzmeas (j : Fin p) : Measurable (fun w => Z w j) := (pr j).continuous.measurable.comp hZ
  have hg0le : g0 ≤ g := by
    let ell := pr j0
    have hell : Measurable ell := ell.continuous.measurable
    have hmap := IsGaussian.map_eq_gaussianReal (μ := Measure.map Z Q) ell
    rw [Measure.map_map hell hZ, integral_map hZ.aemeasurable hell.aestronglyMeasurable,
      variance_map hell.aemeasurable hZ.aemeasurable] at hmap
    change Measure.map (fun w => Z w j0) Q = gaussianReal (∫ w, Z w j0 ∂Q)
      (variance (fun w => Z w j0) Q).toNNReal at hmap
    rw [← covariance_self (hzmeas j0).aemeasurable, hZcov, hdiag, hZm, Real.toNNReal_one] at hmap
    have he := integral_map (μ := Q) (hzmeas j0).aemeasurable
      (measurable_id.abs.aestronglyMeasurable : AEStronglyMeasurable (fun x : ℝ => |x|) _)
    rw [hmap] at he
    change g0 = (∫ w, |Z w j0| ∂Q) at he
    rw [he]
    exact integral_mono (hZi j0).abs (hZ2v.integrable (by norm_num)).norm
      (fun w => norm_le_pi_norm (Z w) j0)
  letI : Nonempty (Fin p) := ⟨j0⟩
  let IW (w : Ω) : ℝ := ⨆ j : Fin p, |W w j - W w j0|
  let IZ (w : ΩG) : ℝ := ⨆ j : Fin p, |Z w j - Z w j0|
  have hIZle (w : ΩG) : IZ w ≤ 2 * ‖Z w‖ := by
    apply ciSup_le
    intro j
    have h₁ := norm_le_pi_norm (Z w) j
    have h₂ := norm_le_pi_norm (Z w) j0
    exact (abs_sub _ _).trans (by change |Z w j| ≤ _ at h₁; change |Z w j0| ≤ _ at h₂; linarith)
  have hIZ0 (w : ΩG) : 0 ≤ IZ w :=
    (abs_nonneg _).trans (le_ciSup (Set.finite_range (fun j => |Z w j - Z w j0|)).bddAbove j0)
  have hIZm : Measurable IZ := Measurable.iSup fun j => ((hzmeas j).sub (hzmeas j0)).abs
  have hZI : Integrable (fun w => 2 * ‖Z w‖) Q := (hZ2v.integrable (by norm_num)).norm.const_mul 2
  have hIZi : Integrable IZ Q := hZI.mono' hIZm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (hIZ0 w)]; exact hIZle w)
  have g2final : (G 2 d2).toReal ≤ 2 * A * g := by
    have hg := integral_mono hIZi hZI hIZle
    rw [integral_const_mul] at hg
    have hh : G 2 d2 ≤ ENNReal.ofReal (2 * A * g) := by
      refine g2le.trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        A * (∫ w, IZ w ∂Q) ≤ A * (2 * g) := mul_le_mul_of_nonneg_left hg hA.le
        _ = _ := by ring
    have hgpos : 0 < g := hg0.trans_le hg0le
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * A * g)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  have hwmeas (j : Fin p) : Measurable (fun w => W w j) := (pr j).continuous.measurable.comp hW
  have hIWm : Measurable IW := Measurable.iSup fun j => ((hwmeas j).sub (hwmeas j0)).abs
  have hIW0 (w : Ω) : 0 ≤ IW w :=
    (abs_nonneg _).trans (le_ciSup (Set.finite_range (fun j => |W w j - W w j0|)).bddAbove j0)
  have hIWle (w : Ω) : IW w ≤ ∑ j : Fin p, |W w j - W w j0| := by
    apply ciSup_le
    intro j
    exact Finset.single_le_sum (f := fun k => |W w k - W w j0|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  have hIWi : Integrable IW P := by
    have hh : Integrable (fun w => ∑ j : Fin p, |W w j - W w j0|) P :=
      integrable_finset_sum _ (fun j _ => ((hWi j).sub (hWi j0)).abs)
    exact hh.mono' hIWm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (hIW0 w)]; exact hIWle w)
  have hWle (w : Ω) : ‖W w‖ ≤ IW w + |W w j0| := by
    apply (pi_norm_le_iff_of_nonneg (add_nonneg (hIW0 w) (abs_nonneg _))).2
    intro j
    change |W w j| ≤ _
    have hh : |W w j - W w j0| ≤ IW w :=
      le_ciSup (Set.finite_range (fun j => |W w j - W w j0|)).bddAbove j
    simpa only [sub_add_cancel] using (abs_add_le (W w j - W w j0) (W w j0)).trans
      (by linarith : |W w j - W w j0| + |W w j0| ≤ IW w + |W w j0|)
  have hWexp : (∫ w, ‖W w‖ ∂P) ≤ (∫ w, IW w ∂P) + (∫ w, |W w j0| ∂P) := by
    have hi := hIWi.add (hWi j0).abs
    have hj : Integrable (fun w => ‖W w‖) P := hi.mono' hW.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hWle w)
    rw [← integral_add hIWi (hWi j0).abs]
    exact integral_mono hj hi hWle
  have hWabs (j : Fin p) : (∫ w, |W w j| ∂P) ≤ 1 := by
    let f : Ω → ℝ := fun w => W w j
    have hf : MemLp f 2 P := hW2 j
    have h₁ : eLpNorm f 1 P = ENNReal.ofReal (∫ w, |W w j| ∂P) := by
      rw [(hf.mono_exponent (by norm_num : (1 : ENNReal) ≤ 2)).eLpNorm_eq_integral_rpow_norm
        (by norm_num) (by norm_num)]
      simp [Real.norm_eq_abs, f]
    have h₂ : eLpNorm f 2 P = ENNReal.ofReal 1 := by
      rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
      have htwo : (2 : ENNReal).toReal = 2 := by norm_num
      have hvar : (∫ w, |W w j| ^ (2 : ℝ) ∂P) = 1 := by
        have he : (fun w => |W w j| ^ (2 : ℝ)) = fun w => W w j * W w j := by
          funext w
          change |W w j| ^ (2 : ℝ) = _
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, pow_two]
        rw [he, hWprod, hdiag]
      rw [htwo]
      simp only [Real.norm_eq_abs, f, hvar, Real.one_rpow]
    have h := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ENNReal) ≤ 2) hf.aestronglyMeasurable
    rw [h₁, h₂] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp h
  have hadd : (⨆ j : Fin p, ∫ w, |W w j - W w j0| ∂P) ≤ 2 := by
    apply ciSup_le
    intro j
    calc
      _ ≤ ∫ w, (|W w j| + |W w j0|) ∂P :=
        integral_mono ((hWi j).sub (hWi j0)).abs ((hWi j).abs.add (hWi j0).abs)
          (fun w => abs_sub _ _)
      _ = (∫ w, |W w j| ∂P) + (∫ w, |W w j0| ∂P) := integral_add (hWi j).abs (hWi j0).abs
      _ ≤ 2 := by linarith [hWabs j, hWabs j0]
  change (∫ w, IW w ∂P) ≤ C * ((G 2 d2).toReal + (G 1 d1).toReal) +
    2 * (⨆ j : Fin p, ∫ w, |W w j - W w j0| ∂P) at hchain
  have hlast : (∫ w, ‖W w‖ ∂P) ≤ C * (2 * A * g + D * (delta * L)) + 5 := by
    calc
      _ ≤ _ := hWexp
      _ ≤ _ := add_le_add hchain (hWabs j0)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (add_le_add g2final g1le) hC.le
        linarith
  have habsorb : 5 ≤ (5 / g0) * g := by
    calc
      5 = (5 / g0) * g0 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hg0le (by positivity)
  have hgpos : 0 ≤ g := hg0.le.trans hg0le
  have hdl : 0 ≤ delta * L := mul_nonneg hd hL0
  change (∫ w, ‖W w‖ ∂P) ≤ (C * (2 * A + D) + 5 / g0) * (g + delta * L)
  refine hlast.trans ?_
  have hnon : 0 ≤ C * (2 * A * (delta * L) + D * g) + (5 / g0) * (delta * L) := by positivity
  nlinarith only [habsorb, hnon]
  /- @proof-region region.target-node.session.9e552ced45980889 end -/

end Statlib.Imported

