import Lean
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Vocabulary
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.ProvedNodes
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Base

namespace PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Theorem_1 (k : ℕ → ℕ)
    (hk : ∀ m : ℕ, 2 ≤ m → 0 < k m ∧ k m ≤ m)
    (hkGrowth : ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧
      ∀ᶠ m : ℕ in atTop, C * (m : ℝ) ^ c ≤ (k m : ℝ))
    (hAC : ∀ (m : ℕ) (mu : ℝ), 2 ≤ m → 0 < mu →
      cliqueAlternative m (k m) mu ≪ cliqueNull m) :
    (CliquePolySmaller (fun m => (k m : ℝ)) (fun m => (m : ℝ) ^ ((2 : ℝ) / 3)) →
      CliqueStatisticalThreshold k (fun m => Real.sqrt (1 / (k m : ℝ)))) ∧
    (CliquePolySmaller (fun m => (m : ℝ) ^ ((2 : ℝ) / 3)) (fun m => (k m : ℝ)) →
      CliqueStatisticalThreshold k (fun m => (m : ℝ) / (k m : ℝ) ^ (2 : ℕ))) ∧
    (CliquePolySmaller (fun m => (k m : ℝ)) (fun m => (m : ℝ) ^ ((1 : ℝ) / 2)) →
      CliqueComputationalThreshold k (fun _ => 1)) ∧
    (CliquePolySmaller (fun m => (m : ℝ) ^ ((1 : ℝ) / 2)) (fun m => (k m : ℝ)) →
      CliqueComputationalThreshold k (fun m => (m : ℝ) / (k m : ℝ) ^ (2 : ℕ)))
:= by
  /- @proof-region region.root.009e49d2dd72 begin -/
  classical
  let rs : ℕ → ℝ := fun m => Real.sqrt (1 / (k m : ℝ))
  let rd : ℕ → ℝ := fun m => (m : ℝ) / (k m : ℝ) ^ (2 : ℕ)
  have hm2 : ∀ᶠ m : ℕ in atTop, 2 ≤ m := eventually_atTop.2 ⟨2, fun _ h => h⟩
  have hsize : ∀ᶠ m : ℕ in atTop, (m : ℝ) ≤ (m.choose 2 : ℝ) := by
    have hm3 : ∀ᶠ m : ℕ in atTop, 3 ≤ m := eventually_atTop.2 ⟨3, fun _ h => h⟩
    filter_upwards [hm3] with m hm
    have hmn : m ≤ m.choose 2 := by
      rw [Nat.choose_two_right]
      have hprod : m * 2 ≤ m * (m - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    exact_mod_cast hmn
  have hgap (a b : ℕ → ℝ) (hb : CliquePositiveSequence b) (hab : CliquePolySmaller a b) :
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop,
        a m ≤ C * (m : ℝ) ^ (-c) * b m := by
    obtain ⟨c, C, hc, hC, he⟩ := hab
    refine ⟨c, C, hc, hC, ?_⟩
    filter_upwards [hm2, hsize, he] with m hm hn h
    have hmpos : 0 < (m : ℝ) := by positivity
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hmpos hn (by linarith)) hC.le)
      (hb m hm).le)
  have hrs : CliquePositiveSequence rs := by
    intro m hm
    have hkp : 0 < (k m : ℝ) := by exact_mod_cast (hk m hm).1
    dsimp [rs]
    positivity
  have hrd : CliquePositiveSequence rd := by
    intro m hm
    have hkp : 0 < (k m : ℝ) := by exact_mod_cast (hk m hm).1
    dsimp [rd]
    positivity
  have hkLarge : ∀ᶠ m : ℕ in atTop, 2 ≤ k m := by
    obtain ⟨c, C, hc, hC, he⟩ := hkGrowth
    have hp : Tendsto (fun m : ℕ => (m : ℝ) ^ c) atTop atTop :=
      (tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop
    filter_upwards [he, (tendsto_atTop.1 hp) (2 / C)] with m h hpow
    have htwo : (2 : ℝ) ≤ (k m : ℝ) := by
      calc
        2 ≤ C * (m : ℝ) ^ c := by linarith [(div_le_iff₀ hC).1 hpow]
        _ ≤ (k m : ℝ) := h
    exact_mod_cast htwo
  have hchoose (j : ℕ) (hj : 2 ≤ j) :
      (j : ℝ) ^ 2 / 8 ≤ (j.choose 2 : ℝ) ∧ (j.choose 2 : ℝ) ≤ (j : ℝ) ^ 2 := by
    have hs : (j - 1 : ℕ) ≤ j := by omega
    have hu := Nat.mul_le_mul_left j hs
    have hp : j * (j - 1) ≤ 2 * j.choose 2 + 1 := by
      rw [Nat.choose_two_right]
      omega
    have hl : j.choose 2 ≤ j * (j - 1) := by
      rw [Nat.choose_two_right]
      omega
    have h2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have hs' : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (m := 1) (n := j) (by omega)
    constructor
    · have hp' : (j : ℝ) * ((j - 1 : ℕ) : ℝ) ≤ 2 * (j.choose 2 : ℝ) + 1 := by exact_mod_cast hp
      rw [hs'] at hp'
      nlinarith [sq_nonneg ((j : ℝ) - 2)]
    · exact_mod_cast (show j.choose 2 ≤ j ^ 2 by simpa [pow_two] using hl.trans hu)
  have hsizePow (c : ℝ) (hc : 0 < c) : Tendsto (fun m : ℕ => (m : ℝ) ^ c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop
  have hgapUp (a mu : ℕ → ℝ) (ha : CliquePositiveSequence a) (hmu : CliquePositiveSequence mu)
      (h : CliquePolySmaller a mu) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ c ≤ C * (mu m / a m) := by
    obtain ⟨c, C, hc, hC, he⟩ := hgap a mu hmu h
    refine ⟨c, C, hc, hC, ?_⟩
    filter_upwards [hm2, he] with m hm hmle
    have hp : 0 < (m : ℝ) ^ c := Real.rpow_pos_of_pos (by positivity) _
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv] at hmle
    rw [div_mul_eq_mul_div] at hmle
    have hp' := (le_div_iff₀ hp).1 hmle
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (ha m hm)).2
    simpa only [mul_comm ((m : ℝ) ^ c)] using hp'
  have hbigSquare (a mu : ℕ → ℝ) (ha : CliquePositiveSequence a) (hmu : CliquePositiveSequence mu)
      (h : CliquePolySmaller a mu) (A : ℝ) (hA : 0 < A) : ∀ᶠ m : ℕ in atTop,
      A * (Real.log (m : ℝ) + 1) ≤ (mu m / a m) ^ 2 := by
    obtain ⟨c, C, hc, hC, he⟩ := hgapUp a mu ha hmu h
    have hc2 : 0 < 2 * A * C ^ 2 := by positivity
    have hlog := ((isLittleO_log_rpow_atTop hc).def (show 0 < (2 * A * C ^ 2)⁻¹ by positivity)).natCast_atTop
    filter_upwards [hm2, he, hlog, (tendsto_atTop.1 (hsizePow c hc)) (max 1 (2 * A * C ^ 2))] with m hm hle hl hp
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hl0 := Real.log_nonneg hm1
    have hp1 : 1 ≤ (m : ℝ) ^ c := (le_max_left _ _).trans hp
    have hp2 : 2 * A * C ^ 2 ≤ (m : ℝ) ^ c := (le_max_right _ _).trans hp
    have hlog' : Real.log (m : ℝ) ≤ (m : ℝ) ^ c / (2 * A * C ^ 2) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hl0, abs_of_nonneg (zero_le_one.trans hp1), div_eq_inv_mul] using hl
    have hlog'' := (le_div_iff₀ hc2).1 hlog'
    have hp3 : (m : ℝ) ^ c ≤ ((m : ℝ) ^ c) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (zero_le_one.trans hp1)]
    have hsq : ((m : ℝ) ^ c) ^ 2 ≤ (C * (mu m / a m)) ^ 2 := by
      gcongr
    apply (le_of_mul_le_mul_right _ (show 0 < C ^ 2 by positivity))
    calc
      A * (Real.log (m : ℝ) + 1) * C ^ 2 ≤ (m : ℝ) ^ c := by linarith only [hlog'', hp2]
      _ ≤ ((m : ℝ) ^ c) ^ 2 := hp3
      _ ≤ (mu m / a m) ^ 2 * C ^ 2 := by simpa only [mul_pow, mul_comm (C ^ 2)] using hsq
  have hvanish : Tendsto (fun m : ℕ => 2 * Real.exp (-Real.log (m : ℝ))) atTop (𝓝 0) := by
    have hlogt : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have he : Tendsto (fun m : ℕ => Real.exp (-Real.log (m : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlogt)
    simpa only [mul_zero] using he.const_mul (2 : ℝ)
  have riskSqueeze (mu : ℕ → ℝ) (test : CliqueTestSeq) (f : ℕ → ℝ)
      (hf : Tendsto f atTop (𝓝 0))
      (hr : ∀ᶠ m : ℕ in atTop, cliqueRisk m (k m) (mu m) (test m) ≤ f m) :
      Tendsto (fun m => cliqueRisk m (k m) (mu m) (test m)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf ?_ hr
    exact Filter.Eventually.of_forall (fun m => by unfold cliqueRisk; positivity)
  have scanUpper (mu : ℕ → ℝ) (hmu : CliquePositiveSequence mu)
      (h : CliquePolySmaller rs mu) : ∃ test : CliqueTestSeq, CliqueStrongDetection k mu test := by
    let test : CliqueTestSeq := fun m y =>
      @decide (∃ S : Finset (Fin m), S.card = k m ∧ (mu m) * ((k m).choose 2 : ℝ) / 2 <
        ∑ e ∈ Finset.univ.filter (fun e : CliqueEdge m => e.val.1 ∈ S ∧ e.val.2 ∈ S), y e)
        (Classical.propDecidable _)
    refine ⟨test, ?_, ?_⟩
    · intro m _
      exact (clique_gaussian_midpoint_risk_bounds_30c883d1 m (k m) (mu m)).2.2.1
    have hb : ∀ᶠ m : ℕ in atTop, cliqueRisk m (k m) (mu m) (test m) ≤
        ((m : ℝ) ^ (k m) + 1) * Real.exp (-(mu m ^ 2 * ((k m).choose 2 : ℝ)) / 8) := by
      filter_upwards [hm2, hkLarge] with m hm hk2
      exact ((clique_gaussian_midpoint_risk_bounds_30c883d1 m (k m) (mu m)).2.2.2
        hm hk2 (hk m hm).2 (hmu m hm)).2.2
    apply riskSqueeze mu test _ hvanish
    filter_upwards [hb, hm2, hkLarge, hbigSquare rs mu hrs hmu h 128 (by norm_num)] with m hb hm hk2 hsq
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hmpos : 0 < (m : ℝ) := by positivity
    have hk1 : (1 : ℝ) ≤ k m := by exact_mod_cast (show 1 ≤ k m by omega)
    have hlog0 := Real.log_nonneg hm1
    have hkp : 0 < (k m : ℝ) := by positivity
    have hs : (rs m) ^ 2 = 1 / (k m : ℝ) := Real.sq_sqrt (by positivity)
    rw [div_pow, hs] at hsq
    have hdiv : mu m ^ 2 / (1 / (k m : ℝ)) = mu m ^ 2 * (k m : ℝ) := by field_simp
    rw [hdiv] at hsq
    have h1 : (k m : ℝ) * (2 * Real.log (m : ℝ) + 1) ≤
        mu m ^ 2 * ((k m).choose 2 : ℝ) / 8 := by
      have hx : (k m : ℝ) * (2 * Real.log (m : ℝ) + 1) ≤
          (mu m ^ 2 * (k m : ℝ)) * (k m : ℝ) / 64 := by
        have ht := mul_le_mul_of_nonneg_left hsq hkp.le
        nlinarith only [ht, hkp]
      have hy := mul_le_mul_of_nonneg_left (hchoose (k m) hk2).1 (sq_nonneg (mu m))
      linarith only [hx, hy]
    have h2 : (k m : ℝ) * Real.log (m : ℝ) + Real.log (m : ℝ) ≤
        mu m ^ 2 * ((k m).choose 2 : ℝ) / 8 := by
      nlinarith only [h1, hk1, mul_nonneg (sub_nonneg.mpr hk1) hlog0]
    have hexp : Real.exp ((k m : ℝ) * Real.log (m : ℝ)) = (m : ℝ) ^ (k m) := by
      rw [Real.exp_nat_mul, Real.exp_log hmpos]
    have hmPow : 1 ≤ (m : ℝ) ^ (k m) := one_le_pow₀ hm1
    refine hb.trans ?_
    calc
      _ ≤ (2 * (m : ℝ) ^ (k m)) * Real.exp (-(mu m ^ 2 * ((k m).choose 2 : ℝ)) / 8) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 2 * Real.exp ((k m : ℝ) * Real.log (m : ℝ) - mu m ^ 2 * ((k m).choose 2 : ℝ) / 8) := by
        rw [← hexp, sub_eq_add_neg, Real.exp_add]
        ring_nf
      _ ≤ _ := by gcongr; linarith only [h2]
  have midpointUpper (mu : ℕ → ℝ) (hmu : CliquePositiveSequence mu) (mode : Bool)
      (h : CliquePolySmaller (if mode then fun _ => 1 else rd) mu) : CliqueEfficientDetection k mu := by
    let test : CliqueTestSeq := fun m y => if 2 ≤ m then
      if mode then decide (∃ e : CliqueEdge m, mu m / 2 < y e)
      else decide (mu m * ((k m).choose 2 : ℝ) / 2 < ∑ e : CliqueEdge m, y e)
      else false
    obtain ⟨program, C, hC, hprogram⟩ :=
      clique_ram_midpoint_tests_5103f6b4 k mu hk hmu mode
    have hout (m : ℕ) (hm : 2 ≤ m) : (fun y : CliqueObs m =>
        if 2 ≤ m then decide (∃ e : CliqueEdge m, mu m / 2 < y e) else false) =
        (fun y : CliqueObs m => @decide (∃ e : CliqueEdge m, mu m / 2 < y e) (Classical.propDecidable _)) := by
      funext y
      rw [if_pos hm]
      exact congrArg (fun v => @decide (∃ e : CliqueEdge m, mu m / 2 < y e) v) (Subsingleton.elim _ _)
    refine ⟨test, ⟨?_, ?_⟩, ⟨program, C, 1, hC, ?_⟩⟩
    · intro m hm
      cases mode
      · simpa only [test, if_pos hm, Bool.false_eq_true, if_false] using
          (clique_gaussian_midpoint_risk_bounds_30c883d1 m (k m) (mu m)).1
      · unfold test
        simp only [if_true]
        rw [hout m hm]
        exact (clique_gaussian_midpoint_risk_bounds_30c883d1 m (k m) (mu m)).2.1
    · cases mode
      · have hb : ∀ᶠ m : ℕ in atTop, cliqueRisk m (k m) (mu m) (test m) ≤
            2 * Real.exp (-(mu m ^ 2 * ((k m).choose 2 : ℝ) ^ 2) / (8 * (m.choose 2 : ℝ))) := by
          filter_upwards [hm2, hkLarge] with m hm hk2
          simpa only [test, if_pos hm, Bool.false_eq_true, if_false] using
            ((clique_gaussian_midpoint_risk_bounds_30c883d1 m (k m) (mu m)).2.2.2
              hm hk2 (hk m hm).2 (hmu m hm)).1
        apply riskSqueeze mu test _ hvanish
        filter_upwards [hb, hm2, hkLarge, hbigSquare rd mu hrd hmu h 512 (by norm_num)] with m hb hm hk2 hsq
        have hmpos : 0 < (m : ℝ) := by positivity
        have hkpos : 0 < (k m : ℝ) := by exact_mod_cast (hk m hm).1
        have hrr : mu m / rd m = mu m * (k m : ℝ) ^ 2 / (m : ℝ) := by
          dsimp [rd]
          field_simp
        rw [hrr, div_pow, mul_pow] at hsq
        have ht : Real.log (m : ℝ) ≤ mu m ^ 2 * ((k m).choose 2 : ℝ) ^ 2 / (8 * (m.choose 2 : ℝ)) := by
          have h1 : Real.log (m : ℝ) ≤ mu m ^ 2 * ((k m : ℝ) ^ 2) ^ 2 / (512 * (m : ℝ) ^ 2) := by
            apply (le_div_iff₀ (by positivity : 0 < 512 * (m : ℝ) ^ 2)).2
            have hu := (le_div_iff₀ (sq_pos_of_pos hmpos)).1 hsq
            nlinarith only [hu, sq_nonneg (m : ℝ)]
          refine h1.trans ?_
          have hn : 0 < (m.choose 2 : ℝ) := lt_of_lt_of_le (by positivity) (hchoose m hm).1
          calc
            _ = mu m ^ 2 * ((k m : ℝ) ^ 2 / 8) ^ 2 / (8 * (m : ℝ) ^ 2) := by ring
            _ ≤ _ := by
              gcongr
              · exact (hchoose (k m) hk2).1
              · exact (hchoose m hm).2
        exact hb.trans (by gcongr; simpa only [neg_div] using neg_le_neg ht)
      · have hb : ∀ᶠ m : ℕ in atTop, cliqueRisk m (k m) (mu m) (test m) ≤
            ((m.choose 2 : ℝ) + 1) * Real.exp (-(mu m ^ 2) / 8) := by
          filter_upwards [hm2, hkLarge] with m hm hk2
          unfold test
          simp only [if_true]
          rw [hout m hm]
          exact ((clique_gaussian_midpoint_risk_bounds_30c883d1 m (k m) (mu m)).2.2.2
              hm hk2 (hk m hm).2 (hmu m hm)).2.1
        apply riskSqueeze mu test _ hvanish
        have h1seq : CliquePositiveSequence (fun _ => 1) := fun _ _ => zero_lt_one
        filter_upwards [hb, hm2, hbigSquare (fun _ => 1) mu h1seq hmu h 24 (by norm_num)] with m hb hm hsq
        simp only [div_one] at hsq
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        have hmpos : 0 < (m : ℝ) := by positivity
        have hmn := (hchoose m hm).2
        have ht : 3 * Real.log (m : ℝ) ≤ mu m ^ 2 / 8 := by linarith only [hsq]
        have hexp : Real.exp (2 * Real.log (m : ℝ)) = (m : ℝ) ^ 2 := by
          simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul (Real.log (m : ℝ)) 2).trans
            (congrArg (fun x : ℝ => x ^ (2 : ℕ)) (Real.exp_log hmpos))
        refine hb.trans ?_
        calc
          _ ≤ (2 * (m : ℝ) ^ 2) * Real.exp (-(mu m ^ 2) / 8) :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hmn, hm1, sq_nonneg ((m : ℝ) - 1)]) (Real.exp_pos _).le
          _ = 2 * Real.exp (2 * Real.log (m : ℝ) - mu m ^ 2 / 8) := by
            rw [← hexp, sub_eq_add_neg, Real.exp_add]
            ring_nf
          _ ≤ _ := by gcongr; linarith only [ht]
    · intro m hm y
      simpa only [test, pow_one] using hprogram m hm y
  have denseUpper (mu : ℕ → ℝ) (hmu : CliquePositiveSequence mu)
      (h : CliquePolySmaller rd mu) : CliqueEfficientDetection k mu := midpointUpper mu hmu false h
  have sparseUpper (mu : ℕ → ℝ) (hmu : CliquePositiveSequence mu)
      (h : CliquePolySmaller (fun _ => 1) mu) : CliqueEfficientDetection k mu := midpointUpper mu hmu true h
  have hpowsmall (c C B : ℝ) (hc : 0 < c) (hB : 0 < B) :
      ∀ᶠ m : ℕ in atTop, C * (m : ℝ) ^ (-c) ≤ B := by
    filter_upwards [hm2, (tendsto_atTop.1 (hsizePow c hc)) (C / B)] with m hm hp
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).2
    linarith [(div_le_iff₀ hB).1 hp]
  have hgapBound (a b : ℕ → ℝ) (hb : CliquePositiveSequence b) (h : CliquePolySmaller a b) :
      ∀ᶠ m : ℕ in atTop, a m ≤ b m := by
    obtain ⟨c, C, hc, _, he⟩ := hgap a b hb h
    filter_upwards [hm2, he, hpowsmall c C 1 hc zero_lt_one] with m hm hh hp
    exact hh.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (hb m hm).le)
  have hbasePow (a : ℝ) : CliquePositiveSequence (fun m => (m : ℝ) ^ a) := by
    intro m hm
    exact Real.rpow_pos_of_pos (by positivity) _
  have hnatPow (m j : ℕ) (a : ℝ) : ((m : ℝ) ^ a) ^ j = (m : ℝ) ^ (a * (j : ℝ)) := by
    rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
  have noDetection (mu : ℕ → ℝ) (hmu : CliquePositiveSequence mu) (B : ℝ) (hB : 0 < B)
      (hb : ∀ᶠ m : ℕ in atTop, ((k m : ℝ)^3 / (2 * (m : ℝ)^2)) *
        (Real.exp (mu m ^ 2 * (k m : ℝ)) - 1) ≤ B) :
      ¬ ∃ test : CliqueTestSeq, CliqueStrongDetection k mu test := by
    rintro ⟨test, hmeas, ht⟩
    let C := Real.exp B
    have hC : 1 < C := by dsimp [C]; linarith [Real.add_one_le_exp B]
    have hfrac : 0 < 1 / C := by positivity
    have harg : 0 ≤ 1 - 1 / C := by
      have hu : 1 / C ≤ 1 := (div_le_iff₀ (by linarith : 0 < C)).2 (by linarith)
      linarith
    have hrad : 0 < 1 - Real.sqrt (1 - 1 / C) := by
      have hh := Real.sqrt_lt_sqrt harg (show 1 - 1 / C < 1 by linarith)
      apply sub_pos.mpr
      simpa only [Real.sqrt_one] using hh
    have hsmall : ∀ᶠ m : ℕ in atTop, cliqueRisk m (k m) (mu m) (test m) < 1 - Real.sqrt (1 - 1 / C) :=
      ht.eventually (Iio_mem_nhds hrad)
    obtain ⟨m, hm, hh, hl⟩ := (hm2.and (hb.and hsmall)).exists
    letI : IsProbabilityMeasure (cliqueNull m) := by unfold cliqueNull; infer_instance
    letI : IsProbabilityMeasure (cliqueAlternative m (k m) (mu m)) := by
      haveI (p : Equiv.Perm (Fin m)) : IsProbabilityMeasure (cliqueConditional m (k m) (mu m) p) := by
        unfold cliqueConditional
        infer_instance
      apply isProbabilityMeasure_iff.2
      unfold cliqueAlternative
      rw [Measure.finset_sum_apply]
      calc
        _ = ∑ p : Equiv.Perm (Fin m), PMF.uniformOfFintype (Equiv.Perm (Fin m)) p := by
          apply Finset.sum_congr rfl
          intro p _
          rw [Measure.smul_apply, measure_univ]
          rw [smul_eq_mul, mul_one]
        _ = 1 := by
          letI := SummationFilter.instLeAtTopUnconditional (Equiv.Perm (Fin m))
          simpa only [tsum_fintype] using (PMF.tsum_coe (PMF.uniformOfFintype (Equiv.Perm (Fin m))))
    have hac := hAC m (mu m) hm (hmu m hm)
    have hbound := clique_full_moment_bound_e6e75340 m (k m) (mu m) hm (hk m hm).1 (hk m hm).2 (hmu m hm) hac
    have hbound' := hbound.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hh))
    exact not_lt_of_ge (clique_second_moment_risk_05e59d49 _ _ hac C hC hbound' _ (hmeas m hm)) hl
  have sparseStatLower (hreg : CliquePolySmaller (fun m => (k m : ℝ))
        (fun m => (m : ℝ) ^ ((2 : ℝ) / 3))) (mu : ℕ → ℝ)
      (hmu : CliquePositiveSequence mu) (h : CliquePolySmaller mu rs) :
      ¬ ∃ test : CliqueTestSeq, CliqueStrongDetection k mu test := by
    apply noDetection mu hmu (Real.exp 1) (Real.exp_pos _)
    filter_upwards [hm2, hgapBound _ _ (hbasePow (2 / 3)) hreg, hgapBound _ _ hrs h] with m hm hk' hmu'
    have hmp : 0 < (m : ℝ) := by positivity
    have hkp : 0 < (k m : ℝ) := by exact_mod_cast (hk m hm).1
    have hpow : ((m : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (m : ℝ) ^ (2 : ℕ) := by
      rw [hnatPow, show (2 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hk3 : (k m : ℝ) ^ 3 ≤ (m : ℝ) ^ (2 : ℕ) := by
      rw [← hpow]
      gcongr
    have hρ : (k m : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ) ^ (2 : ℕ))).2
      nlinarith only [hk3, sq_nonneg (m : ℝ)]
    have hmu2 : mu m ^ 2 ≤ 1 / (k m : ℝ) := by
      rw [← Real.sq_sqrt (show (0 : ℝ) ≤ 1 / (k m : ℝ) by positivity)]
      exact pow_le_pow_left₀ (hmu m hm).le hmu' 2
    have hx : mu m ^ 2 * (k m : ℝ) ≤ 1 := by rwa [← le_div_iff₀ hkp]
    calc
      _ ≤ 1 * (Real.exp (mu m ^ 2 * (k m : ℝ)) - 1) := by
        apply mul_le_mul_of_nonneg_right hρ
        have hh := Real.add_one_le_exp (mu m ^ 2 * (k m : ℝ))
        linarith only [hh, mul_nonneg (sq_nonneg (mu m)) hkp.le]
      _ ≤ Real.exp 1 := by linarith only [Real.exp_le_exp.mpr hx]
  have denseStatLower (hreg : CliquePolySmaller (fun m => (m : ℝ) ^ ((2 : ℝ) / 3))
        (fun m => (k m : ℝ))) (mu : ℕ → ℝ)
      (hmu : CliquePositiveSequence mu) (h : CliquePolySmaller mu rd) :
      ¬ ∃ test : CliqueTestSeq, CliqueStrongDetection k mu test := by
    apply noDetection mu hmu (Real.exp 1) (Real.exp_pos _)
    filter_upwards [hm2, hgapBound _ _ (fun m hm => by exact_mod_cast (hk m hm).1) hreg,
      hgapBound _ _ hrd h] with m hm hmk hmr
    have hmp : 0 < (m : ℝ) := by positivity
    have hkp : 0 < (k m : ℝ) := by exact_mod_cast (hk m hm).1
    let ρ := (k m : ℝ)^3 / (m : ℝ)^2
    let x := mu m ^ 2 * (k m : ℝ)
    have hk3 : (m : ℝ) ^ (2 : ℕ) ≤ (k m : ℝ) ^ 3 := by
      calc
        _ = ((m : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
          rw [hnatPow, show (2 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ ≤ _ := by gcongr
    have hρ : 1 ≤ ρ := (le_div_iff₀ (by positivity)).2 (by simpa only [one_mul] using hk3)
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hmul : ρ * x ≤ 1 := by
      have hratio : mu m / rd m ≤ 1 := (div_le_iff₀ (hrd m hm)).2 (by simpa only [one_mul] using hmr)
      have hs := pow_le_pow_left₀ (div_nonneg (hmu m hm).le (hrd m hm).le) hratio 2
      have heq : ρ * x = (mu m / rd m)^2 := by
        dsimp [ρ, x, rd]
        field_simp
        <;> ring
      simpa only [heq, one_pow] using hs
    have hx1 : x ≤ 1 := (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hρ hx0 : x ≤ ρ * x).trans hmul
    have hex : Real.exp x - 1 ≤ x * Real.exp x := by
      have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
      rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne'] at ht
      linarith only [ht]
    have hfinal : ρ * (Real.exp x - 1) ≤ Real.exp 1 := calc
      _ ≤ ρ * (x * Real.exp x) := mul_le_mul_of_nonneg_left hex (by linarith)
      _ = (ρ * x) * Real.exp x := (mul_assoc _ _ _).symm
      _ ≤ 1 * Real.exp 1 := by
        exact mul_le_mul hmul (Real.exp_le_exp.mpr hx1) (Real.exp_pos _).le zero_le_one
      _ = _ := one_mul _
    change (k m : ℝ)^3 / (2 * (m : ℝ)^2) * (Real.exp x - 1) ≤ Real.exp 1
    rw [mul_comm (2 : ℝ), ← div_div]
    change ρ / 2 * (Real.exp x - 1) ≤ Real.exp 1
    nlinarith only [hfinal, Real.exp_pos 1]
  let D : ℕ → ℕ := fun m => ⌈(Real.log (m.choose 2 : ℝ)) ^ (2 : ℕ)⌉₊
  let lam : ℕ → ℝ := fun m => (k m : ℝ) ^ 2 / (m : ℝ)
  have hKpos : CliquePositiveSequence (fun m => (k m : ℝ)) := by
    intro m hm
    change 0 < (k m : ℝ)
    exact_mod_cast (hk m hm).1
  have hlamp (m : ℕ) (hm : 2 ≤ m) : 0 < lam m := by
    have hp := hKpos m hm
    dsimp [lam]
    positivity
  have hDsmall (c B : ℝ) (hc : 0 < c) (hB : 0 < B) :
      ∀ᶠ m : ℕ in atTop, B * (D m : ℝ) ≤ (m : ℝ) ^ c := by
    have hb : 0 < (8 * B)⁻¹ := by positivity
    have he := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) hc).def hb).natCast_atTop
    filter_upwards [hm2, hsize, he, (tendsto_atTop.1 (hsizePow c hc)) (2 * B)] with m hm hn he hp
    have hmp : 0 < (m : ℝ) := by positivity
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hln : 0 ≤ Real.log (m.choose 2 : ℝ) := Real.log_nonneg (hm1.trans hn)
    have hlog : Real.log (m.choose 2 : ℝ) ≤ 2 * Real.log (m : ℝ) := by
      have hu := Real.log_le_log (hmp.trans_le hn) (hchoose m hm).2
      simpa only [Real.log_pow, Nat.cast_ofNat] using hu
    have hl : Real.log (m : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ c / (8 * B) := by
      have hcast : Real.log (m : ℝ) ^ ((2 : ℕ) : ℝ) = Real.log (m : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ _
      change ‖Real.log (m : ℝ) ^ (2 : ℝ)‖ ≤ (8 * B)⁻¹ * ‖(m : ℝ) ^ c‖ at he
      have hncast : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [hncast, hcast] at he
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (m : ℝ))),
        abs_of_nonneg (Real.rpow_nonneg hmp.le c), div_eq_inv_mul] using he
    have hd : (D m : ℝ) ≤ 4 * Real.log (m : ℝ) ^ 2 + 1 := by
      have hceil : (D m : ℝ) < Real.log (m.choose 2 : ℝ) ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
      have hsq := pow_le_pow_left₀ hln hlog 2
      nlinarith only [hceil, hsq]
    have h1 := (le_div_iff₀ (by positivity : 0 < 8 * B)).1 hl
    have h2 := mul_le_mul_of_nonneg_left hd hB.le
    nlinarith only [h1, h2, hp]
  have compLower (mu : ℕ → ℝ) (hmu : CliquePositiveSequence mu)
      (hb : ∀ᶠ m : ℕ in atTop, ∀ d ∈ Finset.Icc 1 (D m),
        0 ≤ mu m * ((d : ℝ) / Real.log (1 + 2 * (d : ℝ) / lam m)) ∧
        mu m * ((d : ℝ) / Real.log (1 + 2 * (d : ℝ) / lam m)) ≤ 1) :
      CliqueLowDegreeConjecture k mu → ¬ CliqueEfficientDetection k mu := by
    intro hConj
    apply hConj
    refine ⟨1, D, zero_lt_one, ?_, ?_⟩
    · intro m _
      change Real.log (m.choose 2 : ℝ) ^ (1 + (1 : ℝ)) ≤ (D m : ℝ)
      rw [show 1 + (1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact Nat.le_ceil _
    have hw (m : ℕ) (hm : 2 ≤ m) := clique_low_degree_series_bound_01d4ecf7 m (k m)
      hm (hk m hm).1 (hk m hm).2 (mu m) (hmu m hm) (D m) (hAC m (mu m) hm (hmu m hm))
    choose g hg using hw
    let G : (m : ℕ) → CliqueObs m → ℝ := fun m => if hm : 2 ≤ m then g m hm else fun _ => 0
    refine ⟨G, ?_, 1 + Real.exp 2, by positivity, ?_⟩
    · intro m hm
      simpa only [G, dif_pos hm] using (hg m hm).1
    filter_upwards [hm2, hb] with m hm hb
    rw [show G m = g m hm by simp only [G, dif_pos hm]]
    refine (hg m hm).2.trans (ENNReal.ofReal_le_ofReal (?_ : 1 + _ ≤ 1 + Real.exp 2))
    apply add_le_add_right
    calc
      _ ≤ ∑ d ∈ Finset.Icc 1 (D m), (2 : ℝ) ^ d / (d.factorial : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨h0, h1⟩ := hb d hd
        have he := pow_le_pow_left₀ h0 h1 (2 * d)
        rw [mul_pow, one_pow] at he
        change ((2 : ℝ) ^ d * mu m ^ (2 * d) / (d.factorial : ℝ)) *
          ((d : ℝ) / Real.log (1 + 2 * (d : ℝ) / lam m)) ^ (2 * d) ≤ _
        calc
          _ = ((2 : ℝ) ^ d / (d.factorial : ℝ)) *
              (mu m ^ (2 * d) * ((d : ℝ) / Real.log (1 + 2 * (d : ℝ) / lam m)) ^ (2 * d)) := by ring
          _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ ∑ d ∈ Finset.range (D m + 1), (2 : ℝ) ^ d / (d.factorial : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro d hd
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hd).2)
        · intro d _ _
          positivity
      _ ≤ Real.exp 2 := Real.sum_le_exp_of_nonneg (by norm_num) _
  have hsqrtPow (m : ℕ) : ((m : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (m : ℝ) := by
    rw [hnatPow, show (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have sparseCompLower (hreg : CliquePolySmaller (fun m => (k m : ℝ))
        (fun m => (m : ℝ) ^ ((1 : ℝ) / 2))) (mu : ℕ → ℝ)
      (hmu : CliquePositiveSequence mu) (h : CliquePolySmaller mu (fun _ => 1)) :
      CliqueLowDegreeConjecture k mu → ¬ CliqueEfficientDetection k mu := by
    apply compLower mu hmu
    obtain ⟨a, A, ha, _, hka⟩ := hgap _ _ (hbasePow (1 / 2)) hreg
    obtain ⟨b, B, hb, hB, hmb⟩ := hgap _ _ (fun _ _ => zero_lt_one) h
    filter_upwards [hm2, hka, hpowsmall a A (Real.exp (-(1 : ℝ) / 2)) ha (Real.exp_pos _),
      hmb, hDsmall b B hb hB] with m hm hk' hA hm' hd'
    have hmp : 0 < (m : ℝ) := by positivity
    have hLam := hlamp m hm
    have hLamSmall : lam m ≤ Real.exp (-1) := by
      have hκ : (k m : ℝ) ≤ Real.exp (-(1 : ℝ) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2) :=
        hk'.trans (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hmp.le _))
      have hsq := pow_le_pow_left₀ (hKpos m hm).le hκ 2
      rw [mul_pow, hsqrtPow, ← Real.exp_nat_mul] at hsq
      norm_num at hsq
      exact (div_le_iff₀ hmp).2 hsq
    have hmuD : mu m * (D m : ℝ) ≤ 1 := by
      rw [mul_one, Real.rpow_neg hmp.le, ← div_eq_mul_inv] at hm'
      have hp := Real.rpow_pos_of_pos hmp b
      have hu := mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).1 hm') (Nat.cast_nonneg (D m))
      have hv := hu.trans hd'
      apply (le_of_mul_le_mul_right _ hp)
      nlinarith only [hv]
    intro d hd
    obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
    have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hdD' : (d : ℝ) ≤ D m := by exact_mod_cast hdD
    have hlog : 1 ≤ Real.log (1 + 2 * (d : ℝ) / lam m) := by
      have hlog1 : Real.log (Real.exp 1) = 1 := Real.log_exp 1
      refine hlog1.ge.trans (Real.log_le_log (Real.exp_pos _) ?_)
      have hinv : Real.exp 1 ≤ 2 * (d : ℝ) / lam m := by
        apply (le_div_iff₀ hLam).2
        have he := mul_le_mul_of_nonneg_left hLamSmall (Real.exp_pos 1).le
        rw [← Real.exp_add] at he
        norm_num at he
        linarith only [he, hd1']
      linarith
    have hratio : (d : ℝ) / Real.log (1 + 2 * (d : ℝ) / lam m) ≤ (d : ℝ) := by
      apply (div_le_iff₀ (by linarith : 0 < Real.log (1 + 2 * (d : ℝ) / lam m))).2
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg d)
    exact ⟨mul_nonneg (hmu m hm).le (div_nonneg (Nat.cast_nonneg d) (by linarith)),
      (mul_le_mul_of_nonneg_left (hratio.trans hdD') (hmu m hm).le).trans hmuD⟩
  have denseCompLower (hreg : CliquePolySmaller (fun m => (m : ℝ) ^ ((1 : ℝ) / 2))
        (fun m => (k m : ℝ))) (mu : ℕ → ℝ)
      (hmu : CliquePositiveSequence mu) (h : CliquePolySmaller mu rd) :
      CliqueLowDegreeConjecture k mu → ¬ CliqueEfficientDetection k mu := by
    apply compLower mu hmu
    obtain ⟨c, C, hc, hC, he⟩ := hgapUp _ _ (hbasePow (1 / 2)) hKpos hreg
    filter_upwards [hm2, he, hDsmall c (2 * C ^ 2) hc (by positivity),
      (tendsto_atTop.1 (hsizePow c hc)) 1, hgapBound _ _ hrd h] with m hm he hD hp hmr
    have hLam := hlamp m hm
    have hmp : 0 < (m : ℝ) := by positivity
    have hκ : 0 < (k m : ℝ) := hKpos m hm
    have hDLam : 2 * (D m : ℝ) ≤ lam m := by
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hmp.le c) he 2
      rw [mul_pow, div_pow, hsqrtPow] at hsq
      have ht : (m : ℝ) ^ c ≤ ((m : ℝ) ^ c) ^ 2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (zero_le_one.trans hp)]
      apply (le_of_mul_le_mul_left _ (show 0 < C ^ 2 by positivity))
      change C ^ 2 * (2 * (D m : ℝ)) ≤ C ^ 2 * ((k m : ℝ) ^ 2 / (m : ℝ))
      nlinarith only [hD.trans (ht.trans hsq)]
    have hmLam : mu m * lam m ≤ 1 := by
      have heq : rd m * lam m = 1 := by dsimp [rd, lam]; field_simp
      exact (mul_le_mul_of_nonneg_right hmr hLam.le).trans_eq heq
    intro d hd
    obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
    have hd1' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hdD' : (d : ℝ) ≤ D m := by exact_mod_cast hdD
    let z := (d : ℝ) / lam m
    have hz : 0 < z := div_pos hd1' hLam
    have hz2 : 2 * z ≤ 1 := by
      dsimp [z]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hLam).2
      linarith only [hdD', hDLam]
    have hlog : z ≤ Real.log (1 + 2 * z) := by
      have hpos : 0 < 1 + 2 * z := by positivity
      have h0 := Real.one_sub_inv_le_log_of_pos hpos
      have h1 : z ≤ 1 - (1 + 2 * z)⁻¹ := by
        have heq : 1 - (1 + 2 * z)⁻¹ = (2 * z) / (1 + 2 * z) := by
          field_simp
          <;> ring
        rw [heq]
        apply (le_div_iff₀ hpos).2
        nlinarith only [mul_nonneg hz.le (show 0 ≤ 1 - 2 * z by linarith only [hz2])]
      exact h1.trans h0
    have hlog' : z ≤ Real.log (1 + 2 * (d : ℝ) / lam m) := by
      simpa only [z, mul_div_assoc] using hlog
    have hlogp := hz.trans_le hlog'
    have hratio : (d : ℝ) / Real.log (1 + 2 * (d : ℝ) / lam m) ≤ lam m := by
      apply (div_le_iff₀ hlogp).2
      rw [mul_comm]
      exact (div_le_iff₀ hLam).1 hlog'
    exact ⟨mul_nonneg (hmu m hm).le (div_nonneg hd1'.le hlogp.le),
      (mul_le_mul_of_nonneg_left hratio (hmu m hm).le).trans hmLam⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hreg
    exact ⟨hrs, fun mu hmu => ⟨scanUpper mu hmu, sparseStatLower hreg mu hmu⟩⟩
  · intro hreg
    exact ⟨hrd, fun mu hmu => ⟨fun h => by
      obtain ⟨test, hs, _⟩ := denseUpper mu hmu h
      exact ⟨test, hs⟩, denseStatLower hreg mu hmu⟩⟩
  · intro hreg
    exact ⟨fun _ _ => zero_lt_one, fun mu hmu => ⟨sparseUpper mu hmu, sparseCompLower hreg mu hmu⟩⟩
  · intro hreg
    exact ⟨hrd, fun mu hmu => ⟨denseUpper mu hmu, denseCompLower hreg mu hmu⟩⟩
  /- @proof-region region.root.009e49d2dd72 end -/

end

end Statlib.Imported

