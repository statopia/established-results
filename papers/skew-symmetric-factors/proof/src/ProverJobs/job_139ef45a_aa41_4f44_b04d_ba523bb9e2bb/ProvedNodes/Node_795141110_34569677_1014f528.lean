import Lean
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Vocabulary
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Base

namespace PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb

open Filter MeasureTheory ProbabilityTheory Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem empirical_test_difference_of_cdf_gap_34569677 : ∀ (a b : (n : ℕ) → Fin n → ℝ)
    (R : ℝ) (hR : 0 < R)
    (C : ℝ) (hC : 0 ≤ C)
    (hSupport : ∀ᶠ n : ℕ in atTop, ∀ j : Fin n, b n j ∈ Set.Ioo (-R) R)
    (hGap : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      let cdf (c : Fin n → ℝ) : ℝ :=
        ((Finset.univ.filter (fun j : Fin n => c j ≤ x)).card : ℝ) / (n : ℝ)
      |cdf (a n) - cdf (b n)| ≤ C / (n : ℝ))
    (f : BoundedContinuousFunction ℝ ℝ),
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) *
      ((∑ j : Fin n, f (a n j)) - (∑ j : Fin n, f (b n j)))) atTop (𝓝 0) := by
  /- @proof-region region.target-node.session.1b287358453fc096 begin -/
  classical
  intro a b R hR C hC hSupport hGap f
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / 4
  let M : ℝ := ‖f‖
  have hη : 0 < η := by dsimp [η]; positivity
  have hM : 0 ≤ M := norm_nonneg _
  have hf (x : ℝ) : |f x| ≤ M := by
    simpa [Real.norm_eq_abs, M] using f.norm_coe_le_norm x
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp
    ((ConditionallyCompleteLinearOrder.isCompact_Icc (-R) R).uniformContinuousOn_of_continuous
      f.continuous.continuousOn) η hη
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * R / δ)
  have hm' : 0 < (m : ℝ) := (div_pos (by positivity) hδ).trans hm
  let w : ℝ := 2 * R / (m : ℝ)
  have hw : 0 < w := div_pos (by positivity) hm'
  have hwδ : w < δ := by
    apply (div_lt_iff₀ hm').2
    have hh := (div_lt_iff₀ hδ).1 hm
    simpa [mul_comm] using hh
  let t (k : ℕ) : ℝ := -R + (k : ℝ) * w
  have ht0 : t 0 = -R := by simp [t]
  have htm : t m = R := by
    dsimp [t, w]
    field_simp
    <;> ring
  have ht_succ (k : ℕ) : t (k + 1) = t k + w := by
    push_cast [t]
    ring
  have ht_mono : Monotone t := by
    intro k l hkl
    have hh : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
    dsimp [t]
    linarith [mul_le_mul_of_nonneg_right hh hw.le]
  have hbin_osc {k : ℕ} (hk : k + 1 ≤ m) {x : ℝ}
      (hx₁ : t k < x) (hx₂ : x ≤ t (k + 1)) : |f x - f (t (k + 1))| ≤ η := by
    have hl : -R ≤ t k := ht0 ▸ ht_mono (Nat.zero_le k)
    have hu : t (k + 1) ≤ R := htm ▸ ht_mono hk
    have hh := hosc x ⟨hl.trans hx₁.le, hx₂.trans hu⟩ (t (k + 1))
      ⟨hl.trans (hx₁.le.trans hx₂), hu⟩
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx₂)] at hh
    apply (hh ?_).le
    rw [ht_succ]
    linarith
  let K : ℝ := (2 * (m : ℝ) + 2) * (M * C)
  obtain ⟨N, hN⟩ := exists_nat_gt (K / (ε / 2))
  filter_upwards [hSupport, hGap, eventually_ge_atTop (max 1 N)] with n hnSupp hnGap hnLarge
  have hn : 0 < (n : ℝ) := by
    have : 1 ≤ n := (le_max_left 1 N).trans hnLarge
    exact_mod_cast this
  have hnErr : K < (n : ℝ) * (ε / 2) := by
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right 1 N).trans hnLarge
    have hh := (div_lt_iff₀ (show 0 < ε / 2 by positivity)).mp (hN.trans_le hNn)
    exact hh
  let U : Finset (Fin n) := Finset.univ
  let cut (c : Fin n → ℝ) (x : ℝ) := U.filter (fun j => c j ≤ x)
  let cnt (s : Finset (Fin n)) : ℝ := s.card
  let S (c : Fin n → ℝ) (s : Finset (Fin n)) : ℝ := ∑ j ∈ s, f (c j)
  have hgap (x : ℝ) : |cnt (cut (a n) x) - cnt (cut (b n) x)| ≤ C := by
    have hh : |cnt (cut (a n) x) / (n : ℝ) - cnt (cut (b n) x) / (n : ℝ)| ≤
        C / (n : ℝ) := hnGap x
    rw [← sub_div, abs_div, abs_of_pos hn] at hh
    exact (div_le_div_iff_of_pos_right hn).mp hh
  have hcntU : cnt U = (n : ℝ) := by simp [cnt, U]
  have hcnt_le (c : Fin n → ℝ) (x : ℝ) : cnt (cut c x) ≤ (n : ℝ) := by
    rw [← hcntU]
    change ((U.filter (fun j => c j ≤ x)).card : ℝ) ≤ (U.card : ℝ)
    exact_mod_cast Finset.card_filter_le U (fun j => c j ≤ x)
  have hS (c : Fin n → ℝ) (s : Finset (Fin n)) (d L : ℝ)
      (h : ∀ j ∈ s, |f (c j) - d| ≤ L) : |S c s - cnt s * d| ≤ cnt s * L := by
    have hconst (v : ℝ) : ∑ _j ∈ s, v = cnt s * v := by
      simp [Finset.sum_const, nsmul_eq_mul, cnt]
    rw [← hconst d, ← hconst L]
    change |(∑ j ∈ s, f (c j)) - ∑ j ∈ s, d| ≤ _
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)
  have hS₀ (c : Fin n → ℝ) (s : Finset (Fin n)) : |S c s| ≤ cnt s * M := by
    simpa using hS c s 0 M (fun j _ => by simpa using hf (c j))
  have hpart (c : Fin n → ℝ) (s : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
      cnt (s.filter p) + cnt (s.filter (fun j => ¬ p j)) = cnt s ∧
      S c (s.filter p) + S c (s.filter (fun j => ¬ p j)) = S c s := by
    constructor
    · dsimp [cnt]
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := s) p)
    · exact Finset.sum_filter_add_sum_filter_not s p (fun j => f (c j))
  let bin (c : Fin n → ℝ) (x y : ℝ) := (cut c y).filter (fun j => ¬ c j ≤ x)
  have hbin (c : Fin n → ℝ) {x y : ℝ} (hxy : x ≤ y) :
      cnt (cut c x) + cnt (bin c x y) = cnt (cut c y) ∧
      S c (cut c x) + S c (bin c x y) = S c (cut c y) := by
    have he : (cut c y).filter (fun j => c j ≤ x) = cut c x := by
      ext j
      simp only [cut, Finset.mem_filter]
      constructor
      · exact fun ⟨⟨hj, _⟩, hx⟩ => ⟨hj, hx⟩
      · exact fun ⟨hj, hx⟩ => ⟨⟨hj, hx.trans hxy⟩, hx⟩
    have hh := hpart c (cut c y) (fun j => c j ≤ x)
    rw [he] at hh
    exact hh
  have hb₀ : cut (b n) (-R) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro j _
    exact not_le.mpr (hnSupp j).1
  have hbR : cut (b n) R = U := by
    apply Finset.filter_eq_self.mpr
    intro j _
    exact (hnSupp j).2.le
  have htrunc (k : ℕ) (hk : k ≤ m) :
      |S (a n) (cut (a n) (t k)) - S (b n) (cut (b n) (t k))| ≤
        (cnt (cut (a n) (t k)) + cnt (cut (b n) (t k))) * η +
          (2 * (k : ℝ) + 1) * (M * C) := by
    induction k with
    | zero =>
      rw [ht0, hb₀]
      have hcount := (abs_le.mp (hgap (-R))).2
      rw [hb₀] at hcount
      have hcount' : cnt (cut (a n) (-R)) ≤ C := by simpa [cnt] using hcount
      have hterm := (hS₀ (a n) (cut (a n) (-R))).trans
        (mul_le_mul_of_nonneg_right hcount' hM)
      have hpos : 0 ≤ cnt (cut (a n) (-R)) * η := by
        apply mul_nonneg _ hη.le
        dsimp [cnt]
        positivity
      simp only [S, Finset.sum_empty, sub_zero, Nat.cast_zero, mul_zero, zero_add]
      have hz : cnt (∅ : Finset (Fin n)) = 0 := by simp [cnt]
      rw [hz, add_zero]
      change |S (a n) (cut (a n) (-R))| ≤ _
      linarith only [hterm, hpos]
    | succ k ih =>
      have hprev := ih (by omega)
      let x := t k
      let y := t (k + 1)
      let A := bin (a n) x y
      let B := bin (b n) x y
      let v := f y
      have hxy : x ≤ y := ht_mono (by omega)
      obtain ⟨haC, haS⟩ := hbin (a n) hxy
      obtain ⟨hbC, hbS⟩ := hbin (b n) hxy
      change cnt (cut (a n) x) + cnt A = cnt (cut (a n) y) at haC
      change cnt (cut (b n) x) + cnt B = cnt (cut (b n) y) at hbC
      change S (a n) (cut (a n) x) + S (a n) A = S (a n) (cut (a n) y) at haS
      change S (b n) (cut (b n) x) + S (b n) B = S (b n) (cut (b n) y) at hbS
      have hBcnt : |cnt A - cnt B| ≤ 2 * C := by
        have hx := abs_le.mp (hgap x)
        have hy := abs_le.mp (hgap y)
        exact abs_le.mpr ⟨by linarith only [hx.2, hy.1, haC, hbC],
          by linarith only [hx.1, hy.2, haC, hbC]⟩
      have hbnd (c : Fin n → ℝ) : |S c (bin c x y) - cnt (bin c x y) * v| ≤
          cnt (bin c x y) * η := by
        apply hS
        intro j hj
        have h := Finset.mem_filter.mp hj
        exact hbin_osc hk (lt_of_not_ge h.2) (Finset.mem_filter.mp h.1).2
      have ha := abs_le.mp (hbnd (a n))
      have hb := abs_le.mp (hbnd (b n))
      change -(cnt A * η) ≤ S (a n) A - cnt A * v ∧
        S (a n) A - cnt A * v ≤ cnt A * η at ha
      change -(cnt B * η) ≤ S (b n) B - cnt B * v ∧
        S (b n) B - cnt B * v ≤ cnt B * η at hb
      have hv : |cnt A * v - cnt B * v| ≤ 2 * (M * C) := by
        rw [← sub_mul, abs_mul]
        calc
          |cnt A - cnt B| * |v| ≤ (2 * C) * |v| :=
            mul_le_mul_of_nonneg_right hBcnt (abs_nonneg _)
          _ ≤ (2 * C) * M := mul_le_mul_of_nonneg_left (hf y) (by positivity)
          _ = _ := by ring
      have hd : |S (a n) A - S (b n) B| ≤ (cnt A + cnt B) * η + 2 * (M * C) := by
        rcases abs_le.mp hv with ⟨hl, hu⟩
        exact abs_le.mpr ⟨by linarith only [hl, ha.1, hb.2], by linarith only [hu, ha.2, hb.1]⟩
      change |S (a n) (cut (a n) y) - S (b n) (cut (b n) y)| ≤ _
      rw [← haS, ← hbS]
      have he : S (a n) (cut (a n) x) + S (a n) A -
          (S (b n) (cut (b n) x) + S (b n) B) =
          (S (a n) (cut (a n) x) - S (b n) (cut (b n) x)) +
            (S (a n) A - S (b n) B) := by ring
      rw [he]
      change |S (a n) (cut (a n) x) - S (b n) (cut (b n) x)| ≤ _ at hprev
      refine (abs_add_le _ _).trans ((add_le_add hprev hd).trans_eq ?_)
      change _ = (cnt (cut (a n) y) + cnt (cut (b n) y)) * η +
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * (M * C)
      rw [← haC, ← hbC, Nat.cast_succ]
      ring
  let T := U.filter (fun j => ¬ a n j ≤ R)
  obtain ⟨hTC, hTS⟩ := hpart (a n) U (fun j => a n j ≤ R)
  change cnt (cut (a n) R) + cnt T = cnt U at hTC
  change S (a n) (cut (a n) R) + S (a n) T = S (a n) U at hTS
  have hTailC : cnt T ≤ C := by
    have hh := (abs_le.mp (hgap R)).1
    rw [hbR] at hh
    linarith only [hh, hTC]
  have hTail := (hS₀ (a n) T).trans (mul_le_mul_of_nonneg_right hTailC hM)
  have hMain := htrunc m le_rfl
  rw [htm, hbR, hcntU] at hMain
  have hMain' : |S (a n) (cut (a n) R) - S (b n) U| ≤
      (2 * (n : ℝ)) * η + (2 * (m : ℝ) + 1) * (M * C) := by
    have hc : cnt (cut (a n) R) + (n : ℝ) ≤ 2 * (n : ℝ) := by
      linarith only [hcnt_le (a n) R]
    exact hMain.trans (add_le_add (mul_le_mul_of_nonneg_right hc hη.le) le_rfl)
  have hFinal : |S (a n) U - S (b n) U| ≤ (2 * (n : ℝ)) * η + K := by
    rw [← hTS]
    have he : S (a n) (cut (a n) R) + S (a n) T - S (b n) U =
        (S (a n) (cut (a n) R) - S (b n) U) + S (a n) T := by ring
    rw [he]
    refine (abs_add_le _ _).trans ((add_le_add hMain' hTail).trans_eq ?_)
    dsimp [K]
    ring
  rw [Real.dist_eq, sub_zero, one_div_mul_eq_div, abs_div, abs_of_pos hn]
  apply (div_lt_iff₀ hn).2
  change |S (a n) U - S (b n) U| < _
  dsimp [η] at hFinal
  linarith only [hFinal, hnErr]
  /- @proof-region region.target-node.session.1b287358453fc096 end -/

end Statlib.Imported

