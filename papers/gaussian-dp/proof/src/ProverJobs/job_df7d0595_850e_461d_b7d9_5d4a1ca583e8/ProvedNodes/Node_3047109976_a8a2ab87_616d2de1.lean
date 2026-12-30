import Lean
import ProverJobs.job_df7d0595_850e_461d_b7d9_5d4a1ca583e8.Vocabulary
import ProverJobs.job_df7d0595_850e_461d_b7d9_5d4a1ca583e8.Base
import ProverJobs.job_df7d0595_850e_461d_b7d9_5d4a1ca583e8.ProvedNodes.Node_1496168346_9c33ed75_97492621

namespace PaperProofTasks.job_df7d0595_850e_461d_b7d9_5d4a1ca583e8

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_df7d0595_850e_461d_b7d9_5d4a1ca583e8.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

set_option autoImplicit false in
theorem berry_esseen_error_asymptotic_a8a2ab87 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : (n : ℕ) → Fin n → Measure Ω)
    (hμ : ∀ (n : ℕ) (i : Fin n), IsProbabilityMeasure (μ n i))
    (hν : ∀ (n : ℕ) (i : Fin n), IsProbabilityMeasure (ν n i))
    (K s : ℝ) (hK : 0 ≤ K) (hs : 0 < s)
    (h1 : Tendsto
      (fun n : ℕ => ∑ i : Fin n, kl (tradeOff (μ n i) (ν n i)))
      atTop (𝓝 (ENNReal.ofReal K)))
    (h2 : Tendsto
      (fun n : ℕ =>
        Finset.univ.sup (fun i : Fin n => kl (tradeOff (μ n i) (ν n i))))
      atTop (𝓝 (0 : ℝ≥0∞)))
    (h4 : Tendsto
      (fun n : ℕ => ∑ i : Fin n, kappa3 (tradeOff (μ n i) (ν n i)))
      atTop (𝓝 (0 : ℝ≥0∞)))
    (hD : ∃ N0 : ℕ,
      (∀ n ≥ N0,
        (∀ i : Fin n,
          kl (tradeOff (μ n i) (ν n i)) < ⊤ ∧
          kappa2 (tradeOff (μ n i) (ν n i)) < ⊤) ∧
        (∑ i : Fin n, kl (tradeOff (μ n i) (ν n i))) < ⊤ ∧
        (∑ i : Fin n, kappa2 (tradeOff (μ n i) (ν n i))) < ⊤) ∧
      Tendsto
        (fun n : ℕ =>
          (∑ i : Fin n, (kappa2 (tradeOff (μ n i) (ν n i))).toReal) -
          (∑ i : Fin n, ((kl (tradeOff (μ n i) (ν n i))).toReal) ^ 2))
        atTop (𝓝 (s ^ 2)) ∧
      ∃ N1 : ℕ, ∀ n ≥ N1,
        0 <
          (∑ i : Fin n, (kappa2 (tradeOff (μ n i) (ν n i))).toReal) -
          (∑ i : Fin n, ((kl (tradeOff (μ n i) (ν n i))).toReal) ^ 2)),
    ∃ N1 : ℕ,
      (∀ n ≥ N1,
        (∀ i : Fin n,
          kl (tradeOff (μ n i) (ν n i)) < ⊤ ∧
          kappa2 (tradeOff (μ n i) (ν n i)) < ⊤ ∧
          kappa3 (tradeOff (μ n i) (ν n i)) < ⊤ ∧
          (if kl (tradeOff (μ n i) (ν n i)) = ⊤ then ⊤
           else ∫⁻ x in Set.Ioo (0 : ℝ) 1,
             if deriv (tradeOff (μ n i) (ν n i)) x = 0 then ⊤
             else ENNReal.ofReal
               ((|Real.log (|deriv (tradeOff (μ n i) (ν n i)) x|) +
                  (kl (tradeOff (μ n i) (ν n i))).toReal|) ^ 3)) < ⊤) ∧
        0 <
          (∑ i : Fin n, (kappa2 (tradeOff (μ n i) (ν n i))).toReal) -
          (∑ i : Fin n, ((kl (tradeOff (μ n i) (ν n i))).toReal) ^ 2)) ∧
      Tendsto
        (fun n : ℕ =>
          (0.56 : ℝ) *
            (∑ i : Fin n,
              ((if kl (tradeOff (μ n i) (ν n i)) = ⊤ then ⊤
                else ∫⁻ x in Set.Ioo (0 : ℝ) 1,
                  if deriv (tradeOff (μ n i) (ν n i)) x = 0 then ⊤
                  else ENNReal.ofReal
                    ((|Real.log (|deriv (tradeOff (μ n i) (ν n i)) x|) +
                       (kl (tradeOff (μ n i) (ν n i))).toReal|) ^ 3))).toReal)
            / Real.rpow
                ((∑ i : Fin n, (kappa2 (tradeOff (μ n i) (ν n i))).toReal) -
                 (∑ i : Fin n, ((kl (tradeOff (μ n i) (ν n i))).toReal) ^ 2))
                ((3 : ℝ) / 2))
        atTop (𝓝 (0 : ℝ)) ∧
      ∃ N2 : ℕ, N1 ≤ N2 ∧ ∀ n ≥ N2,
        (0.56 : ℝ) *
            (∑ i : Fin n,
              ((if kl (tradeOff (μ n i) (ν n i)) = ⊤ then ⊤
                else ∫⁻ x in Set.Ioo (0 : ℝ) 1,
                  if deriv (tradeOff (μ n i) (ν n i)) x = 0 then ⊤
                  else ENNReal.ofReal
                    ((|Real.log (|deriv (tradeOff (μ n i) (ν n i)) x|) +
                       (kl (tradeOff (μ n i) (ν n i))).toReal|) ^ 3))).toReal)
            / Real.rpow
                ((∑ i : Fin n, (kappa2 (tradeOff (μ n i) (ν n i))).toReal) -
                 (∑ i : Fin n, ((kl (tradeOff (μ n i) (ν n i))).toReal) ^ 2))
                ((3 : ℝ) / 2) < (1 : ℝ) / 2 := by
  /- @proof-region region.target-node.session.77d01b091888e5fd begin -/
  intro Ω _ μ ν hμ hν K s hK hs h1 h2 h4 hD
  rcases hD with ⟨N0, hDfin, hDtend, Npos, hDpos⟩
  let f : (n : ℕ) → Fin n → ℝ → ℝ := fun n i => tradeOff (μ n i) (ν n i)
  have hk3sum_lt : ∀ᶠ n : ℕ in atTop, (∑ i : Fin n, kappa3 (f n i)) < (⊤ : ℝ≥0∞) := by
    exact h4.eventually (Iio_mem_nhds ENNReal.zero_lt_top)
  rw [Filter.eventually_atTop] at hk3sum_lt
  rcases hk3sum_lt with ⟨Nk, hNk⟩
  have hbar_le : ∀ (n : ℕ) (i : Fin n),
      kl (f n i) ≠ ⊤ →
      (∫⁻ x in Set.Ioo (0 : ℝ) 1,
        if deriv (f n i) x = 0 then ⊤
        else ENNReal.ofReal
          ((|Real.log (|deriv (f n i) x|) +
             (kl (f n i)).toReal|) ^ 3))
      ≤ 4 * (kappa3 (f n i) +
          ENNReal.ofReal (((kl (f n i)).toReal) ^ 3)) := by
    intro n i hkl_ne
    let a : ℝ := (kl (f n i)).toReal
    have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
    have hpoint : ∀ x : ℝ,
        (if deriv (f n i) x = 0 then (⊤ : ℝ≥0∞)
         else ENNReal.ofReal
           ((|Real.log (|deriv (f n i) x|) + a|) ^ 3))
        ≤ 4 * (ENNReal.ofReal (a ^ 3) +
          (if deriv (f n i) x = 0 then (⊤ : ℝ≥0∞)
           else ENNReal.ofReal ((|Real.log (|deriv (f n i) x|)|) ^ 3))) := by
      intro x
      by_cases hd : deriv (f n i) x = 0
      · simp [hd]
      · simp only [hd, if_false]
        let u : ℝ := Real.log (|deriv (f n i) x|)
        have hu_abs : |u + a| ≤ |u| + a := by
          simpa [u, abs_of_nonneg ha0] using abs_add_le u a
        have hcube : |u + a| ^ 3 ≤ 4 * (|u| ^ 3 + a ^ 3) := by
          have h1 : |u + a| ^ 3 ≤ (|u| + a) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg (u + a)) hu_abs 3
          have hident : 4 * (|u| ^ 3 + a ^ 3) - (|u| + a) ^ 3 =
              3 * (|u| + a) * ((|u| - a) ^ 2) := by ring
          have hnonneg : 0 ≤ 4 * (|u| ^ 3 + a ^ 3) - (|u| + a) ^ 3 := by
            rw [hident]
            positivity
          linarith
        calc
          ENNReal.ofReal (|u + a| ^ 3)
              ≤ ENNReal.ofReal (4 * (|u| ^ 3 + a ^ 3)) :=
                ENNReal.ofReal_le_ofReal hcube
          _ = ENNReal.ofReal 4 * ENNReal.ofReal (|u| ^ 3 + a ^ 3) := by
                rw [ENNReal.ofReal_mul (by norm_num)]
          _ = (4 : ℝ≥0∞) *
                (ENNReal.ofReal (|u| ^ 3) + ENNReal.ofReal (a ^ 3)) := by
                rw [ENNReal.ofReal_add (pow_nonneg (abs_nonneg u) 3)
                  (pow_nonneg ha0 3)]
                norm_num
          _ = (4 : ℝ≥0∞) *
                (ENNReal.ofReal (a ^ 3) + ENNReal.ofReal (|u| ^ 3)) := by
                rw [add_comm]
    calc
      (∫⁻ x in Set.Ioo (0 : ℝ) 1,
        if deriv (f n i) x = 0 then ⊤
        else ENNReal.ofReal
          ((|Real.log (|deriv (f n i) x|) + a|) ^ 3))
          ≤ ∫⁻ x in Set.Ioo (0 : ℝ) 1,
              4 * (ENNReal.ofReal (a ^ 3) +
                (if deriv (f n i) x = 0 then (⊤ : ℝ≥0∞)
                 else ENNReal.ofReal ((|Real.log (|deriv (f n i) x|)|) ^ 3))) :=
            MeasureTheory.lintegral_mono hpoint
      _ = 4 * ∫⁻ x in Set.Ioo (0 : ℝ) 1,
              (ENNReal.ofReal (a ^ 3) +
                (if deriv (f n i) x = 0 then (⊤ : ℝ≥0∞)
                 else ENNReal.ofReal ((|Real.log (|deriv (f n i) x|)|) ^ 3))) := by
            exact MeasureTheory.lintegral_const_mul' (4 : ℝ≥0∞) _ (by norm_num)
      _ = 4 * ((∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (a ^ 3)) +
              kappa3 (f n i)) := by
            rw [MeasureTheory.lintegral_add_left measurable_const]
            congr 1
      _ = 4 * (ENNReal.ofReal (a ^ 3) + kappa3 (f n i)) := by
            have hvol : (∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (a ^ 3)) =
                ENNReal.ofReal (a ^ 3) := by
              simp [MeasureTheory.lintegral_const, Real.volume_Ioo]
            rw [hvol]
      _ = 4 * (kappa3 (f n i) + ENNReal.ofReal (a ^ 3)) := by
            rw [add_comm]
  let M : ℕ → ℝ := fun n =>
    (Finset.univ.sup (fun i : Fin n => kl (f n i))).toReal
  let Kr : ℕ → ℝ := fun n =>
    ∑ i : Fin n, (kl (f n i)).toReal
  let K3r : ℕ → ℝ := fun n =>
    ∑ i : Fin n, (kappa3 (f n i)).toReal
  let bar : (n : ℕ) → Fin n → ℝ≥0∞ := fun n i =>
    if kl (f n i) = ⊤ then ⊤
    else ∫⁻ x in Set.Ioo (0 : ℝ) 1,
      if deriv (f n i) x = 0 then ⊤
      else ENNReal.ofReal
        ((|Real.log (|deriv (f n i) x|) +
          (kl (f n i)).toReal|) ^ 3)
  let S : ℕ → ℝ := fun n => ∑ i : Fin n, (bar n i).toReal
  let D : ℕ → ℝ := fun n =>
    (∑ i : Fin n, (kappa2 (f n i)).toReal) -
    (∑ i : Fin n, ((kl (f n i)).toReal) ^ 2)
  have hM0 : Tendsto M atTop (𝓝 (0 : ℝ)) := by
    have hsup : Tendsto
        (fun n : ℕ => Finset.univ.sup (fun i : Fin n => kl (f n i)))
        atTop (𝓝 (0 : ℝ≥0∞)) := h2
    have h := (ENNReal.tendsto_toReal
      (show (0 : ℝ≥0∞) ≠ ⊤ from ne_of_lt ENNReal.zero_lt_top)).comp hsup
    simpa [M] using h
  have hsumkl_toReal : Tendsto
      (fun n : ℕ => (∑ i : Fin n, kl (f n i)).toReal) atTop (𝓝 K) := by
    have h := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h1
    simpa [f, Function.comp_def, ENNReal.toReal_ofReal hK] using h
  have hsumkl_eq :
      (fun n : ℕ => (∑ i : Fin n, kl (f n i)).toReal) =ᶠ[atTop] Kr := by
    change ∀ᶠ n : ℕ in atTop, (∑ i : Fin n, kl (f n i)).toReal = Kr n
    rw [Filter.eventually_atTop]
    refine ⟨N0, ?_⟩
    intro n hn
    dsimp [Kr]
    rw [ENNReal.toReal_sum]
    intro i _
    exact ne_of_lt ((hDfin n hn).1 i).1
  have hKr_tend : Tendsto Kr atTop (𝓝 K) :=
    Filter.Tendsto.congr' hsumkl_eq hsumkl_toReal
  have hsumk3_toReal : Tendsto
      (fun n : ℕ => (∑ i : Fin n, kappa3 (f n i)).toReal)
      atTop (𝓝 (0 : ℝ)) := by
    have hsum : Tendsto
        (fun n : ℕ => ∑ i : Fin n, kappa3 (f n i))
        atTop (𝓝 (0 : ℝ≥0∞)) := h4
    have h := (ENNReal.tendsto_toReal
      (show (0 : ℝ≥0∞) ≠ ⊤ from ne_of_lt ENNReal.zero_lt_top)).comp hsum
    simpa using h
  have hsumk3_eq :
      (fun n : ℕ => (∑ i : Fin n, kappa3 (f n i)).toReal) =ᶠ[atTop] K3r := by
    change ∀ᶠ n : ℕ in atTop, (∑ i : Fin n, kappa3 (f n i)).toReal = K3r n
    rw [Filter.eventually_atTop]
    refine ⟨Nk, ?_⟩
    intro n hn
    dsimp [K3r]
    rw [ENNReal.toReal_sum]
    intro i _
    have hle : kappa3 (f n i) ≤ ∑ j : Fin n, kappa3 (f n j) :=
      Finset.single_le_sum (f := fun j : Fin n => kappa3 (f n j))
        (fun j _ => zero_le _) (Finset.mem_univ i)
    exact ne_of_lt (lt_of_le_of_lt hle (hNk n hn))
  have hK3r_tend : Tendsto K3r atTop (𝓝 (0 : ℝ)) :=
    Filter.Tendsto.congr' hsumk3_eq hsumk3_toReal
  have hB_tend : Tendsto
      (fun n : ℕ => 4 * (K3r n + (M n) ^ 2 * Kr n))
      atTop (𝓝 (0 : ℝ)) := by
    have hM2 : Tendsto (fun n : ℕ => (M n) ^ 2) atTop (𝓝 (0 : ℝ)) := by
      have h := hM0.pow 2
      simpa using h
    have hprod : Tendsto (fun n : ℕ => (M n) ^ 2 * Kr n)
        atTop (𝓝 (0 : ℝ)) := by
      have h := hM2.mul hKr_tend
      simpa using h
    have hadd : Tendsto (fun n : ℕ => K3r n + (M n) ^ 2 * Kr n)
        atTop (𝓝 (0 : ℝ)) := by
      have h := hK3r_tend.add hprod
      simpa using h
    have h := Filter.Tendsto.const_mul (4 : ℝ) hadd
    simpa using h
  have hS_le_B : ∀ᶠ n : ℕ in atTop,
      S n ≤ 4 * (K3r n + (M n) ^ 2 * Kr n) := by
    rw [Filter.eventually_atTop]
    refine ⟨max N0 Nk, ?_⟩
    intro n hn
    have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
    have hnk : Nk ≤ n := le_trans (le_max_right _ _) hn
    have hDn := hDfin n hn0
    have hterm : ∀ i : Fin n, (bar n i).toReal ≤
        4 * ((kappa3 (f n i)).toReal + ((kl (f n i)).toReal) ^ 3) := by
      intro i
      rcases hDn.1 i with ⟨hkl_lt, _⟩
      have hkl_ne : kl (f n i) ≠ ⊤ := ne_of_lt hkl_lt
      have hk3_le : kappa3 (f n i) ≤ ∑ j : Fin n, kappa3 (f n j) :=
        Finset.single_le_sum (f := fun j : Fin n => kappa3 (f n j))
          (fun j _ => zero_le _) (Finset.mem_univ i)
      have hk3_lt : kappa3 (f n i) < ⊤ := lt_of_le_of_lt hk3_le (hNk n hnk)
      let a : ℝ := (kl (f n i)).toReal
      have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
      have hbar_eq : bar n i =
          (∫⁻ x in Set.Ioo (0 : ℝ) 1,
            if deriv (f n i) x = 0 then ⊤
            else ENNReal.ofReal
              ((|Real.log (|deriv (f n i) x|) + a|) ^ 3)) := by
        dsimp [bar]
        rw [if_neg hkl_ne]
      have hP_ne : (4 : ℝ≥0∞) *
          (kappa3 (f n i) + ENNReal.ofReal (a ^ 3)) ≠ ⊤ := by
        simp [ENNReal.mul_eq_top, ENNReal.add_eq_top, ne_of_lt hk3_lt]
      have htra := ENNReal.toReal_mono hP_ne (hbar_le n i hkl_ne)
      rw [← hbar_eq] at htra
      have hP_toReal : ((4 : ℝ≥0∞) *
          (kappa3 (f n i) + ENNReal.ofReal (a ^ 3))).toReal =
          4 * ((kappa3 (f n i)).toReal + a ^ 3) := by
        rw [ENNReal.toReal_mul]
        rw [ENNReal.toReal_add (ne_of_lt hk3_lt) ENNReal.ofReal_ne_top]
        rw [ENNReal.toReal_ofReal (pow_nonneg ha0 3)]
        norm_num
      rw [hP_toReal] at htra
      exact htra
    have hsum_bar_le : S n ≤
        ∑ i : Fin n,
          4 * ((kappa3 (f n i)).toReal + ((kl (f n i)).toReal) ^ 3) := by
      dsimp [S]
      exact Finset.sum_le_sum (fun i _ => hterm i)
    have hsup_le_sum :
        Finset.univ.sup (fun j : Fin n => kl (f n j)) ≤
          ∑ j : Fin n, kl (f n j) := by
      apply Finset.sup_le
      intro j hj
      exact Finset.single_le_sum (f := fun l : Fin n => kl (f n l))
        (fun l _ => zero_le _) hj
    have hsup_ne : Finset.univ.sup (fun j : Fin n => kl (f n j)) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hsup_le_sum hDn.2.1)
    have hcube_sum : ∑ i : Fin n, ((kl (f n i)).toReal) ^ 3
        ≤ (M n) ^ 2 * Kr n := by
      have hper : ∀ i : Fin n, ((kl (f n i)).toReal) ^ 3
          ≤ (M n) ^ 2 * (kl (f n i)).toReal := by
        intro i
        have ha0 : 0 ≤ (kl (f n i)).toReal := ENNReal.toReal_nonneg
        have hle_sup : kl (f n i) ≤
            Finset.univ.sup (fun j : Fin n => kl (f n j)) :=
          Finset.le_sup (s := Finset.univ)
            (f := fun j : Fin n => kl (f n j)) (Finset.mem_univ i)
        have ha_le_M : (kl (f n i)).toReal ≤ M n :=
          ENNReal.toReal_mono hsup_ne hle_sup
        have hsq : ((kl (f n i)).toReal) ^ 2 ≤ (M n) ^ 2 :=
          pow_le_pow_left₀ ha0 ha_le_M 2
        have hmul := mul_le_mul_of_nonneg_right hsq ha0
        calc
          ((kl (f n i)).toReal) ^ 3 =
              ((kl (f n i)).toReal) ^ 2 * (kl (f n i)).toReal := by ring
          _ ≤ (M n) ^ 2 * (kl (f n i)).toReal := hmul
      calc
        (∑ i : Fin n, ((kl (f n i)).toReal) ^ 3)
            ≤ ∑ i : Fin n, (M n) ^ 2 * (kl (f n i)).toReal :=
              Finset.sum_le_sum (fun i _ => hper i)
        _ = (M n) ^ 2 * Kr n := by
              dsimp [Kr]
              rw [Finset.mul_sum]
    have hsum_rhs_eq :
        (∑ i : Fin n,
          4 * ((kappa3 (f n i)).toReal + ((kl (f n i)).toReal) ^ 3))
        = 4 * (K3r n + ∑ i : Fin n, ((kl (f n i)).toReal) ^ 3) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    calc
      S n ≤ ∑ i : Fin n,
          4 * ((kappa3 (f n i)).toReal + ((kl (f n i)).toReal) ^ 3) :=
            hsum_bar_le
      _ = 4 * (K3r n + ∑ i : Fin n, ((kl (f n i)).toReal) ^ 3) :=
            hsum_rhs_eq
      _ ≤ 4 * (K3r n + (M n) ^ 2 * Kr n) := by
            exact mul_le_mul_of_nonneg_left
              (add_le_add (le_refl (K3r n)) hcube_sum) (by norm_num)
  have hS_nonneg : ∀ n : ℕ, 0 ≤ S n := by
    intro n
    dsimp [S]
    exact Finset.sum_nonneg (fun i _ => ENNReal.toReal_nonneg)
  have hS0 : Tendsto S atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero' (Filter.Eventually.of_forall hS_nonneg) hS_le_B hB_tend
  have hnum0 : Tendsto (fun n : ℕ => (0.56 : ℝ) * S n) atTop (𝓝 (0 : ℝ)) := by
    have h := Filter.Tendsto.const_mul (0.56 : ℝ) hS0
    simpa using h
  have hDtend' : Tendsto D atTop (𝓝 (s ^ 2)) := by
    simpa [D] using hDtend
  have hDen_tend : Tendsto (fun n : ℕ => Real.rpow (D n) ((3 : ℝ) / 2)) atTop
      (𝓝 (Real.rpow (s ^ 2) ((3 : ℝ) / 2))) := by
    have hcont : Continuous (fun x : ℝ => Real.rpow x ((3 : ℝ) / 2)) :=
      Real.continuous_rpow_const (by norm_num)
    exact (hcont.tendsto (s ^ 2)).comp hDtend'
  have hDen_ne : Real.rpow (s ^ 2) ((3 : ℝ) / 2) ≠ 0 := by
    exact ne_of_gt (Real.rpow_pos_of_pos (pow_pos hs 2) ((3 : ℝ) / 2))
  have hgamma0 : Tendsto
      (fun n : ℕ => ((0.56 : ℝ) * S n) / Real.rpow (D n) ((3 : ℝ) / 2))
      atTop (𝓝 (0 : ℝ)) := by
    have h := hnum0.div hDen_tend hDen_ne
    simpa using h
  refine ⟨max (max N0 Npos) Nk, ?_, ?_, ?_⟩
  · intro n hn
    have hn' : max N0 Npos ≤ n := le_trans (le_max_left _ _) hn
    have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn'
    have hnp : Npos ≤ n := le_trans (le_max_right _ _) hn'
    have hnk : Nk ≤ n := le_trans (le_max_right _ _) hn
    refine ⟨?_, hDpos n hnp⟩
    intro i
    rcases (hDfin n hn0).1 i with ⟨hkl_lt, hk2_lt⟩
    have hk3_le : kappa3 (f n i) ≤ ∑ j : Fin n, kappa3 (f n j) :=
      Finset.single_le_sum (f := fun j : Fin n => kappa3 (f n j))
        (fun j _ => zero_le _) (Finset.mem_univ i)
    have hk3_lt : kappa3 (f n i) < ⊤ := lt_of_le_of_lt hk3_le (hNk n hnk)
    have hkl_ne : kl (f n i) ≠ ⊤ := ne_of_lt hkl_lt
    refine ⟨hkl_lt, hk2_lt, hk3_lt, ?_⟩
    rw [if_neg hkl_ne]
    have hbar_lt : (∫⁻ x in Set.Ioo (0 : ℝ) 1,
        if deriv (f n i) x = 0 then ⊤
        else ENNReal.ofReal
          ((|Real.log (|deriv (f n i) x|) +
             (kl (f n i)).toReal|) ^ 3)) < ⊤ := by
      refine lt_of_le_of_lt (hbar_le n i hkl_ne) ?_
      rw [lt_top_iff_ne_top]
      simp [ENNReal.mul_eq_top, ENNReal.add_eq_top, ne_of_lt hk3_lt]
    exact hbar_lt
  · simpa [S, D, bar] using hgamma0
  · have hev : ∀ᶠ n : ℕ in atTop,
        (0.56 : ℝ) * S n / Real.rpow (D n) ((3 : ℝ) / 2) < (1 : ℝ) / 2 :=
      hgamma0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < (1 : ℝ) / 2))
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N2raw, hN2raw⟩
    refine ⟨max (max (max N0 Npos) Nk) N2raw, le_max_left _ _, ?_⟩
    intro n hn
    have hge : N2raw ≤ n := le_trans (le_max_right _ _) hn
    simpa [S, D, bar] using hN2raw n hge
  /- @proof-region region.target-node.session.77d01b091888e5fd end -/

end Statlib.Imported

