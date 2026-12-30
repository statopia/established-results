import Lean
import ProverJobs.job_df7d0595_850e_461d_b7d9_5d4a1ca583e8.Vocabulary
import ProverJobs.job_df7d0595_850e_461d_b7d9_5d4a1ca583e8.Base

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
theorem dispersion_denominator_asymptotic_9c33ed75 : ∀ {Ω : Type*} [MeasurableSpace Ω]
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
    (h3 : Tendsto
      (fun n : ℕ => ∑ i : Fin n, kappa2 (tradeOff (μ n i) (ν n i)))
      atTop (𝓝 (ENNReal.ofReal (s ^ 2)))), ∃ N0 : ℕ,
        (∀ n ≥ N0,
          (∀ i : Fin n,
              kl (tradeOff (μ n i) (ν n i)) < ⊤ ∧
              kappa2 (tradeOff (μ n i) (ν n i)) < ⊤) ∧
          (∑ i : Fin n, kl (tradeOff (μ n i) (ν n i))) < ⊤ ∧
          (∑ i : Fin n, kappa2 (tradeOff (μ n i) (ν n i))) < ⊤) ∧
        Tendsto
          (fun n : ℕ =>
            (∑ i : Fin n,
                (kappa2 (tradeOff (μ n i) (ν n i))).toReal) -
              (∑ i : Fin n,
                ((kl (tradeOff (μ n i) (ν n i))).toReal) ^ 2))
          atTop (𝓝 (s ^ 2)) ∧
        ∃ N1 : ℕ, ∀ n ≥ N1,
          0 <
            (∑ i : Fin n,
                (kappa2 (tradeOff (μ n i) (ν n i))).toReal) -
              (∑ i : Fin n,
                ((kl (tradeOff (μ n i) (ν n i))).toReal) ^ 2) := by
  /- @proof-region region.target-node.session.6368f86382b3c1d7 begin -/
  intro Ω _ μ ν hμ hν K s hK hs h1 h2 h3
  have hS_real_sum :
      Tendsto
        (fun n : ℕ =>
          (∑ i : Fin n, kl (tradeOff (μ n i) (ν n i))).toReal)
        atTop (𝓝 K) := by
    have h := (ENNReal.tendsto_toReal (a := ENNReal.ofReal K)
      ENNReal.ofReal_ne_top).comp h1
    simpa [ENNReal.toReal_ofReal hK] using h
  have hQ_real_sum :
      Tendsto
        (fun n : ℕ =>
          (∑ i : Fin n, kappa2 (tradeOff (μ n i) (ν n i))).toReal)
        atTop (𝓝 (s ^ 2)) := by
    have h := (ENNReal.tendsto_toReal (a := ENNReal.ofReal (s ^ 2))
      ENNReal.ofReal_ne_top).comp h3
    simpa [ENNReal.toReal_ofReal (sq_nonneg s)] using h
  have hM_real :
      Tendsto
        (fun n : ℕ =>
          (Finset.univ.sup fun i : Fin n =>
            kl (tradeOff (μ n i) (ν n i))).toReal)
        atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal (a := (0 : ℝ≥0∞)) (by simp)).comp h2
    simpa using h
  have hS_lt_ev :
      ∀ᶠ n : ℕ in atTop,
        (∑ i : Fin n, kl (tradeOff (μ n i) (ν n i))) < ⊤ :=
    h1.eventually (Iio_mem_nhds (show ENNReal.ofReal K < ⊤ from
      Ne.lt_top ENNReal.ofReal_ne_top))
  have hQ_lt_ev :
      ∀ᶠ n : ℕ in atTop,
        (∑ i : Fin n, kappa2 (tradeOff (μ n i) (ν n i))) < ⊤ :=
    h3.eventually (Iio_mem_nhds (show ENNReal.ofReal (s ^ 2) < ⊤ from
      Ne.lt_top ENNReal.ofReal_ne_top))
  have hM_lt_ev :
      ∀ᶠ n : ℕ in atTop,
        (Finset.univ.sup fun i : Fin n =>
          kl (tradeOff (μ n i) (ν n i))) < ⊤ :=
    h2.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ⊤ from
      Ne.lt_top (by simp)))
  have hS_eq :
      ∀ᶠ n : ℕ in atTop,
        (∑ i : Fin n, kl (tradeOff (μ n i) (ν n i))).toReal =
          ∑ i : Fin n, (kl (tradeOff (μ n i) (ν n i))).toReal := by
    filter_upwards [hS_lt_ev] with n hSn
    have hkl_lt : ∀ i : Fin n, kl (tradeOff (μ n i) (ν n i)) < ⊤ :=
      fun i => (ENNReal.sum_lt_top.mp hSn) i (Finset.mem_univ i)
    exact ENNReal.toReal_sum fun i _ => ne_of_lt (hkl_lt i)
  have hQ_eq :
      ∀ᶠ n : ℕ in atTop,
        (∑ i : Fin n, kappa2 (tradeOff (μ n i) (ν n i))).toReal =
          ∑ i : Fin n, (kappa2 (tradeOff (μ n i) (ν n i))).toReal := by
    filter_upwards [hQ_lt_ev] with n hQn
    have hκ_lt : ∀ i : Fin n, kappa2 (tradeOff (μ n i) (ν n i)) < ⊤ :=
      fun i => (ENNReal.sum_lt_top.mp hQn) i (Finset.mem_univ i)
    exact ENNReal.toReal_sum fun i _ => ne_of_lt (hκ_lt i)
  have hSconv :
      Tendsto
        (fun n : ℕ =>
          ∑ i : Fin n, (kl (tradeOff (μ n i) (ν n i))).toReal)
        atTop (𝓝 K) :=
    Filter.Tendsto.congr' hS_eq hS_real_sum
  have hQconv :
      Tendsto
        (fun n : ℕ =>
          ∑ i : Fin n, (kappa2 (tradeOff (μ n i) (ν n i))).toReal)
        atTop (𝓝 (s ^ 2)) :=
    Filter.Tendsto.congr' hQ_eq hQ_real_sum
  have hC_bound :
      ∀ᶠ n : ℕ in atTop,
        (∑ i : Fin n,
            ((kl (tradeOff (μ n i) (ν n i))).toReal) ^ 2) ≤
          (Finset.univ.sup fun i : Fin n =>
              kl (tradeOff (μ n i) (ν n i))).toReal *
            (∑ i : Fin n,
              (kl (tradeOff (μ n i) (ν n i))).toReal) := by
    filter_upwards [hS_lt_ev, hM_lt_ev] with n hSn hMn
    have hkl_lt : ∀ i : Fin n, kl (tradeOff (μ n i) (ν n i)) < ⊤ :=
      fun i => (ENNReal.sum_lt_top.mp hSn) i (Finset.mem_univ i)
    have hM_ne :
        (Finset.univ.sup fun i : Fin n =>
          kl (tradeOff (μ n i) (ν n i))) ≠ ⊤ := ne_of_lt hMn
    calc
      (∑ i : Fin n,
          ((kl (tradeOff (μ n i) (ν n i))).toReal) ^ 2)
          ≤ ∑ i : Fin n,
              (Finset.univ.sup fun j : Fin n =>
                  kl (tradeOff (μ n j) (ν n j))).toReal *
                (kl (tradeOff (μ n i) (ν n i))).toReal := by
            apply Finset.sum_le_sum
            intro i _
            have hai : 0 ≤ (kl (tradeOff (μ n i) (ν n i))).toReal :=
              ENNReal.toReal_nonneg
            have hle_enn : kl (tradeOff (μ n i) (ν n i)) ≤
                Finset.univ.sup fun j : Fin n =>
                  kl (tradeOff (μ n j) (ν n j)) :=
              Finset.le_sup (s := Finset.univ)
                (f := fun j : Fin n => kl (tradeOff (μ n j) (ν n j)))
                (Finset.mem_univ i)
            have hle :
                (kl (tradeOff (μ n i) (ν n i))).toReal ≤
                  (Finset.univ.sup fun j : Fin n =>
                    kl (tradeOff (μ n j) (ν n j))).toReal :=
              ENNReal.toReal_mono hM_ne hle_enn
            nlinarith [mul_nonneg hai (sub_nonneg.mpr hle)]
      _ = (Finset.univ.sup fun c : Fin n =>
              kl (tradeOff (μ n c) (ν n c))).toReal *
            (∑ i : Fin n,
              (kl (tradeOff (μ n i) (ν n i))).toReal) := by
            rw [Finset.mul_sum]
  have hC_nonneg :
      ∀ᶠ n : ℕ in atTop,
        0 ≤ ∑ i : Fin n,
          ((kl (tradeOff (μ n i) (ν n i))).toReal) ^ 2 :=
    Filter.Eventually.of_forall fun n =>
      Finset.sum_nonneg fun i _ => sq_nonneg _
  have hupper :
      Tendsto
        (fun n : ℕ =>
          (Finset.univ.sup fun i : Fin n =>
              kl (tradeOff (μ n i) (ν n i))).toReal *
            (∑ i : Fin n,
              (kl (tradeOff (μ n i) (ν n i))).toReal))
        atTop (𝓝 0) := by
    simpa using hM_real.mul hSconv
  have hC :
      Tendsto
        (fun n : ℕ =>
          ∑ i : Fin n,
            ((kl (tradeOff (μ n i) (ν n i))).toReal) ^ 2)
        atTop (𝓝 0) :=
    squeeze_zero' hC_nonneg hC_bound hupper
  have hD :
      Tendsto
        (fun n : ℕ =>
          (∑ i : Fin n,
              (kappa2 (tradeOff (μ n i) (ν n i))).toReal) -
            (∑ i : Fin n,
              ((kl (tradeOff (μ n i) (ν n i))).toReal) ^ 2))
        atTop (𝓝 (s ^ 2)) := by
    simpa using hQconv.sub hC
  have hfin_event :
      ∀ᶠ n : ℕ in atTop,
        (∀ i : Fin n,
            kl (tradeOff (μ n i) (ν n i)) < ⊤ ∧
            kappa2 (tradeOff (μ n i) (ν n i)) < ⊤) ∧
          (∑ i : Fin n, kl (tradeOff (μ n i) (ν n i))) < ⊤ ∧
          (∑ i : Fin n,
            kappa2 (tradeOff (μ n i) (ν n i))) < ⊤ := by
    filter_upwards [hS_lt_ev, hQ_lt_ev] with n hSn hQn
    have hkl_lt : ∀ i : Fin n, kl (tradeOff (μ n i) (ν n i)) < ⊤ :=
      fun i => (ENNReal.sum_lt_top.mp hSn) i (Finset.mem_univ i)
    have hκ_lt : ∀ i : Fin n, kappa2 (tradeOff (μ n i) (ν n i)) < ⊤ :=
      fun i => (ENNReal.sum_lt_top.mp hQn) i (Finset.mem_univ i)
    exact ⟨fun i => ⟨hkl_lt i, hκ_lt i⟩, hSn, hQn⟩
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hfin_event
  have hpos_event :
      ∀ᶠ n : ℕ in atTop,
        0 <
          (∑ i : Fin n,
              (kappa2 (tradeOff (μ n i) (ν n i))).toReal) -
            (∑ i : Fin n,
              ((kl (tradeOff (μ n i) (ν n i))).toReal) ^ 2) :=
    hD.eventually (Ioi_mem_nhds (sq_pos_of_pos hs))
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hpos_event
  exact ⟨N0, hN0, hD, N1, hN1⟩
  /- @proof-region region.target-node.session.6368f86382b3c1d7 end -/

end Statlib.Imported

