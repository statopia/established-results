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
theorem norm_rpow_second_order_remainder_vec_1186b142 : ∀ {d : ℕ} (hd : 0 < d) (p : ℝ) (hp : 2 ≤ p) (u v : Vec d),
    ‖u + v‖ ^ p ≤ ‖u‖ ^ p + p * ‖u‖ ^ (p - 2) * inner ℝ u v +
      ((‖u‖ + ‖v‖) ^ p - ‖u‖ ^ p - p * ‖u‖ ^ (p - 1) * ‖v‖) := by
  /- @proof-region region.target-node.session.a219aea770e1b66e begin -/
  intro d hd p hp u v
  have ha : 0 ≤ ‖u‖ := norm_nonneg u
  have hq : 0 ≤ ‖v‖ := norm_nonneg v
  have hs_eq : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 :=
    norm_add_sq_real u v
  have hinner_upper : inner ℝ u v ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
  have hinner_lower : -(‖u‖ * ‖v‖) ≤ inner ℝ u v := by
    have h := real_inner_le_norm (-u) v
    simp only [norm_neg] at h
    rw [inner_neg_left] at h
    linarith
  have endpoint : ∀ {A B : ℝ}, 0 ≤ B → B ≤ A →
      (A - B) ^ p + 2 * p * A ^ (p - 1) * B ≤ (A + B) ^ p := by
    intro A B hB hBA
    rcases eq_or_lt_of_le hB with rfl | hBpos
    · simp
    let f : ℝ → ℝ := fun t => (A + t) ^ p - (A - t) ^ p - 2 * p * A ^ (p - 1) * t
    have hcont : ContinuousOn f (Set.Icc 0 B) := by
      dsimp [f]
      have h1 : ContinuousOn (fun t : ℝ => A + t) (Set.Icc 0 B) :=
        continuousOn_const.add continuousOn_id
      have h2 : ContinuousOn (fun t : ℝ => A - t) (Set.Icc 0 B) :=
        continuousOn_const.sub continuousOn_id
      have hpow1 : ContinuousOn (fun t : ℝ => (A + t) ^ p) (Set.Icc 0 B) :=
        h1.rpow_const (fun t _ => Or.inr (by linarith [hp]))
      have hpow2 : ContinuousOn (fun t : ℝ => (A - t) ^ p) (Set.Icc 0 B) :=
        h2.rpow_const (fun t _ => Or.inr (by linarith [hp]))
      exact (hpow1.sub hpow2).sub (continuousOn_const.mul continuousOn_id)
    have hderiv_at : ∀ t ∈ Set.Ioo 0 B,
        HasDerivAt f (p * ((A + t) ^ (p - 1) + (A - t) ^ (p - 1) - 2 * A ^ (p - 1))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => A + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add A
      have h2 : HasDerivAt (fun s : ℝ => A - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub A
      have hpow1 : HasDerivAt (fun s : ℝ => (A + s) ^ p) (1 * p * (A + t) ^ (p - 1)) t :=
        h1.rpow_const (Or.inr (by linarith [hp]))
      have hpow2 : HasDerivAt (fun s : ℝ => (A - s) ^ p) ((-1) * p * (A - t) ^ (p - 1)) t :=
        h2.rpow_const (Or.inr (by linarith [hp]))
      have hlin : HasDerivAt (fun s : ℝ => (2 * p * A ^ (p - 1)) * s)
          (2 * p * A ^ (p - 1)) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * p * A ^ (p - 1))
      have hall := (hpow1.sub hpow2).sub hlin
      dsimp [f]
      convert hall using 1
      ring
    have hfactor_nonneg : ∀ t ∈ Set.Ioo 0 B,
        0 ≤ p * ((A + t) ^ (p - 1) + (A - t) ^ (p - 1) - 2 * A ^ (p - 1)) := by
      intro t ht
      have htA : t ≤ A := le_trans (le_of_lt ht.2) hBA
      have hconv := convexOn_rpow (p := p - 1) (by linarith [hp])
      have hx : A - t ∈ Set.Ici (0 : ℝ) := by
        exact sub_nonneg.mpr htA
      have hy : A + t ∈ Set.Ici (0 : ℝ) := by
        change 0 ≤ A + t
        have hsub : 0 ≤ A - t := sub_nonneg.mpr htA
        linarith [ht.1, hsub]
      have hraw := hconv.2 hx hy
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      have hbase : (1 / 2 : ℝ) • (A - t) + (1 / 2 : ℝ) • (A + t) = A := by
        simp only [smul_eq_mul]
        ring
      rw [hbase] at hraw
      have hmid : A ^ (p - 1) ≤
          (1 / 2) * (A - t) ^ (p - 1) + (1 / 2) * (A + t) ^ (p - 1) := by
        simpa [smul_eq_mul] using hraw
      have hsum : 0 ≤ (A + t) ^ (p - 1) + (A - t) ^ (p - 1) - 2 * A ^ (p - 1) := by
        linarith
      exact mul_nonneg (by linarith [hp]) hsum
    have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 B)) := by
      intro t ht
      have ht' : t ∈ Set.Ioo 0 B := by simpa [interior_Icc] using ht
      exact (hderiv_at t ht').differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn f (Set.Icc 0 B) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 B) hcont hdiff
      intro t ht
      have ht' : t ∈ Set.Ioo 0 B := by simpa [interior_Icc] using ht
      rw [(hderiv_at t ht').deriv]
      exact hfactor_nonneg t ht'
    have h0mem : (0 : ℝ) ∈ Set.Icc 0 B := by
      exact ⟨le_rfl, hB⟩
    have hBmem : B ∈ Set.Icc 0 B := by
      exact ⟨hB, le_rfl⟩
    have h0B : f 0 ≤ f B := hmono h0mem hBmem hB
    dsimp [f] at h0B
    have hzero : (A + (0 : ℝ)) ^ p - (A - 0) ^ p - 2 * p * A ^ (p - 1) * 0 = 0 := by
      ring
    rw [hzero] at h0B
    linarith
  have rpow_sq : ∀ (x : ℝ), 0 ≤ x → x ^ p = (x ^ 2) ^ (p / 2) := by
    intro x hx
    have h := Real.rpow_mul hx 2 (p / 2)
    rw [show (2 : ℝ) * (p / 2) = p by ring] at h
    calc
      x ^ p = (x ^ (2 : ℝ)) ^ (p / 2) := h
      _ = (x ^ 2) ^ (p / 2) := by
        congr 1
        exact Real.rpow_natCast x 2
  by_cases hu0 : ‖u‖ = 0
  · have hu : u = 0 := norm_eq_zero.mp hu0
    subst u
    have hp_ne : p ≠ 0 := by linarith
    have hp1_ne : p - 1 ≠ 0 := by linarith
    simp [Real.zero_rpow hp_ne, Real.zero_rpow hp1_ne]
  have hApos : 0 < ‖u‖ := lt_of_le_of_ne ha (Ne.symm hu0)
  by_cases hv0 : ‖v‖ = 0
  · have hv : v = 0 := norm_eq_zero.mp hv0
    subst v
    simp
  have hBpos : 0 < ‖v‖ := lt_of_le_of_ne hq (Ne.symm hv0)
  have line_bound : ∀ {l r s m : ℝ}, 0 ≤ l → l ≤ s → s ≤ r →
      l ^ (p / 2) ≤ r ^ (p / 2) - m * (r - l) →
      s ^ (p / 2) ≤ r ^ (p / 2) + m * (s - r) := by
    intro l r s m hl hls hsr hend
    have hconv := convexOn_rpow (p := p / 2) (by linarith [hp])
    rcases eq_or_lt_of_le hsr with hsr_eq | hsr_lt
    · rw [← hsr_eq]
      simp
    rcases eq_or_lt_of_le hls with hls_eq | hls_lt
    · rw [← hls_eq]
      linarith
    have hl_mem : l ∈ Set.Ici (0 : ℝ) := hl
    have hr_mem : r ∈ Set.Ici (0 : ℝ) := le_trans hl (le_trans hls_lt.le hsr_lt.le)
    have hsec := hconv.secant_mono_aux1 hl_mem hr_mem hls_lt hsr_lt
    have hml : (r - s) * l ^ (p / 2) ≤
        (r - s) * (r ^ (p / 2) - m * (r - l)) :=
      mul_le_mul_of_nonneg_left hend (sub_nonneg.mpr hsr_lt.le)
    have hlr_pos : 0 < r - l := sub_pos.mpr (lt_trans hls_lt hsr_lt)
    have hcomb : (r - l) * s ^ (p / 2) ≤
        (r - l) * (r ^ (p / 2) + m * (s - r)) := by
      calc
        (r - l) * s ^ (p / 2) ≤
            (r - s) * l ^ (p / 2) + (s - l) * r ^ (p / 2) := hsec
        _ ≤ (r - s) * (r ^ (p / 2) - m * (r - l)) +
              (s - l) * r ^ (p / 2) := by linarith
        _ = (r - l) * (r ^ (p / 2) + m * (s - r)) := by ring
    exact le_of_mul_le_mul_left hcomb hlr_pos
  have hscalar_sq : (‖u + v‖ ^ 2) ^ (p / 2) ≤
      ((‖u‖ + ‖v‖) ^ 2) ^ (p / 2) +
        (p / 2) * ‖u‖ ^ (p - 2) *
          (‖u + v‖ ^ 2 - (‖u‖ + ‖v‖) ^ 2) := by
    have hleft_le : (‖u‖ - ‖v‖) ^ 2 ≤ ‖u + v‖ ^ 2 := by
      rw [hs_eq]
      nlinarith [hinner_lower]
    have hright_le : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by
      rw [hs_eq]
      nlinarith [hinner_upper]
    have hl_nonneg : 0 ≤ (‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
    have hright_nonneg : 0 ≤ (‖u‖ + ‖v‖) ^ 2 := sq_nonneg _
    have hcoefA : ‖u‖ ^ (p - 2) * ‖u‖ = ‖u‖ ^ (p - 1) := by
      rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hApos]
      simp [Real.rpow_one]
    rcases le_total ‖v‖ ‖u‖ with hvu | huv
    · have hdiff_nonneg : 0 ≤ ‖u‖ - ‖v‖ := sub_nonneg.mpr hvu
      have hleft_pow : ((‖u‖ - ‖v‖) ^ 2) ^ (p / 2) = (‖u‖ - ‖v‖) ^ p :=
        (rpow_sq (‖u‖ - ‖v‖) hdiff_nonneg).symm
      have hright_pow : ((‖u‖ + ‖v‖) ^ 2) ^ (p / 2) = (‖u‖ + ‖v‖) ^ p :=
        (rpow_sq (‖u‖ + ‖v‖) (add_nonneg ha hq)).symm
      have hend_ep := endpoint (A := ‖u‖) (B := ‖v‖) hq hvu
      have hrl : (‖u‖ + ‖v‖) ^ 2 - (‖u‖ - ‖v‖) ^ 2 = 4 * ‖u‖ * ‖v‖ := by
        ring
      have hmul : (p / 2) * ‖u‖ ^ (p - 2) *
            ((‖u‖ + ‖v‖) ^ 2 - (‖u‖ - ‖v‖) ^ 2) =
          2 * p * ‖u‖ ^ (p - 1) * ‖v‖ := by
        rw [hrl]
        calc
          (p / 2) * ‖u‖ ^ (p - 2) * (4 * ‖u‖ * ‖v‖) =
              2 * p * (‖u‖ ^ (p - 2) * ‖u‖) * ‖v‖ := by ring
          _ = 2 * p * ‖u‖ ^ (p - 1) * ‖v‖ := by rw [hcoefA]
      have hend_cond : ((‖u‖ - ‖v‖) ^ 2) ^ (p / 2) ≤
          ((‖u‖ + ‖v‖) ^ 2) ^ (p / 2) -
            (p / 2) * ‖u‖ ^ (p - 2) *
              ((‖u‖ + ‖v‖) ^ 2 - (‖u‖ - ‖v‖) ^ 2) := by
        rw [hleft_pow, hright_pow, hmul]
        linarith
      have hline := line_bound (l := (‖u‖ - ‖v‖) ^ 2)
        (r := (‖u‖ + ‖v‖) ^ 2) (s := ‖u + v‖ ^ 2)
        (m := (p / 2) * ‖u‖ ^ (p - 2))
        hl_nonneg hleft_le hright_le hend_cond
      exact hline
    · have hdiff_nonneg : 0 ≤ ‖v‖ - ‖u‖ := sub_nonneg.mpr huv
      have hsq_diff : (‖u‖ - ‖v‖) ^ 2 = (‖v‖ - ‖u‖) ^ 2 := by ring
      have hleft_pow : ((‖u‖ - ‖v‖) ^ 2) ^ (p / 2) = (‖v‖ - ‖u‖) ^ p := by
        rw [hsq_diff]
        exact (rpow_sq (‖v‖ - ‖u‖) hdiff_nonneg).symm
      have hright_pow : ((‖u‖ + ‖v‖) ^ 2) ^ (p / 2) = (‖u‖ + ‖v‖) ^ p :=
        (rpow_sq (‖u‖ + ‖v‖) (add_nonneg ha hq)).symm
      have hend_ep := endpoint (A := ‖v‖) (B := ‖u‖) ha huv
      have hrl : (‖u‖ + ‖v‖) ^ 2 - (‖u‖ - ‖v‖) ^ 2 = 4 * ‖u‖ * ‖v‖ := by
        ring
      have hcoefB : ‖v‖ ^ (p - 2) * ‖v‖ = ‖v‖ ^ (p - 1) := by
        rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hBpos]
        simp [Real.rpow_one]
      have hpow_le : ‖u‖ ^ (p - 2) ≤ ‖v‖ ^ (p - 2) :=
        Real.rpow_le_rpow ha huv (by linarith [hp])
      have hcommon := mul_le_mul_of_nonneg_right hpow_le (mul_nonneg ha hq)
      have hcoef_ineq : ‖u‖ ^ (p - 1) * ‖v‖ ≤ ‖v‖ ^ (p - 1) * ‖u‖ := by
        calc
          ‖u‖ ^ (p - 1) * ‖v‖ = ‖u‖ ^ (p - 2) * ‖u‖ * ‖v‖ := by rw [hcoefA]
          _ = ‖u‖ ^ (p - 2) * (‖u‖ * ‖v‖) := by ring
          _ ≤ ‖v‖ ^ (p - 2) * (‖u‖ * ‖v‖) := hcommon
          _ = ‖v‖ ^ (p - 2) * ‖v‖ * ‖u‖ := by ring
          _ = ‖v‖ ^ (p - 1) * ‖u‖ := by rw [hcoefB]
      have hmul : (p / 2) * ‖u‖ ^ (p - 2) *
            ((‖u‖ + ‖v‖) ^ 2 - (‖u‖ - ‖v‖) ^ 2) =
          2 * p * ‖u‖ ^ (p - 1) * ‖v‖ := by
        rw [hrl]
        calc
          (p / 2) * ‖u‖ ^ (p - 2) * (4 * ‖u‖ * ‖v‖) =
              2 * p * (‖u‖ ^ (p - 2) * ‖u‖) * ‖v‖ := by ring
          _ = 2 * p * ‖u‖ ^ (p - 1) * ‖v‖ := by rw [hcoefA]
      have hbound_right : 2 * p * ‖u‖ ^ (p - 1) * ‖v‖ ≤
          2 * p * ‖v‖ ^ (p - 1) * ‖u‖ := by
        nlinarith [hcoef_ineq]
      have hend_cond : ((‖u‖ - ‖v‖) ^ 2) ^ (p / 2) ≤
          ((‖u‖ + ‖v‖) ^ 2) ^ (p / 2) -
            (p / 2) * ‖u‖ ^ (p - 2) *
              ((‖u‖ + ‖v‖) ^ 2 - (‖u‖ - ‖v‖) ^ 2) := by
        rw [hleft_pow, hright_pow, hmul]
        have hswap : (‖u‖ + ‖v‖) ^ p = (‖v‖ + ‖u‖) ^ p := by ring_nf
        rw [hswap]
        linarith
      have hline := line_bound (l := (‖u‖ - ‖v‖) ^ 2)
        (r := (‖u‖ + ‖v‖) ^ 2) (s := ‖u + v‖ ^ 2)
        (m := (p / 2) * ‖u‖ ^ (p - 2))
        hl_nonneg hleft_le hright_le hend_cond
      exact hline
  have hleft_rpow : ‖u + v‖ ^ p = (‖u + v‖ ^ 2) ^ (p / 2) :=
    rpow_sq ‖u + v‖ (norm_nonneg (u + v))
  have hright_rpow : (‖u‖ + ‖v‖) ^ p = ((‖u‖ + ‖v‖) ^ 2) ^ (p / 2) :=
    rpow_sq (‖u‖ + ‖v‖) (add_nonneg ha hq)
  have hscalar : ‖u + v‖ ^ p ≤
      (‖u‖ + ‖v‖) ^ p +
        (p / 2) * ‖u‖ ^ (p - 2) *
          (‖u + v‖ ^ 2 - (‖u‖ + ‖v‖) ^ 2) := by
    rw [hleft_rpow, hright_rpow]
    exact hscalar_sq
  have hcoefA : ‖u‖ ^ (p - 2) * ‖u‖ = ‖u‖ ^ (p - 1) := by
    rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hApos]
    simp [Real.rpow_one]
  have hdiff_sq : ‖u + v‖ ^ 2 - (‖u‖ + ‖v‖) ^ 2 =
      2 * (inner ℝ u v - ‖u‖ * ‖v‖) := by
    rw [hs_eq]
    ring
  have hterm : (p / 2) * ‖u‖ ^ (p - 2) *
        (2 * (inner ℝ u v - ‖u‖ * ‖v‖)) =
      p * ‖u‖ ^ (p - 2) * inner ℝ u v - p * ‖u‖ ^ (p - 1) * ‖v‖ := by
    calc
      _ = p * ‖u‖ ^ (p - 2) * inner ℝ u v -
            p * (‖u‖ ^ (p - 2) * ‖u‖) * ‖v‖ := by ring
      _ = p * ‖u‖ ^ (p - 2) * inner ℝ u v - p * ‖u‖ ^ (p - 1) * ‖v‖ := by
        rw [hcoefA]
  have hbound_eq : (‖u‖ + ‖v‖) ^ p +
        (p / 2) * ‖u‖ ^ (p - 2) *
          (‖u + v‖ ^ 2 - (‖u‖ + ‖v‖) ^ 2) =
      ‖u‖ ^ p + p * ‖u‖ ^ (p - 2) * inner ℝ u v +
        ((‖u‖ + ‖v‖) ^ p - ‖u‖ ^ p - p * ‖u‖ ^ (p - 1) * ‖v‖) := by
    rw [hdiff_sq, hterm]
    ring
  rw [hbound_eq] at hscalar
  exact hscalar
  /- @proof-region region.target-node.session.a219aea770e1b66e end -/

end Statlib.Imported

