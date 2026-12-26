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
theorem power_bound_ge2_75af0bb1 : ∀ {d : ℕ} (hd : 0 < d) (p : ℝ) (hp : 2 ≤ p) (x y : Vec d),
    0 ≤ ‖x + y‖ ^ p - ‖x‖ ^ p - p * (‖x‖ ^ (p - 2) * inner ℝ x y) ∧
      ‖x + y‖ ^ p - ‖x‖ ^ p - p * (‖x‖ ^ (p - 2) * inner ℝ x y)
        ≤ (‖x‖ + ‖y‖) ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p - 1) * ‖y‖ := by
  /- @proof-region region.target-node.session.42d38aa63b324aa2 begin -/
  intro d hd p hp x y
  by_cases hx : ‖x‖ = 0
  · have hx0 : x = 0 := norm_eq_zero.mp hx
    subst x
    have hp_ne : p ≠ 0 := by linarith
    have hp1_ne : p - 1 ≠ 0 := by linarith
    have h0p : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp_ne
    have h0p1 : (0 : ℝ) ^ (p - 1) = 0 := Real.zero_rpow hp1_ne
    have hnorm_nonneg : 0 ≤ ‖y‖ ^ p := Real.rpow_nonneg (norm_nonneg y) p
    simp only [norm_zero, zero_add, inner_zero_left, mul_zero, sub_zero, h0p, h0p1, zero_mul]
    exact ⟨hnorm_nonneg, le_rfl⟩
  · by_cases hy : ‖y‖ = 0
    · have hy0 : y = 0 := norm_eq_zero.mp hy
      subst y
      simp [inner_zero_right]
    · have hp_pos : 0 < p := by linarith
      let r : ℝ := ‖x‖
      let s : ℝ := ‖y‖
      let t : ℝ := inner ℝ x y
      have hr0 : 0 ≤ r := by dsimp [r]; exact norm_nonneg x
      have hs0 : 0 ≤ s := by dsimp [s]; exact norm_nonneg y
      have hrpos : 0 < r := by
        dsimp [r]
        exact lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
      have hspos : 0 < s := by
        dsimp [s]
        exact lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
      have hpq : 1 ≤ p / 2 := by linarith
      have hconv := convexOn_rpow hpq
      let u : ℝ := t / (r * s)
      have hu_abs : |u| ≤ 1 := by
        dsimp [u, t, r, s]
        exact abs_real_inner_div_norm_mul_norm_le_one x y
      have hu_low : -1 ≤ u := (abs_le.mp hu_abs).1
      have hu_high : u ≤ 1 := (abs_le.mp hu_abs).2
      have ht_eq : t = r * s * u := by
        dsimp [u]
        field_simp [ne_of_gt hrpos, ne_of_gt hspos]
      have hnorm_sq : ‖x + y‖ ^ 2 = r ^ 2 + 2 * r * s * u + s ^ 2 := by
        calc
          ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_add_sq_real x y
          _ = ‖x‖ ^ 2 + 2 * t + ‖y‖ ^ 2 := rfl
          _ = r ^ 2 + 2 * r * s * u + s ^ 2 := by
            rw [ht_eq]
            dsimp [r, s]
            ring
      have hsq_rpow : ∀ {z : ℝ}, 0 ≤ z → (z ^ 2) ^ (p / 2) = z ^ p := by
        intro z hz
        have htwo : z ^ (2 : ℝ) = z ^ 2 := Real.rpow_natCast z 2
        have hmul := Real.rpow_mul hz (2 : ℝ) (p / 2)
        rw [htwo] at hmul
        rw [show (2 : ℝ) * (p / 2) = p by ring] at hmul
        exact hmul.symm
      have hcomb_bound :
          (r ^ 2 + 2 * r * s * u + s ^ 2) ^ (p / 2) ≤
            ((1 - u) / 2) * ((|r - s|) ^ 2) ^ (p / 2) +
            ((1 + u) / 2) * ((r + s) ^ 2) ^ (p / 2) := by
        let lam : ℝ := (1 - u) / 2
        have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
        have hlam1 : 0 ≤ 1 - lam := by dsimp [lam]; linarith
        have ha : 0 ≤ |r - s| ^ 2 := sq_nonneg _
        have hb : 0 ≤ (r + s) ^ 2 := sq_nonneg _
        obtain ⟨_, hcombine⟩ := hconv
        have h := hcombine (x := |r - s| ^ 2) (y := (r + s) ^ 2)
          (a := lam) (b := 1 - lam) ha hb hlam0 hlam1 (by ring)
        have harg : lam • (|r - s| ^ 2) + (1 - lam) • ((r + s) ^ 2) =
            r ^ 2 + 2 * r * s * u + s ^ 2 := by
          dsimp [lam]
          rw [sq_abs]
          ring
        have hcoef : 1 - (1 - u) / 2 = (1 + u) / 2 := by ring
        have h' := h
        rw [harg] at h'
        simpa [lam, smul_eq_mul, hcoef] using h'
      have hnorm_pow : ‖x + y‖ ^ p = (r ^ 2 + 2 * r * s * u + s ^ 2) ^ (p / 2) := by
        rw [← hsq_rpow (norm_nonneg (x + y)), hnorm_sq]
      have htangent : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
          b ^ (p / 2) ≥ a ^ (p / 2) + (p / 2) * a ^ (p / 2 - 1) * (b - a) := by
        intro a b ha hb
        have hdiff : Differentiable ℝ (fun x : ℝ => x ^ (p / 2)) :=
          Real.differentiable_rpow_const hpq
        have hconvq : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => x ^ (p / 2)) :=
          convexOn_rpow hpq
        rcases lt_trichotomy a b with hab | habeq | hba
        · have hslope := hconvq.deriv_le_slope ha hb hab hdiff.differentiableAt
          rw [slope_def_field] at hslope
          rw [Real.deriv_rpow_const] at hslope
          have hpos : 0 < b - a := sub_pos.mpr hab
          have hmul := (le_div_iff₀ hpos).mp hslope
          linarith
        · subst b
          simp
        · have hslope := hconvq.slope_le_deriv hb ha hba hdiff.differentiableAt
          rw [slope_def_field] at hslope
          rw [Real.deriv_rpow_const] at hslope
          have hpos : 0 < a - b := sub_pos.mpr hba
          have hmul := (div_le_iff₀ hpos).mp hslope
          linarith
      have hl_lower : 0 ≤ ‖x + y‖ ^ p - r ^ p - p * (r ^ (p - 2) * t) := by
        have hb_nonneg : 0 ≤ r ^ 2 + 2 * r * s * u + s ^ 2 := by
          rw [← hnorm_sq]
          exact sq_nonneg ‖x + y‖
        have htan := htangent (a := r ^ 2) (b := r ^ 2 + 2 * r * s * u + s ^ 2)
          (sq_nonneg r) hb_nonneg
        have hsq_rm1 : (r ^ 2) ^ (p / 2 - 1) = r ^ (p - 2) := by
          have htwo : r ^ (2 : ℝ) = r ^ 2 := Real.rpow_natCast r 2
          have hmul := Real.rpow_mul hr0 (2 : ℝ) (p / 2 - 1)
          rw [htwo] at hmul
          rw [show (2 : ℝ) * (p / 2 - 1) = p - 2 by ring] at hmul
          exact hmul.symm
        rw [← hnorm_pow, hsq_rpow hr0, hsq_rm1] at htan
        have hbminus : r ^ 2 + 2 * r * s * u + s ^ 2 - r ^ 2 =
            2 * r * s * u + s ^ 2 := by ring
        rw [hbminus] at htan
        rw [ht_eq]
        have hextra : 0 ≤ (p / 2) * r ^ (p - 2) * s ^ 2 := by
          exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hr0 _)) (sq_nonneg s)
        have halg : (p / 2) * r ^ (p - 2) * (2 * r * s * u + s ^ 2) =
            p * (r ^ (p - 2) * (r * s * u)) +
              (p / 2) * r ^ (p - 2) * s ^ 2 := by ring
        linarith
      have hdiff_pow : ((|r - s|) ^ 2) ^ (p / 2) = |r - s| ^ p :=
        hsq_rpow (abs_nonneg (r - s))
      have hsum_pow : ((r + s) ^ 2) ^ (p / 2) = (r + s) ^ p :=
        hsq_rpow (add_nonneg hr0 hs0)
      have hend : |r - s| ^ p ≤ (r + s) ^ p - 2 * p * r ^ (p - 1) * s := by
        have hp_one : 1 ≤ p := by linarith
        have hp_sub : 1 ≤ p - 1 := by linarith
        let g1 : ℝ → ℝ := fun t => (r + t) ^ p - (r - t) ^ p -
          (2 * p * r ^ (p - 1)) * t
        have hderiv1 : ∀ t : ℝ, deriv g1 t =
            p * ((r + t) ^ (p - 1) + (r - t) ^ (p - 1) - 2 * r ^ (p - 1)) := by
          intro t
          have hA : HasDerivAt (fun x : ℝ => (r + x) ^ p)
              (p * (r + t) ^ (p - 1)) t := by
            have h := ((hasDerivAt_id t).const_add r).rpow_const (Or.inr hp_one)
            simpa using h
          have hB : HasDerivAt (fun x : ℝ => (r - x) ^ p)
              (-p * (r - t) ^ (p - 1)) t := by
            have h := ((hasDerivAt_id t).const_sub r).rpow_const (Or.inr hp_one)
            simpa using h
          have hC : HasDerivAt (fun x : ℝ => (2 * p * r ^ (p - 1)) * x)
              (2 * p * r ^ (p - 1)) t := by
            simpa using (hasDerivAt_id t).const_mul (2 * p * r ^ (p - 1))
          have hAll := (hA.sub hB).sub hC
          have hd := hAll.deriv
          dsimp [g1]
          rw [show deriv (fun x : ℝ =>
              (r + x) ^ p - (r - x) ^ p - (2 * p * r ^ (p - 1)) * x) t =
              (p * (r + t) ^ (p - 1) - (-p * (r - t) ^ (p - 1)) -
                (2 * p * r ^ (p - 1))) from hd]
          ring
        have hdiff1 : Differentiable ℝ g1 := by
          intro t
          exact (by
            have hderiv1_t := hderiv1 t
            -- Differentiability follows from the constructed derivative below.
            have hA : HasDerivAt (fun x : ℝ => (r + x) ^ p)
                (p * (r + t) ^ (p - 1)) t := by
              have h := ((hasDerivAt_id t).const_add r).rpow_const (Or.inr hp_one)
              simpa using h
            have hB : HasDerivAt (fun x : ℝ => (r - x) ^ p)
                (-p * (r - t) ^ (p - 1)) t := by
              have h := ((hasDerivAt_id t).const_sub r).rpow_const (Or.inr hp_one)
              simpa using h
            have hC : HasDerivAt (fun x : ℝ => (2 * p * r ^ (p - 1)) * x)
                (2 * p * r ^ (p - 1)) t := by
              simpa using (hasDerivAt_id t).const_mul (2 * p * r ^ (p - 1))
            exact ((hA.sub hB).sub hC).differentiableAt)
        have hconv_p1 := convexOn_rpow hp_sub
        obtain ⟨_, hcomb_p1⟩ := hconv_p1
        have hmono1 : MonotoneOn g1 (Set.Icc 0 r) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
          · exact hdiff1.continuous.continuousOn
          · exact hdiff1.differentiableOn
          · intro t ht
            have htI : t ∈ Set.Icc 0 r := interior_subset ht
            have ht0 : 0 ≤ t := htI.1
            have htr : t ≤ r := htI.2
            have ha : 0 ≤ r - t := sub_nonneg.mpr htr
            have hb : 0 ≤ r + t := add_nonneg hr0 ht0
            have hmid := hcomb_p1 (x := r - t) (y := r + t)
              (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) ha hb
              (by norm_num) (by norm_num) (by norm_num)
            simp only [smul_eq_mul] at hmid
            have hleft : (1 / 2 : ℝ) * (r - t) + (1 / 2) * (r + t) = r := by ring
            rw [hleft] at hmid
            have hsum : 0 ≤ (r + t) ^ (p - 1) + (r - t) ^ (p - 1) -
                2 * r ^ (p - 1) := by linarith
            rw [hderiv1 t]
            exact mul_nonneg (by linarith) hsum
        have hg1_zero : g1 0 = 0 := by dsimp [g1]; ring
        have hg1_nonneg : ∀ {t : ℝ}, t ∈ Set.Icc 0 r → 0 ≤ g1 t := by
          intro t ht
          have hle := hmono1 ⟨le_rfl, hr0⟩ ht ht.1
          linarith
        by_cases hsr : s ≤ r
        · have hg := hg1_nonneg (t := s) ⟨hs0, hsr⟩
          rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
          dsimp [g1] at hg
          linarith
        · have hrs : r ≤ s := le_of_not_ge hsr
          let g2 : ℝ → ℝ := fun t => (r + t) ^ p - (t - r) ^ p -
            (2 * p * r ^ (p - 1)) * t
          have hderiv2 : ∀ t : ℝ, deriv g2 t =
              p * ((r + t) ^ (p - 1) - (t - r) ^ (p - 1) -
                2 * r ^ (p - 1)) := by
            intro t
            have hA : HasDerivAt (fun x : ℝ => (r + x) ^ p)
                (p * (r + t) ^ (p - 1)) t := by
              have h := ((hasDerivAt_id t).const_add r).rpow_const (Or.inr hp_one)
              simpa using h
            have hB : HasDerivAt (fun x : ℝ => (x - r) ^ p)
                (p * (t - r) ^ (p - 1)) t := by
              have hlin : HasDerivAt (fun x : ℝ => x - r) 1 t := by
                have hsub := (hasDerivAt_id t).sub (hasDerivAt_const t r)
                simpa only [Pi.sub_apply, id_eq, sub_zero] using hsub
              have h := hlin.rpow_const (Or.inr hp_one)
              simpa using h
            have hC : HasDerivAt (fun x : ℝ => (2 * p * r ^ (p - 1)) * x)
                (2 * p * r ^ (p - 1)) t := by
              simpa using (hasDerivAt_id t).const_mul (2 * p * r ^ (p - 1))
            have hAll := (hA.sub hB).sub hC
            have hd := hAll.deriv
            dsimp [g2]
            rw [show deriv (fun x : ℝ =>
                (r + x) ^ p - (x - r) ^ p - (2 * p * r ^ (p - 1)) * x) t =
                (p * (r + t) ^ (p - 1) - p * (t - r) ^ (p - 1) -
                  (2 * p * r ^ (p - 1))) from hd]
            ring_nf
          have hdiff2 : Differentiable ℝ g2 := by
            intro t
            have hA : HasDerivAt (fun x : ℝ => (r + x) ^ p)
                (p * (r + t) ^ (p - 1)) t := by
              have h := ((hasDerivAt_id t).const_add r).rpow_const (Or.inr hp_one)
              simpa using h
            have hB : HasDerivAt (fun x : ℝ => (x - r) ^ p)
                (p * (t - r) ^ (p - 1)) t := by
              have hlin : HasDerivAt (fun x : ℝ => x - r) 1 t := by
                have hsub := (hasDerivAt_id t).sub (hasDerivAt_const t r)
                simpa only [Pi.sub_apply, id_eq, sub_zero] using hsub
              have h := hlin.rpow_const (Or.inr hp_one)
              simpa using h
            have hC : HasDerivAt (fun x : ℝ => (2 * p * r ^ (p - 1)) * x)
                (2 * p * r ^ (p - 1)) t := by
              simpa using (hasDerivAt_id t).const_mul (2 * p * r ^ (p - 1))
            exact ((hA.sub hB).sub hC).differentiableAt
          have hmono2 : MonotoneOn g2 (Set.Icc r s) := by
            apply monotoneOn_of_deriv_nonneg (convex_Icc r s)
            · exact hdiff2.continuous.continuousOn
            · exact hdiff2.differentiableOn
            · intro t ht
              have htI : t ∈ Set.Icc r s := interior_subset ht
              have htr : r ≤ t := htI.1
              have hz : 0 ≤ t - r := sub_nonneg.mpr htr
              have h2r : 0 ≤ 2 * r := by positivity
              have hsup := Real.add_rpow_le_rpow_add (p := p - 1)
                (a := t - r) (b := 2 * r) hz h2r hp_sub
              have harg : t - r + 2 * r = r + t := by ring
              rw [harg] at hsup
              have h2rpow : (2 : ℝ) ^ (p - 1) ≥ 2 := by
                have h := Real.rpow_le_rpow_of_exponent_le
                  (by norm_num : (1 : ℝ) ≤ 2) hp_sub
                simpa using h
              have hmul2r : (2 * r) ^ (p - 1) =
                  (2 : ℝ) ^ (p - 1) * r ^ (p - 1) := by
                rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr0]
              have htwo_r : 2 * r ^ (p - 1) ≤ (2 * r) ^ (p - 1) := by
                rw [hmul2r]
                exact mul_le_mul_of_nonneg_right h2rpow (Real.rpow_nonneg hr0 _)
              have hinner : 0 ≤ (r + t) ^ (p - 1) - (t - r) ^ (p - 1) -
                  2 * r ^ (p - 1) := by linarith
              rw [hderiv2 t]
              exact mul_nonneg (by linarith) hinner
          have hg1r : 0 ≤ g1 r := hg1_nonneg (t := r) ⟨hr0, le_rfl⟩
          have hg2r : 0 ≤ g2 r := by
            dsimp [g1, g2] at hg1r ⊢
            exact hg1r
          have hmono2_apply := hmono2 ⟨le_rfl, hrs⟩ ⟨hrs, le_rfl⟩ hrs
          have hg2s : 0 ≤ g2 s := by linarith
          rw [abs_of_nonpos (sub_nonpos.mpr hrs), neg_sub]
          dsimp [g2] at hg2s
          linarith
      constructor
      · change 0 ≤ ‖x + y‖ ^ p - r ^ p - p * (r ^ (p - 2) * t)
        exact hl_lower
      · change ‖x + y‖ ^ p - r ^ p - p * (r ^ (p - 2) * t) ≤
          (r + s) ^ p - r ^ p - p * r ^ (p - 1) * s
        rw [hnorm_pow]
        have hcomb' := hcomb_bound
        rw [hdiff_pow, hsum_pow] at hcomb'
        have hlam_nonneg : 0 ≤ (1 - u) / 2 := by linarith
        have hgap : 0 ≤ (r + s) ^ p - |r - s| ^ p - 2 * p * r ^ (p - 1) * s := by
          linarith
        rw [ht_eq]
        have hlin : p * (r ^ (p - 2) * (r * s * u)) = p * r ^ (p - 1) * s * u := by
          have hrpow : r ^ (p - 2) * r = r ^ (p - 1) := by
            rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hrpos,
              Real.rpow_one]
          calc
            p * (r ^ (p - 2) * (r * s * u)) =
                p * (r ^ (p - 2) * r) * s * u := by ring
            _ = p * r ^ (p - 1) * s * u := by rw [hrpow]
        rw [hlin]
        have hcomb'' :
            (r ^ 2 + 2 * r * s * u + s ^ 2) ^ (p / 2) - r ^ p - p * r ^ (p - 1) * s * u ≤
              ((1 - u) / 2) * |r - s| ^ p + ((1 + u) / 2) * (r + s) ^ p - r ^ p -
                p * r ^ (p - 1) * s * u := by
          linarith
        have hdiff_target :
            ((1 - u) / 2) * |r - s| ^ p + ((1 + u) / 2) * (r + s) ^ p - r ^ p -
                p * r ^ (p - 1) * s * u ≤
              (r + s) ^ p - r ^ p - p * r ^ (p - 1) * s := by
          nlinarith [hgap, hlam_nonneg]
        exact le_trans hcomb'' hdiff_target
  /- @proof-region region.target-node.session.42d38aa63b324aa2 end -/

end Statlib.Imported

