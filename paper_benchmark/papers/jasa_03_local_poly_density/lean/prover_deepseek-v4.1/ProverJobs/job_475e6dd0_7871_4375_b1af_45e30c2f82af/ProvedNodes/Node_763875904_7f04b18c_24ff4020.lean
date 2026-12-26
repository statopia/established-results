import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem within_peano_taylor_convex_7f04b18c : ∀ (p : ℕ) (f : ℝ → ℝ) (s : Set ℝ) (hs : Convex ℝ s)
    (x : ℝ) (hx : x ∈ s)
    (h_unique : ∀ t ∈ s, UniqueDiffWithinAt ℝ s t)
    (hf : ContDiffOn ℝ (p + 1) f s)
    (ε : ℝ) (hε : 0 < ε),
    ∃ η : ℝ, 0 < η ∧
      (∀ y : ℝ, y ∈ s → |y - x| < η →
        |f y -
            (∑ l ∈ Finset.range (p + 1),
              (y - x) ^ l * iteratedDerivWithin l f s x /
                (Nat.factorial l : ℝ)) -
            (y - x) ^ (p + 1) * iteratedDerivWithin (p + 1) f s x /
              (Nat.factorial (p + 1) : ℝ)|
          ≤ ε * |y - x| ^ (p + 1)) := by
  /- @proof-region region.target-node.session.e40b3fe189a2210c begin -/
  intro p f s hs x hx h_unique hf ε hε
  let g : ℝ → ℝ := fun t => iteratedDerivWithin (p + 1) f s t
  let D : ℝ := g x
  have hU : UniqueDiffOn ℝ s := h_unique
  have hcont_g : ContinuousOn g s := by
    simpa [g] using
      hf.continuousOn_iteratedDerivWithin (m := p + 1) le_rfl hU
  have hfac_pos : (0 : ℝ) < (Nat.factorial p : ℝ) := by
    exact_mod_cast Nat.factorial_pos p
  have hεfac : 0 < ε * (Nat.factorial p : ℝ) := mul_pos hε hfac_pos
  obtain ⟨η₀, hη₀pos, hη₀⟩ :=
    Metric.continuousWithinAt_iff.mp (hcont_g x hx) (ε * (Nat.factorial p : ℝ)) hεfac
  have hη₀' : ∀ t ∈ s, |t - x| < η₀ → |g t - D| < ε * (Nat.factorial p : ℝ) := by
    intro t ht htx
    have hd : dist t x < η₀ := by simpa [Real.dist_eq] using htx
    have hgd := hη₀ ht hd
    simpa [Real.dist_eq, D] using hgd
  refine ⟨η₀, hη₀pos, ?_⟩
  intro y hy hyxη
  let H : ℝ → ℝ := fun t =>
    taylorWithinEval f p s t y +
      (y - t) ^ (p + 1) * (D / (Nat.factorial (p + 1) : ℝ))
  let fder : ℝ → ℝ := fun t =>
    (y - t) ^ p / (Nat.factorial p : ℝ) * (g t - D)
  have hf_p : ContDiffOn ℝ (p : WithTop ℕ∞) f s :=
    hf.of_le (by exact_mod_cast Nat.le_succ p)
  have hdiff_p : DifferentiableOn ℝ (iteratedDerivWithin p f s) s :=
    hf.differentiableOn_iteratedDerivWithin
      (m := p) (by exact_mod_cast Nat.lt_succ_self p) hU
  have hH_deriv_s : ∀ t ∈ s, HasDerivWithinAt H (fder t) s t := by
    intro t ht
    have hTaylor :
        HasDerivWithinAt (fun u : ℝ => taylorWithinEval f p s u y)
          (((Nat.factorial p : ℝ)⁻¹ * (y - t) ^ p) * g t) s t := by
      have hraw := hasDerivWithinAt_taylorWithinEval
        (E := ℝ) (f := f) (x := y) (y := t) (n := p) (s := s) (s' := s)
        hU self_mem_nhdsWithin ht (by intro u hu; exact hu) hf_p
        (hdiff_p t ht)
      simpa [g, smul_eq_mul] using hraw
    have hlin : HasDerivWithinAt (fun u : ℝ => y - u) (-1) s t := by
      simpa using
        (hasDerivWithinAt_const (𝕜 := ℝ) (F := ℝ) t s y).sub
          (hasDerivWithinAt_id (𝕜 := ℝ) t s)
    have hbase :
        HasDerivWithinAt (fun u : ℝ => (y - u) ^ (p + 1))
          (-((p + 1 : ℝ) * (y - t) ^ p)) s t := by
      have hpow := hasDerivWithinAt_pow (s := Set.univ) (p + 1) (y - t)
      have hcomp := hpow.comp t hlin (by intro u hu; trivial)
      simpa using hcomp
    have hcorr :
        HasDerivWithinAt
          (fun u : ℝ => (y - u) ^ (p + 1) *
            (D / (Nat.factorial (p + 1) : ℝ)))
          ((-((p + 1 : ℝ) * (y - t) ^ p)) *
            (D / (Nat.factorial (p + 1) : ℝ))) s t :=
      hbase.mul_const _
    have hderiv_eq :
        (((Nat.factorial p : ℝ)⁻¹ * (y - t) ^ p * g t) +
            -(((p : ℝ) + 1) * (y - t) ^ p *
              (D / (Nat.factorial (p + 1) : ℝ)))) =
          fder t := by
      have hfact :
          (Nat.factorial (p + 1) : ℝ) =
            ((p : ℝ) + 1) * (Nat.factorial p : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hfac_ne : (Nat.factorial p : ℝ) ≠ 0 := ne_of_gt hfac_pos
      have hp1_ne : ((p : ℝ) + 1) ≠ 0 := by positivity
      simp only [fder]
      rw [hfact]
      field_simp [hfac_ne, hp1_ne]
      ring
    simpa [H, hderiv_eq] using hTaylor.add hcorr
  let seg : Set ℝ := segment ℝ x y
  have hseg_sub : seg ⊆ s := hs.segment_subset hx hy
  have hseg_deriv : ∀ t ∈ seg, HasDerivWithinAt H (fder t) seg t := by
    intro t ht
    exact (hH_deriv_s t (hseg_sub ht)).mono hseg_sub
  have hseg_dist : ∀ t ∈ seg,
      |t - x| ≤ |y - x| ∧ |y - t| ≤ |y - x| := by
    intro t ht
    rcases le_total x y with hxy | hyx
    · have hseg_eq : seg = Set.Icc x y := segment_eq_Icc hxy
      rw [hseg_eq] at ht
      rw [Set.mem_Icc] at ht
      constructor
      · rw [abs_of_nonneg (by linarith : 0 ≤ t - x),
          abs_of_nonneg (by linarith : 0 ≤ y - x)]
        linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ y - t),
          abs_of_nonneg (by linarith : 0 ≤ y - x)]
        linarith
    · have hseg_eq : seg = Set.Icc y x := by
        rw [show seg = segment ℝ y x from segment_symm ℝ x y]
        exact segment_eq_Icc hyx
      rw [hseg_eq] at ht
      rw [Set.mem_Icc] at ht
      constructor
      · rw [abs_of_nonpos (by linarith : t - x ≤ 0),
          abs_of_nonpos (by linarith : y - x ≤ 0)]
        linarith
      · rw [abs_of_nonpos (by linarith : y - t ≤ 0),
          abs_of_nonpos (by linarith : y - x ≤ 0)]
        linarith
  have hseg_bound : ∀ t ∈ seg, |fder t| ≤ ε * |y - x| ^ p := by
    intro t ht
    have ht_s : t ∈ s := hseg_sub ht
    have hdistx : |t - x| < η₀ :=
      lt_of_le_of_lt (hseg_dist t ht).1 hyxη
    have hgclose : |g t - D| < ε * (Nat.factorial p : ℝ) :=
      hη₀' t ht_s hdistx
    have hpowle : |y - t| ^ p ≤ |y - x| ^ p :=
      pow_le_pow_left₀ (abs_nonneg _) (hseg_dist t ht).2 p
    have hratio_le :
        |y - t| ^ p / (Nat.factorial p : ℝ) ≤
          |y - x| ^ p / (Nat.factorial p : ℝ) :=
      div_le_div_of_nonneg_right hpowle (le_of_lt hfac_pos)
    have hratio_nonneg :
        0 ≤ |y - x| ^ p / (Nat.factorial p : ℝ) :=
      div_nonneg (pow_nonneg (abs_nonneg _) p) (le_of_lt hfac_pos)
    have hprod := mul_le_mul hratio_le (le_of_lt hgclose)
      (abs_nonneg (g t - D)) hratio_nonneg
    have hcalc :
        |fder t| =
          |y - t| ^ p / (Nat.factorial p : ℝ) * |g t - D| := by
      simp only [fder]
      rw [abs_mul, abs_div, abs_pow, abs_of_pos hfac_pos]
    rw [hcalc]
    have hrat :
        |y - x| ^ p / (Nat.factorial p : ℝ) *
            (ε * (Nat.factorial p : ℝ)) = ε * |y - x| ^ p := by
      have hfac_ne : (Nat.factorial p : ℝ) ≠ 0 := ne_of_gt hfac_pos
      field_simp [hfac_ne]
    rw [hrat] at hprod
    exact hprod
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := H) (f' := fder) (s := seg) (x := x) (y := y)
    (C := ε * |y - x| ^ p) hseg_deriv hseg_bound
    (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have htaylor_x :
      taylorWithinEval f p s x y =
        ∑ l ∈ Finset.range (p + 1),
          (y - x) ^ l * iteratedDerivWithin l f s x /
            (Nat.factorial l : ℝ) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl ?_
    intro l hl
    simp [smul_eq_mul]
    ring
  have hHy : H y = f y := by
    simp [H, taylorWithinEval_self]
  have hHx :
      H x = (∑ l ∈ Finset.range (p + 1),
          (y - x) ^ l * iteratedDerivWithin l f s x /
            (Nat.factorial l : ℝ)) +
        (y - x) ^ (p + 1) *
          (D / (Nat.factorial (p + 1) : ℝ)) := by
    simp [H, htaylor_x]
  have hmv' :
      |f y - ((∑ l ∈ Finset.range (p + 1),
          (y - x) ^ l * iteratedDerivWithin l f s x /
            (Nat.factorial l : ℝ)) +
        (y - x) ^ (p + 1) *
          (D / (Nat.factorial (p + 1) : ℝ)))| ≤
        (ε * |y - x| ^ p) * |y - x| := by
    simpa [hHy, hHx, Real.norm_eq_abs] using hmv
  have hD : D = iteratedDerivWithin (p + 1) f s x := rfl
  have hcorrection :
      (y - x) ^ (p + 1) * (D / (Nat.factorial (p + 1) : ℝ)) =
        (y - x) ^ (p + 1) * iteratedDerivWithin (p + 1) f s x /
          (Nat.factorial (p + 1) : ℝ) := by
    rw [hD]
    ring
  have hsub :
      f y - ((∑ l ∈ Finset.range (p + 1),
          (y - x) ^ l * iteratedDerivWithin l f s x /
            (Nat.factorial l : ℝ)) +
        (y - x) ^ (p + 1) *
          (D / (Nat.factorial (p + 1) : ℝ))) =
      f y -
        (∑ l ∈ Finset.range (p + 1),
          (y - x) ^ l * iteratedDerivWithin l f s x /
            (Nat.factorial l : ℝ)) -
        (y - x) ^ (p + 1) *
          (D / (Nat.factorial (p + 1) : ℝ)) := by
    ring
  have hright :
      (ε * |y - x| ^ p) * |y - x| = ε * |y - x| ^ (p + 1) := by
    rw [pow_succ]
    ring
  have htarget :
      |f y -
          (∑ l ∈ Finset.range (p + 1),
            (y - x) ^ l * iteratedDerivWithin l f s x /
              (Nat.factorial l : ℝ)) -
          (y - x) ^ (p + 1) * iteratedDerivWithin (p + 1) f s x /
            (Nat.factorial (p + 1) : ℝ)| ≤
        ε * |y - x| ^ (p + 1) := by
    rw [← hcorrection, ← hsub, ← hright]
    exact hmv'
  exact htarget
  /- @proof-region region.target-node.session.e40b3fe189a2210c end -/

end Statlib.Imported

