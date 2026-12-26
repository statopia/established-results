import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Chernozhukov--Chetverikov--Kato--Koike Theorem 1

This file formalizes the statement and the proof architecture of Theorem 1 in
arXiv:2611.21474v2 (``Sharp High-Dimensional Gaussian Approximations over
Rectangles without Covariance Restrictions'').

The ambient coordinate space is `PiLp ∞ (fun _ : Fin p => ℝ)`, whose norm is the
maximum-coordinate norm used in the paper.  Rectangles are represented by
coordinatewise closed intervals with optional infinite endpoints.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

namespace CCK

/-- The coordinate space `ℝ^p`, equipped with the maximum norm. -/
abbrev Vec (p : ℕ) : Type := PiLp ∞ (fun _ : Fin p => ℝ)

/-- A random array of `n` vectors in `ℝ^p`. -/
abbrev Sample (n p : ℕ) : Type := Fin n → Vec p

/-- Coordinate sum of a sample. -/
noncomputable def arraySum {n p : ℕ} (ω : Sample n p) : Vec p :=
  ∑ i, ω i

/-- A possibly unbounded interval, with endpoint inclusion recorded explicitly. -/
structure Interval : Type where
  lo : Option (ℝ × Bool)
  hi : Option (ℝ × Bool)
  deriving Inhabited

/-- Membership in an interval.  The Boolean component records whether the endpoint is included. -/
def Interval.mem (I : Interval) (x : ℝ) : Prop :=
  (match I.lo with
    | none => True
    | some (a, closed) => if closed then a ≤ x else a < x) ∧
  (match I.hi with
    | none => True
    | some (b, closed) => if closed then x ≤ b else x < b)

/-- An arbitrary axis-aligned rectangle in `ℝ^p`, including unbounded rectangles. -/
def Box {p : ℕ} (I : Fin p → Interval) : Set (Vec p) :=
  {x | ∀ j, (I j).mem (x j)}

/-- Rectangle Kolmogorov distance between the law of the sample sum and `ν`. -/
noncomputable def rhoR {n p : ℕ} (μ : Measure (Sample n p)) (ν : Measure (Vec p)) : ℝ :=
  ⨆ (I : Fin p → Interval),
    |(μ {ω | arraySum ω ∈ Box I}).toReal - (ν (Box I)).toReal|

/-- Covariance matrix of the sample sum under `μ`. -/
noncomputable def covMat {n p : ℕ} (μ : Measure (Sample n p)) : Fin p → Fin p → ℝ :=
  fun j k => ∫ ω, (arraySum ω j) * (arraySum ω k) ∂μ

/-- The paper's logarithmic dimension factor `L = log (e p)`. -/
noncomputable def L (p : ℕ) : ℝ :=
  Real.log (Real.exp 1 * (p : ℝ))

/-- Gaussian width `E ‖Z‖∞`. -/
noncomputable def gaussianWidth {p : ℕ} (ν : Measure (Vec p)) : ℝ :=
  ∫ z, ‖z‖ ∂ν

/-- The paper's boundary-concentration scale `κ` in equation (16). -/
noncomputable def kappa {n p : ℕ} (μ : Measure (Sample n p)) (ν : Measure (Vec p)) : ℝ :=
  min (Real.sqrt (L p))
    (1 + max (∫ ω, ‖arraySum ω‖ ∂μ) (gaussianWidth ν))

/-- The logistic width `M_h` from Section 2.1. -/
noncomputable def logisticWidth {n p : ℕ} (μ : Measure (Sample n p))
    (ν : Measure (Vec p)) (h : ℝ) : ℝ :=
  ⨆ (a : (Bool × Fin p) → ℝ),
    |(∫ ω, (1 + ∑ s : Bool × Fin p,
        Real.exp (((if s.1 then (arraySum ω) s.2 else -(arraySum ω) s.2) - a s) / h))⁻¹ ∂μ) -
     (∫ z, (1 + ∑ s : Bool × Fin p,
        Real.exp (((if s.1 then z s.2 else -z s.2) - a s) / h))⁻¹ ∂ν)|

/-- The bounded independent centered summand assumptions (1). -/
structure BoundedSummandSetup (n p : ℕ) (μ : Measure (Sample n p)) (δ : ℝ) : Prop where
  probability : IsProbabilityMeasure μ
  independent : ProbabilityTheory.iIndepFun (fun i (ω : Sample n p) => ω i) μ
  measurable : ∀ i : Fin n, Measurable (fun ω : Sample n p => ω i)
  nonneg_envelope : 0 ≤ δ
  centered : ∀ (i : Fin n) (j : Fin p), ∫ ω, (ω i j) ∂μ = 0
  bounded : ∀ i : Fin n, ∀ᵐ ω ∂μ, ‖ω i‖ ≤ δ
  unit_variance : ∀ j : Fin p, ∫ ω, ((arraySum ω j) ^ 2) ∂μ = 1

/-- A centered Gaussian law with covariance matching the sample sum. -/
structure MatchingGaussian (n p : ℕ) (μ : Measure (Sample n p)) (ν : Measure (Vec p)) : Prop where
  probability : IsProbabilityMeasure ν
  gaussian : IsGaussian ν
  centered : ∀ j : Fin p, ∫ z, z j ∂ν = 0
  covariance : ∀ j k : Fin p, ∫ z, (z j) * (z k) ∂ν = covMat μ j k

section BasicBounds

lemma rhoR_nonneg {n p : ℕ} (μ : Measure (Sample n p)) (ν : Measure (Vec p)) :
    0 ≤ rhoR μ ν := by
  unfold rhoR
  exact Real.iSup_nonneg fun _ => abs_nonneg _

lemma rhoR_le_one {n p : ℕ} (μ : Measure (Sample n p)) (ν : Measure (Vec p))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : rhoR μ ν ≤ 1 := by
  unfold rhoR
  refine ciSup_le fun I => ?_
  rw [abs_le]
  have hμ : ((μ {ω | arraySum ω ∈ Box I}).toReal) ≤ 1 := by
    have hsub : μ {ω | arraySum ω ∈ Box I} ≤ μ Set.univ :=
      measure_mono (Set.subset_univ _)
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top
      (by simpa using hsub)
  have hν : ((ν (Box I)).toReal) ≤ 1 := by
    have hsub : ν (Box I) ≤ ν Set.univ := measure_mono (Set.subset_univ _)
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top
      (by simpa using hsub)
  have hμ0 : 0 ≤ (μ {ω | arraySum ω ∈ Box I}).toReal := ENNReal.toReal_nonneg
  have hν0 : 0 ≤ (ν (Box I)).toReal := ENNReal.toReal_nonneg
  constructor <;> linarith

lemma abs_sq_le_mul_abs_add_quarter_fourth (t : ℝ) :
    t ^ 2 ≤ (4 / (3 * Real.sqrt 3)) * |t| + |t| ^ 4 / 4 := by
  let s : ℝ := Real.sqrt 3
  let u : ℝ := |t| / s
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hu : 0 ≤ u := div_nonneg (abs_nonneg t) hs.le
  have hpoly : 0 ≤ u * (3 * u - 2) ^ 2 * (3 * u + 4) := by positivity
  have hmain : 36 * u ^ 2 ≤ 16 * u + 27 * u ^ 4 := by nlinarith [hpoly]
  have hu2 : u ^ 2 = t ^ 2 / 3 := by
    simp only [u, s, div_pow, sq_abs]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hu4 : u ^ 4 = t ^ 4 / 9 := by
    have h2 := congrArg (fun y : ℝ => y ^ 2) hu2
    field_simp at h2
    linarith
  have hmain2 : 12 * t ^ 2 ≤ 16 * |t| / s + 3 * t ^ 4 := by
    calc
      12 * t ^ 2 = 36 * u ^ 2 := by rw [hu2]; ring
      _ ≤ 16 * u + 27 * u ^ 4 := hmain
      _ = 16 * |t| / s + 3 * t ^ 4 := by
        rw [hu4]
        change 16 * (|t| / s) + 27 * (t ^ 4 / 9) = _
        ring_nf
  have hdiv : t ^ 2 ≤ (16 * |t| / s + 3 * t ^ 4) / 12 := by linarith
  have habs4 : |t| ^ 4 = t ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, pow_mul]
  calc
    t ^ 2 ≤ (16 * |t| / s + 3 * t ^ 4) / 12 := hdiv
    _ = (4 / (3 * s)) * |t| + |t| ^ 4 / 4 := by
      rw [habs4]
      field_simp
      ring

lemma normal_second_moment :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal (0 : ℝ) (1 : NNReal) = 1 := by
  have h := variance_of_integral_eq_zero
    (X := id) (μ := gaussianReal (0 : ℝ) (1 : NNReal)) (by fun_prop) (by simp)
  have hv : Var[id; gaussianReal (0 : ℝ) (1 : NNReal)] = 1 := by simp
  rw [h] at hv
  simpa [Pi.pow_apply, id_eq] using hv

lemma normal_fourth_moment :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal (0 : ℝ) (1 : NNReal) = 3 := by
  change ∫ x : ℝ, ((id : ℝ → ℝ) ^ 4) x ∂gaussianReal (0 : ℝ) (1 : NNReal) = 3
  rw [← iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal (0 : ℝ) (1 : NNReal))
    (by simp [integrableExpSet_id_gaussianReal]) 4]
  rw [mgf_id_gaussianReal]
  norm_num
  have h1 : deriv (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      fun t => t * Real.exp (t ^ 2 / 2) := by
    ext t
    rw [deriv_exp (by fun_prop)]
    simp [div_eq_mul_inv]
    ring
  have h2 : deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2)) =
      fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), h1]
    simp
    ring
  have h3 : deriv (fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2)) =
      fun t => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), h1]
    have hp : deriv (fun x : ℝ => 1 + x ^ 2) t = 2 * t := by
      have h := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).pow 2)
      simpa using h.deriv
    rw [hp]
    ring
  have h4 : deriv (fun t : ℝ => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2)) =
      fun t => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), h1]
    have hp : deriv (fun x : ℝ => 3 * x + x ^ 3) t = 3 + 3 * t ^ 2 := by
      have h := ((hasDerivAt_id t).const_mul 3).add ((hasDerivAt_id t).pow 3)
      simpa using h.deriv
    rw [show (fun x : ℝ => 3 * x + x ^ 3) = (fun x : ℝ => 3 * x + x ^ 3) by rfl, hp]
    ring
  rw [iteratedDeriv_succ (n := 3), iteratedDeriv_succ (n := 2),
    iteratedDeriv_succ (n := 1), iteratedDeriv_one, h1, h2, h3, h4]
  norm_num

lemma standard_normal_abs_lower_bound :
    (3 * Real.sqrt 3 / 16 : ℝ) ≤
      ∫ x : ℝ, |x| ∂gaussianReal (0 : ℝ) (1 : NNReal) := by
  let c : ℝ := 4 / (3 * Real.sqrt 3)
  have h2 : ∫ x, x ^ 2 ∂gaussianReal (0 : ℝ) (1 : NNReal) = 1 := normal_second_moment
  have h4 : ∫ x, x ^ 4 ∂gaussianReal (0 : ℝ) (1 : NNReal) = 3 := normal_fourth_moment
  have h_abs2 : ∫ x, |x| ^ 2 ∂gaussianReal (0 : ℝ) (1 : NNReal) = 1 := by
    simpa [sq_abs] using h2
  have h_abs4 : ∫ x, |x| ^ 4 ∂gaussianReal (0 : ℝ) (1 : NNReal) = 3 := by
    have hfun : (fun x : ℝ => |x| ^ 4) = (fun x : ℝ => x ^ 4) := by
      ext x
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, pow_mul]
    rw [hfun, h4]
  have hint1 : Integrable (fun x : ℝ => |x|) (gaussianReal (0 : ℝ) (1 : NNReal)) := by
    have hMem : MemLp id (1 : ℝ≥0∞) (gaussianReal (0 : ℝ) (1 : NNReal)) := by
      simpa using memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) (1 : NNReal)
    have h := hMem.integrable_norm_rpow (by norm_num) (by simp)
    simpa [Real.norm_eq_abs] using h
  have hint4 : Integrable (fun x : ℝ => |x| ^ 4) (gaussianReal (0 : ℝ) (1 : NNReal)) := by
    have hMem : MemLp id (4 : ℝ≥0∞) (gaussianReal (0 : ℝ) (1 : NNReal)) := by
      simpa using memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) (4 : NNReal)
    have h := hMem.integrable_norm_rpow (by norm_num) (by simp)
    simpa [Real.norm_eq_abs] using h
  have hint2 : Integrable (fun x : ℝ => |x| ^ 2) (gaussianReal (0 : ℝ) (1 : NNReal)) := by
    have hMem : MemLp id (2 : ℝ≥0∞) (gaussianReal (0 : ℝ) (1 : NNReal)) := by
      simpa using memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) (2 : NNReal)
    have h := hMem.integrable_norm_rpow (by norm_num) (by simp)
    simpa [Real.norm_eq_abs] using h
  have hintR : Integrable (fun x : ℝ => c * |x| + |x| ^ 4 / 4)
      (gaussianReal (0 : ℝ) (1 : NNReal)) := by
    exact (hint1.const_mul c).add (hint4.div_const 4)
  have hpoint : (fun x : ℝ => |x| ^ 2) ≤
      (fun x : ℝ => c * |x| + |x| ^ 4 / 4) := by
    intro x
    simp only [c]
    simpa [sq_abs] using abs_sq_le_mul_abs_add_quarter_fourth x
  have hmono := integral_mono hint2 hintR hpoint
  have hR : ∫ x, (c * |x| + |x| ^ 4 / 4) ∂gaussianReal (0 : ℝ) (1 : NNReal) =
      c * (∫ x, |x| ∂gaussianReal (0 : ℝ) (1 : NNReal)) +
        (∫ x, |x| ^ 4 ∂gaussianReal (0 : ℝ) (1 : NNReal)) / 4 := by
    rw [integral_add (hint1.const_mul c) (hint4.div_const 4),
      integral_const_mul, integral_div]
  rw [hR] at hmono
  rw [h_abs2, h_abs4] at hmono
  norm_num at hmono
  have hcpos : 0 < c := by positivity
  have hc : c * (∫ x, |x| ∂gaussianReal (0 : ℝ) (1 : NNReal)) ≥ 1 / 4 := by
    linarith
  have hgeom : (3 * Real.sqrt 3 / 16) = (1 / 4) / c := by
    simp only [c]
    field_simp
    ring
  rw [hgeom, div_le_iff₀ hcpos]
  simpa [mul_comm] using hc

end BasicBounds

section GaussianBounds

lemma coordinate_law_eq_standardNormal {n p : ℕ} {μ : Measure (Sample n p)}
    {ν : Measure (Vec p)} {δ : ℝ}
    (hs : BoundedSummandSetup n p μ δ) (hg : MatchingGaussian n p μ ν) (j : Fin p) :
    ν.map (PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin p => ℝ) j) =
      gaussianReal (0 : ℝ) (1 : NNReal) := by
  let L : StrongDual ℝ (Vec p) := PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin p => ℝ) j
  letI : IsGaussian ν := hg.gaussian
  have hmean : ∫ z, L z ∂ν = 0 := by
    simpa [L, PiLp.proj_apply] using hg.centered j
  have hcov : ∫ z, (z j) ^ 2 ∂ν = 1 := by
    calc
      ∫ z, (z j) ^ 2 ∂ν = ∫ z, (z j) * (z j) ∂ν := by
        congr with z
        ring
      _ = covMat μ j j := hg.covariance j j
      _ = ∫ ω, ((arraySum ω j) ^ 2) ∂μ := by simp [covMat, pow_two]
      _ = 1 := hs.unit_variance j
  have hvar : variance (⇑L) ν = 1 := by
    rw [variance_of_integral_eq_zero (by fun_prop) hmean]
    simpa [L, PiLp.proj_apply] using hcov
  have hmap := IsGaussian.map_eq_gaussianReal (μ := ν) L
  rw [hmean, hvar] at hmap
  simpa [L] using hmap

lemma gaussianWidth_ge_standard_normal {n p : ℕ} {μ : Measure (Sample n p)}
    {ν : Measure (Vec p)} {δ : ℝ}
    (hs : BoundedSummandSetup n p μ δ) (hg : MatchingGaussian n p μ ν) (j : Fin p) :
    (3 * Real.sqrt 3 / 16 : ℝ) ≤ gaussianWidth ν := by
  let L : StrongDual ℝ (Vec p) := PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin p => ℝ) j
  letI : IsGaussian ν := hg.gaussian
  have hcoord : ν.map L = gaussianReal (0 : ℝ) (1 : NNReal) := by
    simpa [L] using coordinate_law_eq_standardNormal hs hg j
  have hint_norm : Integrable (fun z : Vec p => ‖z‖) ν :=
    IsGaussian.integrable_id.norm
  have hint_coord : Integrable (fun z : Vec p => |z j|) ν := by
    have h := (IsGaussian.integrable_dual ν L).norm
    simpa [L, PiLp.proj_apply, Real.norm_eq_abs] using h
  have hpoint : (fun z : Vec p => |z j|) ≤ (fun z : Vec p => ‖z‖) := by
    intro z
    have h : ‖z j‖ ≤ ‖z‖ := by
      rw [PiLp.norm_eq_ciSup]
      exact le_ciSup (Finite.bddAbove_range fun i => ‖z i‖) j
    simpa [Real.norm_eq_abs] using h
  have hmono := integral_mono hint_coord hint_norm hpoint
  have hmapint : ∫ z, |z j| ∂ν =
      ∫ x : ℝ, |x| ∂gaussianReal (0 : ℝ) (1 : NNReal) := by
    have h1 := integral_map (μ := ν) (φ := L) (f := fun x : ℝ => |x|)
      (by fun_prop : AEMeasurable L ν)
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => |x|) (ν.map L))
    rw [hcoord] at h1
    simpa [L, PiLp.proj_apply] using h1.symm
  rw [hmapint] at hmono
  exact standard_normal_abs_lower_bound.trans hmono

lemma exp_mul_abs_le_add (lam t : ℝ) :
    Real.exp (lam * |t|) ≤ Real.exp (lam * t) + Real.exp (-lam * t) := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    exact le_add_of_nonneg_right (le_of_lt (Real.exp_pos _))
  · have hlt : t ≤ 0 := le_of_not_ge ht
    have heq : lam * |t| = -lam * t := by
      rw [abs_of_nonpos hlt]
      ring
    rw [heq]
    exact le_add_of_nonneg_left (le_of_lt (Real.exp_pos _))

lemma exists_coord_eq_norm {p : ℕ} (hp : 0 < p) (z : Vec p) :
    ∃ j : Fin p, ‖z‖ = |z j| := by
  letI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := Finset.univ_nonempty
  obtain ⟨j, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i : Fin p => |z i|) hne
  have hle_norm : |z j| ≤ ‖z‖ := by
    have h : ‖z j‖ ≤ ‖z‖ := by
      rw [PiLp.norm_eq_ciSup]
      exact le_ciSup (Finite.bddAbove_range fun i => ‖z i‖) j
    simpa [Real.norm_eq_abs] using h
  have hnorm_le : ‖z‖ ≤ |z j| := by
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i => ?_
    simpa [Real.norm_eq_abs] using hmax i (Finset.mem_univ i)
  exact ⟨j, le_antisymm hnorm_le hle_norm⟩

lemma exp_mul_norm_le_sum {p : ℕ} (hp : 0 < p) (z : Vec p) (lam : ℝ) :
    Real.exp (lam * ‖z‖) ≤
      ∑ j : Fin p, (Real.exp (lam * z j) + Real.exp (-lam * z j)) := by
  obtain ⟨j, hj⟩ := exists_coord_eq_norm hp z
  have hsingle : Real.exp (lam * ‖z‖) ≤
      Real.exp (lam * z j) + Real.exp (-lam * z j) := by
    rw [hj]
    exact exp_mul_abs_le_add lam (z j)
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin p)),
      0 ≤ Real.exp (lam * z i) + Real.exp (-lam * z i) := by
    intro i _
    positivity
  exact hsingle.trans (Finset.single_le_sum hnonneg (Finset.mem_univ j))

lemma coordinate_exp_integrable {n p : ℕ} {μ : Measure (Sample n p)}
    {ν : Measure (Vec p)} {δ : ℝ}
    (hs : BoundedSummandSetup n p μ δ) (hg : MatchingGaussian n p μ ν)
    (j : Fin p) (t : ℝ) :
    Integrable (fun z : Vec p => Real.exp (t * z j)) ν := by
  let L : StrongDual ℝ (Vec p) := PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin p => ℝ) j
  have hcoord : ν.map L = gaussianReal (0 : ℝ) (1 : NNReal) := by
    simpa [L] using coordinate_law_eq_standardNormal hs hg j
  have hmapint : Integrable (fun x : ℝ => Real.exp (t * x)) (ν.map L) := by
    rw [hcoord]
    exact integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) t
  have h := (integrable_map_measure (μ := ν) (f := L) (g := fun x : ℝ => Real.exp (t * x))
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x)) (ν.map L))
    (by fun_prop : AEMeasurable L ν)).1 hmapint
  simpa [Function.comp, L, PiLp.proj_apply] using h

lemma coordinate_exp_integral {n p : ℕ} {μ : Measure (Sample n p)}
    {ν : Measure (Vec p)} {δ : ℝ}
    (hs : BoundedSummandSetup n p μ δ) (hg : MatchingGaussian n p μ ν)
    (j : Fin p) (t : ℝ) :
    ∫ z, Real.exp (t * z j) ∂ν = Real.exp (t ^ 2 / 2) := by
  let L : StrongDual ℝ (Vec p) := PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin p => ℝ) j
  have hcoord : ν.map L = gaussianReal (0 : ℝ) (1 : NNReal) := by
    simpa [L] using coordinate_law_eq_standardNormal hs hg j
  have hmap := integral_map (μ := ν) (φ := L) (f := fun x : ℝ => Real.exp (t * x))
    (by fun_prop : AEMeasurable L ν)
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x)) (ν.map L))
  rw [hcoord] at hmap
  have hgauss : ∫ x : ℝ, Real.exp (t * x) ∂gaussianReal (0 : ℝ) (1 : NNReal) =
      Real.exp (t ^ 2 / 2) := by
    change mgf id (gaussianReal (0 : ℝ) (1 : NNReal)) t = Real.exp (t ^ 2 / 2)
    rw [mgf_id_gaussianReal]
    simp
  rw [hgauss] at hmap
  simpa [L, PiLp.proj_apply] using hmap.symm

lemma exp_norm_integrable {n p : ℕ} (hp : 0 < p) {μ : Measure (Sample n p)}
    {ν : Measure (Vec p)} {δ : ℝ}
    (hs : BoundedSummandSetup n p μ δ) (hg : MatchingGaussian n p μ ν) (lam : ℝ) :
    Integrable (fun z : Vec p => Real.exp (lam * ‖z‖)) ν := by
  let S : Vec p → ℝ := fun z =>
    ∑ j : Fin p, (Real.exp (lam * z j) + Real.exp (-lam * z j))
  have hS : Integrable S ν := by
    refine integrable_finset_sum Finset.univ ?_
    intro j _
    exact (coordinate_exp_integrable hs hg j lam).add
      (coordinate_exp_integrable hs hg j (-lam))
  refine hS.mono (by fun_prop : AEStronglyMeasurable (fun z : Vec p => Real.exp (lam * ‖z‖)) ν) ?_
  filter_upwards with z
  have hle := exp_mul_norm_le_sum hp z lam
  have hpos : 0 ≤ Real.exp (lam * ‖z‖) := (Real.exp_pos _).le
  have hSnonneg : 0 ≤ S z := by
    refine Finset.sum_nonneg ?_
    intro j _
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hpos, Real.norm_eq_abs, abs_of_nonneg hSnonneg]
  exact hle

lemma gaussianWidth_le_sqrt_two_log {n p : ℕ} (hp : 0 < p)
    {μ : Measure (Sample n p)} {ν : Measure (Vec p)} {δ : ℝ}
    (hs : BoundedSummandSetup n p μ δ) (hg : MatchingGaussian n p μ ν) :
    gaussianWidth ν ≤ Real.sqrt (2 * Real.log (2 * (p : ℝ))) := by
  letI : IsProbabilityMeasure ν := hg.probability
  letI : IsGaussian ν := hg.gaussian
  let lam : ℝ := Real.sqrt (2 * Real.log (2 * (p : ℝ)))
  have hp_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h2p_gt_one : 1 < 2 * (p : ℝ) := by nlinarith
  have hlog_pos : 0 < Real.log (2 * (p : ℝ)) := Real.log_pos h2p_gt_one
  have hlam_pos : 0 < lam := Real.sqrt_pos.2 (by positivity)
  have hlam_sq : lam ^ 2 = 2 * Real.log (2 * (p : ℝ)) :=
    Real.sq_sqrt (by positivity)
  let S : Vec p → ℝ := fun z =>
    ∑ j : Fin p, (Real.exp (lam * z j) + Real.exp (-lam * z j))
  have hS_int : Integrable S ν := by
    refine integrable_finset_sum Finset.univ ?_
    intro j _
    exact (coordinate_exp_integrable hs hg j lam).add
      (coordinate_exp_integrable hs hg j (-lam))
  letI : IsProbabilityMeasure μ := hs.probability
  have hleft_int : Integrable (fun z : Vec p => Real.exp (lam * ‖z‖)) ν :=
    exp_norm_integrable hp hs hg lam
  have hmono : ∫ z, Real.exp (lam * ‖z‖) ∂ν ≤ ∫ z, S z ∂ν := by
    refine integral_mono hleft_int hS_int ?_
    intro z
    exact exp_mul_norm_le_sum hp z lam
  have hS_integral : ∫ z, S z ∂ν =
      2 * (p : ℝ) * Real.exp (lam ^ 2 / 2) := by
    change ∫ z, (∑ j : Fin p, (Real.exp (lam * z j) + Real.exp (-lam * z j))) ∂ν = _
    rw [integral_finset_sum Finset.univ]
    · have hterm : ∀ j : Fin p,
          ∫ z, (Real.exp (lam * z j) + Real.exp (-lam * z j)) ∂ν =
            2 * Real.exp (lam ^ 2 / 2) := by
        intro j
        rw [integral_add (coordinate_exp_integrable hs hg j lam)
          (coordinate_exp_integrable hs hg j (-lam))]
        rw [coordinate_exp_integral hs hg j lam,
          coordinate_exp_integral hs hg j (-lam)]
        rw [show (-lam) ^ 2 = lam ^ 2 by ring]
        ring
      simp only [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · intro j _
      exact (coordinate_exp_integrable hs hg j lam).add
        (coordinate_exp_integrable hs hg j (-lam))
  have hexp_le : Real.exp (lam * gaussianWidth ν) ≤
      2 * (p : ℝ) * Real.exp (lam ^ 2 / 2) := by
    calc
      Real.exp (lam * gaussianWidth ν) ≤
          ∫ z, Real.exp (lam * ‖z‖) ∂ν := by
        have hjensen := convexOn_exp.map_average_le (s := Set.univ)
          (f := fun z : Vec p => lam * ‖z‖) (g := Real.exp) (μ := ν)
          Real.continuous_exp.continuousOn isClosed_univ
          (Eventually.of_forall fun z => Set.mem_univ (lam * ‖z‖))
          (IsGaussian.integrable_id.norm.const_mul lam) hleft_int
        have hjensen' : Real.exp (∫ z, lam * ‖z‖ ∂ν) ≤
            ∫ z, Real.exp (lam * ‖z‖) ∂ν := by
          simpa only [average_eq_integral] using hjensen
        rw [integral_const_mul] at hjensen'
        simpa [gaussianWidth] using hjensen'
      _ ≤ ∫ z, S z ∂ν := hmono
      _ = 2 * (p : ℝ) * Real.exp (lam ^ 2 / 2) := hS_integral
  have hlog_le := Real.log_le_log (Real.exp_pos (lam * gaussianWidth ν)) hexp_le
  rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp] at hlog_le
  have hlam_g_le : lam * gaussianWidth ν ≤ lam ^ 2 := by nlinarith [hlog_le, hlam_sq]
  have hg_le_lam : gaussianWidth ν ≤ lam := by
    have h' : lam * gaussianWidth ν ≤ lam * lam := by simpa [pow_two] using hlam_g_le
    exact (mul_le_mul_iff_right₀ hlam_pos).1 h'
  simpa [lam] using hg_le_lam

lemma L_ge_one {p : ℕ} (hp : 0 < p) : 1 ≤ L p := by
  have hp_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hmul : Real.exp 1 ≤ Real.exp 1 * (p : ℝ) := by nlinarith [Real.exp_pos 1]
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 * (p : ℝ)) := Real.log_le_log (Real.exp_pos 1) hmul

lemma gaussianWidth_le_two_sqrt_L {n p : ℕ} (hp : 0 < p)
    {μ : Measure (Sample n p)} {ν : Measure (Vec p)} {δ : ℝ}
    (hs : BoundedSummandSetup n p μ δ) (hg : MatchingGaussian n p μ ν) :
    gaussianWidth ν ≤ 2 * Real.sqrt (L p) := by
  have hp_real : 0 < (p : ℝ) := by exact_mod_cast hp
  have hg_sqrt := gaussianWidth_le_sqrt_two_log hp hs hg
  have hL_eq : L p = 1 + Real.log (p : ℝ) := by
    unfold L
    rw [Real.log_mul (Real.exp_pos 1).ne' hp_real.ne', Real.log_exp]
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlog2p : Real.log (2 * (p : ℝ)) = Real.log 2 + Real.log (p : ℝ) := by
    rw [Real.log_mul (by norm_num) hp_real.ne']
  have htwo_log_le : 2 * Real.log (2 * (p : ℝ)) ≤ 4 * L p := by
    rw [hlog2p, hL_eq]
    have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
    nlinarith
  have hL_nonneg : 0 ≤ L p := le_trans zero_le_one (L_ge_one hp)
  have hsqrt := Real.sqrt_le_sqrt htwo_log_le
  have hfour : Real.sqrt (4 * L p) = 2 * Real.sqrt (L p) := by
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      Real.sqrt (4 * L p) = Real.sqrt 4 * Real.sqrt (L p) :=
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) _
      _ = 2 * Real.sqrt (L p) := by rw [hsqrt4]
  rw [hfour] at hsqrt
  exact hg_sqrt.trans hsqrt

end GaussianBounds

section ExpectedMaximum

/-- The signed coordinate functionals `0, ±e_j`, indexed by `Option (Bool × Fin p)`. -/
noncomputable def signedProj {p : ℕ} (t : Option (Bool × Fin p)) :
    StrongDual ℝ (Vec p) :=
  match t with
  | none => 0
  | some (b, j) =>
      if b then PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin p => ℝ) j
      else -PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin p => ℝ) j

noncomputable def signedCoord {p : ℕ} (t : Option (Bool × Fin p)) (x : Vec p) : ℝ :=
  signedProj t x

def signedCoeff {p : ℕ} (t : Option (Bool × Fin p)) (j : Fin p) : ℝ :=
  match t with
  | none => 0
  | some (b, k) => if j = k then (if b then 1 else -1) else 0

lemma signedCoord_none {p : ℕ} (x : Vec p) : signedCoord (p := p) none x = 0 := by
  simp [signedCoord, signedProj]

lemma signedCoord_eq_sum {p : ℕ} (t : Option (Bool × Fin p)) (x : Vec p) :
    signedCoord t x = ∑ j : Fin p, signedCoeff t j * x j := by
  cases t with
  | none => simp [signedCoord, signedProj, signedCoeff]
  | some bj =>
      rcases bj with ⟨b, j₀⟩
      have hsum : (∑ j : Fin p, signedCoeff (some (b, j₀)) j * x j) =
          signedCoeff (some (b, j₀)) j₀ * x j₀ := by
        refine Finset.sum_eq_single j₀ ?_ ?_
        · intro j _ hne
          simp [signedCoeff, hne]
        · intro hnot
          exact (hnot (Finset.mem_univ j₀)).elim
      rw [hsum]
      cases b <;> simp [signedCoord, signedProj, signedCoeff]

lemma abs_signedCoord_le_norm {p : ℕ} (t : Option (Bool × Fin p)) (x : Vec p) :
    |signedCoord t x| ≤ ‖x‖ := by
  have hcoord : ∀ j : Fin p, |x j| ≤ ‖x‖ := by
    intro j
    have h : ‖x j‖ ≤ ‖x‖ := by
      rw [PiLp.norm_eq_ciSup]
      exact le_ciSup (Finite.bddAbove_range fun i => ‖x i‖) j
    simpa [Real.norm_eq_abs] using h
  cases t with
  | none => simp [signedCoord, signedProj]
  | some bj =>
      rcases bj with ⟨b, j⟩
      cases b
      · simpa [signedCoord, signedProj, abs_neg] using hcoord j
      · simpa [signedCoord, signedProj] using hcoord j

lemma sSup_abs_signedCoord_eq_norm {p : ℕ} (hp : 0 < p) (x : Vec p) :
    (⨆ t : Option (Bool × Fin p), |signedCoord t x|) = ‖x‖ := by
  apply le_antisymm
  · exact ciSup_le fun t => abs_signedCoord_le_norm t x
  · obtain ⟨j, hj⟩ := exists_coord_eq_norm hp x
    let t : Option (Bool × Fin p) := some (true, j)
    have ht : |signedCoord t x| = ‖x‖ := by
      simpa [t, signedCoord, signedProj] using hj.symm
    rw [← ht]
    exact le_ciSup
      (Finite.bddAbove_range fun t : Option (Bool × Fin p) => |signedCoord t x|) t

lemma measurable_coord_mu {n p : ℕ} {μ : Measure (Sample n p)} {δ : ℝ}
    (hs : BoundedSummandSetup n p μ δ) (i : Fin n) (j : Fin p) :
    Measurable (fun ω : Sample n p => (ω i) j) := by
  exact (PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin p => ℝ) j).continuous.measurable.comp
    (hs.measurable i)

lemma integrable_coord_mu {n p : ℕ} {μ : Measure (Sample n p)} {δ : ℝ}
    (hs : BoundedSummandSetup n p μ δ) (i : Fin n) (j : Fin p) :
    Integrable (fun ω : Sample n p => (ω i) j) μ := by
  letI : IsProbabilityMeasure μ := hs.probability
  have hmeas : AEStronglyMeasurable (fun ω : Sample n p => (ω i) j) μ :=
    Measurable.aestronglyMeasurable (μ := μ)
      (m₀ := (inferInstance : MeasurableSpace (Sample n p))) (measurable_coord_mu hs i j)
  have hb : ∀ᵐ ω ∂μ, ‖(ω i) j‖ ≤ δ := by
    filter_upwards [hs.bounded i] with ω hω
    have hcoord : ‖(ω i) j‖ ≤ ‖ω i‖ := by
      rw [PiLp.norm_eq_ciSup]
      exact le_ciSup (Finite.bddAbove_range fun k => ‖(ω i) k‖) j
    exact hcoord.trans hω
  exact Integrable.of_bound hmeas δ hb

lemma measurable_arraySum_coord {n p : ℕ} {μ : Measure (Sample n p)} {δ : ℝ}
    (hs : BoundedSummandSetup n p μ δ) (j : Fin p) :
    Measurable (fun ω : Sample n p => arraySum ω j) := by
  have h : (fun ω : Sample n p => arraySum ω j) =
      fun ω => ∑ i : Fin n, (ω i) j := by
    ext ω
    simp [arraySum]
  rw [h]
  exact Finset.measurable_sum _ fun i _ => measurable_coord_mu hs i j

lemma memLp_arraySum_coord {n p : ℕ} {μ : Measure (Sample n p)} {δ : ℝ}
    (hs : BoundedSummandSetup n p μ δ) (j : Fin p) :
    MemLp (fun ω : Sample n p => arraySum ω j) 2 μ := by
  letI : IsProbabilityMeasure μ := hs.probability
  have hmeas : AEStronglyMeasurable (fun ω : Sample n p => arraySum ω j) μ :=
    Measurable.aestronglyMeasurable (μ := μ)
      (m₀ := (inferInstance : MeasurableSpace (Sample n p))) (measurable_arraySum_coord hs j)
  have hall : ∀ᵐ ω ∂μ, ∀ i ∈ (Finset.univ : Finset (Fin n)), ‖ω i‖ ≤ δ := by
    rw [Finset.eventually_all]
    intro i _
    exact hs.bounded i
  have hb : ∀ᵐ ω ∂μ, ‖arraySum ω j‖ ≤ (n : ℝ) * δ := by
    filter_upwards [hall] with ω hω
    have hsum : |arraySum ω j| ≤ ∑ _i : Fin n, δ := by
      calc
        |arraySum ω j| = |∑ i : Fin n, (ω i) j| := by simp [arraySum]
        _ ≤ ∑ i : Fin n, |(ω i) j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ‖ω i‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h : ‖(ω i) j‖ ≤ ‖ω i‖ := by
            rw [PiLp.norm_eq_ciSup]
            exact le_ciSup (Finite.bddAbove_range fun k => ‖(ω i) k‖) j
          simpa [Real.norm_eq_abs] using h
        _ ≤ ∑ _i : Fin n, δ :=
          Finset.sum_le_sum fun i hi => hω i hi
    simpa [Real.norm_eq_abs, Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum
  exact MemLp.of_bound hmeas ((n : ℝ) * δ) hb

lemma integrable_arraySum_mul_mu {n p : ℕ} {μ : Measure (Sample n p)} {δ : ℝ}
    (hs : BoundedSummandSetup n p μ δ) (j k : Fin p) :
    Integrable (fun ω : Sample n p => arraySum ω j * arraySum ω k) μ := by
  letI : IsProbabilityMeasure μ := hs.probability
  have h1 := memLp_arraySum_coord hs j
  have h2 := memLp_arraySum_coord hs k
  exact (h2.mul h1).integrable le_rfl

lemma integrable_coord_nu {n p : ℕ} {μ : Measure (Sample n p)} {ν : Measure (Vec p)}
    (hg : MatchingGaussian n p μ ν) (j : Fin p) :
    Integrable (fun z : Vec p => z j) ν := by
  letI : IsGaussian ν := hg.gaussian
  let L : StrongDual ℝ (Vec p) := PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin p => ℝ) j
  simpa [L, PiLp.proj_apply] using IsGaussian.integrable_dual ν L

lemma memLp_coord_nu {n p : ℕ} {μ : Measure (Sample n p)} {ν : Measure (Vec p)}
    (hg : MatchingGaussian n p μ ν) (j : Fin p) :
    MemLp (fun z : Vec p => z j) 2 ν := by
  letI : IsGaussian ν := hg.gaussian
  let L : StrongDual ℝ (Vec p) := PiLp.proj (𝕜 := ℝ) ∞ (fun _ : Fin p => ℝ) j
  simpa [L, PiLp.proj_apply] using IsGaussian.memLp_dual ν L 2 (by simp)

lemma integrable_coord_mul_nu {n p : ℕ} {μ : Measure (Sample n p)} {ν : Measure (Vec p)}
    (hg : MatchingGaussian n p μ ν) (j k : Fin p) :
    Integrable (fun z : Vec p => z j * z k) ν := by
  letI : IsProbabilityMeasure ν := hg.probability
  have h1 := memLp_coord_nu hg j
  have h2 := memLp_coord_nu hg k
  exact (h2.mul h1).integrable le_rfl

lemma integral_square_sum_eq_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (c : ι → ℝ) (f : ι → Ω → ℝ)
    (hprod : ∀ j k, Integrable (fun ω => f j ω * f k ω) μ) :
    ∫ ω, (∑ j, c j * f j ω) ^ 2 ∂μ =
      ∑ j, ∑ k, c j * c k * ∫ ω, f j ω * f k ω ∂μ := by
  have hpoint : (fun ω => (∑ j, c j * f j ω) ^ 2) =
      fun ω => ∑ j, ∑ k, c j * c k * (f j ω * f k ω) := by
    ext ω
    calc
      (∑ j, c j * f j ω) ^ 2 = (∑ j, c j * f j ω) * (∑ k, c k * f k ω) := by ring
      _ = ∑ j, ∑ k, (c j * f j ω) * (c k * f k ω) := by
        rw [Finset.sum_mul_sum]
      _ = ∑ j, ∑ k, c j * c k * (f j ω * f k ω) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        ring
  rw [hpoint]
  have hinner : ∀ j, Integrable
      (fun ω => ∑ k, c j * c k * (f j ω * f k ω)) μ := by
    intro j
    exact integrable_finset_sum _ fun k _ => (hprod j k).const_mul (c j * c k)
  rw [integral_finset_sum _ fun j _ => hinner j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ fun k _ => (hprod j k).const_mul (c j * c k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]

lemma linear_combo_integral_sq_eq {n p : ℕ} {μ : Measure (Sample n p)} {ν : Measure (Vec p)} {δ : ℝ}
    (hs : BoundedSummandSetup n p μ δ) (hg : MatchingGaussian n p μ ν) (c : Fin p → ℝ) :
    ∫ z, (∑ j : Fin p, c j * z j) ^ 2 ∂ν =
      ∫ ω, (∑ j : Fin p, c j * arraySum ω j) ^ 2 ∂μ := by
  letI : IsProbabilityMeasure μ := hs.probability
  letI : IsProbabilityMeasure ν := hg.probability
  have hν := integral_square_sum_eq_sum ν c (fun j z => z j)
    (fun j k => integrable_coord_mul_nu hg j k)
  have hμ := integral_square_sum_eq_sum μ c (fun j ω => arraySum ω j)
    (fun j k => integrable_arraySum_mul_mu hs j k)
  rw [hν, hμ]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hg.covariance j k]
  simp [covMat]

lemma integral_signedCoord_mu_eq_zero {n p : ℕ} {μ : Measure (Sample n p)} {δ : ℝ}
    (hs : BoundedSummandSetup n p μ δ) (i : Fin n) (t : Option (Bool × Fin p)) :
    ∫ ω, signedCoord t (ω i) ∂μ = 0 := by
  letI : IsProbabilityMeasure μ := hs.probability
  calc
    ∫ ω, signedCoord t (ω i) ∂μ =
        ∫ ω, (∑ j : Fin p, signedCoeff t j * (ω i) j) ∂μ := by
      congr 1
      ext ω
      exact signedCoord_eq_sum t (ω i)
    _ = ∑ j : Fin p, signedCoeff t j * ∫ ω, (ω i) j ∂μ := by
      have h := integral_finset_sum (Finset.univ : Finset (Fin p))
        (f := fun (j : Fin p) (x : Sample n p) => signedCoeff t j * (x i) j)
        (fun j _ => (integrable_coord_mu hs i j).const_mul _)
      simpa [integral_const_mul] using h
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [hs.centered i j]

lemma integral_signedCoord_nu_eq_zero {n p : ℕ} {μ : Measure (Sample n p)} {ν : Measure (Vec p)}
    (hg : MatchingGaussian n p μ ν) (t : Option (Bool × Fin p)) :
    ∫ z, signedCoord t z ∂ν = 0 := by
  calc
    ∫ z, signedCoord t z ∂ν = ∫ z, (∑ j : Fin p, signedCoeff t j * z j) ∂ν := by
      congr 1
      ext z
      exact signedCoord_eq_sum t z
    _ = ∑ j : Fin p, signedCoeff t j * ∫ z, z j ∂ν := by
      have h := integral_finset_sum (Finset.univ : Finset (Fin p))
        (f := fun (j : Fin p) (x : Vec p) => signedCoeff t j * x j)
        (fun j _ => (integrable_coord_nu hg j).const_mul _)
      simpa [integral_const_mul] using h
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [hg.centered j]

lemma eventually_abs_signedCoord_le_envelope {n p : ℕ} {μ : Measure (Sample n p)} {δ : ℝ}
    (hs : BoundedSummandSetup n p μ δ) (i : Fin n) (t : Option (Bool × Fin p)) :
    ∀ᵐ ω ∂μ, |signedCoord t (ω i)| ≤ δ := by
  filter_upwards [hs.bounded i] with ω hω
  exact (abs_signedCoord_le_norm t (ω i)).trans hω

lemma signedProj_diff_map_eq_gaussianReal {n p : ℕ} {μ : Measure (Sample n p)}
    {ν : Measure (Vec p)} {δ : ℝ} (hs : BoundedSummandSetup n p μ δ)
    (hg : MatchingGaussian n p μ ν) (s t : Option (Bool × Fin p)) :
    ν.map (fun z : Vec p => signedCoord t z - signedCoord s z) =
      gaussianReal 0 (Real.toNNReal
        (∫ ω, (signedCoord t (arraySum ω) - signedCoord s (arraySum ω)) ^ 2 ∂μ)) := by
  letI : IsProbabilityMeasure μ := hs.probability
  letI : IsProbabilityMeasure ν := hg.probability
  letI : IsGaussian ν := hg.gaussian
  let L : StrongDual ℝ (Vec p) := signedProj t - signedProj s
  let c : Fin p → ℝ := fun j => signedCoeff t j - signedCoeff s j
  have hLsum : (fun z : Vec p => L z) = fun z => ∑ j : Fin p, c j * z j := by
    ext z
    calc
      L z = signedCoord t z - signedCoord s z := rfl
      _ = (∑ j : Fin p, signedCoeff t j * z j) -
          (∑ j : Fin p, signedCoeff s j * z j) := by
        rw [signedCoord_eq_sum, signedCoord_eq_sum]
      _ = ∑ j : Fin p, c j * z j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [c]
        ring
  have hmean : ∫ z, L z ∂ν = 0 := by
    calc
      ∫ z, L z ∂ν = ∫ z, (∑ j : Fin p, c j * z j) ∂ν := by
        rw [hLsum]
      _ = ∑ j : Fin p, c j * ∫ z, z j ∂ν := by
        have h := integral_finset_sum (Finset.univ : Finset (Fin p))
          (f := fun (j : Fin p) (x : Vec p) => c j * x j)
          (fun j _ => (integrable_coord_nu hg j).const_mul _)
        simpa [integral_const_mul] using h
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        simp [hg.centered j]
  have hvar : variance L ν =
      ∫ ω, (signedCoord t (arraySum ω) - signedCoord s (arraySum ω)) ^ 2 ∂μ := by
    calc
      variance L ν = ∫ z, (L z) ^ 2 ∂ν := by
        rw [variance_of_integral_eq_zero (by fun_prop) hmean]
      _ = ∫ z, (∑ j : Fin p, c j * z j) ^ 2 ∂ν := by simp_rw [hLsum]
      _ = ∫ ω, (∑ j : Fin p, c j * arraySum ω j) ^ 2 ∂μ :=
        linear_combo_integral_sq_eq hs hg c
      _ = ∫ ω, (signedCoord t (arraySum ω) - signedCoord s (arraySum ω)) ^ 2 ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        change (∑ j : Fin p, c j * arraySum ω j) ^ 2 =
          (signedCoord t (arraySum ω) - signedCoord s (arraySum ω)) ^ 2
        have hval := congrFun hLsum (arraySum ω)
        have hLval : L (arraySum ω) =
            signedCoord t (arraySum ω) - signedCoord s (arraySum ω) := rfl
        rw [← hLval, hval]
  have hmap := IsGaussian.map_eq_gaussianReal (μ := ν) L
  rw [hmean, hvar] at hmap
  simpa [L, signedCoord] using hmap

end ExpectedMaximum

section Section2Inputs

/--
Mixed-tail generic chaining for bounded independent sums, with the Gaussian
majorizing-measure comparison.  This is the finite-dimensional chaining estimate
from G. Dirksen, *Tail bounds via generic chaining* (2015), Theorem 3.5, together
with Remark 3.3(i); the bounded-summand Bernstein tail is Boucheron--Lugosi--Massart
(2013), Section 2.10.  It is an external concentration-chaining theorem, not a
rectangle-specific comparison result.
-/
axiom finite_bounded_sum_chaining :
    ∃ C : ℝ, 0 < C ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
        {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
        {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
        (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        (t0 : ι) (u : ι → StrongDual ℝ E)
        (ξ : Fin n → Ω → E) (Y : ι → Ω' → ℝ) (η : ℝ),
        0 ≤ η →
        u t0 = 0 →
        (∀ t z, |u t z| ≤ ‖z‖) →
        ProbabilityTheory.iIndepFun ξ μ →
        (∀ i t, ∫ ω, u t (ξ i ω) ∂μ = 0) →
        (∀ i t, ∀ᵐ ω ∂μ, |u t (ξ i ω)| ≤ η) →
        (∀ t, ∫ ω', Y t ω' ∂ν = 0) →
        (∀ ω', Y t0 ω' = 0) →
        (∀ s t, ν.map (fun ω' => Y t ω' - Y s ω') =
          gaussianReal 0 (Real.toNNReal
            (∫ ω, (u t (∑ i, ξ i ω) - u s (∑ i, ξ i ω)) ^ 2 ∂μ))) →
        ∫ ω, (⨆ t, |u t (∑ i, ξ i ω)|) ∂μ ≤
          C * (∫ ω', (⨆ t, |Y t ω'|) ∂ν +
            η * Real.log ((Fintype.card ι : ℝ) + 1))

/--
Lemma C.2 of the paper: the expected maximum of the bounded sum is controlled by
the Gaussian width and the envelope times the logarithmic dimension factor.
-/
theorem lemma_C2_expected_max_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n p : ℕ}, 0 < p →
      ∀ {μ : Measure (Sample n p)} {ν : Measure (Vec p)} {δ : ℝ},
        BoundedSummandSetup n p μ δ → MatchingGaussian n p μ ν →
          (∫ ω, ‖arraySum ω‖ ∂μ) ≤ C * (gaussianWidth ν + δ * L p) := by
  obtain ⟨Cch, hCch_pos, hCch⟩ := finite_bounded_sum_chaining
  refine ⟨3 * Cch, by positivity, ?_⟩
  intro n p hp μ ν δ hs hg
  letI : IsProbabilityMeasure μ := hs.probability
  letI : IsProbabilityMeasure ν := hg.probability
  let ι := Option (Bool × Fin p)
  let t0 : ι := none
  let u : ι → StrongDual ℝ (Vec p) := signedProj
  let ξ : Fin n → Sample n p → Vec p := fun i ω => ω i
  let Y : ι → Vec p → ℝ := fun t z => signedCoord t z
  have hu0 : u t0 = 0 := by
    ext z
    simp [u, t0, signedProj]
  have hu_le : ∀ t z, |u t z| ≤ ‖z‖ := by
    intro t z
    simpa [u, signedCoord] using abs_signedCoord_le_norm t z
  have hcent_mu : ∀ i t, ∫ ω, u t (ξ i ω) ∂μ = 0 := by
    intro i t
    simpa [u, ξ, signedCoord] using integral_signedCoord_mu_eq_zero hs i t
  have hbnd : ∀ i t, ∀ᵐ ω ∂μ, |u t (ξ i ω)| ≤ δ := by
    intro i t
    simpa [u, ξ, signedCoord] using eventually_abs_signedCoord_le_envelope hs i t
  have hcent_nu : ∀ t, ∫ z, Y t z ∂ν = 0 := by
    intro t
    exact integral_signedCoord_nu_eq_zero hg t
  have hY0 : ∀ z, Y t0 z = 0 := by
    intro z
    simp [Y, t0, signedCoord_none]
  have hgauss : ∀ s t,
      ν.map (fun z : Vec p => Y t z - Y s z) =
        gaussianReal 0 (Real.toNNReal
          (∫ ω, (u t (∑ i : Fin n, ξ i ω) - u s (∑ i : Fin n, ξ i ω)) ^ 2 ∂μ)) := by
    intro s t
    simpa [Y, u, ξ, signedCoord, arraySum] using
      signedProj_diff_map_eq_gaussianReal hs hg s t
  have hchain := hCch (E := Vec p) (n := n) (ι := ι)
    (Ω := Sample n p) (Ω' := Vec p) μ ν t0 u ξ Y δ
    hs.nonneg_envelope hu0 hu_le hs.independent hcent_mu hbnd hcent_nu hY0 hgauss
  have hleft : (∫ ω, (⨆ t : ι, |u t (∑ i : Fin n, ξ i ω)|) ∂μ) =
      ∫ ω, ‖arraySum ω‖ ∂μ := by
    congr 1
    ext ω
    simpa [u, ι, ξ, arraySum, signedCoord] using
      sSup_abs_signedCoord_eq_norm hp (arraySum ω)
  have hright : (∫ z, (⨆ t : ι, |Y t z|) ∂ν) = gaussianWidth ν := by
    unfold gaussianWidth
    congr 1
    ext z
    simpa [Y, ι, signedCoord] using sSup_abs_signedCoord_eq_norm hp z
  have hcard : (Fintype.card ι : ℝ) = 2 * (p : ℝ) + 1 := by
    simp [ι, Fintype.card_option, Fintype.card_prod]
  have hp_real : 0 < (p : ℝ) := by exact_mod_cast hp
  have hp_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hL_eq : L p = 1 + Real.log (p : ℝ) := by
    unfold L
    rw [Real.log_mul (Real.exp_pos 1).ne' hp_real.ne', Real.log_exp]
  have hlog_le : Real.log ((Fintype.card ι : ℝ) + 1) ≤ 3 * L p := by
    rw [hcard]
    have harg : 2 * (p : ℝ) + 1 + 1 = 2 * (p : ℝ) + 2 := by ring
    rw [harg]
    have h2p_le : 2 * (p : ℝ) + 2 ≤ 4 * (p : ℝ) := by nlinarith
    have hlog_mono : Real.log (2 * (p : ℝ) + 2) ≤ Real.log (4 * (p : ℝ)) :=
      Real.log_le_log (by positivity) h2p_le
    have hlog4 : Real.log (4 : ℝ) ≤ 3 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      norm_num at h
      exact h
    have hlog4p : Real.log (4 * (p : ℝ)) = Real.log 4 + Real.log (p : ℝ) := by
      rw [Real.log_mul (by norm_num) hp_real.ne']
    rw [hlog4p] at hlog_mono
    rw [hL_eq]
    have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_one
    nlinarith
  have hlog_scaled : δ * Real.log ((Fintype.card ι : ℝ) + 1) ≤ δ * (3 * L p) :=
    mul_le_mul_of_nonneg_left hlog_le hs.nonneg_envelope
  have hstep : (∫ ω, ‖arraySum ω‖ ∂μ) ≤ Cch * (gaussianWidth ν + δ * (3 * L p)) := by
    calc
      ∫ ω, ‖arraySum ω‖ ∂μ =
          ∫ ω, (⨆ t : ι, |u t (∑ i : Fin n, ξ i ω)|) ∂μ := hleft.symm
      _ ≤ Cch * (∫ z, (⨆ t : ι, |Y t z|) ∂ν +
            δ * Real.log ((Fintype.card ι : ℝ) + 1)) := hchain
      _ = Cch * (gaussianWidth ν +
            δ * Real.log ((Fintype.card ι : ℝ) + 1)) := by rw [hright]
      _ ≤ Cch * (gaussianWidth ν + δ * (3 * L p)) := by
        have hadd : gaussianWidth ν + δ * Real.log ((Fintype.card ι : ℝ) + 1) ≤
            gaussianWidth ν + δ * (3 * L p) := by linarith
        exact mul_le_mul_of_nonneg_left hadd (le_of_lt hCch_pos)
  have hgw_nonneg : 0 ≤ gaussianWidth ν := by
    unfold gaussianWidth
    exact integral_nonneg fun z => norm_nonneg z
  have hL_nonneg : 0 ≤ L p := le_trans zero_le_one (L_ge_one hp)
  have hdL_nonneg : 0 ≤ δ * L p := mul_nonneg hs.nonneg_envelope hL_nonneg
  have hCg_nonneg : 0 ≤ Cch * gaussianWidth ν := mul_nonneg (le_of_lt hCch_pos) hgw_nonneg
  have hfinal : Cch * (gaussianWidth ν + δ * (3 * L p)) ≤
      3 * Cch * (gaussianWidth ν + δ * L p) := by
    have hrewrite : gaussianWidth ν + δ * (3 * L p) =
        gaussianWidth ν + 3 * (δ * L p) := by ring
    rw [hrewrite]
    nlinarith
  exact hstep.trans hfinal

/--
The core comparison estimate proved in Section 2 (using Lemma 1, Lemma 2,
Proposition 1, Proposition H.1, and Lemma G.2).
-/
axiom section2_comparison_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ {n p : ℕ}, 0 < p →
      ∀ {μ : Measure (Sample n p)} {ν : Measure (Vec p)} {δ : ℝ},
        BoundedSummandSetup n p μ δ → MatchingGaussian n p μ ν →
          rhoR μ ν ≤ C * δ * kappa μ ν * L p

end Section2Inputs

section MainTheorem

/-- Theorem 1 (Unrestricted covariance) of arXiv:2611.21474v2. -/
theorem cck_theorem1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n p : ℕ}, 0 < p →
        ∀ {μ : Measure (Sample n p)} {ν : Measure (Vec p)} {δ : ℝ},
          BoundedSummandSetup n p μ δ → MatchingGaussian n p μ ν →
            rhoR μ ν ≤ C * min 1 (δ * gaussianWidth ν * L p) := by
  obtain ⟨Cmax, hCmax_pos, hCmax⟩ := lemma_C2_expected_max_bound
  obtain ⟨Ccmp, hCcmp_pos, hCcmp⟩ := section2_comparison_estimate
  let c : ℝ := 3 * Real.sqrt 3 / 16
  let M : ℝ := max 1 (Cmax * (1 + 1 / c ^ 2))
  let K : ℝ := 1 / c + M
  let C : ℝ := max 1 (Ccmp * K)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro n p hp μ ν δ hs hg
  letI : IsProbabilityMeasure μ := hs.probability
  letI : IsProbabilityMeasure ν := hg.probability
  let g : ℝ := gaussianWidth ν
  let ell : ℝ := L p
  have hc_pos : 0 < c := by positivity
  have hc_le_g : c ≤ g := by
    let j : Fin p := ⟨0, hp⟩
    simpa [g] using gaussianWidth_ge_standard_normal hs hg j
  have hg_pos : 0 < g := lt_of_lt_of_le hc_pos hc_le_g
  have hL_ge_one : 1 ≤ ell := by
    have hp_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hmul : Real.exp 1 ≤ Real.exp 1 * (p : ℝ) := by
      nlinarith [Real.exp_pos 1]
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * (p : ℝ)) :=
        Real.log_le_log (Real.exp_pos 1) hmul
  have hL_nonneg : 0 ≤ ell := le_trans zero_le_one hL_ge_one
  have hdelta_nonneg : 0 ≤ δ := hs.nonneg_envelope
  have hr_between : rhoR μ ν ≤ 1 := rhoR_le_one μ ν
  by_cases hsmall : δ * g * ell ≤ 1
  · have hdelta_prod_nonneg : 0 ≤ δ * ell := mul_nonneg hdelta_nonneg hL_nonneg
    have hprod_le_one : (δ * ell) * g ≤ 1 := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hsmall
    have hdeltaL_bound : δ * ell ≤ (1 / c ^ 2) * g := by
      have hc2_nonneg : 0 ≤ c ^ 2 := sq_nonneg c
      have hc2_le_g2 : c ^ 2 ≤ g ^ 2 := by nlinarith
      have hstep1 : (δ * ell) * c ^ 2 * g ≤ c ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hprod_le_one hc2_nonneg
        nlinarith
      have hstep2 : (δ * ell) * c ^ 2 * g ≤ g * g := by
        nlinarith [hstep1, hc2_le_g2]
      have hstep3 : (δ * ell) * c ^ 2 ≤ g := by
        have hstep2' : g * ((δ * ell) * c ^ 2) ≤ g * g := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using hstep2
        exact (mul_le_mul_iff_right₀ hg_pos).1 (by simpa [pow_two] using hstep2')
      have hc2_ne : c ^ 2 ≠ 0 := by positivity
      have hstep4 : δ * ell ≤ g / c ^ 2 := (le_div_iff₀ (by positivity : 0 < c ^ 2)).2 hstep3
      calc
        δ * ell ≤ g / c ^ 2 := hstep4
        _ = (1 / c ^ 2) * g := by ring
    have hE_bound := hCmax hp hs hg
    have hE_bound' : (∫ ω, ‖arraySum ω‖ ∂μ) ≤ Cmax * ((1 + 1 / c ^ 2) * g) := by
      have hCmax_nonneg : 0 ≤ Cmax := le_of_lt hCmax_pos
      have hsum : g + δ * ell ≤ (1 + 1 / c ^ 2) * g := by
        nlinarith
      calc
        (∫ ω, ‖arraySum ω‖ ∂μ) ≤ Cmax * (g + δ * ell) := hE_bound
        _ ≤ Cmax * ((1 + 1 / c ^ 2) * g) :=
          mul_le_mul_of_nonneg_left hsum hCmax_nonneg
    have hmax_bound : max (∫ ω, ‖arraySum ω‖ ∂μ) g ≤ M * g := by
      have h1 : (∫ ω, ‖arraySum ω‖ ∂μ) ≤ M * g := by
        have hMge : Cmax * (1 + 1 / c ^ 2) ≤ M := le_max_right _ _
        have hMg_nonneg : 0 ≤ M * g := by
          have hM_nonneg : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
          exact mul_nonneg hM_nonneg (le_of_lt hg_pos)
        have hrewrite : Cmax * ((1 + 1 / c ^ 2) * g) =
            (Cmax * (1 + 1 / c ^ 2)) * g := by ring
        rw [hrewrite] at hE_bound'
        exact hE_bound'.trans (mul_le_mul_of_nonneg_right hMge (le_of_lt hg_pos))
      have h2 : g ≤ M * g := by
        have hMge : 1 ≤ M := le_max_left _ _
        nlinarith [hg_pos, hMge]
      exact max_le h1 h2
    have hkappa_bound : kappa μ ν ≤ K * g := by
      have hmax_nonneg : 0 ≤ max (∫ ω, ‖arraySum ω‖ ∂μ) g := by
        exact le_trans (le_of_lt hg_pos) (le_max_right _ _)
      have hone_bound : (1 : ℝ) ≤ (1 / c) * g := by
        have hci : 1 ≤ g / c := (le_div_iff₀ hc_pos).2 (by simpa using hc_le_g)
        simpa [div_eq_mul_inv, mul_comm] using hci
      have hmax_scaled : max (∫ ω, ‖arraySum ω‖ ∂μ) g ≤ M * g := hmax_bound
      have hsum_bound : 1 + max (∫ ω, ‖arraySum ω‖ ∂μ) g ≤ K * g := by
        have hK : K * g = (1 / c) * g + M * g := by simp [K, add_mul]
        rw [hK]
        linarith
      unfold kappa
      exact (min_le_right _ _).trans hsum_bound
    have hrho_bound := hCcmp hp hs hg
    have hCcmp_nonneg : 0 ≤ Ccmp := le_of_lt hCcmp_pos
    have hprod := mul_le_mul_of_nonneg_left hkappa_bound hCcmp_nonneg
    have hprod2 : Ccmp * δ * ell * kappa μ ν ≤ Ccmp * δ * ell * (K * g) := by
      calc
        Ccmp * δ * ell * kappa μ ν = (δ * ell * Ccmp) * kappa μ ν := by ring
        _ ≤ (δ * ell * Ccmp) * (K * g) :=
          mul_le_mul_of_nonneg_left hkappa_bound
            (mul_nonneg (mul_nonneg hdelta_nonneg hL_nonneg) hCcmp_nonneg)
        _ = Ccmp * δ * ell * (K * g) := by ring
    have hrho_scaled : rhoR μ ν ≤ (Ccmp * K) * (δ * g * ell) := by
      calc
        rhoR μ ν ≤ Ccmp * δ * kappa μ ν * ell := hrho_bound
        _ = (Ccmp * δ * ell) * kappa μ ν := by ring
        _ ≤ (Ccmp * δ * ell) * (K * g) := hprod2
        _ = (Ccmp * K) * (δ * g * ell) := by ring
    have hC_ge : Ccmp * K ≤ C := le_max_right _ _
    have hmin : min 1 (δ * g * ell) = δ * g * ell := min_eq_right hsmall
    rw [hmin]
    have hCK_nonneg : 0 ≤ C * (δ * g * ell) := by
      exact mul_nonneg (le_of_lt hC_pos) (by nlinarith)
    calc
      rhoR μ ν ≤ (Ccmp * K) * (δ * g * ell) := hrho_scaled
      _ ≤ C * (δ * g * ell) :=
        mul_le_mul_of_nonneg_right hC_ge (by nlinarith)
  · have hx_ge : 1 ≤ δ * g * ell := le_of_not_ge hsmall
    have hC_ge_one : 1 ≤ C := le_max_left _ _
    have hmin : min 1 (δ * g * ell) = 1 := min_eq_left hx_ge
    rw [hmin]
    calc
      rhoR μ ν ≤ 1 := hr_between
      _ ≤ C * 1 := by simpa using hC_ge_one

/-- The dimension-only consequence (4) of Theorem 1. -/
theorem cck_theorem1_dimension_corollary :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n p : ℕ}, 0 < p →
        ∀ {μ : Measure (Sample n p)} {ν : Measure (Vec p)} {δ : ℝ},
          BoundedSummandSetup n p μ δ → MatchingGaussian n p μ ν →
            rhoR μ ν ≤
              C * min 1 (δ * Real.rpow (L p) (3 / 2 : ℝ)) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := cck_theorem1
  refine ⟨2 * C0, by positivity, ?_⟩
  intro n p hp μ ν δ hs hg
  have hmain := hC0 hp hs hg
  have hg_le := gaussianWidth_le_two_sqrt_L hp hs hg
  have hdelta_nonneg : 0 ≤ δ := hs.nonneg_envelope
  have hL_ge : 1 ≤ L p := L_ge_one hp
  have hL_nonneg : 0 ≤ L p := le_trans zero_le_one hL_ge
  have hL_rpow_nonneg : 0 ≤ Real.rpow (L p) (3 / 2 : ℝ) :=
    Real.rpow_nonneg hL_nonneg _
  let x : ℝ := δ * Real.rpow (L p) (3 / 2 : ℝ)
  have hx_nonneg : 0 ≤ x := mul_nonneg hdelta_nonneg hL_rpow_nonneg
  have hL_rpow : Real.rpow (L p) (3 / 2 : ℝ) = Real.sqrt (L p) * L p := by
    rw [Real.rpow_eq_pow]
    rw [Real.rpow_div_two_eq_sqrt (3 : ℝ) hL_nonneg, Real.rpow_ofNat]
    rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, Real.sq_sqrt hL_nonneg]
    ring
  have hprod_le : δ * gaussianWidth ν * L p ≤ 2 * x := by
    have h1 : δ * gaussianWidth ν * L p ≤ δ * (2 * Real.sqrt (L p)) * L p := by
      have hdL_nonneg : 0 ≤ δ * L p := mul_nonneg hdelta_nonneg hL_nonneg
      have hleft : δ * gaussianWidth ν ≤ δ * (2 * Real.sqrt (L p)) :=
        mul_le_mul_of_nonneg_left hg_le hdelta_nonneg
      exact mul_le_mul_of_nonneg_right hleft hL_nonneg
    have h2 : δ * (2 * Real.sqrt (L p)) * L p = 2 * x := by
      simp only [x, hL_rpow]
      ring
    exact h1.trans_eq h2
  have hmin_le : min 1 (δ * gaussianWidth ν * L p) ≤ 2 * min 1 x := by
    by_cases hx : x ≤ 1
    · have h2x_le : 2 * x ≤ 2 := by linarith
      have hmin_eq : min 1 x = x := min_eq_right hx
      rw [hmin_eq]
      exact (min_le_right _ _).trans (hprod_le.trans_eq rfl)
    · have hx_ge : 1 ≤ x := le_of_not_ge hx
      have hmin_eq : min 1 x = 1 := min_eq_left hx_ge
      rw [hmin_eq]
      exact (min_le_left _ _).trans (by norm_num)
  have hC0_nonneg : 0 ≤ C0 := le_of_lt hC0_pos
  calc
    rhoR μ ν ≤ C0 * min 1 (δ * gaussianWidth ν * L p) := hmain
    _ ≤ C0 * (2 * min 1 x) := mul_le_mul_of_nonneg_left hmin_le hC0_nonneg
    _ = (2 * C0) * min 1 (δ * Real.rpow (L p) (3 / 2 : ℝ)) := by
      simp only [x]
      ring

end MainTheorem

#print axioms CCK.cck_theorem1
#print axioms CCK.cck_theorem1_dimension_corollary

end CCK
