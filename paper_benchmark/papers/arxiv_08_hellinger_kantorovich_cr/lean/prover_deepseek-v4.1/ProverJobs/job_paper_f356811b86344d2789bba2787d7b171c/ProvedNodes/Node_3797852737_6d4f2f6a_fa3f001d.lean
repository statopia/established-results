import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ExternalNodes.Node_09d644dca8f0a8aeedfc
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.ExternalNodes.Node_0200c4ee6f6e18e19373

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c.Statlib.Imported
open MeasureTheory Filter Topology
open scoped ContDiff

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped ContDiff

set_option autoImplicit false in
theorem lipschitz_mollifier_gradient_approx_6d4f2f6a : ∀ {m : ℕ} (hm : 1 ≤ m)
    (g : DataSpace m → ℝ)
    (L : ℝ) (hL : 0 ≤ L)
    (hg_lip : ∀ x y : DataSpace m,
      |g x - g y| ≤ L * Real.sqrt (euclidNormSq (x - y)))
    (hg_cs : HasCompactSupport g),
    ∃ (gn : ℕ → DataSpace m → ℝ) (N₀ : ℕ) (C : ℝ) (K : Set (DataSpace m)),
      1 ≤ N₀ ∧ 0 ≤ C ∧ IsCompact K ∧
      Function.support g ⊆ K ∧
      Function.support (gradVec g) ⊆ K ∧
      (∀ᵐ x ∂(volume : Measure (DataSpace m)),
        Real.sqrt (euclidNormSq (gradVec g x)) ≤ L) ∧
      (∀ᵐ x ∂(volume : Measure (DataSpace m)),
        Tendsto (fun n : ℕ => gradVec (gn n) x) atTop (𝓝 (gradVec g x))) ∧
      (∀ n : ℕ, N₀ ≤ n →
        SmoothCompactSupport (gn n) ∧
        Function.support (gn n) ⊆ K ∧
        (∀ x : DataSpace m,
          Real.sqrt (euclidNormSq (gradVec (gn n) x)) ≤ L) ∧
        (∀ x : DataSpace m, |gn n x - g x| ≤ C / (n : ℝ))) := by
  /- @proof-region region.target-node.session.24096c7c201ba7ed begin -/
  intro m hm g L hL hg_lip hg_cs
  have hgrad_bound : ∀ (f : DataSpace m → ℝ) (A : ℝ), 0 ≤ A →
      (∀ x y : DataSpace m,
        |f x - f y| ≤ A * Real.sqrt (euclidNormSq (x - y))) →
      (∀ᵐ x ∂(volume : Measure (DataSpace m)),
        Real.sqrt (euclidNormSq (gradVec f x)) ≤ A) := by
    intro f A hA0 hf
    have hE (z : DataSpace m) :
        Real.sqrt (euclidNormSq z) ≤ (m : ℝ) ^ 2 * ‖z‖ := by
      have hsum : ∑ a : Fin m, |z a| ≤ (m : ℝ) * ‖z‖ := by
        have h := Pi.sum_norm_apply_le_norm z
        simpa [Real.norm_eq_abs, Fintype.card_fin, nsmul_eq_mul] using h
      have hcoord (a : Fin m) : |z a| ≤ (m : ℝ) * ‖z‖ :=
        (Finset.single_le_sum (fun b _ => abs_nonneg (z b))
          (Finset.mem_univ a)).trans hsum
      let C : ℝ := (m : ℝ) * ‖z‖
      have hC0 : 0 ≤ C := mul_nonneg (Nat.cast_nonneg m) (norm_nonneg z)
      have hsq : euclidNormSq z ≤ (m : ℝ) * C ^ 2 := by
        unfold euclidNormSq
        calc
          ∑ a : Fin m, (z a) ^ 2 ≤ ∑ _a : Fin m, C ^ 2 := by
            refine Finset.sum_le_sum ?_
            intro a _
            have h := mul_le_mul (hcoord a) (hcoord a)
              (abs_nonneg (z a)) hC0
            simpa [C, sq, sq_abs] using h
          _ = (m : ℝ) * C ^ 2 := by simp
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm_m2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      have hC2_nonneg : 0 ≤ C ^ 2 := sq_nonneg C
      have hmul : (m : ℝ) * C ^ 2 ≤ (m : ℝ) ^ 2 * C ^ 2 :=
        mul_le_mul_of_nonneg_right hm_m2 hC2_nonneg
      have htarget : euclidNormSq z ≤ ((m : ℝ) ^ 2 * ‖z‖) ^ 2 := by
        calc
          euclidNormSq z ≤ (m : ℝ) * C ^ 2 := hsq
          _ ≤ (m : ℝ) ^ 2 * C ^ 2 := hmul
          _ = ((m : ℝ) ^ 2 * ‖z‖) ^ 2 := by ring
      calc
        Real.sqrt (euclidNormSq z) ≤ Real.sqrt (((m : ℝ) ^ 2 * ‖z‖) ^ 2) :=
          Real.sqrt_le_sqrt htarget
        _ = |((m : ℝ) ^ 2 * ‖z‖)| := Real.sqrt_sq_eq_abs _
        _ = (m : ℝ) ^ 2 * ‖z‖ := abs_of_nonneg
          (mul_nonneg (sq_nonneg _) (norm_nonneg z))
    let K : NNReal := ⟨A * (m : ℝ) ^ 2, mul_nonneg hA0 (sq_nonneg _)⟩
    have hLip : LipschitzWith K f := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have hxy := hf x y
      have hEn := hE (x - y)
      calc
        dist (f x) (f y) = |f x - f y| := Real.dist_eq _ _
        _ ≤ A * Real.sqrt (euclidNormSq (x - y)) := hxy
        _ ≤ A * ((m : ℝ) ^ 2 * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left hEn hA0
        _ = (K : ℝ) * dist x y := by
          simp [K, dist_eq_norm, mul_assoc]
    have hae : ∀ᵐ x ∂(volume : Measure (DataSpace m)), DifferentiableAt ℝ f x :=
      hLip.ae_differentiableAt
    filter_upwards [hae] with x hx
    let v : DataSpace m := gradVec f x
    have hdecomp (w : DataSpace m) :
        w = ∑ a : Fin m, w a • (Pi.single a (1 : ℝ) : DataSpace m) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    have hlin : fderiv ℝ f x v = ∑ a : Fin m, (v a) ^ 2 := by
      conv_lhs => rw [hdecomp v]
      simp [map_sum, map_smul, v, gradVec, pderiv, pow_two]
    have hline : HasDerivAt (fun t : ℝ => f (x + t • v))
        (fderiv ℝ f x v) 0 := by
      have hpath : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hF : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
        simpa using hx.hasFDerivAt
      simpa [Function.comp] using hF.comp_hasDerivAt (0 : ℝ) hpath
    have hnorm_smul (t : ℝ) :
        Real.sqrt (euclidNormSq (t • v)) =
          |t| * Real.sqrt (euclidNormSq v) := by
      have hS : 0 ≤ euclidNormSq v :=
        Finset.sum_nonneg (fun a _ => sq_nonneg (v a))
      have hsq : euclidNormSq (t • v) = t ^ 2 * euclidNormSq v := by
        unfold euclidNormSq
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro a _
        simp [Pi.smul_apply, mul_pow]
      rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        |(f (x + t • v) - f x) / t| ≤
          A * Real.sqrt (euclidNormSq v) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hbound := hf (x + t • v) x
      have hsub : x + t • v - x = t • v := by abel
      have hbound' : |f (x + t • v) - f x| ≤
          A * (|t| * Real.sqrt (euclidNormSq v)) := by
        simpa [hsub, hnorm_smul] using hbound
      have htne : |t| ≠ 0 := abs_ne_zero.mpr ht
      calc
        |(f (x + t • v) - f x) / t| =
            |f (x + t • v) - f x| / |t| := abs_div _ _
        _ ≤ (A * (|t| * Real.sqrt (euclidNormSq v))) / |t| :=
          div_le_div_of_nonneg_right hbound' (abs_nonneg t)
        _ = A * Real.sqrt (euclidNormSq v) := by
          field_simp [htne]
    have htend : Tendsto (fun t : ℝ => |(f (x + t • v) - f x) / t|)
        (𝓝[≠] (0 : ℝ)) (𝓝 (|fderiv ℝ f x v|)) := by
      simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
        (hline.tendsto_slope_zero).abs
    have hlim := le_of_tendsto htend hev
    rw [hlin] at hlim
    have hS : 0 ≤ euclidNormSq v :=
      Finset.sum_nonneg (fun a _ => sq_nonneg (v a))
    let s := Real.sqrt (euclidNormSq v)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 = euclidNormSq v := Real.sq_sqrt hS
    have hmul : s * s ≤ A * s := by
      have : |euclidNormSq v| ≤ A * s := hlim
      rw [abs_of_nonneg hS] at this
      nlinarith [this, hss]
    by_cases hs : s = 0
    · simpa [v, s, hs] using hA0
    · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      exact le_of_mul_le_mul_right hmul hspos
  have hgrad_at : ∀ (f : DataSpace m → ℝ) (A : ℝ) (x : DataSpace m),
      0 ≤ A →
      (∀ x y : DataSpace m,
        |f x - f y| ≤ A * Real.sqrt (euclidNormSq (x - y))) →
      DifferentiableAt ℝ f x →
      Real.sqrt (euclidNormSq (gradVec f x)) ≤ A := by
    intro f A x hA0 hf hx
    let v : DataSpace m := gradVec f x
    have hdecomp (w : DataSpace m) :
        w = ∑ a : Fin m, w a • (Pi.single a (1 : ℝ) : DataSpace m) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    have hlin : fderiv ℝ f x v = ∑ a : Fin m, (v a) ^ 2 := by
      conv_lhs => rw [hdecomp v]
      simp [map_sum, map_smul, v, gradVec, pderiv, pow_two]
    have hline : HasDerivAt (fun t : ℝ => f (x + t • v))
        (fderiv ℝ f x v) 0 := by
      have hpath : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hF : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
        simpa using hx.hasFDerivAt
      simpa [Function.comp] using hF.comp_hasDerivAt (0 : ℝ) hpath
    have hnorm_smul (t : ℝ) :
        Real.sqrt (euclidNormSq (t • v)) =
          |t| * Real.sqrt (euclidNormSq v) := by
      have hS : 0 ≤ euclidNormSq v :=
        Finset.sum_nonneg (fun a _ => sq_nonneg (v a))
      have hsq : euclidNormSq (t • v) = t ^ 2 * euclidNormSq v := by
        unfold euclidNormSq
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro a _
        simp [Pi.smul_apply, mul_pow]
      rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        |(f (x + t • v) - f x) / t| ≤
          A * Real.sqrt (euclidNormSq v) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hbound := hf (x + t • v) x
      have hsub : x + t • v - x = t • v := by abel
      have hbound' : |f (x + t • v) - f x| ≤
          A * (|t| * Real.sqrt (euclidNormSq v)) := by
        simpa [hsub, hnorm_smul] using hbound
      have htne : |t| ≠ 0 := abs_ne_zero.mpr ht
      calc
        |(f (x + t • v) - f x) / t| =
            |f (x + t • v) - f x| / |t| := abs_div _ _
        _ ≤ (A * (|t| * Real.sqrt (euclidNormSq v))) / |t| :=
          div_le_div_of_nonneg_right hbound' (abs_nonneg t)
        _ = A * Real.sqrt (euclidNormSq v) := by
          field_simp [htne]
    have htend : Tendsto (fun t : ℝ => |(f (x + t • v) - f x) / t|)
        (𝓝[≠] (0 : ℝ)) (𝓝 (|fderiv ℝ f x v|)) := by
      simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
        (hline.tendsto_slope_zero).abs
    have hlim := le_of_tendsto htend hev
    rw [hlin] at hlim
    have hS : 0 ≤ euclidNormSq v :=
      Finset.sum_nonneg (fun a _ => sq_nonneg (v a))
    let s := Real.sqrt (euclidNormSq v)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 = euclidNormSq v := Real.sq_sqrt hS
    have hmul : s * s ≤ A * s := by
      have : |euclidNormSq v| ≤ A * s := hlim
      rw [abs_of_nonneg hS] at this
      nlinarith [this, hss]
    by_cases hs : s = 0
    · simpa [v, s, hs] using hA0
    · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      exact le_of_mul_le_mul_right hmul hspos
  have hE_norm (z : DataSpace m) :
      Real.sqrt (euclidNormSq z) ≤ (m : ℝ) ^ 2 * ‖z‖ := by
    have hsum : ∑ a : Fin m, |z a| ≤ (m : ℝ) * ‖z‖ := by
      have h := Pi.sum_norm_apply_le_norm z
      simpa [Real.norm_eq_abs, Fintype.card_fin, nsmul_eq_mul] using h
    have hcoord (a : Fin m) : |z a| ≤ (m : ℝ) * ‖z‖ :=
      (Finset.single_le_sum (fun b _ => abs_nonneg (z b))
        (Finset.mem_univ a)).trans hsum
    let C : ℝ := (m : ℝ) * ‖z‖
    have hC0 : 0 ≤ C := mul_nonneg (Nat.cast_nonneg m) (norm_nonneg z)
    have hsq : euclidNormSq z ≤ (m : ℝ) * C ^ 2 := by
      unfold euclidNormSq
      calc
        ∑ a : Fin m, (z a) ^ 2 ≤ ∑ _a : Fin m, C ^ 2 := by
          refine Finset.sum_le_sum ?_
          intro a _
          have h := mul_le_mul (hcoord a) (hcoord a)
            (abs_nonneg (z a)) hC0
          simpa [C, sq, sq_abs] using h
        _ = (m : ℝ) * C ^ 2 := by simp
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_m2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hC2_nonneg : 0 ≤ C ^ 2 := sq_nonneg C
    have hmul : (m : ℝ) * C ^ 2 ≤ (m : ℝ) ^ 2 * C ^ 2 :=
      mul_le_mul_of_nonneg_right hm_m2 hC2_nonneg
    have htarget : euclidNormSq z ≤ ((m : ℝ) ^ 2 * ‖z‖) ^ 2 := by
      calc
        euclidNormSq z ≤ (m : ℝ) * C ^ 2 := hsq
        _ ≤ (m : ℝ) ^ 2 * C ^ 2 := hmul
        _ = ((m : ℝ) ^ 2 * ‖z‖) ^ 2 := by ring
    calc
      Real.sqrt (euclidNormSq z) ≤ Real.sqrt (((m : ℝ) ^ 2 * ‖z‖) ^ 2) :=
        Real.sqrt_le_sqrt htarget
      _ = |((m : ℝ) ^ 2 * ‖z‖)| := Real.sqrt_sq_eq_abs _
      _ = (m : ℝ) ^ 2 * ‖z‖ := abs_of_nonneg
        (mul_nonneg (sq_nonneg _) (norm_nonneg z))
  let A₀ : ℝ := L * (m : ℝ) ^ 2
  have hA₀_nonneg : 0 ≤ A₀ := mul_nonneg hL (sq_nonneg _)
  have hg_lip_norm : ∀ x y : DataSpace m,
      |g x - g y| ≤ A₀ * ‖x - y‖ := by
    intro x y
    calc
      |g x - g y| ≤ L * Real.sqrt (euclidNormSq (x - y)) := hg_lip x y
      _ ≤ L * ((m : ℝ) ^ 2 * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (hE_norm (x - y)) hL
      _ = A₀ * ‖x - y‖ := by ring
  have hg_lipw : ∃ K : NNReal, LipschitzWith K g := by
    refine ⟨⟨A₀, hA₀_nonneg⟩, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc
      dist (g x) (g y) = |g x - g y| := Real.dist_eq _ _
      _ ≤ A₀ * ‖x - y‖ := hg_lip_norm x y
      _ = (⟨A₀, hA₀_nonneg⟩ : NNReal) * dist x y := by
        simp [dist_eq_norm]
  have hsupport_bound : ∃ R : ℝ, 0 < R ∧
      ∀ x ∈ Function.support g, ‖x‖ ≤ R := by
    let K₀ : Set (DataSpace m) := tsupport g
    have hK₀_compact : IsCompact K₀ := hg_cs
    have hK₀_zero : ∀ x : DataSpace m, x ∉ K₀ → g x = 0 := by
      intro x hx
      by_contra hne
      exact hx (subset_closure hne)
    obtain ⟨R₀, hK₀_sub⟩ := hK₀_compact.isBounded.subset_closedBall (0 : DataSpace m)
    refine ⟨|R₀| + 1, by positivity, ?_⟩
    intro x hx
    have hxK : x ∈ K₀ := by
      by_contra hxnot
      exact hx (hK₀_zero x hxnot)
    have hxball : x ∈ Metric.closedBall (0 : DataSpace m) R₀ := hK₀_sub hxK
    have hnorm : ‖x‖ ≤ R₀ := by simpa [dist_eq_norm] using hxball
    calc
      ‖x‖ ≤ R₀ := hnorm
      _ ≤ |R₀| := le_abs_self R₀
      _ ≤ |R₀| + 1 := by linarith
  let b : ContDiffBump (0 : DataSpace m) :=
    { rIn := (1 / 2 : ℝ)
      rOut := 1
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let η : DataSpace m → ℝ := b.normed (volume : Measure (DataSpace m))
  have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η := by
    simpa [η] using b.contDiff_normed (μ := (volume : Measure (DataSpace m)))
  have hη_nonneg : ∀ z : DataSpace m, 0 ≤ η z := by
    intro z
    exact b.nonneg_normed z
  have hη_int : ∫ z : DataSpace m, η z = 1 := by
    simpa [η] using b.integral_normed (μ := (volume : Measure (DataSpace m)))
  have hη_supp : ∀ z : DataSpace m, 1 ≤ ‖z‖ → η z = 0 := by
    intro z hz
    by_contra hne
    have hmem : z ∈ Function.support η := hne
    have hball : z ∈ Metric.ball (0 : DataSpace m) b.rOut := by
      rw [← b.support_normed_eq (μ := (volume : Measure (DataSpace m)))]
      exact hmem
    have hzlt : ‖z‖ < 1 := by
      simpa [dist_eq_norm, b] using hball
    linarith
  have hη_cont : Continuous η := hη_smooth.continuous
  have hη_cs : HasCompactSupport η := by
    simpa [η] using b.hasCompactSupport_normed
      (μ := (volume : Measure (DataSpace m)))
  let ε : ℕ → ℝ := fun n => 1 / (n : ℝ)
  have hε_pos : ∀ n : ℕ, 1 ≤ n → 0 < ε n := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    exact one_div_pos.mpr hnpos
  have hε_zero : ∀ n : ℕ, 1 ≤ n → ε n = 1 / (n : ℝ) := by
    intro n _
    rfl
  let sc : ℕ → ℝ := fun n => (ε n) ^ (-(m : ℝ))
  have hsc : ∀ n : ℕ, 1 ≤ n → sc n = (ε n) ^ (-(m : ℝ)) := by
    intro n _
    rfl
  let fn : ℕ → DataSpace m → ℝ := fun n x =>
    ∫ y : DataSpace m, g y * (sc n * η ((ε n)⁻¹ • (x - y)))
  have hfn : ∀ n : ℕ, 1 ≤ n → fn n = fun x : DataSpace m =>
      ∫ y : DataSpace m, g y * (sc n * η ((ε n)⁻¹ • (x - y))) := by
    intro n _
    rfl
  have hchange (n : ℕ) (hn : 1 ≤ n) (x : DataSpace m) :
      fn n x = ∫ z : DataSpace m, g (x - ε n • z) * η z := by
    let a : ℝ := ε n
    have ha : 0 < a := hε_pos n hn
    have ha0 : 0 ≤ a := le_of_lt ha
    let F : DataSpace m → ℝ :=
      fun y => g y * (sc n * η (a⁻¹ • (x - y)))
    let H : DataSpace m → ℝ :=
      fun z => g (z + x) * (sc n * η (a⁻¹ • (-z)))
    have hF : fn n x = ∫ y : DataSpace m, F y := by
      simp [fn, F, a]
    have hshift : ∫ z : DataSpace m, H z = ∫ y : DataSpace m, F y := by
      have hFH : ∀ z : DataSpace m, F (z + x) = H z := by
        intro z
        have harg : x - (z + x) = -z := by abel
        simp [F, H, harg]
      calc
        ∫ z : DataSpace m, H z = ∫ z : DataSpace m, F (z + x) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun z => (hFH z).symm)
        _ = ∫ y : DataSpace m, F y :=
          MeasureTheory.integral_add_right_eq_self F x
    let R : ℝ := -a
    let c : ℝ := |((R ^ Module.finrank ℝ (DataSpace m))⁻¹)|
    have hRne : R ≠ 0 := by
      simp [R, ha.ne']
    have hscale := MeasureTheory.Measure.integral_comp_smul
      (μ := (volume : Measure (DataSpace m))) H R
    have hscale' : ∫ w : DataSpace m, H (R • w) =
        c * ∫ z : DataSpace m, H z := by
      simpa [c, smul_eq_mul] using hscale
    have hcpos : 0 < c := by
      have hpow_ne : R ^ Module.finrank ℝ (DataSpace m) ≠ 0 :=
        pow_ne_zero _ hRne
      exact abs_pos.mpr (inv_ne_zero hpow_ne)
    have hrev : ∫ z : DataSpace m, H z =
        c⁻¹ * ∫ w : DataSpace m, H (R • w) := by
      calc
        ∫ z : DataSpace m, H z =
            (c⁻¹ * c) * ∫ z : DataSpace m, H z := by
          rw [inv_mul_cancel₀ (ne_of_gt hcpos), one_mul]
        _ = c⁻¹ * (c * ∫ z : DataSpace m, H z) := by ring
        _ = c⁻¹ * ∫ w : DataSpace m, H (R • w) := by rw [← hscale']
    have hHR (w : DataSpace m) : H (R • w) =
        g (x - a • w) * (sc n * η w) := by
      have harg1 : R • w + x = x - a • w := by
        calc
          R • w + x = (-a) • w + x := rfl
          _ = -(a • w) + x := by rw [neg_smul]
          _ = x - a • w := by abel
      have harg2 : a⁻¹ • (-(R • w)) = w := by
        have hRw : -(R • w) = a • w := by
          calc
            -(R • w) = -((-a) • w) := rfl
            _ = -(-(a • w)) := by rw [neg_smul]
            _ = a • w := neg_neg _
        rw [hRw, smul_smul, inv_mul_cancel₀ (ne_of_gt ha), one_smul]
      change g (R • w + x) * (sc n * η (a⁻¹ • (-(R • w)))) =
        g (x - a • w) * (sc n * η w)
      rw [harg1, harg2]
    have hfin : Module.finrank ℝ (DataSpace m) = m := by
      simp [DataSpace]
    have hc_eq : c = (a ^ m)⁻¹ := by
      have habs : |R ^ m| = a ^ m := by
        change |(-a) ^ m| = a ^ m
        rw [abs_pow, abs_neg, abs_of_pos ha]
      simp [c, hfin, abs_inv, habs]
    have hsc_eq : sc n = (a ^ m)⁻¹ := by
      rw [hsc n hn, Real.rpow_neg ha0, Real.rpow_natCast]
    have hcsc : c⁻¹ * sc n = 1 := by
      rw [hc_eq, inv_inv, hsc_eq]
      exact mul_inv_cancel₀ (pow_ne_zero m (ne_of_gt ha))
    have hHR_int : (∫ w : DataSpace m, H (R • w)) =
        ∫ w : DataSpace m, g (x - a • w) * (sc n * η w) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hHR
    have hconst : (∫ w : DataSpace m,
          g (x - a • w) * (sc n * η w)) =
        sc n * ∫ w : DataSpace m, g (x - a • w) * η w := by
      calc
        (∫ w : DataSpace m, g (x - a • w) * (sc n * η w)) =
            ∫ w : DataSpace m, sc n * (g (x - a • w) * η w) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun w => by ring)
        _ = sc n * ∫ w : DataSpace m, g (x - a • w) * η w :=
          MeasureTheory.integral_const_mul (sc n) _
    have hlin : c⁻¹ * (∫ w : DataSpace m,
          g (x - a • w) * (sc n * η w)) =
        ∫ w : DataSpace m, g (x - a • w) * η w := by
      calc
        c⁻¹ * (∫ w : DataSpace m, g (x - a • w) * (sc n * η w)) =
            c⁻¹ * (sc n * ∫ w : DataSpace m, g (x - a • w) * η w) := by
          rw [hconst]
        _ = (c⁻¹ * sc n) * (∫ w : DataSpace m, g (x - a • w) * η w) := by
          ring
        _ = ∫ w : DataSpace m, g (x - a • w) * η w := by
          rw [hcsc, one_mul]
    calc
      fn n x = ∫ y : DataSpace m, F y := hF
      _ = ∫ z : DataSpace m, H z := hshift.symm
      _ = c⁻¹ * ∫ w : DataSpace m, H (R • w) := hrev
      _ = c⁻¹ * ∫ w : DataSpace m,
            g (x - a • w) * (sc n * η w) := by rw [hHR_int]
      _ = ∫ z : DataSpace m, g (x - ε n • z) * η z := hlin
  have hExt := ExternalRevision_ee6eaf32be4653d3222a2d212d20614ae14f7c9cf4f8334baa9a8c4ce35907e0.citation
    hm g hg_lipw hg_cs A₀ hA₀_nonneg hg_lip_norm η hη_smooth hη_nonneg hη_int hη_supp
    ε hε_pos hε_zero sc hsc fn hfn
  rcases hExt with ⟨_, hfn_smooth, hfn_support_each, hfn_grad, hconv_part, hconv_ae, _⟩
  rcases hg_lipw with ⟨Kg, hKg⟩
  rcases hconv_part with ⟨N, hNmeas, hNvol, hNlim⟩
  rcases hsupport_bound with ⟨R, hRpos, hR_supp⟩
  let K : Set (DataSpace m) := Metric.closedBall (0 : DataSpace m) (R + 2)
  have hK_compact : IsCompact K := by
    simpa [K] using ProperSpace.isCompact_closedBall (0 : DataSpace m) (R + 2)
  have hsupp_gK : Function.support g ⊆ K := by
    intro x hx
    have hxR := hR_supp x hx
    have hxball : dist x (0 : DataSpace m) ≤ R + 2 := by
      have hRle : ‖x‖ ≤ R + 2 := by linarith
      simpa [dist_eq_norm] using hRle
    simpa [K, Metric.mem_closedBall] using hxball
  have hsupp_gradK : Function.support (gradVec g) ⊆ K := by
    intro x hx
    by_contra hxK
    have hx_notle : ¬ ‖x‖ ≤ R + 2 := by
      simpa [K, Metric.mem_closedBall, dist_eq_norm] using hxK
    have hx_gt : R + 2 < ‖x‖ := lt_of_not_ge hx_notle
    have hball_mem : Metric.ball x 1 ∈ 𝓝 x :=
      Metric.ball_mem_nhds x (by norm_num)
    have heq : g =ᶠ[𝓝 x] (fun _ : DataSpace m => (0 : ℝ)) := by
      filter_upwards [hball_mem] with y hy
      by_contra hgy
      have hyg : y ∈ Function.support g := hgy
      have hyR := hR_supp y hyg
      have hxy : ‖x - y‖ < 1 := by
        have := Metric.mem_ball.mp hy
        simpa [dist_eq_norm, norm_sub_rev] using this
      have hsum : y + (x - y) = x := by abel
      have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
        simpa [hsum] using norm_add_le y (x - y)
      linarith
    have hfd : fderiv ℝ g x = 0 := by
      have h0eq : (fun _ : DataSpace m => (0 : ℝ)) =ᶠ[𝓝 x] g := heq.symm
      have hff := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (x := x) h0eq
      simpa using hff.symm
    have hgradzero : gradVec g x = 0 := by
      ext a
      simp [gradVec, pderiv, hfd]
    exact hx hgradzero
  have hgradg_ae : ∀ᵐ x ∂(volume : Measure (DataSpace m)),
      Real.sqrt (euclidNormSq (gradVec g x)) ≤ L :=
    hgrad_bound g L hL hg_lip
  refine ⟨fn, 1, A₀, K, by norm_num, hA₀_nonneg, hK_compact, hsupp_gK,
    hsupp_gradK, hgradg_ae, hconv_ae, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := hn
  refine ⟨hfn_smooth n hn1, ?_, ?_, ?_⟩
  · intro x hx
    by_contra hxK
    have hx_notle : ¬ ‖x‖ ≤ R + 2 := by
      simpa [K, Metric.mem_closedBall, dist_eq_norm] using hxK
    have hx_gt : R + 2 < ‖x‖ := lt_of_not_ge hx_notle
    have hzero : fn n x = 0 := by
      have hfun : (fun y : DataSpace m =>
          g y * (sc n * η ((ε n)⁻¹ • (x - y)))) = fun _ => 0 := by
        funext y
        by_cases hyg : y ∈ Function.support g
        · have hyR := hR_supp y hyg
          have hsum : y + (x - y) = x := by abel
          have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
            simpa [hsum] using norm_add_le y (x - y)
          have hxy : 2 < ‖x - y‖ := by linarith
          have hnpos : (0 : ℝ) < (n : ℝ) := by
            exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
          have hεinv : (ε n)⁻¹ = (n : ℝ) := by
            simp [ε]
          have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          have hscaled : 1 ≤ ‖(ε n)⁻¹ • (x - y)‖ := by
            rw [hεinv, norm_smul, Real.norm_eq_abs, abs_of_pos hnpos]
            nlinarith
          have hηzero := hη_supp ((ε n)⁻¹ • (x - y)) hscaled
          simp [hηzero]
        · have hgy0 : g y = 0 := by
            by_contra hne
            exact hyg hne
          simp [hgy0]
      have hintzero :
          (∫ y : DataSpace m, g y * (sc n * η ((ε n)⁻¹ • (x - y)))) = 0 := by
        rw [hfun]
        simp
      simpa [fn] using hintzero
    exact hx hzero
  · intro x
    have hfn_lip : ∀ x y : DataSpace m,
        |fn n x - fn n y| ≤ L * Real.sqrt (euclidNormSq (x - y)) := by
      intro x y
      let a : ℝ := ε n
      have ha : 0 < a := hε_pos n hn1
      have hcont_path_x : Continuous (fun z : DataSpace m => x - a • z) :=
        continuous_const.sub (continuous_const.smul continuous_id)
      have hcont_path_y : Continuous (fun z : DataSpace m => y - a • z) :=
        continuous_const.sub (continuous_const.smul continuous_id)
      have hcont_gx : Continuous (fun z : DataSpace m => g (x - a • z)) :=
        hKg.continuous.comp hcont_path_x
      have hcont_gy : Continuous (fun z : DataSpace m => g (y - a • z)) :=
        hKg.continuous.comp hcont_path_y
      have hintx : Integrable (fun z : DataSpace m =>
          g (x - a • z) * η z) (volume : Measure (DataSpace m)) :=
        Continuous.integrable_of_hasCompactSupport
          (hcont_gx.mul hη_cont) hη_cs.mul_left
      have hinty : Integrable (fun z : DataSpace m =>
          g (y - a • z) * η z) (volume : Measure (DataSpace m)) :=
        Continuous.integrable_of_hasCompactSupport
          (hcont_gy.mul hη_cont) hη_cs.mul_left
      have hcont_diff : Continuous (fun z : DataSpace m =>
          (g (x - a • z) - g (y - a • z)) * η z) :=
        (hcont_gx.sub hcont_gy).mul hη_cont
      have hintdiff : Integrable (fun z : DataSpace m =>
          (g (x - a • z) - g (y - a • z)) * η z)
          (volume : Measure (DataSpace m)) :=
        Continuous.integrable_of_hasCompactSupport hcont_diff hη_cs.mul_left
      have hIntDiff : (∫ z : DataSpace m,
          (g (x - a • z) - g (y - a • z)) * η z) = fn n x - fn n y := by
        have hcongr : (fun z : DataSpace m =>
            (g (x - a • z) - g (y - a • z)) * η z) =
            fun z => g (x - a • z) * η z - g (y - a • z) * η z := by
          funext z
          ring
        rw [hcongr, MeasureTheory.integral_sub hintx hinty]
        have hIx : (∫ z : DataSpace m, g (x - a • z) * η z) = fn n x :=
          (hchange n hn1 x).symm
        have hIy : (∫ z : DataSpace m, g (y - a • z) * η z) = fn n y :=
          (hchange n hn1 y).symm
        rw [hIx, hIy]
      have hpoint (z : DataSpace m) :
          |(g (x - a • z) - g (y - a • z)) * η z| ≤
            (L * Real.sqrt (euclidNormSq (x - y))) * η z := by
        have hsub : (x - a • z) - (y - a • z) = x - y := by abel
        have hlip : |g (x - a • z) - g (y - a • z)| ≤
            L * Real.sqrt (euclidNormSq (x - y)) := by
          simpa [hsub] using hg_lip (x - a • z) (y - a • z)
        calc
          |(g (x - a • z) - g (y - a • z)) * η z| =
              |g (x - a • z) - g (y - a • z)| * |η z| := abs_mul _ _
          _ = |g (x - a • z) - g (y - a • z)| * η z := by
            rw [abs_of_nonneg (hη_nonneg z)]
          _ ≤ (L * Real.sqrt (euclidNormSq (x - y))) * η z :=
            mul_le_mul_of_nonneg_right hlip (hη_nonneg z)
      have hint_abs : Integrable (fun z : DataSpace m =>
          |(g (x - a • z) - g (y - a • z)) * η z|)
          (volume : Measure (DataSpace m)) :=
        hintdiff.abs
      have hint_bound_int : Integrable (fun z : DataSpace m =>
          (L * Real.sqrt (euclidNormSq (x - y))) * η z)
          (volume : Measure (DataSpace m)) :=
        Continuous.integrable_of_hasCompactSupport
          (continuous_const.mul hη_cont) hη_cs.mul_left
      have hint_le : (∫ z : DataSpace m,
            |(g (x - a • z) - g (y - a • z)) * η z|) ≤
          ∫ z : DataSpace m,
            (L * Real.sqrt (euclidNormSq (x - y))) * η z :=
        MeasureTheory.integral_mono_ae hint_abs hint_bound_int
          (Filter.Eventually.of_forall hpoint)
      have hint_const : (∫ z : DataSpace m,
            (L * Real.sqrt (euclidNormSq (x - y))) * η z) =
          L * Real.sqrt (euclidNormSq (x - y)) := by
        calc
          (∫ z : DataSpace m,
              (L * Real.sqrt (euclidNormSq (x - y))) * η z) =
              (L * Real.sqrt (euclidNormSq (x - y))) *
                ∫ z : DataSpace m, η z :=
            MeasureTheory.integral_const_mul _ η
          _ = L * Real.sqrt (euclidNormSq (x - y)) := by
            rw [hη_int, mul_one]
      calc
        |fn n x - fn n y| =
            |∫ z : DataSpace m,
              (g (x - a • z) - g (y - a • z)) * η z| := by
          rw [hIntDiff]
        _ ≤ ∫ z : DataSpace m,
              |(g (x - a • z) - g (y - a • z)) * η z| := by
          simpa [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm
              (fun z : DataSpace m =>
                (g (x - a • z) - g (y - a • z)) * η z)
        _ ≤ L * Real.sqrt (euclidNormSq (x - y)) :=
          hint_le.trans (le_of_eq hint_const)
    have hdiff_fn : DifferentiableAt ℝ (fn n) x :=
      ((hfn_smooth n hn1).1.differentiable (by simp)) x
    exact hgrad_at (fn n) L x hL hfn_lip hdiff_fn
  · intro x
    let a : ℝ := ε n
    have ha : 0 < a := hε_pos n hn1
    have ha0 : 0 ≤ a := le_of_lt ha
    have hKg_cont : Continuous g := hKg.continuous
    have hpath_cont : Continuous (fun z : DataSpace m => x - a • z) :=
      continuous_const.sub (continuous_const.smul continuous_id)
    have hcont1 : Continuous (fun z : DataSpace m => g (x - a • z)) :=
      hKg_cont.comp hpath_cont
    have hcont_diff : Continuous (fun z : DataSpace m =>
        (g (x - a • z) - g x) * η z) :=
      (hcont1.sub continuous_const).mul hη_cont
    have hint_diff : Integrable (fun z : DataSpace m =>
        (g (x - a • z) - g x) * η z) (volume : Measure (DataSpace m)) :=
      Continuous.integrable_of_hasCompactSupport hcont_diff hη_cs.mul_left
    have hint1 : Integrable (fun z : DataSpace m =>
        g (x - a • z) * η z) (volume : Measure (DataSpace m)) :=
      Continuous.integrable_of_hasCompactSupport (hcont1.mul hη_cont) hη_cs.mul_left
    have hint2 : Integrable (fun z : DataSpace m =>
        g x * η z) (volume : Measure (DataSpace m)) :=
      Continuous.integrable_of_hasCompactSupport
        (continuous_const.mul hη_cont) hη_cs.mul_left
    have hIntDiff : (∫ z : DataSpace m,
        (g (x - a • z) - g x) * η z) = fn n x - g x := by
      have hcongr : (fun z : DataSpace m =>
          (g (x - a • z) - g x) * η z) =
          fun z => g (x - a • z) * η z - g x * η z := by
        funext z
        ring
      rw [hcongr, MeasureTheory.integral_sub hint1 hint2]
      have hI1 : (∫ z : DataSpace m, g (x - a • z) * η z) = fn n x :=
        (hchange n hn1 x).symm
      have hI2 : (∫ z : DataSpace m, g x * η z) = g x := by
        calc
          (∫ z : DataSpace m, g x * η z) = g x * ∫ z : DataSpace m, η z :=
            MeasureTheory.integral_const_mul (g x) η
          _ = g x := by rw [hη_int, mul_one]
      rw [hI1, hI2]
    have hpoint (z : DataSpace m) :
        |(g (x - a • z) - g x) * η z| ≤ (A₀ * a) * η z := by
      by_cases hz0 : η z = 0
      · simp [hz0]
      · have hzpos : 0 < η z := lt_of_le_of_ne (hη_nonneg z) (Ne.symm hz0)
        have hznorm : ‖z‖ < 1 := by
          by_contra h
          have hge : 1 ≤ ‖z‖ := le_of_not_gt h
          exact hz0 (hη_supp z hge)
        have hsubnorm : ‖(x - a • z) - x‖ = a * ‖z‖ := by
          have hsub : (x - a • z) - x = -(a • z) := by abel
          rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
        have hEn := hE_norm ((x - a • z) - x)
        have hnorm_le1 : ‖z‖ ≤ 1 := le_of_lt hznorm
        have hm2_nonneg : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
        have hsqrt_le :
            Real.sqrt (euclidNormSq ((x - a • z) - x)) ≤ a * (m : ℝ) ^ 2 := by
          calc
            Real.sqrt (euclidNormSq ((x - a • z) - x)) ≤
                (m : ℝ) ^ 2 * ‖(x - a • z) - x‖ := hEn
            _ = (m : ℝ) ^ 2 * (a * ‖z‖) := by rw [hsubnorm]
            _ ≤ (m : ℝ) ^ 2 * (a * 1) := by
              have hle : a * ‖z‖ ≤ a * 1 :=
                mul_le_mul_of_nonneg_left hnorm_le1 ha0
              exact mul_le_mul_of_nonneg_left hle hm2_nonneg
            _ = a * (m : ℝ) ^ 2 := by ring
        have hdiff_bound : |g (x - a • z) - g x| ≤ A₀ * a := by
          calc
            |g (x - a • z) - g x| ≤
                L * Real.sqrt (euclidNormSq ((x - a • z) - x)) :=
              hg_lip (x - a • z) x
            _ ≤ L * (a * (m : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hsqrt_le hL
            _ = A₀ * a := by
              simp only [A₀]
              ring
        calc
          |(g (x - a • z) - g x) * η z| =
              |g (x - a • z) - g x| * |η z| := abs_mul _ _
          _ = |g (x - a • z) - g x| * η z := by
            rw [abs_of_nonneg (hη_nonneg z)]
          _ ≤ (A₀ * a) * η z :=
            mul_le_mul_of_nonneg_right hdiff_bound (hη_nonneg z)
    have hint_abs : Integrable (fun z : DataSpace m =>
        |(g (x - a • z) - g x) * η z|) (volume : Measure (DataSpace m)) :=
      hint_diff.abs
    have hint_bound_int : Integrable (fun z : DataSpace m =>
        (A₀ * a) * η z) (volume : Measure (DataSpace m)) :=
      Continuous.integrable_of_hasCompactSupport
        (continuous_const.mul hη_cont) hη_cs.mul_left
    have hint_le : (∫ z : DataSpace m,
          |(g (x - a • z) - g x) * η z|) ≤
        ∫ z : DataSpace m, (A₀ * a) * η z :=
      MeasureTheory.integral_mono_ae hint_abs hint_bound_int
        (Filter.Eventually.of_forall hpoint)
    have hint_const : (∫ z : DataSpace m, (A₀ * a) * η z) = A₀ * a := by
      calc
        (∫ z : DataSpace m, (A₀ * a) * η z) =
            (A₀ * a) * ∫ z : DataSpace m, η z :=
          MeasureTheory.integral_const_mul (A₀ * a) η
        _ = A₀ * a := by rw [hη_int, mul_one]
    calc
      |fn n x - g x| =
          |∫ z : DataSpace m, (g (x - a • z) - g x) * η z| := by
        rw [hIntDiff]
      _ ≤ ∫ z : DataSpace m,
            |(g (x - a • z) - g x) * η z| := by
        simpa [Real.norm_eq_abs] using
          MeasureTheory.norm_integral_le_integral_norm
            (fun z : DataSpace m => (g (x - a • z) - g x) * η z)
      _ ≤ A₀ * a := by
        exact hint_le.trans (le_of_eq hint_const)
      _ = A₀ / (n : ℝ) := by
        have haval : a = 1 / (n : ℝ) := hε_zero n hn1
        rw [haval]
        ring
  /- @proof-region region.target-node.session.24096c7c201ba7ed end -/

end Statlib.Imported

