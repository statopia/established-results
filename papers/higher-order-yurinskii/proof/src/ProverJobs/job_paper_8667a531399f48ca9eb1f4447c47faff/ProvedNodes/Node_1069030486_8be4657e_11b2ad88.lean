import Lean
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Vocabulary
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Base
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.ProvedNodes.Node_4095921530_eb2c68de_334469f0
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.ProvedNodes.Node_478563309_374d8c77_b8eaa5c7
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.ExternalNodes.Node_4e38c0b212aeaf238af1

namespace PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem hermite_increment_bound_8be4657e : ∀ (d : ℕ) (hd : 0 < d) (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (eta sigma : ℝ) (heta : 0 < eta) (hsigma : 0 < sigma)
    (gamma : ℝ) (hgammaPos : 0 < gamma) (hgammaLe : gamma ≤ 1)
    (ell b : ℕ) (c : ↥(yurinskiiMultiIndices d ell) → ℝ)
    (x q : Fin d → ℝ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
    let f := yurinskiiSmooth A p eta sigma
    let axis : Fin d → (Fin d → ℝ) := fun j => Pi.single j (1 : ℝ)
    let coordLine : (Fin d → ℝ) → Fin d → ℝ → (Fin d → ℝ) :=
      fun y j s => y + s • axis j
    let D : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun a =>
      (List.ofFn (fun j : Fin d => j)).foldr
        (fun (j : Fin d) (F : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) =>
          iteratedDeriv (a j) (fun s : ℝ => F (coordLine y j s)) 0) f
    let h : ℕ := ell + b
    let C : ℝ := if ell = 0 then 1 else (2 : ℝ) ^ h
    let R : ℝ :=
      ∑ a ∈ (yurinskiiMultiIndices d ell).attach, ∑ u ∈ yurinskiiMultiIndices d b,
        (c a * yurinskiiMonomial u q /
          ((yurinskiiMultiFactorial a.val : ℝ) * (yurinskiiMultiFactorial u : ℝ))) *
          (D (a.val + u) (x + t • q) - D (a.val + u) x)
    |R| ≤ C / (sigma ^ h * Real.rpow eta gamma) *
      (yurinskiiNormTwo q ^ b * Real.rpow (yurinskiiNormP p q) gamma /
        Real.sqrt (b.factorial : ℝ)) *
      Real.sqrt (∑ a ∈ (yurinskiiMultiIndices d ell).attach,
        c a ^ (2 : ℕ) / (yurinskiiMultiFactorial a.val : ℝ)) := by
  /- @proof-region region.target-node.session.7b27e1d7735d2f83 begin -/
  classical
  intro d hd A hA p hp eta sigma heta hsigma gamma hgammaPos hgammaLe ell b c x q t ht
  intro f axis coordLine D h C R
  let g := yurinskiiCutoff A p eta
  let H : ℕ → ℝ → ℝ := fun j s => (-1 : ℝ) ^ j * Real.exp (s ^ (2 : ℕ) / 2) *
    iteratedDeriv j (fun u : ℝ => Real.exp (-(u ^ (2 : ℕ)) / 2)) s
  let HH : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun a z => ∏ j : Fin d, H (a j) (z j)
  let μ := yurinskiiStdGaussian d
  obtain ⟨hg, hgmod, _, _, _, hjet, _⟩ :=
    gaussian_cutoff_jet_eb2c68de d hd A hA p hp eta sigma heta hsigma
  have hD (a : Fin d → ℕ) (y : Fin d → ℝ) :
      D a y = (sigma ^ yurinskiiDegree a)⁻¹ * ∫ z, g (y + sigma • z) * HH a z ∂μ :=
    congrFun (hjet a).symm y
  have horth (a u : Fin d → ℕ) :
      (∫ z, HH a z * HH u z ∂μ) =
        (yurinskiiMultiFactorial a : ℝ) * (if a = u then 1 else 0) :=
    ext_hermite_orthogonality_samworth_and_shah_2026_4e38c0b2 d hd a u
  have hfac (a : Fin d → ℕ) : 0 < (yurinskiiMultiFactorial a : ℝ) := by
    exact_mod_cast (Finset.prod_pos (fun j _ => Nat.factorial_pos (a j)) :
      0 < yurinskiiMultiFactorial a)
  have hdeg {k : ℕ} {a : Fin d → ℕ} (ha : a ∈ yurinskiiMultiIndices d k) :
      yurinskiiDegree a = k := by
    unfold yurinskiiMultiIndices at ha
    exact (Finset.mem_filter.mp ha).2
  have hdegadd (a u : Fin d → ℕ) :
      yurinskiiDegree (a + u) = yurinskiiDegree a + yurinskiiDegree u := by
    simp only [yurinskiiDegree, Pi.add_apply, Finset.sum_add_distrib]
  have hmem {k : ℕ} {a : Fin d → ℕ} (ha : yurinskiiDegree a = k) :
      a ∈ yurinskiiMultiIndices d k := by
    have hj (j : Fin d) : a j ≤ k := by
      rw [← ha]
      exact Finset.single_le_sum (f := a) (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ j)
    unfold yurinskiiMultiIndices
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨fun j => ⟨a j, Nat.lt_succ_of_le (hj j)⟩, Finset.mem_univ _, rfl⟩, ha⟩
  let T := yurinskiiMultiIndices d h
  let coef (a : ↥(yurinskiiMultiIndices d ell)) (u : Fin d → ℕ) : ℝ :=
    c a * yurinskiiMonomial u q /
      ((yurinskiiMultiFactorial a.val : ℝ) * (yurinskiiMultiFactorial u : ℝ))
  let w (θ : Fin d → ℕ) : ℝ :=
    ∑ a ∈ (yurinskiiMultiIndices d ell).attach, ∑ u ∈ yurinskiiMultiIndices d b,
      if a.val + u = θ then coef a u else 0
  let P (z : Fin d → ℝ) : ℝ := ∑ θ ∈ T, w θ * HH θ z
  let G (z : Fin d → ℝ) : ℝ := g ((x + t • q) + sigma • z) - g (x + sigma • z)
  let B := Real.rpow (yurinskiiNormP p q) gamma / Real.rpow eta gamma
  let U := yurinskiiNormTwo q ^ b / Real.sqrt (b.factorial : ℝ)
  let V := ∑ a ∈ (yurinskiiMultiIndices d ell).attach,
    c a ^ (2 : ℕ) / (yurinskiiMultiFactorial a.val : ℝ)
  have hcoeff : (∑ θ ∈ T, (yurinskiiMultiFactorial θ : ℝ) * w θ ^ 2) ≤
      C ^ 2 * U ^ 2 * V := hermite_coefficients_square_bound_374d8c77 d ell b c q
  have hsumdeg (a : ↥(yurinskiiMultiIndices d ell)) (u : Fin d → ℕ)
      (hu : u ∈ yurinskiiMultiIndices d b) : yurinskiiDegree (a.val + u) = h := by
    rw [hdegadd, hdeg a.property, hdeg hu]
  have hgroup (F : (Fin d → ℕ) → ℝ) :
      (∑ θ ∈ T, w θ * F θ) =
        ∑ a ∈ (yurinskiiMultiIndices d ell).attach, ∑ u ∈ yurinskiiMultiIndices d b,
          coef a u * F (a.val + u) := by
    simp only [w, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hm : a.val + u ∈ T := hmem (hsumdeg a u hu)
    calc
      _ = ∑ θ ∈ T, if a.val + u = θ then coef a u * F (a.val + u) else 0 := by
        refine Finset.sum_congr rfl fun θ _ => ?_
        split_ifs with heq
        · rw [heq]
        · simp
      _ = _ := by simp [Finset.sum_ite_eq, hm]
  have hNnon (v : Fin d → ℝ) : 0 ≤ yurinskiiNormP p v := by
    unfold yurinskiiNormP
    split
    · exact norm_nonneg _
    · exact Real.rpow_nonneg (Finset.sum_nonneg fun j _ =>
        Real.rpow_nonneg (abs_nonneg (v j)) _) _
  have hpzero : p ≠ 0 := by
    intro he
    simpa [he] using hp
  have hNzero : yurinskiiNormP p (0 : Fin d → ℝ) = 0 := by
    unfold yurinskiiNormP
    split_ifs with hpTop
    · simp
    · have hpPos := ENNReal.toReal_pos hpzero hpTop
      have hz (j : Fin d) : Real.rpow |(0 : Fin d → ℝ) j| p.toReal = 0 := by
        change Real.rpow |(0 : ℝ)| p.toReal = 0
        rw [abs_zero]
        exact Real.zero_rpow hpPos.ne'
      simp only [hz, Finset.sum_const_zero]
      exact Real.zero_rpow (one_div_pos.mpr hpPos).ne'
  have hNcont : Continuous (yurinskiiNormP p : (Fin d → ℝ) → ℝ) := by
    unfold yurinskiiNormP
    by_cases hpTop : p = ⊤
    · simp only [hpTop, if_true]
      fun_prop
    · simp only [hpTop, if_false]
      apply (Real.continuous_rpow_const (one_div_nonneg.mpr ENNReal.toReal_nonneg)).comp
      have hc : ∀ s : Finset (Fin d), Continuous (fun v : Fin d → ℝ =>
          ∑ j ∈ s, Real.rpow |v j| p.toReal) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa only [Finset.sum_empty] using (continuous_const : Continuous (fun _ : Fin d → ℝ => (0 : ℝ)))
        | insert j s hj ih =>
          simp only [Finset.sum_insert hj]
          exact ((Real.continuous_rpow_const ENNReal.toReal_nonneg).comp
            ((continuous_apply j).abs)).add ih
      exact hc Finset.univ
  have hgcont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro y
    change Filter.Tendsto g (nhds y) (nhds (g y))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hc : Continuous (fun v : Fin d → ℝ => yurinskiiNormP p (v - y) / eta) :=
      (hNcont.comp (continuous_id.sub continuous_const)).div_const eta
    have hlim : Filter.Tendsto (fun v : Fin d → ℝ => yurinskiiNormP p (v - y) / eta)
        (nhds y) (nhds 0) := by
      have hc' := hc.continuousAt (x := y)
      change Filter.Tendsto _ _ (nhds (yurinskiiNormP p (y - y) / eta)) at hc'
      rwa [sub_self, hNzero, zero_div] at hc'
    refine squeeze_zero (fun v => norm_nonneg _) (fun v => ?_) hlim
    have hv := (hgmod y (v - y)).trans (min_le_right _ _)
    rw [show y + (v - y) = v by abel] at hv
    simpa only [Real.norm_eq_abs] using hv
  have hGcont : Continuous G := by
    exact (hgcont.comp (by fun_prop : Continuous (fun z => (x + t • q) + sigma • z))).sub
      (hgcont.comp (by fun_prop : Continuous (fun z => x + sigma • z)))
  have hNsmul : yurinskiiNormP p (t • q) = t * yurinskiiNormP p q := by
    unfold yurinskiiNormP
    by_cases hpTop : p = ⊤
    · simp only [hpTop, if_true, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    · have hr (j : Fin d) : Real.rpow (t * |q j|) p.toReal =
          Real.rpow t p.toReal * Real.rpow |q j| p.toReal :=
        Real.mul_rpow ht.1 (abs_nonneg _)
      simp only [hpTop, if_false, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg ht.1, hr, ← Finset.mul_sum]
      let S : ℝ := ∑ j : Fin d, Real.rpow |q j| p.toReal
      change (t ^ p.toReal * S) ^ (1 / p.toReal) = t * S ^ (1 / p.toReal)
      have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg (q j)) _
      rw [Real.mul_rpow (Real.rpow_nonneg ht.1 _) hS, ← Real.rpow_mul ht.1,
        show p.toReal * (1 / p.toReal) = 1 by field_simp [(ENNReal.toReal_pos hpzero hpTop).ne'],
        Real.rpow_one]
  have hG (z : Fin d → ℝ) : |G z| ≤ B := by
    have hz := hgmod (x + sigma • z) (t • q)
    rw [show x + sigma • z + t • q = (x + t • q) + sigma • z by abel, hNsmul] at hz
    have hn := hNnon q
    have hv : 0 ≤ yurinskiiNormP p q / eta := div_nonneg hn heta.le
    have hle : t * yurinskiiNormP p q / eta ≤ yurinskiiNormP p q / eta :=
      div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hn (sub_nonneg.mpr ht.2)]) heta.le
    calc
      |G z| ≤ min 1 (t * yurinskiiNormP p q / eta) := hz
      _ ≤ min 1 (yurinskiiNormP p q / eta) := min_le_min le_rfl hle
      _ ≤ Real.rpow (yurinskiiNormP p q / eta) gamma := by
        rcases eq_or_lt_of_le hv with he | hpos
        · rw [← he]
          change min (1 : ℝ) 0 ≤ (0 : ℝ) ^ gamma
          rw [Real.zero_rpow hgammaPos.ne']
          exact min_le_right _ _
        · by_cases hsmall : yurinskiiNormP p q / eta ≤ 1
          · exact (min_le_right _ _).trans (by
              simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hsmall hgammaLe)
          · exact (min_le_left _ _).trans (by
              simpa only [Real.one_rpow] using
                Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) (le_of_not_ge hsmall) hgammaPos.le)
      _ = B := Real.div_rpow hn heta.le _
  letI : IsProbabilityMeasure μ := by
    unfold μ yurinskiiStdGaussian
    infer_instance
  have hHcont (k : ℕ) : Continuous (H k) := by
    have hs : ContDiff ℝ (⊤ : WithTop ENat)
        (fun s : ℝ => Real.exp (-(s ^ (2 : ℕ)) / 2)) := by fun_prop
    have hi := hs.continuous_iteratedDeriv k (by simp)
    exact (show Continuous (fun s : ℝ => (-1 : ℝ) ^ k * Real.exp (s ^ (2 : ℕ) / 2)) by
      fun_prop).mul hi
  have hHHcont (a : Fin d → ℕ) : Continuous (HH a) :=
    continuous_finset_prod Finset.univ fun j _ => (hHcont (a j)).comp (continuous_apply j)
  have hHHsq (a : Fin d → ℕ) : Integrable (fun z => HH a z ^ 2) μ := by
    apply Integrable.of_integral_ne_zero
    rw [show (fun z => HH a z ^ 2) = (fun z => HH a z * HH a z) by
      funext z; exact pow_two _ , horth a a, if_pos (Eq.refl a), mul_one]
    exact (hfac a).ne'
  have hHHint (a : Fin d → ℕ) : Integrable (HH a) μ := by
    refine ((hHHsq a).add (integrable_const (1 : ℝ))).mono' (hHHcont a).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    change ‖HH a z‖ ≤ HH a z ^ 2 + 1
    rw [Real.norm_eq_abs]
    rcases le_total 0 (HH a z) with hz | hz
    · rw [abs_of_nonneg hz]
      nlinarith [sq_nonneg (HH a z - 1)]
    · rw [abs_of_nonpos hz]
      nlinarith [sq_nonneg (HH a z + 1)]
  have hHHmul (a u : Fin d → ℕ) : Integrable (fun z => HH a z * HH u z) μ := by
    refine ((hHHsq a).add (hHHsq u)).mono'
      ((hHHcont a).mul (hHHcont u)).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    change ‖HH a z * HH u z‖ ≤ HH a z ^ 2 + HH u z ^ 2
    rw [Real.norm_eq_abs]
    rcases le_total 0 (HH a z * HH u z) with hz | hz
    · rw [abs_of_nonneg hz]
      nlinarith [sq_nonneg (HH a z - HH u z)]
    · rw [abs_of_nonpos hz]
      nlinarith [sq_nonneg (HH a z + HH u z)]
  have hgHH (y : Fin d → ℝ) (a : Fin d → ℕ) :
      Integrable (fun z => g (y + sigma • z) * HH a z) μ := by
    refine (hHHint a).abs.mono' ((hgcont.comp (by fun_prop :
      Continuous (fun z => y + sigma • z))).mul (hHHcont a)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    change ‖g (y + sigma • z) * HH a z‖ ≤ |HH a z|
    have hz : g (y + sigma • z) ∈ Set.Icc (0 : ℝ) 1 := hg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hz.1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hz.2 (abs_nonneg (HH a z))
  have hGHH (a : Fin d → ℕ) : Integrable (fun z => G z * HH a z) μ := by
    simpa only [G, sub_mul] using (hgHH (x + t • q) a).sub (hgHH x a)
  have hR : R = (sigma ^ h)⁻¹ * ∫ z, G z * P z ∂μ := by
    calc
      R = ∑ a ∈ (yurinskiiMultiIndices d ell).attach, ∑ u ∈ yurinskiiMultiIndices d b,
          (sigma ^ h)⁻¹ * (coef a u * ∫ z, G z * HH (a.val + u) z ∂μ) := by
        dsimp only [R]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u hu => ?_
        rw [hD, hD, hsumdeg a u hu, ← mul_sub]
        simp only [G, sub_mul, integral_sub (hgHH (x + t • q) _) (hgHH x _)]
        change coef a u * _ = _
        ring
      _ = (sigma ^ h)⁻¹ * (∑ θ ∈ T, w θ * ∫ z, G z * HH θ z ∂μ) := by
        simp only [Finset.mul_sum, hgroup]
      _ = _ := by
        congr 1
        simp only [P, Finset.mul_sum]
        have he (z : Fin d → ℝ) (θ : Fin d → ℕ) :
            G z * (w θ * HH θ z) = w θ * (G z * HH θ z) := by ring
        simp only [he, integral_finset_sum T (fun θ _ => (hGHH θ).const_mul (w θ)),
          integral_const_mul]
  have hPint : Integrable P μ :=
    integrable_finset_sum T fun a _ => (hHHint a).const_mul (w a)
  have hterm (a u : Fin d → ℕ) :
      Integrable (fun z => (w a * w u) * (HH a z * HH u z)) μ :=
    (hHHmul a u).const_mul (w a * w u)
  have hPexpand (z : Fin d → ℝ) : P z ^ 2 =
      ∑ a ∈ T, ∑ u ∈ T, (w a * w u) * (HH a z * HH u z) := by
    simp only [P, pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => by ring
  have hPsq : Integrable (fun z => P z ^ 2) μ := by
    simpa only [hPexpand] using
      (integrable_finset_sum T fun a _ => integrable_finset_sum T fun u _ => hterm a u)
  have henergy : (∫ z, P z ^ 2 ∂μ) = ∑ a ∈ T, (yurinskiiMultiFactorial a : ℝ) * w a ^ 2 := by
    simp only [hPexpand,
      integral_finset_sum T (fun a _ => integrable_finset_sum T fun u _ => hterm a u),
      integral_finset_sum T (fun u _ => hterm _ u), integral_const_mul, horth]
    refine Finset.sum_congr rfl fun a ha => ?_
    calc
      _ = ∑ u ∈ T, if a = u then (yurinskiiMultiFactorial a : ℝ) * w a ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs with he
        · subst u
          ring
        · simp
      _ = _ := by simp [Finset.sum_ite_eq, ha]
  let m : ℝ := ∫ z, |P z| ∂μ
  have hm : 0 ≤ m := integral_nonneg fun z => abs_nonneg (P z)
  have hm2 : m ^ 2 ≤ ∫ z, P z ^ 2 ∂μ := by
    have hn : 0 ≤ ∫ z, (P z ^ 2 - (2 * m) * |P z| + m ^ 2) ∂μ := by
      apply integral_nonneg
      intro z
      change 0 ≤ P z ^ 2 - (2 * m) * |P z| + m ^ 2
      rcases le_total 0 (P z) with hz | hz
      · rw [abs_of_nonneg hz]
        nlinarith [sq_nonneg (P z - m)]
      · rw [abs_of_nonpos hz]
        nlinarith [sq_nonneg (P z + m)]
    have hf : Integrable (fun z => P z ^ 2 - (2 * m) * |P z|) μ :=
      hPsq.sub (hPint.abs.const_mul (2 * m))
    have hc : Integrable (fun _ : Fin d → ℝ => m ^ 2) μ := integrable_const _
    rw [integral_add hf hc, integral_sub hPsq (hPint.abs.const_mul (2 * m)),
      integral_const_mul, integral_const] at hn
    change 0 ≤ (∫ z, P z ^ 2 ∂μ) - 2 * m * m + μ.real Set.univ • m ^ 2 at hn
    simp at hn
    nlinarith
  have hC : 0 ≤ C := by
    dsimp only [C]
    split <;> positivity
  have hU : 0 ≤ U := by
    dsimp only [U, yurinskiiNormTwo]
    positivity
  have hV : 0 ≤ V := by
    exact Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (hfac _).le
  have hmle : m ≤ C * U * Real.sqrt V := by
    apply (sq_le_sq₀ hm (mul_nonneg (mul_nonneg hC hU) (Real.sqrt_nonneg _))).mp
    calc
      m ^ 2 ≤ ∫ z, P z ^ 2 ∂μ := hm2
      _ ≤ C ^ 2 * U ^ 2 * V := henergy ▸ hcoeff
      _ = (C * U * Real.sqrt V) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hV]
  have hB : 0 ≤ B := div_nonneg (Real.rpow_nonneg (hNnon q) _) (Real.rpow_nonneg heta.le _)
  have hGP : Integrable (fun z => G z * P z) μ := by
    refine (hPint.abs.const_mul B).mono' (hGcont.mul ?_).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    · unfold P
      have hc (s : Finset (Fin d → ℕ)) : Continuous (fun z => ∑ a ∈ s, w a * HH a z) := by
        induction s using Finset.induction_on with
        | empty => simpa only [Finset.sum_empty] using (continuous_const : Continuous (fun _ : Fin d → ℝ => (0 : ℝ)))
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (continuous_const.mul (hHHcont a)).add ih
      exact hc T
    · exact (show ‖G z * P z‖ ≤ B * |P z| by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hG z) (abs_nonneg _))
  have hint : |∫ z, G z * P z ∂μ| ≤ B * m := by
    calc
      _ ≤ ∫ z, ‖G z * P z‖ ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z => G z * P z)
      _ ≤ ∫ z, B * |P z| ∂μ := by
        refine integral_mono hGP.norm (hPint.abs.const_mul B) fun z => ?_
        change ‖G z * P z‖ ≤ B * |P z|
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hG z) (abs_nonneg _)
      _ = B * m := integral_const_mul _ _
  have hs : 0 ≤ (sigma ^ h)⁻¹ := inv_nonneg.mpr (pow_nonneg hsigma.le _)
  calc
    |R| = (sigma ^ h)⁻¹ * |∫ z, G z * P z ∂μ| := by rw [hR, abs_mul, abs_of_nonneg hs]
    _ ≤ (sigma ^ h)⁻¹ * (B * m) := mul_le_mul_of_nonneg_left hint hs
    _ ≤ (sigma ^ h)⁻¹ * (B * (C * U * Real.sqrt V)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmle hB) hs
    _ = _ := by dsimp only [B, U, V]; ring
  /- @proof-region region.target-node.session.7b27e1d7735d2f83 end -/

end Statlib.Imported

