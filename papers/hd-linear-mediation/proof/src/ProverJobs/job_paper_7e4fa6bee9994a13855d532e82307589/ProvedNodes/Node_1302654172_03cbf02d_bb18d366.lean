import Lean
import ProverJobs.job_paper_7e4fa6bee9994a13855d532e82307589.Vocabulary
import ProverJobs.job_paper_7e4fa6bee9994a13855d532e82307589.Base
import ProverJobs.job_paper_7e4fa6bee9994a13855d532e82307589.ProvedNodes.Node_932413724_7e165a00_8ae8c99f

namespace PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianWishartD2 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianWishartD2))
open _root_.PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.Statlib.Imported.GaussianWishartD2

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem finite_radial_center_03cbf02d : ∀ (kappa : ℝ) (hkappa : 0 < kappa),
    (∀ (p n : ℕ), 0 < p → 0 < n →
      let a : ℝ := (p : ℝ) / (n : ℝ)
      let nu := GaussianWishartD2.radialLaw p
      let F := GaussianWishartD2.finiteF1 p n kappa
      let w0 := (kappa * F)⁻¹ - 1
      (∀ x : ℝ,
        (0 < x ∧ x < kappa⁻¹ ∧
          x⁻¹ = kappa + (∫ y : ℝ, y / (1 + a * x * y) ∂nu)) ↔ x = F) ∧
      (∀ (u w : ℝ),
        (0 < u ∧ 0 < w ∧ kappa * u = a / (1 + w) ∧
          kappa * w = (∫ y : ℝ, y / (1 + u * y) ∂nu)) ↔
          (u, w) = (a * F, w0)) ∧
      F = (kappa * (1 + w0))⁻¹) ∧
    (∀ c : ℝ, 0 < c →
      let f := GaussianWishartD2.f1 kappa c
      (∀ x : ℝ, (0 < x ∧ kappa * x + x / (1 + c * x) = 1) ↔ x = f) ∧
      (∀ (pSeq nSeq : ℕ → ℕ),
        (∀ j : ℕ, 0 < pSeq j) → (∀ j : ℕ, 0 < nSeq j) →
        Tendsto pSeq atTop atTop →
        Tendsto (fun j : ℕ => (pSeq j : ℝ) / (nSeq j : ℝ)) atTop (𝓝 c) →
        Tendsto (fun j : ℕ => GaussianWishartD2.finiteF1 (pSeq j) (nSeq j) kappa)
          atTop (𝓝 f))) := by
  /- @proof-region region.target-node.session.51950dd104889c15 begin -/
  intro kappa hkappa
  have hkap : kappa ≠ 0 := ne_of_gt hkappa
  have hprob (p : ℕ) (hp : 0 < p) : IsProbabilityMeasure (radialLaw p) := by
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    letI := isProbabilityMeasure_gammaMeasure (show 0 < (p : ℝ) / 2 by positivity)
      (show 0 < (1 : ℝ) / 2 by norm_num)
    unfold radialLaw
    apply Measure.isProbabilityMeasure_map
    fun_prop
  have hmom (p : ℕ) (hp : 0 < p) :
      (∀ᵐ y : ℝ ∂radialLaw p, 0 < y) ∧
      Integrable (fun y : ℝ => y) (radialLaw p) ∧
      Integrable (fun y : ℝ => y ^ 2) (radialLaw p) ∧
      (∫ y : ℝ, y ∂radialLaw p) = (p : ℝ) / Real.sqrt ((p : ℝ) ^ 2 + 2 * p) ∧
      (∫ y : ℝ, y ^ 2 ∂radialLaw p) = 1 := by
    let μ := Measure.pi (fun _ : Fin p => gaussianReal 0 1)
    have hi : iIndepFun (fun (i : Fin p) (z : Fin p → ℝ) => z i) μ := by
      exact iIndepFun_pi (X := fun _ (t : ℝ) => t) (fun _ => measurable_id.aemeasurable)
    have hl (i : Fin p) : Measure.map (fun z : Fin p → ℝ => z i) μ = gaussianReal 0 1 := by
      change Measure.map (Function.eval i) (Measure.pi (fun _ : Fin p => gaussianReal 0 1)) = _
      rw [Measure.pi_map_eval]
      simp
    obtain ⟨_, _, _, hs, h1, h2, hm1, hm2, _⟩ :=
      gaussian_polar_law_7e165a00 μ p hp id measurable_id hi hl
    letI := hprob p hp
    have hae : ∀ᵐ y : ℝ ∂radialLaw p, y ∈ Set.Ioi (0 : ℝ) := by
      apply (ae_mem_iff_measure_eq measurableSet_Ioi.nullMeasurableSet).2
      simpa using hs
    exact ⟨hae, h1, h2, hm1, hm2⟩
  let G (a x y : ℝ) := x * y / (1 + a * x * y)
  let H (p : ℕ) (a x : ℝ) := kappa * x + (∫ y : ℝ, G a x y ∂radialLaw p) - 1
  have hd (a x y : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      1 ≤ 1 + a * x * y := by linarith [mul_nonneg (mul_nonneg ha hx) hy]
  have hiG (p : ℕ) (hp : 0 < p) (a x : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) :
      Integrable (G a x) (radialLaw p) := by
    obtain ⟨hy, hi, _, _, _⟩ := hmom p hp
    apply (hi.const_mul x).mono'
    · apply Measurable.aestronglyMeasurable
      dsimp [G]
      fun_prop
    · filter_upwards [hy] with y hy
      dsimp [G]
      have hd' := hd a x y ha hx hy.le
      rw [abs_of_nonneg (div_nonneg (mul_nonneg hx hy.le) (show 0 ≤ 1 + a * x * y by linarith))]
      exact div_le_self (mul_nonneg hx hy.le) hd'
  have hdiff (a x s y : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hs : 0 ≤ s) (hy : 0 ≤ y) :
      G a x y - G a s y = (x - s) * y / ((1 + a * x * y) * (1 + a * s * y)) := by
    have hdx := hd a x y ha hx hy
    have hds := hd a s y ha hs hy
    dsimp [G]
    field_simp [show 1 + a * x * y ≠ 0 by linarith, show 1 + a * s * y ≠ 0 by linarith]
    <;> ring
  have hslope (p : ℕ) (hp : 0 < p) (a x s : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s) (hsx : s ≤ x) :
      kappa * (x - s) ≤ H p a x - H p a s := by
    have hx := hs.trans hsx
    have hz : 0 ≤ ∫ y : ℝ, (G a x y - G a s y) ∂radialLaw p := by
      apply integral_nonneg_of_ae
      filter_upwards [(hmom p hp).1] with y hy
      change 0 ≤ G a x y - G a s y
      rw [hdiff a x s y ha hx hs hy.le]
      apply div_nonneg (mul_nonneg (sub_nonneg.mpr hsx) hy.le)
      exact mul_nonneg (by linarith [hd a x y ha hx hy.le]) (by linarith [hd a s y ha hs hy.le])
    rw [integral_sub (hiG p hp a x ha hx) (hiG p hp a s ha hs)] at hz
    dsimp [H]
    linarith
  have habsG (p : ℕ) (hp : 0 < p) (a x s : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hs : 0 ≤ s) :
      |(∫ y : ℝ, G a x y ∂radialLaw p) - (∫ y : ℝ, G a s y ∂radialLaw p)| ≤
        |x - s| * (∫ y : ℝ, y ∂radialLaw p) := by
    obtain ⟨hy, hi, _, _, _⟩ := hmom p hp
    have ix := hiG p hp a x ha hx
    have is := hiG p hp a s ha hs
    rw [← integral_sub ix is, ← integral_const_mul]
    calc
      _ ≤ ∫ y : ℝ, ‖G a x y - G a s y‖ ∂radialLaw p := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := radialLaw p) (fun y => G a x y - G a s y))
      _ ≤ _ := by
        apply integral_mono_ae (ix.sub is).norm (hi.const_mul |x - s|)
        filter_upwards [hy] with y hy
        change ‖G a x y - G a s y‖ ≤ |x - s| * y
        have hden : 1 ≤ (1 + a * x * y) * (1 + a * s * y) := by
          simpa using mul_le_mul (hd a x y ha hx hy.le) (hd a s y ha hs hy.le)
            (show (0 : ℝ) ≤ 1 by norm_num) (show 0 ≤ 1 + a * x * y by linarith [hd a x y ha hx hy.le])
        rw [Real.norm_eq_abs, hdiff a x s y ha hx hs hy.le, abs_div, abs_mul,
          abs_of_pos hy, abs_of_nonneg (show 0 ≤ (1 + a * x * y) * (1 + a * s * y) by linarith)]
        exact div_le_self (mul_nonneg (abs_nonneg _) hy.le) hden
  have hcont (p : ℕ) (hp : 0 < p) (a : ℝ) (ha : 0 ≤ a) :
      ContinuousOn (H p a) (Set.Icc 0 kappa⁻¹) := by
    have hI : 0 ≤ ∫ y : ℝ, y ∂radialLaw p :=
      integral_nonneg_of_ae ((hmom p hp).1.mono fun _ hy => hy.le)
    let K : NNReal := ⟨kappa + (∫ y : ℝ, y ∂radialLaw p), add_nonneg hkappa.le hI⟩
    apply LipschitzOnWith.continuousOn (K := K)
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx s hs
    rw [Real.dist_eq, Real.dist_eq]
    change |kappa * x + (∫ y : ℝ, G a x y ∂radialLaw p) - 1 -
      (kappa * s + (∫ y : ℝ, G a s y ∂radialLaw p) - 1)| ≤ _
    rw [show kappa * x + (∫ y : ℝ, G a x y ∂radialLaw p) - 1 -
        (kappa * s + (∫ y : ℝ, G a s y ∂radialLaw p) - 1) =
        kappa * (x - s) + ((∫ y : ℝ, G a x y ∂radialLaw p) -
          (∫ y : ℝ, G a s y ∂radialLaw p)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hkappa]
    dsimp [K]
    linarith [habsG p hp a x s ha hx.1 hs.1]
  have hrec (p : ℕ) (a x : ℝ) (hx : 0 < x) : H p a x = 0 ↔
      x⁻¹ = kappa + (∫ y : ℝ, y / (1 + a * x * y) ∂radialLaw p) := by
    have hG : G a x = fun y => x * (y / (1 + a * x * y)) := by
      funext y
      dsimp [G]
      ring
    dsimp [H]
    rw [hG, integral_const_mul, inv_eq_one_div, div_eq_iff (ne_of_gt hx)]
    constructor <;> intro h <;> linarith [show (kappa + (∫ y : ℝ, y / (1 + a * x * y) ∂radialLaw p)) * x =
      kappa * x + x * (∫ y : ℝ, y / (1 + a * x * y) ∂radialLaw p) by ring]
  have hfinite (p n : ℕ) (hp : 0 < p) (hn : 0 < n) :
      ∀ x : ℝ, (0 < x ∧ x < kappa⁻¹ ∧ H p ((p : ℝ) / (n : ℝ)) x = 0) ↔
        x = finiteF1 p n kappa := by
    let a := (p : ℝ) / (n : ℝ)
    change ∀ x : ℝ, (0 < x ∧ x < kappa⁻¹ ∧ H p a x = 0) ↔ _
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hb : 0 < kappa⁻¹ := by positivity
    have h0 : H p a 0 = -1 := by simp [H, G]
    have hB : 0 < H p a kappa⁻¹ := by
      letI := hprob p hp
      have hpos : ∀ᵐ y : ℝ ∂radialLaw p, 0 < G a kappa⁻¹ y := by
        filter_upwards [(hmom p hp).1] with y hy
        have hh := hd a kappa⁻¹ y ha hb.le hy.le
        exact div_pos (mul_pos hb hy) (by linarith)
      have hsup : 0 < radialLaw p (Function.support (G a kappa⁻¹)) := by
        have he : radialLaw p ((Function.support (G a kappa⁻¹))ᶜ) = 0 := by
          have hh : ∀ᵐ y : ℝ ∂radialLaw p, y ∈ Function.support (G a kappa⁻¹) :=
            hpos.mono fun _ h => ne_of_gt h
          exact ae_iff.mp hh
        have hm : MeasurableSet (Function.support (G a kappa⁻¹)) := by
          have hm' : Measurable (G a kappa⁻¹) := by dsimp [G]; fun_prop
          change MeasurableSet ((G a kappa⁻¹) ⁻¹' ({0}ᶜ : Set ℝ))
          exact hm' (measurableSet_singleton 0).compl
        have heq := measure_add_measure_compl (μ := radialLaw p) hm
        rw [he, add_zero] at heq
        rw [heq]
        simp
      have hi := (integral_pos_iff_support_of_nonneg_ae
        (hpos.mono fun _ h => h.le) (hiG p hp a kappa⁻¹ ha hb.le)).2 hsup
      simpa [H, mul_inv_cancel₀ hkap] using hi
    have hz : (0 : ℝ) ∈ Set.Icc (H p a 0) (H p a kappa⁻¹) := ⟨by rw [h0]; norm_num, hB.le⟩
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hb.le (hcont p hp a ha) hz
    have hrp : 0 < r := by
      refine lt_of_le_of_ne hr.1 (fun he => ?_)
      rw [← he, h0] at hr0
      norm_num at hr0
    have hrb : r < kappa⁻¹ := by
      refine lt_of_le_of_ne hr.2 (fun he => ?_)
      rw [← he, hr0] at hB
      exact (lt_irrefl _ hB)
    have hu (x : ℝ) (hx : 0 ≤ x) (hx0 : H p a x = 0) : x = r := by
      rcases le_total r x with h | h
      · have hs := hslope p hp a x r ha hrp.le h
        rw [hx0, hr0, sub_self] at hs
        by_contra hn
        exact (not_lt_of_ge hs) (mul_pos hkappa (sub_pos.mpr (lt_of_le_of_ne h (Ne.symm hn))))
      · have hs := hslope p hp a r x ha hx h
        rw [hx0, hr0, sub_self] at hs
        by_contra hn
        exact (not_lt_of_ge hs) (mul_pos hkappa (sub_pos.mpr (lt_of_le_of_ne h hn)))
    have hset : {x : ℝ | 0 < x ∧ x < kappa⁻¹ ∧
        x⁻¹ = kappa + (∫ y : ℝ, y / (1 + a * x * y) ∂radialLaw p)} = {r} := by
      ext x
      change (0 < x ∧ x < kappa⁻¹ ∧ _) ↔ x = r
      constructor
      · rintro ⟨hx, _, hh⟩
        exact hu x hx.le ((hrec p a x hx).2 hh)
      · intro he
        subst x
        exact ⟨hrp, hrb, (hrec p a r hrp).1 hr0⟩
    have hF : finiteF1 p n kappa = r := by
      unfold finiteF1
      change sInf {x : ℝ | 0 < x ∧ x < kappa⁻¹ ∧
        x⁻¹ = kappa + (∫ y : ℝ, y / (1 + a * x * y) ∂radialLaw p)} = r
      rw [hset, csInf_singleton]
    intro x
    rw [hF]
    exact ⟨fun h => hu x h.1.le h.2.2, by intro he; subst x; exact ⟨hrp, hrb, hr0⟩⟩
  have hfirst (p n : ℕ) (hp : 0 < p) (hn : 0 < n) :
      let a : ℝ := (p : ℝ) / (n : ℝ)
      let nu := radialLaw p
      let F := finiteF1 p n kappa
      let w0 := (kappa * F)⁻¹ - 1
      (∀ x : ℝ, (0 < x ∧ x < kappa⁻¹ ∧
        x⁻¹ = kappa + (∫ y : ℝ, y / (1 + a * x * y) ∂nu)) ↔ x = F) ∧
      (∀ (u w : ℝ), (0 < u ∧ 0 < w ∧ kappa * u = a / (1 + w) ∧
        kappa * w = (∫ y : ℝ, y / (1 + u * y) ∂nu)) ↔ (u, w) = (a * F, w0)) ∧
      F = (kappa * (1 + w0))⁻¹ := by
    dsimp only
    let a := (p : ℝ) / (n : ℝ)
    let F := finiteF1 p n kappa
    let w0 := (kappa * F)⁻¹ - 1
    let J (u : ℝ) := ∫ y : ℝ, y / (1 + u * y) ∂radialLaw p
    change (∀ x : ℝ, (0 < x ∧ x < kappa⁻¹ ∧ x⁻¹ = kappa + J (a * x)) ↔ x = F) ∧
      (∀ u w : ℝ, (0 < u ∧ 0 < w ∧ kappa * u = a / (1 + w) ∧
        kappa * w = J u) ↔ (u, w) = (a * F, w0)) ∧ F = (kappa * (1 + w0))⁻¹
    have ha : 0 < a := by
      have hp' : (0 : ℝ) < p := by exact_mod_cast hp
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      dsimp [a]
      positivity
    have hroot (x : ℝ) : (0 < x ∧ x < kappa⁻¹ ∧ x⁻¹ = kappa + J (a * x)) ↔ x = F := by
      rw [← hfinite p n hp hn x]
      constructor
      · rintro ⟨hx, hb, he⟩
        exact ⟨hx, hb, (hrec p a x hx).2 he⟩
      · rintro ⟨hx, hb, he⟩
        exact ⟨hx, hb, (hrec p a x hx).1 he⟩
    obtain ⟨hF, hFb, hFe⟩ := (hroot F).2 rfl
    have hFne := ne_of_gt hF
    have hinvw (x : ℝ) (hx : x ≠ 0) : kappa * ((kappa * x)⁻¹ - 1) = x⁻¹ - kappa := by
      field_simp
    have hw0 : 0 < w0 := by
      have hh := (inv_lt_inv₀ (show 0 < kappa⁻¹ by positivity) hF).2 hFb
      rw [inv_inv] at hh
      have he := hinvw F hFne
      change kappa * w0 = F⁻¹ - kappa at he
      by_contra hnw
      have hw := mul_nonpos_of_nonneg_of_nonpos hkappa.le (le_of_not_gt hnw)
      linarith
    have hwId : 1 + w0 = (kappa * F)⁻¹ := by dsimp [w0]; ring
    have hFid : F = (kappa * (1 + w0))⁻¹ := by
      rw [hwId]
      field_simp
    refine ⟨hroot, ?_, hFid⟩
    intro u w
    constructor
    · rintro ⟨hu, hw, huEq, hwEq⟩
      let x := (kappa * (1 + w))⁻¹
      have hwne : 1 + w ≠ 0 := by positivity
      have hx : 0 < x := by dsimp [x]; positivity
      have hb : x < kappa⁻¹ := (inv_lt_inv₀ (by positivity) hkappa).2 (by nlinarith)
      have huu : u = a * x := by
        apply (mul_left_cancel₀ hkap)
        rw [huEq]
        dsimp [x]
        field_simp
      have hxe : x⁻¹ = kappa + J (a * x) := by
        rw [← huu, ← hwEq]
        dsimp [x]
        rw [inv_inv]
        ring
      have hxf := (hroot x).1 ⟨hx, hb, hxe⟩
      have hww : w = w0 := by
        apply mul_left_cancel₀ hkap
        calc
          kappa * w = J u := hwEq
          _ = J (a * F) := by rw [huu, hxf]
          _ = F⁻¹ - kappa := by linarith [hFe]
          _ = kappa * w0 := (hinvw F hFne).symm
      rw [huu, hxf, hww]
    · intro h
      have hu : u = a * F := congrArg Prod.fst h
      have hw : w = w0 := congrArg Prod.snd h
      subst u
      subst w
      refine ⟨mul_pos ha hF, hw0, ?_, ?_⟩
      · rw [hwId]
        field_simp
      · calc
          kappa * w0 = F⁻¹ - kappa := hinvw F hFne
          _ = J (a * F) := by linarith [hFe]
  refine ⟨hfirst, ?_⟩
  intro c hc
  let f := f1 kappa c
  change (∀ x : ℝ, (0 < x ∧ kappa * x + x / (1 + c * x) = 1) ↔ x = f) ∧ _
  let b := 1 - c + kappa
  let D := b ^ 2 + 4 * c * kappa
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hbD : b ^ 2 < D := by dsimp [D]; linarith [mul_pos hc hkappa]
  have hbs : b < Real.sqrt D := by
    have ht := Real.sqrt_lt_sqrt (sq_nonneg b) hbD
    rw [Real.sqrt_sq_eq_abs] at ht
    exact (le_abs_self b).trans_lt ht
  have hfForm : f = (-b + Real.sqrt D) / (2 * c * kappa) := rfl
  have hf : 0 < f := by
    rw [hfForm]
    exact div_pos (by linarith) (by positivity)
  have hpoly : c * kappa * f ^ 2 + b * f - 1 = 0 := by
    have hcf : 2 * c * kappa * f = -b + Real.sqrt D := by
      rw [hfForm]
      field_simp
    have hlin : Real.sqrt D = b + 2 * c * kappa * f := by linarith
    have hh := Real.sq_sqrt hD
    rw [hlin] at hh
    change (b + 2 * c * kappa * f) ^ 2 = b ^ 2 + 4 * c * kappa at hh
    have hmul : (4 * c * kappa) * (c * kappa * f ^ 2 + b * f - 1) = 0 := by
      calc
        _ = (b + 2 * c * kappa * f) ^ 2 - (b ^ 2 + 4 * c * kappa) := by ring
        _ = 0 := sub_eq_zero.mpr hh
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hfEq : kappa * f + f / (1 + c * f) = 1 := by
    have hden : 1 + c * f ≠ 0 := by positivity
    apply (mul_left_cancel₀ hden)
    field_simp
    dsimp [b] at hpoly
    linarith only [hpoly, show (1 + c * f) * (kappa * f) + f - (1 + c * f) =
      c * kappa * f ^ 2 + (1 - c + kappa) * f - 1 by ring]
  have huniq (x : ℝ) (hx : 0 < x) (hxe : kappa * x + x / (1 + c * x) = 1) : x = f := by
    have hdX : 0 < 1 + c * x := by positivity
    have hdF : 0 < 1 + c * f := by positivity
    have hdiff' : x / (1 + c * x) - f / (1 + c * f) =
        (x - f) / ((1 + c * x) * (1 + c * f)) := by
      field_simp
      ring
    have he : kappa * (x - f) + (x - f) / ((1 + c * x) * (1 + c * f)) = 0 := by
      rw [← hdiff']
      linarith
    have hfact : (x - f) * (kappa + ((1 + c * x) * (1 + c * f))⁻¹) = 0 := by
      rw [mul_add, ← div_eq_mul_inv]
      simpa only [mul_comm kappa (x - f)] using he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right (by positivity))
  refine ⟨fun x => ⟨fun h => huniq x h.1 h.2, by intro he; subst x; exact ⟨hf, hfEq⟩⟩, ?_⟩
  intro pSeq nSeq hpSeq hnSeq hpTop haLim
  let a (j : ℕ) : ℝ := (pSeq j : ℝ) / (nSeq j : ℝ)
  let q (p : ℕ) := ∫ y : ℝ, |y - 1| ∂radialLaw p
  let m (p : ℕ) := (p : ℝ) / Real.sqrt ((p : ℝ) ^ 2 + 2 * p)
  have hq (p : ℕ) (hp : 0 < p) : 0 ≤ q p ∧ q p ≤ Real.sqrt (2 - 2 * m p) := by
    letI := hprob p hp
    obtain ⟨_, hi, hi₂, hm₁, hm₂⟩ := hmom p hp
    have hiabs : Integrable (fun y : ℝ => |y - 1|) (radialLaw p) :=
      (hi.sub (integrable_const 1)).norm
    have h0 : 0 ≤ q p := integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    have hisq : Integrable (fun y : ℝ => y ^ 2 - 2 * y + 1) (radialLaw p) :=
      (hi₂.sub (hi.const_mul 2)).add (integrable_const 1)
    have hvar : (∫ y : ℝ, y ^ 2 - 2 * y + 1 ∂radialLaw p) = 2 - 2 * m p := by
      have hA : (∫ y : ℝ, (y ^ 2 - 2 * y) + 1 ∂radialLaw p) =
          (∫ y : ℝ, y ^ 2 - 2 * y ∂radialLaw p) + ∫ _ : ℝ, (1 : ℝ) ∂radialLaw p :=
        integral_add (hi₂.sub (hi.const_mul 2)) (integrable_const 1)
      have hS : (∫ y : ℝ, y ^ 2 - 2 * y ∂radialLaw p) =
          (∫ y : ℝ, y ^ 2 ∂radialLaw p) - ∫ y : ℝ, 2 * y ∂radialLaw p :=
        integral_sub hi₂ (hi.const_mul 2)
      rw [hA, hS, integral_const_mul, hm₁, hm₂]
      simp [m] <;> ring
    have hvar0 : 0 ≤ 2 - 2 * m p := by
      rw [← hvar]
      apply integral_nonneg_of_ae
      exact Filter.Eventually.of_forall fun y => by
        change 0 ≤ y ^ 2 - 2 * y + 1
        nlinarith only [sq_nonneg (y - 1)]
    have hcs : 0 ≤ ∫ y : ℝ, (y ^ 2 - 2 * y + 1) - (2 * q p) * |y - 1| + (q p) ^ 2 ∂radialLaw p := by
      apply integral_nonneg_of_ae
      exact Filter.Eventually.of_forall fun y => by
        change 0 ≤ (y ^ 2 - 2 * y + 1) - (2 * q p) * |y - 1| + (q p) ^ 2
        by_cases hy : 0 ≤ y - 1
        · rw [abs_of_nonneg hy]
          nlinarith [sq_nonneg (y - 1 - q p)]
        · rw [abs_of_nonpos (le_of_not_ge hy)]
          nlinarith [sq_nonneg (-(y - 1) - q p)]
    have hA : (∫ y : ℝ, (y ^ 2 - 2 * y + 1) - (2 * q p) * |y - 1| + (q p) ^ 2 ∂radialLaw p) =
        (∫ y : ℝ, (y ^ 2 - 2 * y + 1) - (2 * q p) * |y - 1| ∂radialLaw p) +
          ∫ _ : ℝ, (q p) ^ 2 ∂radialLaw p :=
      integral_add (hisq.sub (hiabs.const_mul (2 * q p))) (integrable_const _)
    have hS : (∫ y : ℝ, (y ^ 2 - 2 * y + 1) - (2 * q p) * |y - 1| ∂radialLaw p) =
        (∫ y : ℝ, y ^ 2 - 2 * y + 1 ∂radialLaw p) - ∫ y : ℝ, (2 * q p) * |y - 1| ∂radialLaw p :=
      integral_sub hisq (hiabs.const_mul (2 * q p))
    rw [hA, hS, integral_const_mul, hvar] at hcs
    change 0 ≤ 2 - 2 * m p - (2 * q p) * q p + ∫ _ : ℝ, (q p) ^ 2 ∂radialLaw p at hcs
    simp at hcs
    exact ⟨h0, (Real.le_sqrt h0 hvar0).2 (by linarith only [hcs, show (2 * q p) * q p = 2 * (q p) ^ 2 by ring])⟩
  have hmLim : Tendsto (fun j => m (pSeq j)) atTop (𝓝 1) := by
    have hcast : Tendsto (fun j : ℕ => (pSeq j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hpTop
    have hinv : Tendsto (fun j : ℕ => (pSeq j : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hcast
    have hnorm : Tendsto (fun j : ℕ => 1 + 2 * (pSeq j : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul 2)
    have hh : Tendsto (fun j : ℕ => 1 / Real.sqrt (1 + 2 * (pSeq j : ℝ)⁻¹)) atTop (𝓝 1) := by
      have hden : Real.sqrt (1 : ℝ) ≠ 0 := by simp
      have ht := (tendsto_const_nhds (x := (1 : ℝ))).div hnorm.sqrt hden
      change Tendsto (fun j : ℕ => 1 / Real.sqrt (1 + 2 * (pSeq j : ℝ)⁻¹)) atTop
        (𝓝 (1 / Real.sqrt 1)) at ht
      simpa only [Real.sqrt_one, div_one] using ht
    apply hh.congr
    intro j
    have hp : 0 < (pSeq j : ℝ) := by exact_mod_cast hpSeq j
    have hnz := ne_of_gt hp
    have he : (pSeq j : ℝ) ^ 2 + 2 * pSeq j = (pSeq j : ℝ) ^ 2 * (1 + 2 * (pSeq j : ℝ)⁻¹) := by
      field_simp <;> ring
    dsimp [m]
    rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos hp]
    have hd' : Real.sqrt (1 + 2 * (pSeq j : ℝ)⁻¹) ≠ 0 := by positivity
    field_simp
  have hqLim : Tendsto (fun j => q (pSeq j)) atTop (𝓝 0) := by
    apply squeeze_zero (fun j => (hq _ (hpSeq j)).1) (fun j => (hq _ (hpSeq j)).2)
    have hh : Tendsto (fun j => 2 - 2 * m (pSeq j)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub (hmLim.const_mul 2)
    simpa using hh.sqrt
  have ha0 (j : ℕ) : 0 ≤ a j := by dsimp [a]; positivity
  let E (j : ℕ) := (∫ y : ℝ, G (a j) f y ∂radialLaw (pSeq j)) - G (a j) f 1
  have hE (j : ℕ) : |E j| ≤ f * q (pSeq j) := by
    letI := hprob (pSeq j) (hpSeq j)
    have hi := hiG (pSeq j) (hpSeq j) (a j) f (ha0 j) hf.le
    have hconst := integrable_const (μ := radialLaw (pSeq j)) (G (a j) f 1)
    have hiabs : Integrable (fun y : ℝ => |y - 1|) (radialLaw (pSeq j)) :=
      (((hmom (pSeq j) (hpSeq j)).2.1).sub (integrable_const 1)).norm
    have hEq : (∫ y : ℝ, G (a j) f y - G (a j) f 1 ∂radialLaw (pSeq j)) = E j := by
      rw [integral_sub hi hconst]
      simp [E]
    change |E j| ≤ f * (∫ y : ℝ, |y - 1| ∂radialLaw (pSeq j))
    rw [← hEq, ← integral_const_mul]
    calc
      _ ≤ ∫ y : ℝ, ‖G (a j) f y - G (a j) f 1‖ ∂radialLaw (pSeq j) := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := radialLaw (pSeq j)) (fun y => G (a j) f y - G (a j) f 1))
      _ ≤ _ := by
        apply integral_mono_ae (hi.sub hconst).norm (hiabs.const_mul f)
        filter_upwards [(hmom (pSeq j) (hpSeq j)).1] with y hy
        change ‖G (a j) f y - G (a j) f 1‖ ≤ f * |y - 1|
        have hdy := hd (a j) f y (ha0 j) hf.le hy.le
        have hd1 : 1 ≤ 1 + a j * f := by linarith [mul_nonneg (ha0 j) hf.le]
        have hden : 1 ≤ (1 + a j * f * y) * (1 + a j * f) := by
          simpa using mul_le_mul hdy hd1 (show (0 : ℝ) ≤ 1 by norm_num)
            (show 0 ≤ 1 + a j * f * y by linarith)
        have hdiff' : G (a j) f y - G (a j) f 1 =
            f * (y - 1) / ((1 + a j * f * y) * (1 + a j * f)) := by
          have ht := hdiff (a j * f) y 1 1 (mul_nonneg (ha0 j) hf.le) hy.le
            (by norm_num) (by norm_num)
          have ht' := congrArg (fun t : ℝ => f * t) ht
          simpa only [G, mul_one, mul_sub, ← mul_div_assoc] using ht'
        rw [Real.norm_eq_abs, hdiff', abs_div, abs_mul, abs_of_pos hf,
          abs_of_nonneg (show 0 ≤ (1 + a j * f * y) * (1 + a j * f) by linarith)]
        exact div_le_self (mul_nonneg hf.le (abs_nonneg _)) hden
  have hELim : Tendsto E atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    simp only [sub_zero, Real.norm_eq_abs]
    apply squeeze_zero (fun j => abs_nonneg _) hE
    simpa using hqLim.const_mul f
  have hGLim : Tendsto (fun j => G (a j) f 1) atTop (𝓝 (f / (1 + c * f))) := by
    have hA : Tendsto a atTop (𝓝 c) := haLim
    have hD' : Tendsto (fun j => 1 + a j * f) atTop (𝓝 (1 + c * f)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add (hA.mul (tendsto_const_nhds (x := f)))
    have ht := (tendsto_const_nhds (x := f)).div hD' (show 1 + c * f ≠ 0 by positivity)
    change Tendsto (fun j => f / (1 + a j * f)) atTop (𝓝 (f / (1 + c * f))) at ht
    simpa [G] using ht
  have hHLim : Tendsto (fun j => H (pSeq j) (a j) f) atTop (𝓝 0) := by
    have ht := hELim.add (hGLim.sub (tendsto_const_nhds (x := 1 - kappa * f)))
    have hz : 0 + (f / (1 + c * f) - (1 - kappa * f)) = 0 := by linarith [hfEq]
    rw [hz] at ht
    apply ht.congr
    intro j
    dsimp [E, H]
    ring
  let F (j : ℕ) := finiteF1 (pSeq j) (nSeq j) kappa
  change Tendsto F atTop (𝓝 f)
  have hbound (j : ℕ) : |F j - f| ≤ |H (pSeq j) (a j) f| / kappa := by
    obtain ⟨hF, _, hF0⟩ := (hfinite (pSeq j) (nSeq j) (hpSeq j) (hnSeq j) (F j)).2 rfl
    change H (pSeq j) (a j) (F j) = 0 at hF0
    apply (le_div_iff₀ hkappa).2
    rcases le_total f (F j) with h | h
    · have hs := hslope (pSeq j) (hpSeq j) (a j) (F j) f (ha0 j) hf.le h
      rw [hF0, zero_sub] at hs
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [neg_le_abs (H (pSeq j) (a j) f)]
    · have hs := hslope (pSeq j) (hpSeq j) (a j) f (F j) (ha0 j) hF.le h
      rw [hF0, sub_zero] at hs
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [le_abs_self (H (pSeq j) (a j) f)]
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simp only [Real.norm_eq_abs]
  apply squeeze_zero (fun j => abs_nonneg _) hbound
  simpa using hHLim.abs.div_const kappa
  /- @proof-region region.target-node.session.51950dd104889c15 end -/

end

end Statlib.Imported

