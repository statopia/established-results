import Lean
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Vocabulary
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Base
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.ProvedNodes.Node_3560602273_31715d19_129d5fe7

namespace PaperProofTasks.job_40774991_8031_4d53_b4c5_0158325368a5
open MeasureTheory ProbabilityTheory
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_40774991_8031_4d53_b4c5_0158325368a5.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem clean_comparison_moments_f4e6798a : ∀ {A : Type*} [MeasurableSpace A]
    (PX : Measure A) [IsProbabilityMeasure PX]
    (F : Set (A → ℝ))
    (hF : ∀ f : A → ℝ, f ∈ F → Measurable f ∧ MemLp f 2 PX)
    (L sigma : ℝ) (hL : 0 < L) (hSigma : 0 < sigma)
    (hBernstein : T311Bernstein PX F L)
    (P : Measure (A × ℝ)) (hNoise : T311NoiseLaw PX sigma P)
    (fStar f g : A → ℝ) (hStarMem : fStar ∈ F) (hf : f ∈ F) (hg : g ∈ F)
    (C delta : ℝ) (hC : 3 ≤ C) (hDelta : 0 < delta)
    (hNear : t311Dist PX g fStar ≤ delta)
    (hSep : C * delta ≤ t311Dist PX f g),
    let D := t311Dist PX
    let Y : A × ℝ → ℝ := fun z => fStar z.1 + z.2
    let Z : A × ℝ → ℝ := fun z =>
      ((Y z - f z.1) ^ (2 : ℕ) - (Y z - g z.1) ^ (2 : ℕ)) / D f g
    MemLp Z 2 P ∧
      (∫ z, Z z ∂P) = (D f fStar ^ (2 : ℕ) - D g fStar ^ (2 : ℕ)) / D f g ∧
      ProbabilityTheory.variance Z P ≤ 2 * L * (1 + 2 / C) + 4 * sigma ^ (2 : ℕ) := by
  /- @proof-region region.target-node.session.144a8f613bdffddd begin -/
  intro A mA PX hPX F hF L sigma hL hSigma hBernstein P hNoise
    fStar f g hStarMem hf hg C delta hC hDelta hNear hSep
  dsimp only
  obtain ⟨hP, hMap, hXi, hZero, hSecond⟩ := hNoise
  letI : IsProbabilityMeasure P := hP
  let s := t311Dist PX f g
  have hCp : 0 < C := by linarith
  have hs : 0 < s := (mul_pos hCp hDelta).trans_le hSep
  let mProd : MeasurableSpace (A × ℝ) := inferInstance
  let m := MeasurableSpace.comap (Prod.fst : A × ℝ → A) mA
  letI : MeasurableSpace (A × ℝ) := mProd
  let xi : A × ℝ → ℝ := Prod.snd
  let h : A × ℝ → ℝ := fun z => f z.1 - g z.1
  let u : A × ℝ → ℝ := fun z => f z.1 - fStar z.1
  let v : A × ℝ → ℝ := fun z => g z.1 - fStar z.1
  let T : A × ℝ → ℝ := fun z => h z * (u z + v z)
  let N : A × ℝ → ℝ := fun z => h z * xi z
  let Z : A × ℝ → ℝ := fun z => (T z - 2 * N z) / s
  have hZ : (fun z : A × ℝ => ((fStar z.1 + z.2 - f z.1) ^ 2 -
      (fStar z.1 + z.2 - g z.1) ^ 2) / t311Dist PX f g) = Z := by
    funext z
    dsimp [Z, T, N, h, u, v, xi, s]
    congr 1
    ring
  rw [hZ]
  change MemLp Z 2 P ∧ (∫ z, Z z ∂P) =
    (t311Dist PX f fStar ^ 2 - t311Dist PX g fStar ^ 2) / s ∧
    variance Z P ≤ 2 * L * (1 + 2 / C) + 4 * sigma ^ 2
  have hfst : Measurable (Prod.fst : A × ℝ → A) := measurable_fst
  have hm : m ≤ mProd := hfst.comap_le
  have hfst' : @Measurable (A × ℝ) A m mA Prod.fst := Measurable.of_comap_le le_rfl
  have hdiffM (a b : A → ℝ) (ha : a ∈ F) (hb : b ∈ F) :
      Measurable (fun x => a x - b x) := (hF a ha).1.sub (hF b hb).1
  have hdiffLp (a b : A → ℝ) (ha : a ∈ F) (hb : b ∈ F) :
      MemLp (fun x => a x - b x) 2 PX := (hF a ha).2.sub (hF b hb).2
  have hsq (a b : A → ℝ) : t311Dist PX a b ^ 2 = ∫ x, (a x - b x) ^ 2 ∂PX := by
    unfold t311Dist
    exact Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg (a x - b x)))
  obtain ⟨hNLp, hNbound⟩ := t311_weighted_noise_second_moment_31715d19 PX P sigma
    ⟨hP, hMap, hXi, hZero, hSecond⟩ (fun x => f x - g x) (hdiffM f g hf hg) (hdiffLp f g hf hg)
  change MemLp N 2 P at hNLp
  rw [← hsq] at hNbound
  change (∫ z, N z ^ 2 ∂P) ≤ sigma ^ 2 * s ^ 2 at hNbound
  have hJ (k : A → ℝ) (hk : Measurable k) :
      (∫ z : A × ℝ, k z.1 ∂P) = ∫ x, k x ∂PX := by
    rw [← hMap]
    exact (integral_map hfst.aemeasurable hk.aestronglyMeasurable).symm
  have hLpJ (k : A → ℝ) (hk : MemLp k 2 PX) : MemLp (fun z : A × ℝ => k z.1) 2 P := by
    rw [← hMap] at hk
    exact hk.comp_of_map hfst.aemeasurable
  have huLp : MemLp u 2 P := hLpJ _ (hdiffLp f fStar hf hStarMem)
  have hvLp : MemLp v 2 P := hLpJ _ (hdiffLp g fStar hg hStarMem)
  have hhM : @Measurable (A × ℝ) ℝ m _ h := (hdiffM f g hf hg).comp hfst'
  have huM : @Measurable (A × ℝ) ℝ m _ u := (hdiffM f fStar hf hStarMem).comp hfst'
  have hvM : @Measurable (A × ℝ) ℝ m _ v := (hdiffM g fStar hg hStarMem).comp hfst'
  have hT : @Measurable (A × ℝ) ℝ m _ T := hhM.mul (huM.add hvM)
  have center (w : A × ℝ → ℝ) (hw : @Measurable (A × ℝ) ℝ m _ w)
      (hi : Integrable (w * xi) P) : (∫ z, w z * xi z ∂P) = 0 := by
    have he : condExp m P (w * xi) =ᵐ[P] (0 : A × ℝ → ℝ) := by
      apply (condExp_mul_of_stronglyMeasurable_left hw.stronglyMeasurable hi
        (hXi.integrable (by norm_num))).trans
      filter_upwards [hZero] with z hz
      change w z * condExp m P xi z = 0
      rw [show condExp m P xi z = 0 from hz, mul_zero]
    change (∫ z, (w * xi) z ∂P) = 0
    rw [← integral_condExp hm, integral_congr_ae he]
    simp
  have hNmean : (∫ z, N z ∂P) = 0 := center h hhM (hNLp.integrable (by norm_num))
  have hfour (a b : A → ℝ) (ha : a ∈ F) (hb : b ∈ F) :
      MemLp (fun z : A × ℝ => (a z.1 - b z.1) ^ 2) 2 P ∧
        (∫ z : A × ℝ, ((a z.1 - b z.1) ^ 2) ^ 2 ∂P) ≤ L * t311Dist PX a b ^ 2 := by
    have habM := hdiffM a b ha hb
    have hp (x : A) : |a x - b x| ^ (2 * 2 : ℕ) = ((a x - b x) ^ 2) ^ 2 := by
      rw [pow_mul, ← abs_pow, abs_of_nonneg (sq_nonneg (a x - b x))]
    have hb4 := hBernstein 2 (by norm_num) a b ha hb
    simp only [hp] at hb4
    norm_num at hb4
    have hb4P : (∫⁻ z : A × ℝ, ENNReal.ofReal (((a z.1 - b z.1) ^ 2) ^ 2) ∂P) ≤
        ENNReal.ofReal (L * t311Dist PX a b ^ 2) := by
      rw [← lintegral_map ((habM.pow_const 2 |>.pow_const 2).ennreal_ofReal) hfst, hMap]
      exact hb4
    have hmeas : Measurable (fun z : A × ℝ => (a z.1 - b z.1) ^ 2) := (habM.comp hfst).pow_const 2
    have hpos : 0 ≤ᶠ[ae P] (fun z : A × ℝ => ((a z.1 - b z.1) ^ 2) ^ 2) :=
      Filter.Eventually.of_forall (fun z => sq_nonneg _)
    refine ⟨(memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2
      ⟨(hmeas.pow_const 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal hpos).2 (hb4P.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae hpos (hmeas.pow_const 2).aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ L * t311Dist PX a b ^ 2 by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hb4P
  obtain ⟨hh4, hh4b⟩ := hfour f g hf hg
  obtain ⟨hu4, hu4b⟩ := hfour f fStar hf hStarMem
  obtain ⟨hv4, hv4b⟩ := hfour g fStar hg hStarMem
  change MemLp (fun z => h z ^ 2) 2 P at hh4
  change MemLp (fun z => u z ^ 2) 2 P at hu4
  change MemLp (fun z => v z ^ 2) 2 P at hv4
  change (∫ z, (h z ^ 2) ^ 2 ∂P) ≤ L * s ^ 2 at hh4b
  change (∫ z, (u z ^ 2) ^ 2 ∂P) ≤ L * t311Dist PX f fStar ^ 2 at hu4b
  change (∫ z, (v z ^ 2) ^ 2 ∂P) ≤ L * t311Dist PX g fStar ^ 2 at hv4b
  have pair (w : A × ℝ → ℝ) (d : ℝ) (hd : 0 ≤ d) (hw : Measurable w)
      (hw4 : MemLp (fun z => w z ^ 2) 2 P)
      (hwb : (∫ z, (w z ^ 2) ^ 2 ∂P) ≤ L * d ^ 2) :
      MemLp (fun z => h z * w z) 2 P ∧ (∫ z, (h z * w z) ^ 2 ∂P) ≤ L * s * d := by
    have hi : MemLp ((fun z => h z ^ 2) * (fun z => w z ^ 2)) 1 P := hw4.mul hh4
    have hI : Integrable (fun z => (h z * w z) ^ 2) P := by
      simpa only [Pi.mul_apply, mul_pow] using hi.integrable (by norm_num)
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (show 0 ≤ᶠ[ae P] (fun z => h z ^ (2 : ℕ)) from Filter.Eventually.of_forall (fun z => sq_nonneg (h z)))
      (show 0 ≤ᶠ[ae P] (fun z => w z ^ (2 : ℕ)) from Filter.Eventually.of_forall (fun z => sq_nonneg (w z)))
      (show MemLp (fun z => h z ^ 2) (ENNReal.ofReal 2) P by simpa using hh4)
      (show MemLp (fun z => w z ^ 2) (ENNReal.ofReal 2) P by simpa using hw4)
    simp only [← Real.sqrt_eq_rpow, Real.rpow_two] at hH
    have hhB : √(∫ z, (h z ^ 2) ^ 2 ∂P) ≤ √L * s := by
      simpa only [Real.sqrt_mul hL.le, Real.sqrt_sq hs.le] using Real.sqrt_le_sqrt hh4b
    have hwB : √(∫ z, (w z ^ 2) ^ 2 ∂P) ≤ √L * d := by
      simpa only [Real.sqrt_mul hL.le, Real.sqrt_sq hd] using Real.sqrt_le_sqrt hwb
    have hp := mul_le_mul hhB hwB (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hs.le)
    have hprod : √L * s * (√L * d) = L * s * d := by
      rw [show √L * s * (√L * d) = (√L) ^ 2 * s * d by ring, Real.sq_sqrt hL.le]
    rw [hprod] at hp
    exact ⟨(memLp_two_iff_integrable_sq (((hdiffM f g hf hg).comp hfst).mul hw).aestronglyMeasurable).2 hI,
      by simpa only [mul_pow] using hH.trans hp⟩
  obtain ⟨hhu, hhub⟩ := pair u (t311Dist PX f fStar) (by unfold t311Dist; positivity)
    ((hdiffM f fStar hf hStarMem).comp hfst) hu4 hu4b
  obtain ⟨hhv, hhvb⟩ := pair v (t311Dist PX g fStar) (by unfold t311Dist; positivity)
    ((hdiffM g fStar hg hStarMem).comp hfst) hv4 hv4b
  have hTLp : MemLp T 2 P := by
    have he : T = (fun z => h z * u z) + (fun z => h z * v z) := by
      funext z
      exact mul_add _ _ _
    rw [he]
    exact hhu.add hhv
  have hTbound : (∫ z, T z ^ 2 ∂P) ≤
      2 * L * s * (t311Dist PX f fStar + t311Dist PX g fStar) := by
    calc
      _ ≤ ∫ z, 2 * ((h z * u z) ^ 2 + (h z * v z) ^ 2) ∂P := by
        apply integral_mono hTLp.integrable_sq
          ((hhu.integrable_sq.add hhv.integrable_sq).const_mul 2)
        intro z
        change (h z * (u z + v z)) ^ 2 ≤ 2 * ((h z * u z) ^ 2 + (h z * v z) ^ 2)
        rw [mul_add]
        nlinarith [sq_nonneg (h z * u z - h z * v z)]
      _ = 2 * ((∫ z, (h z * u z) ^ 2 ∂P) + (∫ z, (h z * v z) ^ 2 ∂P)) := by
        rw [integral_const_mul, integral_add hhu.integrable_sq hhv.integrable_sq]
      _ ≤ _ := by linarith only [hhub, hhvb]
  have hTN : Integrable (T * N) P := by
    have hprod : MemLp (T * N) 1 P := hNLp.mul hTLp
    exact hprod.integrable (by norm_num)
  have hTNmean : (∫ z, T z * N z ∂P) = 0 := by
    have he : (T * h) * xi = T * N := by
      funext z
      change (T z * h z) * xi z = T z * (h z * xi z)
      exact mul_assoc _ _ _
    have hz := center (T * h) (hT.mul hhM) (he.symm ▸ hTN)
    change (∫ z, ((T * h) * xi) z ∂P) = 0 at hz
    rw [he] at hz
    exact hz
  have hW : MemLp (fun z => T z - 2 * N z) 2 P := hTLp.sub (hNLp.const_mul 2)
  have hZLp : MemLp Z 2 P := by
    simpa only [Z, div_eq_mul_inv] using hW.mul_const s⁻¹
  refine ⟨hZLp, ?_, ?_⟩
  · change (∫ z, (T z - 2 * N z) / s ∂P) = _
    rw [integral_div, integral_sub (hTLp.integrable (by norm_num))
      ((hNLp.integrable (by norm_num)).const_mul 2), integral_const_mul, hNmean]
    have hTeq : T = fun z => u z ^ 2 - v z ^ 2 := by
      funext z
      dsimp [T, h, u, v]
      ring
    rw [hTeq, integral_sub huLp.integrable_sq hvLp.integrable_sq, mul_zero, sub_zero]
    rw [show (∫ z, u z ^ 2 ∂P) = t311Dist PX f fStar ^ 2 from
      (hJ _ ((hdiffM f fStar hf hStarMem).pow_const 2)).trans (hsq _ _).symm,
      show (∫ z, v z ^ 2 ∂P) = t311Dist PX g fStar ^ 2 from
        (hJ _ ((hdiffM g fStar hg hStarMem).pow_const 2)).trans (hsq _ _).symm]
  · rw [variance_eq_sub hZLp]
    change (∫ z, Z z ^ 2 ∂P) - (∫ z, Z z ∂P) ^ 2 ≤ _
    have hZ2 : (∫ z, Z z ^ 2 ∂P) =
        ((∫ z, T z ^ 2 ∂P) + 4 * (∫ z, N z ^ 2 ∂P)) / s ^ 2 := by
      have he : (fun z => Z z ^ 2) =
          fun z => ((T z ^ 2 + 4 * N z ^ 2) - 4 * (T z * N z)) / s ^ 2 := by
        funext z
        dsimp [Z]
        rw [div_pow]
        congr 1
        ring
      have hi : Integrable (fun z => T z ^ 2 + 4 * N z ^ 2) P :=
        hTLp.integrable_sq.add (hNLp.integrable_sq.const_mul 4)
      have hj : Integrable (fun z => 4 * (T z * N z)) P := hTN.const_mul 4
      rw [he, integral_div, integral_sub hi hj,
        integral_add hTLp.integrable_sq (hNLp.integrable_sq.const_mul 4),
        integral_const_mul, integral_const_mul, hTNmean, mul_zero, sub_zero]
    rw [hZ2]
    apply sub_le_iff_le_add.mpr
    apply le_trans _ (le_add_of_nonneg_right (sq_nonneg _))
    have distNorm (a b : A → ℝ) (ha : a ∈ F) (hb : b ∈ F) :
        eLpNorm (fun x => a x - b x) 2 PX = ENNReal.ofReal (t311Dist PX a b) := by
      rw [(hdiffLp a b ha hb).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
      have habs (x : ℝ) : |x| ^ (2 : ℕ) = x ^ 2 := by
        rw [← abs_pow, abs_of_nonneg (sq_nonneg x)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, habs]
      unfold t311Dist
      rw [Real.sqrt_eq_rpow]
      norm_num
    have htri : t311Dist PX f fStar ≤ s + t311Dist PX g fStar := by
      have he : (fun x => f x - fStar x) =
          (fun x => f x - g x) + (fun x => g x - fStar x) := by
        funext x
        change f x - fStar x = (f x - g x) + (g x - fStar x)
        ring
      have ht := eLpNorm_add_le (hdiffLp f g hf hg).aestronglyMeasurable
        (hdiffLp g fStar hg hStarMem).aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have hv0 : 0 ≤ t311Dist PX g fStar := Real.sqrt_nonneg _
      rw [← he, distNorm f fStar hf hStarMem, distNorm f g hf hg, distNorm g fStar hg hStarMem,
        ← ENNReal.ofReal_add hs.le hv0] at ht
      exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hs.le hv0)).1 ht
    have hratio : t311Dist PX f fStar + t311Dist PX g fStar ≤ (1 + 2 / C) * s := by
      have hd : delta ≤ s / C := (le_div_iff₀ hCp).2 (by simpa only [mul_comm] using hSep)
      have he : s + 2 * (s / C) = (1 + 2 / C) * s := by ring
      rw [← he]
      linarith only [htri, hNear, hd]
    apply (div_le_iff₀ (pow_pos hs 2)).2
    have hb := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 2 * L * s by positivity)
    linarith only [hTbound, hNbound, hb]
  /- @proof-region region.target-node.session.144a8f613bdffddd end -/

end Statlib.Imported

