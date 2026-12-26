import Lean
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.ExternalNodes.Node_4e38c0b212aeaf238af1
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Vocabulary
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.ProvedNodes
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Base

namespace PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff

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

theorem paper_8667a531399f48ca9eb1f4447c47faff (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (X Y : Fin n → Ω → Fin d → ℝ)
    (hXmeas : ∀ i : Fin n, Measurable (X i)) (hYmeas : ∀ i : Fin n, Measurable (Y i))
    (hXindep : iIndepFun X μ) (hYindep : iIndepFun Y μ)
    (k : ℕ) (gamma : ℝ) (hgammaPos : 0 < gamma) (hgammaLe : gamma ≤ 1)
    (hMoment : ∀ i : Fin n, Integrable
      (fun ω => Real.rpow (yurinskiiNormTwo (X i ω)) ((k : ℝ) + gamma) +
        Real.rpow (yurinskiiNormTwo (Y i ω)) ((k : ℝ) + gamma)) μ)
    (m : ℕ) (hm : m ≤ k)
    (hHomogeneous : ∀ a : Fin d → ℕ, 1 ≤ yurinskiiDegree a → yurinskiiDegree a ≤ m →
      ∃ muX muY : ℝ, ∀ i : Fin n,
        yurinskiiMoment μ (X i) a = muX ∧ yurinskiiMoment μ (Y i) a = muY)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (kOrder : ℕ → ℕ) (hOrder : ∀ ell : ℕ, m < ell → ell ≤ k → kOrder ell ≤ m)
    (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (eta sigma : ℝ) (heta : 0 < eta) (hsigma : 0 < sigma) :
    let f : (Fin d → ℝ) → ℝ := yurinskiiSmooth A p eta sigma
    (∫ ω, f (∑ i : Fin n, X i ω) - f (∑ i : Fin n, Y i ω) ∂μ) ≤
      (n : ℝ) * yurinskiiBetaBar μ X Y p k gamma / (sigma ^ k * Real.rpow eta gamma) +
        yurinskiiDelta μ X Y k (1 / sigma) +
        yurinskiiGamma μ X Y p m k kOrder gamma eta (1 / sigma)
:= by
  /- @proof-region region.root.2a329563cd0e begin -/
  classical
  dsimp only
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hTwo (x : Fin d → ℝ) : 0 ≤ yurinskiiNormTwo x := Real.sqrt_nonneg _
  have hcoord (x : Fin d → ℝ) (j : Fin d) : |x j| ≤ yurinskiiNormTwo x := by
    have hs : (x j) ^ 2 ≤ ∑ l : Fin d, (x l) ^ 2 :=
      Finset.single_le_sum (fun l _ => sq_nonneg (x l)) (Finset.mem_univ j)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hs
  have cTwo : Continuous (yurinskiiNormTwo (d := d)) := by
    unfold yurinskiiNormTwo
    fun_prop
  have cP : Continuous (yurinskiiNormP (d := d) p) := by
    unfold yurinskiiNormP
    split_ifs
    · exact continuous_norm
    · have ha : 0 ≤ p.toReal := ENNReal.toReal_nonneg
      have hb : 0 ≤ 1 / p.toReal := by positivity
      apply (Real.continuous_rpow_const hb).comp
      apply continuous_finset_sum
      intro j hj
      apply (Real.continuous_rpow_const ha).comp
      fun_prop
  have cPower : Continuous (fun x : Fin d → ℝ =>
      (yurinskiiNormTwo x).rpow ((k : ℝ) + gamma)) := by
    have he : 0 ≤ (k : ℝ) + gamma := by positivity
    exact (Real.continuous_rpow_const he).comp cTwo
  have hPower (i : Fin n) :
      Integrable (fun ω => (yurinskiiNormTwo (X i ω)).rpow ((k : ℝ) + gamma)) μ ∧
      Integrable (fun ω => (yurinskiiNormTwo (Y i ω)).rpow ((k : ℝ) + gamma)) μ := by
    constructor
    · apply (hMoment i).mono' (cPower.measurable.comp (hXmeas i)).aestronglyMeasurable
      filter_upwards with ω
      dsimp only [Function.comp_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Real.rpow (yurinskiiNormTwo (X i ω)) ((k : ℝ) + gamma) from Real.rpow_nonneg (hTwo _) _)]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (hTwo _) _)
    · apply (hMoment i).mono' (cPower.measurable.comp (hYmeas i)).aestronglyMeasurable
      filter_upwards with ω
      dsimp only [Function.comp_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Real.rpow (yurinskiiNormTwo (Y i ω)) ((k : ℝ) + gamma) from Real.rpow_nonneg (hTwo _) _)]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (hTwo _) _)
  have hPnonneg (x : Fin d → ℝ) : 0 ≤ yurinskiiNormP p x := by
    unfold yurinskiiNormP
    split_ifs
    · exact norm_nonneg _
    · exact Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _) _
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hPbound (x : Fin d → ℝ) : yurinskiiNormP p x ≤ (d : ℝ) * yurinskiiNormTwo x := by
    unfold yurinskiiNormP
    split_ifs with hpTop
    · exact ((pi_norm_le_iff_of_nonneg (hTwo x)).2 (fun j => by
        simpa only [Real.norm_eq_abs] using hcoord x j)).trans (by
          nlinarith [mul_nonneg (sub_nonneg.mpr hdR) (hTwo x)])
    · have hpR : 1 ≤ p.toReal := by
        simpa using ENNReal.toReal_mono hpTop hp
      have hpPos : 0 < p.toReal := by linarith
      have hq : 0 ≤ 1 / p.toReal := by positivity
      have hq1 : 1 / p.toReal ≤ 1 := (div_le_iff₀ hpPos).2 (by simpa using hpR)
      have hsum : ∑ j : Fin d, Real.rpow |x j| p.toReal ≤
          (d : ℝ) * Real.rpow (yurinskiiNormTwo x) p.toReal := by
        calc
          _ ≤ ∑ _j : Fin d, Real.rpow (yurinskiiNormTwo x) p.toReal :=
            Finset.sum_le_sum fun j _ => Real.rpow_le_rpow (abs_nonneg _) (hcoord x j) hpPos.le
          _ = _ := by simp [nsmul_eq_mul]
      change (∑ j : Fin d, |x j| ^ p.toReal) ^ (1 / p.toReal) ≤ _
      calc
        _ ≤ ((d : ℝ) * yurinskiiNormTwo x ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _) hsum hq
        _ = (d : ℝ) ^ (1 / p.toReal) * yurinskiiNormTwo x := by
          rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ d) (Real.rpow_nonneg (hTwo x) _),
            ← Real.rpow_mul (hTwo x)]
          have hh : p.toReal * (1 / p.toReal) = 1 := by field_simp
          rw [hh, Real.rpow_one]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (hTwo x)
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hdR hq1
  have hGrowth (x : Fin d → ℝ) (b : ℕ) (hb : b ≤ k) :
      yurinskiiNormTwo x ^ b ≤ 1 + Real.rpow (yurinskiiNormTwo x) ((k : ℝ) + gamma) := by
    have hnn := Real.rpow_nonneg (hTwo x) ((k : ℝ) + gamma)
    change _ ≤ 1 + yurinskiiNormTwo x ^ ((k : ℝ) + gamma)
    by_cases h : 1 ≤ yurinskiiNormTwo x
    · have hbR : (b : ℝ) ≤ k := by exact_mod_cast hb
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow_of_exponent_le h (show (b : ℝ) ≤ (k : ℝ) + gamma by linarith)).trans
        (le_add_of_nonneg_left zero_le_one)
    · have hh : yurinskiiNormTwo x ^ b ≤ (1 : ℝ) ^ b :=
        pow_le_pow_left₀ (hTwo x) (le_of_not_ge h) b
      simp only [one_pow] at hh
      linarith
  have hMonoBound (x : Fin d → ℝ) (a : Fin d → ℕ) (ha : yurinskiiDegree a ≤ k) :
      |yurinskiiMonomial a x| ≤ 1 + Real.rpow (yurinskiiNormTwo x) ((k : ℝ) + gamma) := by
    unfold yurinskiiMonomial
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ j : Fin d, yurinskiiNormTwo x ^ a j := by
        apply Finset.prod_le_prod (fun j _ => abs_nonneg _)
        intro j _
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord x j) _
      _ = yurinskiiNormTwo x ^ yurinskiiDegree a := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := hGrowth x _ ha
  have hMixedBound (x : Fin d → ℝ) (b : ℕ) (hb : b ≤ k) :
      yurinskiiNormTwo x ^ b * Real.rpow (yurinskiiNormP p x) gamma ≤
        Real.rpow (d : ℝ) gamma * (1 + Real.rpow (yurinskiiNormTwo x) ((k : ℝ) + gamma)) := by
    change yurinskiiNormTwo x ^ b * yurinskiiNormP p x ^ gamma ≤
      (d : ℝ) ^ gamma * (1 + yurinskiiNormTwo x ^ ((k : ℝ) + gamma))
    calc
      _ ≤ yurinskiiNormTwo x ^ b * ((d : ℝ) * yurinskiiNormTwo x) ^ gamma :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hPnonneg x) (hPbound x) hgammaPos.le)
          (pow_nonneg (hTwo x) _)
      _ = (d : ℝ) ^ gamma * (yurinskiiNormTwo x ^ b * yurinskiiNormTwo x ^ gamma) := by
        rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ d) (hTwo x)]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
        by_cases h : 1 ≤ yurinskiiNormTwo x
        · have hh : 0 < yurinskiiNormTwo x := by linarith
          have hbR : (b : ℝ) ≤ k := by exact_mod_cast hb
          rw [← Real.rpow_natCast, ← Real.rpow_add hh]
          exact (Real.rpow_le_rpow_of_exponent_le h (show (b : ℝ) + gamma ≤ (k : ℝ) + gamma by linarith)).trans
            (le_add_of_nonneg_left zero_le_one)
        · have hle := le_of_not_ge h
          have hh₁ : yurinskiiNormTwo x ^ b ≤ 1 := by
            simpa only [one_pow] using pow_le_pow_left₀ (hTwo x) hle b
          have hh₂ : yurinskiiNormTwo x ^ gamma ≤ 1 := by
            simpa only [Real.one_rpow] using Real.rpow_le_rpow (hTwo x) hle hgammaPos.le
          calc
            _ ≤ 1 * 1 := mul_le_mul hh₁ hh₂ (Real.rpow_nonneg (hTwo x) _) zero_le_one
            _ ≤ _ := by simpa only [one_mul] using le_add_of_nonneg_right (Real.rpow_nonneg (hTwo x) ((k : ℝ) + gamma))
  have cMono (a : Fin d → ℕ) : Continuous (yurinskiiMonomial a) := by
    unfold yurinskiiMonomial
    fun_prop
  have cMixed (b : ℕ) : Continuous (fun x : Fin d → ℝ =>
      yurinskiiNormTwo x ^ b * Real.rpow (yurinskiiNormP p x) gamma) := by
    exact (cTwo.pow b).mul ((Real.continuous_rpow_const hgammaPos.le).comp cP)
  have hIntBounds {Q : Ω → Fin d → ℝ} (hQ : Measurable Q)
      (hI : Integrable (fun ω => Real.rpow (yurinskiiNormTwo (Q ω)) ((k : ℝ) + gamma)) μ) :
      (∀ a, yurinskiiDegree a ≤ k → Integrable (fun ω => yurinskiiMonomial a (Q ω)) μ) ∧
      (∀ b ≤ k, Integrable (fun ω => yurinskiiNormTwo (Q ω) ^ b *
        Real.rpow (yurinskiiNormP p (Q ω)) gamma) μ) := by
    have hsum := (integrable_const (1 : ℝ) (μ := μ)).add hI
    constructor
    · intro a ha
      apply hsum.mono' ((cMono a).measurable.comp hQ).aestronglyMeasurable
      filter_upwards with ω
      simpa only [Function.comp_apply, Real.norm_eq_abs] using hMonoBound (Q ω) a ha
    · intro b hb
      apply (hsum.const_mul (Real.rpow (d : ℝ) gamma)).mono'
        ((cMixed b).measurable.comp hQ).aestronglyMeasurable
      filter_upwards with ω
      have hh : 0 ≤ yurinskiiNormTwo (Q ω) ^ b * Real.rpow (yurinskiiNormP p (Q ω)) gamma :=
        mul_nonneg (pow_nonneg (hTwo _) _) (Real.rpow_nonneg (hPnonneg _) _)
      simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hh] using hMixedBound (Q ω) b hb
  have hMonoX (i : Fin n) := (hIntBounds (hXmeas i) (hPower i).1).1
  have hMonoY (i : Fin n) := (hIntBounds (hYmeas i) (hPower i).2).1
  have hMixedX (i : Fin n) := (hIntBounds (hXmeas i) (hPower i).1).2
  have hMixedY (i : Fin n) := (hIntBounds (hYmeas i) (hPower i).2).2
  let f := yurinskiiSmooth A p eta sigma
  let axis : Fin d → Fin d → ℝ := fun j => Pi.single j (1 : ℝ)
  let D : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun a =>
    (List.ofFn (fun j : Fin d => j)).foldr
      (fun j F x => iteratedDeriv (a j) (fun t : ℝ => F (x + t • axis j)) 0) f
  have haxis (j : Fin d) : axis j = fun i => if i = j then 1 else 0 := by
    ext i
    by_cases h : i = j
    · subst i
      simp [axis]
    · simp [axis, h]
  have hHermite (c : (Fin d → ℕ) → ℝ) :
      (∀ a : Fin d → ℕ, Continuous (D a) ∧ Measurable (D a) ∧
        ∀ x : Fin d → ℝ, |D a x| ≤ (1 / sigma) ^ yurinskiiDegree a *
          Real.sqrt (yurinskiiMultiFactorial a : ℝ)) ∧
      (∀ w : Fin d → ℝ, |∑ ell ∈ Finset.Icc 1 k, ∑ a ∈ yurinskiiMultiIndices d ell,
        (c a / (yurinskiiMultiFactorial a : ℝ)) * D a w| ≤
        (1 / 2 : ℝ) * Real.sqrt (∑ ell ∈ Finset.Icc 1 k,
          ∑ a ∈ yurinskiiMultiIndices d ell, (c a) ^ (2 : ℕ) * (1 / sigma) ^ (2 * ell) /
          (yurinskiiMultiFactorial a : ℝ))) := by
    simpa only [D, haxis, show (List.ofFn (fun j : Fin d => j)) = List.finRange d from
      List.ofFn_id d, f] using
      yurinskii_centered_hermite_bound_222bf936 d hd A hA p hp eta sigma heta hsigma k c
  have hDzero : D 0 = f := by
    change (List.ofFn (fun j : Fin d => j)).foldr
      (fun j F x => iteratedDeriv ((0 : Fin d → ℕ) j) (fun t : ℝ => F (x + t • axis j)) 0) f = f
    generalize (List.ofFn (fun j : Fin d => j)) = L
    induction L with
    | nil => rfl
    | cons j L ih => simpa only [List.foldr_cons, Pi.zero_apply, iteratedDeriv_zero, zero_smul, add_zero] using ih
  have hfm : Measurable f := hDzero ▸ ((hHermite (fun _ => 0)).1 0).2.1
  have hfb (x : Fin d → ℝ) : |f x| ≤ 1 := by
    have h := ((hHermite (fun _ => 0)).1 0).2.2 x
    simpa [hDzero, yurinskiiDegree, yurinskiiMultiFactorial] using h
  let V := Fin d → ℝ
  let νX (i : Fin n) : Measure V := Measure.map (X i) μ
  let νY (i : Fin n) : Measure V := Measure.map (Y i) μ
  letI (i : Fin n) : IsProbabilityMeasure (νX i) := Measure.isProbabilityMeasure_map (hXmeas i).aemeasurable
  letI (i : Fin n) : IsProbabilityMeasure (νY i) := Measure.isProbabilityMeasure_map (hYmeas i).aemeasurable
  let ν (i : Fin n) := (νX i).prod (νY i)
  letI (i : Fin n) : IsProbabilityMeasure (ν i) := by dsimp [ν]; infer_instance
  let Ω' := Fin n → V × V
  let μ' : Measure Ω' := Measure.pi ν
  letI : IsProbabilityMeasure μ' := by dsimp [μ']; infer_instance
  let X' (i : Fin n) (ω : Ω') : V := (ω i).1
  let Y' (i : Fin n) (ω : Ω') : V := (ω i).2
  have hX' (i : Fin n) : MeasurePreserving (X' i) μ' (νX i) :=
    measurePreserving_fst.comp (measurePreserving_eval ν i)
  have hY' (i : Fin n) : MeasurePreserving (Y' i) μ' (νY i) :=
    measurePreserving_snd.comp (measurePreserving_eval ν i)
  have hI' : iIndepFun (fun i (ω : Ω') => (X' i ω, Y' i ω)) μ' := by
    simpa only [X', Y', Prod.eta, id_eq] using
      (iIndepFun_pi (μ := ν) (X := fun _ => id) (fun _ => measurable_id.aemeasurable))
  have hXind' : iIndepFun X' μ' := hI'.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have hYind' : iIndepFun Y' μ' := hI'.comp (fun _ => Prod.snd) (fun _ => measurable_snd)
  have hTransfer {Q : Ω → V} {Q' : Ω' → V} (hQ : Measurable Q)
      (hQ' : MeasurePreserving Q' μ' (Measure.map Q μ)) (g : V → ℝ) (hg : Measurable g) :
      (Integrable (fun ω => g (Q ω)) μ → Integrable (fun ω => g (Q' ω)) μ') ∧
      (∫ ω, g (Q' ω) ∂μ') = ∫ ω, g (Q ω) ∂μ := by
    constructor
    · intro hh
      exact (hQ'.integrable_comp hg.aestronglyMeasurable).2
        ((integrable_map_measure hg.aestronglyMeasurable hQ.aemeasurable).2 hh)
    · rw [← integral_map hQ'.measurable.aemeasurable hg.aestronglyMeasurable,
        hQ'.map_eq, integral_map hQ.aemeasurable hg.aestronglyMeasurable]
  have hMonomial' (i : Fin n) (a : Fin d → ℕ) (ha : yurinskiiDegree a ≤ k) :
      Integrable (fun ω => yurinskiiMonomial a (X' i ω)) μ' ∧
      Integrable (fun ω => yurinskiiMonomial a (Y' i ω)) μ' :=
    ⟨(hTransfer (hXmeas i) (hX' i) _ (cMono a).measurable).1 (hMonoX i a ha),
     (hTransfer (hYmeas i) (hY' i) _ (cMono a).measurable).1 (hMonoY i a ha)⟩
  have hMixed' (i : Fin n) (b : ℕ) (hb : b ≤ k) :
      Integrable (fun ω => yurinskiiNormTwo (X' i ω) ^ b * Real.rpow (yurinskiiNormP p (X' i ω)) gamma) μ' ∧
      Integrable (fun ω => yurinskiiNormTwo (Y' i ω) ^ b * Real.rpow (yurinskiiNormP p (Y' i ω)) gamma) μ' :=
    ⟨(hTransfer (hXmeas i) (hX' i) _ (cMixed b).measurable).1 (hMixedX i b hb),
     (hTransfer (hYmeas i) (hY' i) _ (cMixed b).measurable).1 (hMixedY i b hb)⟩
  have hmX (i : Fin n) (a : Fin d → ℕ) : yurinskiiMoment μ' (X' i) a = yurinskiiMoment μ (X i) a :=
    (hTransfer (hXmeas i) (hX' i) _ (cMono a).measurable).2
  have hmY (i : Fin n) (a : Fin d → ℕ) : yurinskiiMoment μ' (Y' i) a = yurinskiiMoment μ (Y i) a :=
    (hTransfer (hYmeas i) (hY' i) _ (cMono a).measurable).2
  have hHom' (a : Fin d → ℕ) (ha : 1 ≤ yurinskiiDegree a) (ham : yurinskiiDegree a ≤ m) :
      ∃ u v, ∀ i, yurinskiiMoment μ' (X' i) a = u ∧ yurinskiiMoment μ' (Y' i) a = v := by
    obtain ⟨u, v, huv⟩ := hHomogeneous a ha ham
    exact ⟨u, v, fun i => ⟨(hmX i a).trans (huv i).1, (hmY i a).trans (huv i).2⟩⟩
  have hdMom (a : Fin d → ℕ) (i : Fin n) :
      yurinskiiDeltaMoment μ' X' Y' a i = yurinskiiDeltaMoment μ X Y a i := by
    unfold yurinskiiDeltaMoment
    rw [hmX, hmY]
  have hdBar (a : Fin d → ℕ) : yurinskiiDeltaBar μ' X' Y' a = yurinskiiDeltaBar μ X Y a := by
    simp only [yurinskiiDeltaBar, hdMom]
  have hBeta (b : ℕ) (hb : b ≤ k) (i : Fin n) :
      yurinskiiBeta μ' X' Y' p b gamma i = yurinskiiBeta μ X Y p b gamma i := by
    unfold yurinskiiBeta
    rw [integral_add (hMixed' i b hb).1 (hMixed' i b hb).2,
      integral_add (hMixedX i b hb) (hMixedY i b hb),
      (hTransfer (hXmeas i) (hX' i) _ (cMixed b).measurable).2,
      (hTransfer (hYmeas i) (hY' i) _ (cMixed b).measurable).2]
  have hBetaBar (b : ℕ) (hb : b ≤ k) :
      yurinskiiBetaBar μ' X' Y' p b gamma = yurinskiiBetaBar μ X Y p b gamma := by
    simp only [yurinskiiBetaBar, hBeta b hb]
  have hDelta : yurinskiiDelta μ' X' Y' k (1 / sigma) = yurinskiiDelta μ X Y k (1 / sigma) := by
    simp only [yurinskiiDelta, hdBar]
  have hGamma : yurinskiiGamma μ' X' Y' p m k kOrder gamma eta (1 / sigma) =
      yurinskiiGamma μ X Y p m k kOrder gamma eta (1 / sigma) := by
    unfold yurinskiiGamma
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro ell hell
    have hh := Finset.mem_Icc.1 hell
    have hk : kOrder ell ≤ k := (hOrder ell (by omega) hh.2).trans hm
    simp only [hBetaBar _ hk, hBeta _ hk, hdMom]
  have hLaw {Q : Fin n → Ω → V} {Q' : Fin n → Ω' → V}
      (hQ : ∀ i, Measurable (Q i)) (hQ' : ∀ i, MeasurePreserving (Q' i) μ' (Measure.map (Q i) μ))
      (hi : iIndepFun Q μ) (hi' : iIndepFun Q' μ') :
      MeasurePreserving (fun ω i => Q' i ω) μ' (Measure.map (fun ω i => Q i ω) μ) := by
    refine ⟨measurable_pi_lambda _ (fun i => (hQ' i).measurable), ?_⟩
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hQ' i).measurable.aemeasurable)).1 hi',
      (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hQ i).aemeasurable)).1 hi]
    congr 1
    funext i
    exact (hQ' i).map_eq
  have hBoundInt {S : Type} [MeasurableSpace S] {ρ : Measure S} [IsFiniteMeasure ρ]
      {g : S → ℝ} (hg : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) : Integrable g ρ := by
    apply (integrable_const (μ := ρ) C).mono' hg.aestronglyMeasurable
    filter_upwards with x
    simpa only [Real.norm_eq_abs] using hC x
  have hSumMeas : Measurable (fun z : Fin n → V => ∑ i, z i) :=
    Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hLHS : (∫ ω, f (∑ i, X' i ω) - f (∑ i, Y' i ω) ∂μ') =
      ∫ ω, f (∑ i, X i ω) - f (∑ i, Y i ω) ∂μ := by
    let g : (Fin n → V) → ℝ := fun z => f (∑ i, z i)
    have hg : Measurable g := hfm.comp hSumMeas
    have hInt {Q : Fin n → Ω → V} (hQ : ∀ i, Measurable (Q i)) :
        Integrable (fun ω => f (∑ i, Q i ω)) μ := by
      apply (integrable_const (μ := μ) (1 : ℝ)).mono'
        (hg.comp (measurable_pi_lambda (fun ω i => Q i ω) hQ)).aestronglyMeasurable
      filter_upwards with ω
      simpa only [Real.norm_eq_abs, Function.comp_apply] using hfb (∑ i, Q i ω)
    have hInt' {Q : Fin n → Ω' → V} (hQ : ∀ i, Measurable (Q i)) :
        Integrable (fun ω => f (∑ i, Q i ω)) μ' :=
      hBoundInt (hg.comp (measurable_pi_lambda (fun ω i => Q i ω) hQ)) 1 (fun ω => hfb _)
    have hEq {Q : Fin n → Ω → V} {Q' : Fin n → Ω' → V}
        (hQ : ∀ i, Measurable (Q i)) (hQ' : ∀ i, MeasurePreserving (Q' i) μ' (Measure.map (Q i) μ))
        (hi : iIndepFun Q μ) (hi' : iIndepFun Q' μ') :
        (∫ ω, f (∑ i, Q' i ω) ∂μ') = ∫ ω, f (∑ i, Q i ω) ∂μ := by
      change (∫ ω, g (fun i => Q' i ω) ∂μ') = ∫ ω, g (fun i => Q i ω) ∂μ
      have h := hLaw hQ hQ' hi hi'
      rw [← integral_map h.measurable.aemeasurable hg.aestronglyMeasurable, h.map_eq,
        integral_map (measurable_pi_lambda _ hQ).aemeasurable hg.aestronglyMeasurable]
    rw [integral_sub (hInt' (fun i => (hX' i).measurable)) (hInt' (fun i => (hY' i).measurable)),
      integral_sub (hInt hXmeas) (hInt hYmeas),
      hEq hXmeas hX' hXindep hXind', hEq hYmeas hY' hYindep hYind']
  rw [← hLHS, ← hBetaBar k le_rfl, ← hDelta, ← hGamma]
  let P (r i : Fin n) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun perm => perm r = i)
  let W (r : Fin n) (perm : Equiv.Perm (Fin n)) (ω : Ω') : V :=
    (∑ s ∈ Finset.Iio r, X' (perm s) ω) + (∑ s ∈ Finset.Ioi r, Y' (perm s) ω)
  let M (r i : Fin n) (g : V → ℝ) : ℝ :=
    (∑ perm ∈ P r i, ∫ ω, g (W r perm ω) ∂μ') / ((P r i).card : ℝ)
  let δ := yurinskiiDeltaMoment μ' X' Y'
  let c := yurinskiiDeltaBar μ' X' Y'
  let F (a : Fin d → ℕ) : ℝ := yurinskiiMultiFactorial a
  let I := Finset.Icc 1 k
  let J := yurinskiiMultiIndices d
  let R := (n : ℝ) * yurinskiiBetaBar μ' X' Y' p k gamma / (sigma ^ k * Real.rpow eta gamma)
  have hExpansion : |(∫ ω, f (∑ i, X' i ω) - f (∑ i, Y' i ω) ∂μ') -
      (1 / (n : ℝ)) * (∑ r : Fin n, ∑ i : Fin n, ∑ ell ∈ I, ∑ a ∈ J ell,
        δ a i / F a * M r i (D a))| ≤ R :=
    randomized_lindeberg_expansion_2ee53dab μ' n d hn hd X' Y'
      (fun i => (hX' i).measurable) (fun i => (hY' i).measurable) hI'
      k gamma hgammaPos hgammaLe A hA p hp eta sigma heta hsigma hMonomial'
      (fun i => hMixed' i k le_rfl)
  have hWm (r : Fin n) (perm : Equiv.Perm (Fin n)) : Measurable (W r perm) := by
    exact (Finset.measurable_sum _ (fun s _ => (hX' (perm s)).measurable)).add
      (Finset.measurable_sum _ (fun s _ => (hY' (perm s)).measurable))
  have hPmem (r i : Fin n) (perm : Equiv.Perm (Fin n)) : perm ∈ P r i ↔ perm r = i := by
    simp [P]
  have hPpos (r i : Fin n) : 0 < ((P r i).card : ℝ) := by
    have hh : 0 < (P r i).card := Finset.card_pos.mpr
      ⟨Equiv.swap r i, (hPmem r i _).2 (by simp)⟩
    exact_mod_cast hh
  have hDi (r : Fin n) (perm : Equiv.Perm (Fin n)) (a : Fin d → ℕ) :
      Integrable (fun ω => D a (W r perm ω)) μ' :=
    hBoundInt (((hHermite c).1 a).2.1.comp (hWm r perm)) _
      (fun ω => ((hHermite c).1 a).2.2 _)
  have hCorrection : (1 / (n : ℝ) ^ (2 : ℕ)) *
      (∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ ell ∈ I, ∑ a ∈ J ell,
        (δ a i / F a) * (M r i (D a) - M r j (D a))) ≤
          yurinskiiGamma μ' X' Y' p m k kOrder gamma eta (1 / sigma) := by
    letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    let Q (r i : Fin n) := {perm : Equiv.Perm (Fin n) // perm r = i}
    let νP (r i : Fin n) : Measure (Q r i) := (Nat.card (Q r i) : ℝ≥0∞)⁻¹ • Measure.count
    have hIio (r : Fin n) : Finset.univ.filter (fun s : Fin n => s < r) = Finset.Iio r := by
      ext s
      simp
    have hIoi (r : Fin n) : Finset.univ.filter (fun s : Fin n => r < s) = Finset.Ioi r := by
      ext s
      simp
    have hM (r i : Fin n) (a : Fin d → ℕ) :
        (∫ z : Ω' × Q r i, D a (W r z.2.val z.1) ∂(μ'.prod (νP r i))) = M r i (D a) := by
      letI : Finite (Q r i) := Finite.of_injective Subtype.val Subtype.val_injective
      letI : Fintype (Q r i) := Fintype.ofFinite _
      letI : MeasurableSingletonClass (Q r i) := ⟨fun q => by
        apply MeasurableSpace.measurableSet_comap.2
        exact ⟨Subtype.val '' {q}, MeasurableSpace.measurableSet_top,
          Set.preimage_image_eq _ Subtype.val_injective⟩⟩
      have hc : Nat.card (Q r i) = (P r i).card := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_coe (P r i)]
        exact Fintype.card_congr (Equiv.subtypeEquivRight (fun perm => (hPmem r i perm).symm))
      letI : IsFiniteMeasure (νP r i) := by
        apply (isFiniteMeasure_iff _).2
        change ((Nat.card (Q r i) : ℝ≥0∞)⁻¹ • Measure.count) Set.univ < ⊤
        rw [Measure.smul_apply]
        apply ENNReal.mul_lt_top _ (measure_lt_top Measure.count _)
        apply lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr _)
        have hn' : 0 < (P r i).card := by exact_mod_cast hPpos r i
        rw [hc]
        exact_mod_cast hn'.ne'
      have hmeas : Measurable (fun z : Ω' × Q r i => D a (W r z.2.val z.1)) :=
        measurable_from_prod_countable_left (fun q => ((hHermite c).1 a).2.1.comp (hWm r q.val))
      have hi := hBoundInt (ρ := μ'.prod (νP r i)) hmeas _ (fun z => ((hHermite c).1 a).2.2 _)
      rw [integral_prod_symm _ hi]
      change (∫ q : Q r i, (∫ ω, D a (W r q.val ω) ∂μ') ∂(νP r i)) = _
      rw [show νP r i = (Nat.card (Q r i) : ℝ≥0∞)⁻¹ • Measure.count from rfl,
        integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rw [← Finset.sum_subtype (P r i) (hPmem r i) (fun perm => ∫ ω, D a (W r perm ω) ∂μ')]
      simp only [M, hc, smul_eq_mul, div_eq_mul_inv, mul_comm]
    have h := lindeberg_index_correction_0a5636c5 μ' n d hn hd X' Y'
      (fun i => (hX' i).measurable) (fun i => (hY' i).measurable) hI'
      m k hm gamma hgammaPos hgammaLe A hA p hp eta sigma heta hsigma
      hMonomial' hMixed' hHom' kOrder hOrder
    dsimp only at h
    simp only [hIio, hIoi] at h
    change (1 / (n : ℝ) ^ (2 : ℕ)) *
      (∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ ell ∈ I, ∑ a ∈ J ell,
        (δ a i / F a) * ((∫ z : Ω' × Q r i, D a (W r z.2.val z.1) ∂(μ'.prod (νP r i))) -
          (∫ z : Ω' × Q r j, D a (W r z.2.val z.1) ∂(μ'.prod (νP r j))))) ≤ _ at h
    simpa only [hM] using h
  let B : ℝ := (1 / 2 : ℝ) * Real.sqrt
    (∑ ell ∈ I, ∑ a ∈ J ell, (c a) ^ (2 : ℕ) * (1 / sigma) ^ (2 * ell) / F a)
  have hB : (n : ℝ) * B = yurinskiiDelta μ' X' Y' k (1 / sigma) := by
    unfold B yurinskiiDelta I J c F
    ring
  have hCenterAt (r i : Fin n) : (∑ ell ∈ I, ∑ a ∈ J ell,
      c a / F a * M r i (D a)) ≤ B := by
    let G (perm : Equiv.Perm (Fin n)) (ω : Ω') : ℝ :=
      ∑ ell ∈ I, ∑ a ∈ J ell, c a / F a * D a (W r perm ω)
    have hInt (perm : Equiv.Perm (Fin n)) : Integrable (G perm) μ' :=
      integrable_finset_sum _ (fun ell _ => integrable_finset_sum _
        (fun a _ => (hDi r perm a).const_mul _))
    have hBound (perm : Equiv.Perm (Fin n)) : (∫ ω, G perm ω ∂μ') ≤ B := by
      calc
        _ ≤ ∫ _ω : Ω', B ∂μ' := integral_mono (hInt perm) (integrable_const _)
          (fun ω => (le_abs_self _).trans ((hHermite c).2 (W r perm ω)))
        _ = B := by rw [integral_const, measureReal_univ_eq_one, one_smul]
    have hG (perm : Equiv.Perm (Fin n)) :
        (∫ ω, G perm ω ∂μ') = ∑ ell ∈ I, ∑ a ∈ J ell,
          c a / F a * ∫ ω, D a (W r perm ω) ∂μ' := by
      unfold G
      rw [integral_finset_sum I (fun ell _ => integrable_finset_sum _
        (fun a _ => (hDi r perm a).const_mul _))]
      apply Finset.sum_congr rfl
      intro ell _
      rw [integral_finset_sum (J ell) (fun a _ => (hDi r perm a).const_mul _)]
      simp only [integral_const_mul]
    have hAvg : (∑ ell ∈ I, ∑ a ∈ J ell, c a / F a * M r i (D a)) =
        (∑ perm ∈ P r i, ∫ ω, G perm ω ∂μ') / ((P r i).card : ℝ) := by
      simp only [hG, M, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ell _
      rw [Finset.sum_comm]
    rw [hAvg, div_le_iff₀ (hPpos r i)]
    calc
      _ ≤ ∑ _perm ∈ P r i, B := Finset.sum_le_sum (fun perm _ => hBound perm)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hCenter : (1 / (n : ℝ)) * (∑ r : Fin n, ∑ i : Fin n,
      ∑ ell ∈ I, ∑ a ∈ J ell, c a / F a * M r i (D a)) ≤
      yurinskiiDelta μ' X' Y' k (1 / sigma) := by
    calc
      _ ≤ (1 / (n : ℝ)) * ∑ _r : Fin n, ∑ _i : Fin n, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ =>
          Finset.sum_le_sum (fun i _ => hCenterAt r i))) (by positivity)
      _ = (n : ℝ) * B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      _ = _ := hB
  have hSplitPoint (r : Fin n) (a : Fin d → ℕ) :
      (∑ i : Fin n, δ a i / F a * M r i (D a)) =
        (∑ i : Fin n, c a / F a * M r i (D a)) + (1 / (n : ℝ)) *
          (∑ i : Fin n, ∑ j : Fin n, δ a i / F a * (M r i (D a) - M r j (D a))) := by
    let u (i : Fin n) := δ a i / F a
    let v (i : Fin n) := M r i (D a)
    have hu : (∑ i : Fin n, u i) = (∑ i : Fin n, δ a i) / F a := by
      exact (Finset.sum_div _ _ _).symm
    have hc : c a / F a = (1 / (n : ℝ)) * ∑ i : Fin n, u i := by
      rw [hu]
      unfold c yurinskiiDeltaBar δ
      ring
    have hpair : (∑ i : Fin n, ∑ j : Fin n, u i * (v i - v j)) =
        (n : ℝ) * (∑ i : Fin n, u i * v i) - (∑ i : Fin n, u i) * (∑ j : Fin n, v j) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    change (∑ i : Fin n, u i * v i) = (∑ i : Fin n, c a / F a * v i) + _
    rw [← Finset.mul_sum, hc]
    change _ = _ + (1 / (n : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, u i * (v i - v j))
    rw [hpair]
    field_simp
    ring
  have hSwap (G : (Fin d → ℕ) → Fin n → ℝ) :
      (∑ i : Fin n, ∑ ell ∈ I, ∑ a ∈ J ell, G a i) =
        ∑ ell ∈ I, ∑ a ∈ J ell, ∑ i : Fin n, G a i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ell _
    rw [Finset.sum_comm]
  have hSplitRow (r : Fin n) :
      (∑ i : Fin n, ∑ ell ∈ I, ∑ a ∈ J ell, δ a i / F a * M r i (D a)) =
        (∑ i : Fin n, ∑ ell ∈ I, ∑ a ∈ J ell, c a / F a * M r i (D a)) +
        (1 / (n : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, ∑ ell ∈ I, ∑ a ∈ J ell,
          δ a i / F a * (M r i (D a) - M r j (D a))) := by
    rw [hSwap, hSwap]
    have hh : (∑ i : Fin n, ∑ j : Fin n, ∑ ell ∈ I, ∑ a ∈ J ell,
          δ a i / F a * (M r i (D a) - M r j (D a))) =
        ∑ ell ∈ I, ∑ a ∈ J ell, ∑ i : Fin n, ∑ j : Fin n,
          δ a i / F a * (M r i (D a) - M r j (D a)) := by
      simp_rw [hSwap (fun a j => δ a _ / F a * (M r _ (D a) - M r j (D a)))]
      exact hSwap _
    rw [hh]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun ell _ => Finset.sum_congr rfl (fun a _ => ?_))
    simpa only [Finset.mul_sum, ← Finset.sum_add_distrib] using hSplitPoint r a
  have hSplit : (1 / (n : ℝ)) * (∑ r : Fin n, ∑ i : Fin n,
      ∑ ell ∈ I, ∑ a ∈ J ell, δ a i / F a * M r i (D a)) =
      (1 / (n : ℝ)) * (∑ r : Fin n, ∑ i : Fin n,
        ∑ ell ∈ I, ∑ a ∈ J ell, c a / F a * M r i (D a)) +
      (1 / (n : ℝ) ^ (2 : ℕ)) * (∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        ∑ ell ∈ I, ∑ a ∈ J ell, δ a i / F a * (M r i (D a) - M r j (D a))) := by
    simp only [hSplitRow, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hUpper := (le_abs_self _).trans hExpansion
  rw [hSplit] at hUpper
  change (∫ ω, f (∑ i, X' i ω) - f (∑ i, Y' i ω) ∂μ') ≤
      R + yurinskiiDelta μ' X' Y' k (1 / sigma) +
        yurinskiiGamma μ' X' Y' p m k kOrder gamma eta (1 / sigma)
  linarith only [hUpper, hCenter, hCorrection]
  /- @proof-region region.root.2a329563cd0e end -/

end Statlib.Imported

