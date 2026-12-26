import Lean
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Vocabulary
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.ProvedNodes
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Base

namespace PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix

theorem paper_bf7981984b764f51b5f93fb0305e3835 :
    ∀ C0 : ℝ, 0 < C0 →
    ∃ C1 : ℝ, 1 ≤ C1 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (n p r : ℕ) (Gamma : Matrix (Fin p) (Fin r) ℝ)
        (zeta0 : Fin n → Ω → Support r) (V0 G : Ω → Support r)
        (delta kappa sigma h : ℝ),
        0 < n → 0 < p → 0 ≤ delta →
        Gamma.rank = r →
        (∀ j : Fin p, (∑ q : Fin r, Gamma j q ^ 2) = 1) →
        (∀ i : Fin n, Measurable (zeta0 i)) → iIndepFun zeta0 P →
        (∀ i : Fin n, MemLp (zeta0 i) 2 P) →
        (∀ i : Fin n, (∫ omega, zeta0 i omega ∂P) = 0) →
        (∀ q s : Fin r,
          (∑ i : Fin n, ∫ omega,
            let z := EuclideanSpace.equiv (Fin r) ℝ (zeta0 i omega)
            z q * z s ∂P) = (1 : Matrix (Fin r) (Fin r) ℝ) q s) →
        (∀ i : Fin n, ∀ᵐ omega ∂P,
          ∀ j : Fin (p + p), |faceDot Gamma j (zeta0 i omega)| ≤ delta) →
        Measurable V0 → 1 ≤ kappa →
        (∀ (a : Fin (p + p) → ℝ) (w : ℝ), 0 < w →
          P.real (V0 ⁻¹' (region Gamma a w \ region Gamma a (-w))) ≤
            C0 * kappa * (w + delta)) →
        Measurable G → Measure.map G P = standardLaw r → IndepFun V0 G P →
        delta * Real.sqrt (L p) ≤ sigma → sigma ≤ 1 → delta ≤ h →
        ∀ (a : Fin (p + p) → ℝ) (k : ℕ), 1 ≤ k →
          (∫ omega, ∑ alpha : Fin k → Fin (p + p),
            Statlib.HighDim.Vocabulary.nuclearNorm
              (weightedHermiteMean P G Gamma a h sigma alpha (V0 omega)) ∂P) ≤
          C1 ^ (k + 1) * h * kappa * L p
:= by
  /- @proof-region region.root.26c73aeffb4b begin -/
  intro C0 hC0
  obtain ⟨CM, hCM, hMean⟩ := aggregate_logistic_tilt_mean_34aee208 C0 hC0
  obtain ⟨CT, hCT, hTrace⟩ := arbitrary_normal_signed_trace_cbaad044 C0 hC0
  let B := 2 * max 1 (2 * CM + 2 * CT)
  have hB : 1 ≤ B := by dsimp [B]; linarith [le_max_left (1 : ℝ) (2 * CM + 2 * CT)]
  refine ⟨B, hB, ?_⟩
  intro Ω mΩ P hP n p r Gamma zeta0 V0 G delta kappa sigma h hn hp hd hr hrow hz hi hzLp hzmean hcov hface hV hkappa hshell hG hLaw hInd hsig hsig1 hdh a k hk
  have hrpos : 1 ≤ r := by
    by_contra! hbad
    have he : r = 0 := by omega
    subst r
    have hbad := hrow ⟨0, hp⟩
    simpa using hbad
  have hunit : ∀ j : Fin (p + p), (∑ q : Fin r, signedNormal Gamma j q ^ 2) = 1 := by
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [signedNormal] using hrow j
    · simpa [signedNormal, ← Fin.natAdd_eq_addNat, neg_sq] using hrow j
  have hL : 1 ≤ L p := by
    have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    rw [L, Real.log_mul (Real.exp_ne_zero 1) (by positivity), Real.log_exp]
    linarith [Real.log_nonneg hpR]
  have hdelta : 0 < delta := by
    by_contra! hle
    have hzero : delta = 0 := le_antisymm hle hd
    have hker : Gamma.mulVecLin.ker = ⊥ := by
      have hdim := Gamma.mulVecLin.finrank_range_add_finrank_ker
      rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, hr,
        Module.finrank_fintype_fun_eq_card] at hdim
      apply Submodule.finrank_eq_zero.mp
      simpa using hdim
    have hz0 (i : Fin n) : ∀ᵐ x ∂P, (zeta0 i x).ofLp = 0 := by
      filter_upwards [hface i] with x hx
      apply (Submodule.mem_bot ℝ).mp
      rw [← hker, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      funext j
      have hj := hx (Fin.castAdd p j)
      have hj' : faceDot Gamma (Fin.castAdd p j) (zeta0 i x) = 0 := by
        rw [hzero] at hj
        exact abs_eq_zero.mp (le_antisymm hj (abs_nonneg _))
      simpa [faceDot, signedNormal, Matrix.mulVec, dotProduct] using hj'
    let q : Fin r := ⟨0, hrpos⟩
    have hc := hcov q q
    have hzint (i : Fin n) : (∫ x, (zeta0 i x).ofLp q * (zeta0 i x).ofLp q ∂P) = 0 := by
      rw [← integral_zero Ω ℝ (μ := P)]
      apply integral_congr_ae
      filter_upwards [hz0 i] with x hx
      rw [hx]
      simp
    change (∑ i : Fin n, ∫ x, (zeta0 i x).ofLp q * (zeta0 i x).ofLp q ∂P) = _ at hc
    simp [hzint] at hc
  have hh : 0 < h := lt_of_lt_of_le hdelta hdh
  have hsigma : 0 < sigma := lt_of_lt_of_le (mul_pos hdelta (Real.sqrt_pos.2 (by linarith))) hsig
  have hM := hMean P r p k hrpos hp hk (signedNormal Gamma) hunit V0 G hV hG hLaw hInd
    delta kappa hd hkappa a h sigma hh hdh hsigma hshell
  let u : Fin (p + p) → Support r := fun j => (EuclideanSpace.equiv (Fin r) ℝ).symm (signedNormal Gamma j)
  have hu : ∀ j, ‖u j‖ = 1 := by
    intro j
    have hs : ‖u j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [u, Real.norm_eq_abs, sq_abs] using hunit j
    nlinarith [norm_nonneg (u j)]
  have hdot : ∀ j x, Inner.inner ℝ (u j) x = faceDot Gamma j x := by
    intro j x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ q : Fin r, x.ofLp q * star (signedNormal Gamma j q)) =
      ∑ q : Fin r, signedNormal Gamma j q * x.ofLp q
    simp only [TrivialStar.star_trivial, mul_comm]
  have hshell' : ∀ c t, 0 < t → P.real (V0 ⁻¹'
      (PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold.region u c t \
        PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold.region u c (-t))) ≤
      C0 * kappa * (t + delta) := by
    intro c t ht
    simpa only [PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold.region, hdot, region] using hshell c t ht
  have hT := hTrace P r p k hrpos hp hk u hu V0 G delta kappa sigma h a
    hdelta hkappa hsigma hh hV hG hLaw hInd hshell'
  have hT' : |∫ omega, (‖G omega‖ ^ 2 - (r : ℝ)) *
      smoother Gamma a h (V0 omega + sigma • G omega) *
      (1 - smoother Gamma a h (V0 omega + sigma • G omega)) ^ k ∂P| ≤
      CT * ((2 : ℝ)^k * h / (k : ℝ)) * kappa *
        (L p + (delta / sigma) * (L p) ^ ((3 : ℝ) / 2)) := by
    simpa only [smoother, faceExp, hdot] using hT
  let D (x : Support r) := 1 + ∑ j, faceExp Gamma a h x j
  let F := smoother Gamma a h
  let pi (j : Fin (p + p)) (x : Support r) := faceWeight Gamma a h x j
  let w (alpha : Fin k → Fin (p + p)) (v g : Support r) :=
    F (v + sigma • g) * ∏ i, pi (alpha i) (v + sigma • g)
  have hD (x : Support r) : 1 ≤ D x := by
    change 1 ≤ 1 + ∑ j, faceExp Gamma a h x j
    have hs : 0 ≤ ∑ j, faceExp Gamma a h x j := Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
    linarith
  have hDp (x : Support r) : 0 < D x := lt_of_lt_of_le zero_lt_one (hD x)
  have hF (x : Support r) : 0 < F x := inv_pos.mpr (hDp x)
  have hFle (x : Support r) : F x ≤ 1 := inv_le_one_of_one_le₀ (hD x)
  have hpip (j : Fin (p + p)) (x : Support r) : 0 < pi j x :=
    mul_pos (hF x) (Real.exp_pos _)
  have hpile (j : Fin (p + p)) (x : Support r) : pi j x ≤ 1 := by
    change (D x)⁻¹ * faceExp Gamma a h x j ≤ 1
    rw [mul_comm, ← div_eq_mul_inv, div_le_one (hDp x)]
    have hj := Finset.single_le_sum (f := faceExp Gamma a h x)
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ j)
    dsimp [D]
    linarith
  have hwp (alpha : Fin k → Fin (p + p)) (v g : Support r) : 0 < w alpha v g := by
    exact mul_pos (hF _) (Finset.prod_pos fun i _ => hpip _ _)
  have hwle (alpha : Fin k → Fin (p + p)) (v g : Support r) : w alpha v g ≤ 1 := by
    exact mul_le_one₀ (hFle _) (Finset.prod_nonneg fun i _ => (hpip _ _).le)
      (Finset.prod_le_one (fun i _ => (hpip _ _).le) (fun i _ => hpile _ _))
  have hsum (v g : Support r) : (∑ alpha, w alpha v g) =
      F (v + sigma • g) * (1 - F (v + sigma • g)) ^ k := by
    have hpi (x : Support r) : (∑ j, pi j x) = 1 - F x := by
      change (∑ j, F x * faceExp Gamma a h x j) = _
      rw [← Finset.mul_sum]
      change (D x)⁻¹ * _ = 1 - (D x)⁻¹
      have hnz := (hDp x).ne'
      field_simp
      dsimp [D]
      ring
    change (∑ alpha : Fin k → Fin (p + p), F (v + sigma • g) * ∏ i, pi (alpha i) (v + sigma • g)) = _
    rw [← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (j : Fin (p + p)) => pi j (v + sigma • g))]
    simp [hpi, Fintype.card_fin]
  have hecont (j : Fin (p + p)) : Continuous (fun x => faceExp Gamma a h x j) := by
    simp only [faceExp, ← hdot]
    exact Real.continuous_exp.comp ((((continuous_inner (𝕜 := ℝ)).comp
      (continuous_const.prodMk continuous_id)).sub continuous_const).div_const h)
  have hDc : Continuous D := continuous_const.add (continuous_finset_sum _ fun j _ => hecont j)
  have hFc : Continuous F := hDc.inv₀ fun x => (hDp x).ne'
  have hwc (alpha : Fin k → Fin (p + p)) : Continuous (fun vg : Support r × Support r => w alpha vg.1 vg.2) := by
    have hx : Continuous (fun vg : Support r × Support r => vg.1 + sigma • vg.2) :=
      continuous_fst.add (continuous_const.smul continuous_snd)
    exact (hFc.comp hx).mul (continuous_finset_prod _ fun i _ => (hFc.mul (hecont (alpha i))).comp hx)
  have hexp (v x y : Support r) (t : ℝ) (j : Fin (p + p)) :
      faceExp Gamma a h (v + sigma • ((1 - t) • x + t • y)) j =
        faceExp Gamma a h (v + sigma • x) j ^ (1 - t) * faceExp Gamma a h (v + sigma • y) j ^ t := by
    simp only [faceExp, ← hdot, inner_add_right, inner_smul_right, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  have hlog (alpha : Fin k → Fin (p + p)) (v x y : Support r) (t : ℝ)
      (ht : 0 < t) (ht' : t < 1) :
      w alpha v x ^ (1 - t) * w alpha v y ^ t ≤ w alpha v ((1 - t) • x + t • y) := by
    let X := v + sigma • x
    let Y := v + sigma • y
    let Z := v + sigma • ((1 - t) • x + t • y)
    let R := D X ^ (1 - t) * D Y ^ t
    have hRp : 0 < R := mul_pos (Real.rpow_pos_of_pos (hDp X) _) (Real.rpow_pos_of_pos (hDp Y) _)
    have ham (A B : ℝ) (hA : 0 ≤ A) (hB' : 0 ≤ B) :
        A ^ (1 - t) * B ^ t / R ≤ (1 - t) * (A / D X) + t * (B / D Y) := by
      rw [show A ^ (1 - t) * B ^ t / R = (A / D X) ^ (1 - t) * (B / D Y) ^ t by
        rw [Real.div_rpow hA (hDp X).le, Real.div_rpow hB' (hDp Y).le]; dsimp [R]; ring]
      exact Real.geom_mean_le_arith_mean2_weighted (by linarith) ht.le
        (div_nonneg hA (hDp X).le) (div_nonneg hB' (hDp Y).le) (by ring)
    have hR : D Z ≤ R := by
      apply (div_le_one hRp).mp
      change (1 + ∑ j, faceExp Gamma a h Z j) / R ≤ 1
      rw [add_div]
      have h0 := ham 1 1 zero_le_one zero_le_one
      simp only [Real.one_rpow, mul_one] at h0
      have hj (j : Fin (p+p)) : faceExp Gamma a h Z j / R ≤
          (1 - t) * (faceExp Gamma a h X j / D X) + t * (faceExp Gamma a h Y j / D Y) := by
        change faceExp Gamma a h (v + sigma • ((1 - t) • x + t • y)) j / R ≤ _
        rw [hexp v x y t]
        exact ham _ _ (Real.exp_pos _).le (Real.exp_pos _).le
      have hjs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (p+p)))) (fun j _ => hj j)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, div_eq_mul_inv, ← Finset.sum_mul] at hjs
      change 1 * R⁻¹ + (∑ j, faceExp Gamma a h Z j) * R⁻¹ ≤ 1
      have hX : (1 + ∑ j, faceExp Gamma a h X j) * (D X)⁻¹ = 1 := mul_inv_cancel₀ (hDp X).ne'
      have hY : (1 + ∑ j, faceExp Gamma a h Y j) * (D Y)⁻¹ = 1 := mul_inv_cancel₀ (hDp Y).ne'
      simp only [div_eq_mul_inv] at h0
      nlinarith [congrArg ((1 - t) * ·) hX, congrArg (t * ·) hY]
    let A (s : Support r) := ∑ i : Fin k, (faceDot Gamma (alpha i) s - a (alpha i)) / h
    have hA : A Z = (1 - t) * A X + t * A Y := by
      dsimp [A, X, Y, Z]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [← hdot, inner_add_right, inner_smul_right]
      ring
    have hform (g : Support r) : w alpha v g = Real.exp (A (v + sigma • g)) / (D (v + sigma • g)) ^ (k + 1) := by
      change (D (v + sigma • g))⁻¹ * (∏ i : Fin k,
        (D (v + sigma • g))⁻¹ * faceExp Gamma a h (v + sigma • g) (alpha i)) = _
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Real.exp_sum, pow_succ, div_eq_mul_inv, mul_inv, ← inv_pow]
      simp only [faceExp]
      ring
    rw [hform, hform, hform]
    change (Real.exp (A X) / D X ^ (k + 1)) ^ (1 - t) *
      (Real.exp (A Y) / D Y ^ (k + 1)) ^ t ≤ Real.exp (A Z) / D Z ^ (k + 1)
    rw [Real.div_rpow (Real.exp_pos _).le (pow_nonneg (hDp X).le _),
      Real.div_rpow (Real.exp_pos _).le (pow_nonneg (hDp Y).le _), ← mul_div_mul_comm,
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    rw [show A X * (1 - t) + A Y * t = A Z by rw [hA]; ring]
    have hpwr (s : Support r) (e : ℝ) : (D s ^ (k + 1)) ^ e = (D s ^ e) ^ (k + 1) := by
      rw [← Real.rpow_natCast (D s) (k+1), ← Real.rpow_natCast (D s ^ e) (k+1),
        ← Real.rpow_mul (hDp s).le, ← Real.rpow_mul (hDp s).le, mul_comm ((k+1 : ℕ) : ℝ) e]
    rw [hpwr X, hpwr Y, ← mul_pow]
    exact (div_le_div_iff₀ (pow_pos hRp _) (pow_pos (hDp Z) _)).mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hDp Z).le hR _) (Real.exp_pos _).le)
  let mass (alpha : Fin k → Fin (p + p)) (v : Support r) := ∫ x, w alpha v (G x) ∂P
  let num (alpha : Fin k → Fin (p + p)) (v : Support r) := ∫ x, w alpha v (G x) • G x ∂P
  let M (alpha : Fin k → Fin (p + p)) (v : Support r) := mass alpha v * ‖(mass alpha v)⁻¹ • num alpha v‖ ^ 2
  let H (g : Support r) := ‖g‖ ^ 2 - (r : ℝ)
  let T (alpha : Fin k → Fin (p + p)) (v : Support r) := ∫ x, H (G x) * w alpha v (G x) ∂P
  change (∫ x, ∑ alpha, M alpha (V0 x) ∂P) ≤ _ at hM
  have hmass_nonneg (alpha : Fin k → Fin (p + p)) (v : Support r) : 0 ≤ mass alpha v :=
    integral_nonneg fun x => (hwp alpha v (G x)).le
  have hpoint (alpha : Fin k → Fin (p + p)) (v : Support r) :
      Statlib.HighDim.Vocabulary.nuclearNorm (weightedHermiteMean P G Gamma a h sigma alpha v) ≤
        2 * M alpha v - T alpha v := by
    have hpair : Continuous (fun g : Support r => (v, g)) := continuous_const.prodMk continuous_id
    have hc : Continuous (w alpha v) := by
      change Continuous ((fun vg : Support r × Support r => w alpha vg.1 vg.2) ∘ (fun g : Support r => (v, g)))
      exact (hwc alpha).comp hpair
    haveI : IsProbabilityMeasure (standardLaw r) := hLaw ▸ Measure.isProbabilityMeasure_map hG.aemeasurable
    have hwint : Integrable (w alpha v) (standardLaw r) :=
      (integrable_const (1 : ℝ)).mono' hc.measurable.aestronglyMeasurable
        (Filter.Eventually.of_forall fun g => by rw [Real.norm_eq_abs, abs_of_pos (hwp alpha v g)]; exact hwle alpha v g)
    have hwpos : 0 < ∫ g, w alpha v g ∂(standardLaw r) := by
      apply (integral_pos_iff_support_of_nonneg (fun g => (hwp alpha v g).le) hwint).2
      have he : Function.support (w alpha v) = Set.univ := by
        ext g
        simp [Function.support, (hwp alpha v g).ne']
      rw [he, measure_univ]
      exact zero_lt_one
    have hmap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
        (f : Support r → E) (hf : Continuous f) :
        (∫ g, f g ∂(standardLaw r)) = ∫ x, f (G x) ∂P := by
      rw [← hLaw]
      exact integral_map hG.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable
    have he : (fun i j : Fin r => ∫ g : Support r,
        ((EuclideanSpace.equiv (Fin r) ℝ) g i * (EuclideanSpace.equiv (Fin r) ℝ) g j - (1 : Matrix (Fin r) (Fin r) ℝ) i j) * w alpha v g ∂(standardLaw r)) =
        weightedHermiteMean P G Gamma a h sigma alpha v := by
      funext i j
      have hcoord (i : Fin r) : Continuous (fun g : Support r => g.ofLp i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
      have hci : Continuous (fun g : Support r => (g.ofLp i * g.ofLp j - (1 : Matrix (Fin r) (Fin r) ℝ) i j) * w alpha v g) :=
        (((hcoord i).mul (hcoord j)).sub continuous_const).mul hc
      refine (hmap (fun g : Support r => (g.ofLp i * g.ofLp j - (1 : Matrix (Fin r) (Fin r) ℝ) i j) * w alpha v g) hci).trans ?_
      unfold weightedHermiteMean
      congr 1
      funext x
      dsimp [w]
      ring
    have hb := logconcave_tilt_nuclear_bound_bbf80a5e r hrpos (w alpha v) hc.measurable
      (fun g => ⟨(hwp alpha v g).le, hwle alpha v g⟩) (hlog alpha v) hwpos
    dsimp only at hb
    have hcn : Continuous (fun g : Support r => w alpha v g • g) := hc.smul continuous_id
    have hct : Continuous (fun g : Support r => H g * w alpha v g) :=
      ((continuous_norm.pow 2).sub continuous_const).mul hc
    rw [he, hmap (w alpha v) hc, hmap (fun g : Support r => w alpha v g • g) hcn] at hb
    change _ ≤ _ - (∫ g, H g * w alpha v g ∂(standardLaw r)) at hb
    rw [hmap (fun g : Support r => H g * w alpha v g) hct] at hb
    change _ ≤ 2 * (mass alpha v * ‖(mass alpha v)⁻¹ • num alpha v‖ ^ 2) - T alpha v
    simpa only [M, mass, num, T, H, mul_assoc] using hb
  have hGSq : Integrable (fun x => ‖G x‖ ^ 2) P := by
    have hμ : MeasurePreserving G P (standardLaw r) := ⟨hG, hLaw⟩
    have hψ : MeasurePreserving ((EuclideanSpace.equiv (Fin r) ℝ).symm)
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r) (standardLaw r) :=
      ⟨WithLp.measurable_toLp _ _, rfl⟩
    have hc : Continuous (fun g : Support r => ‖g‖ ^ 2) := continuous_norm.pow 2
    apply (hμ.integrable_comp hc.stronglyMeasurable.aestronglyMeasurable).2
    apply (hψ.integrable_comp hc.stronglyMeasurable.aestronglyMeasurable).1
    change Integrable (fun g : Fin r → ℝ => ‖(EuclideanSpace.equiv (Fin r) ℝ).symm g‖ ^ 2)
      (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r)
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    refine integrable_finset_sum _ fun j _ => ?_
    have hproj : MeasurePreserving (Function.eval j : (Fin r → ℝ) → ℝ)
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r)
        Statlib.StatFoundation.RandomVariable.Gaussian.standardReal :=
      measurePreserving_eval (fun _ => Statlib.StatFoundation.RandomVariable.Gaussian.standardReal) j
    have h2 : Continuous (fun a : ℝ => a ^ 2) := continuous_id.pow 2
    apply (hproj.integrable_comp h2.stronglyMeasurable.aestronglyMeasurable).2
    have hLp : MemLp (fun a : ℝ => a) 2 Statlib.StatFoundation.RandomVariable.Gaussian.standardReal := by
      simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    exact (memLp_two_iff_integrable_sq continuous_id.stronglyMeasurable.aestronglyMeasurable).1 hLp
  have hHI : Integrable (fun x => H (G x)) P := hGSq.sub (integrable_const (r : ℝ))
  have hwsec (alpha : Fin k → Fin (p+p)) (v : Support r) : Measurable (fun x => w alpha v (G x)) := by
    have hp' : Measurable (fun x : Ω => (v, G x)) := measurable_const.prodMk hG
    change Measurable ((fun vg : Support r × Support r => w alpha vg.1 vg.2) ∘ (fun x : Ω => (v, G x)))
    exact (hwc alpha).measurable.comp hp'
  have hMbnd (alpha : Fin k → Fin (p+p)) (v : Support r) : M alpha v ≤ ∫ x, ‖G x‖ ^ 2 ∂P := by
    let f (x : Ω) := Real.sqrt (w alpha v (G x))
    let g (x : Ω) := f x * ‖G x‖
    have hf0 (x : Ω) : 0 ≤ f x := Real.sqrt_nonneg _
    have hf2 (x : Ω) : f x ^ 2 = w alpha v (G x) := Real.sq_sqrt (hwp alpha v (G x)).le
    have hg0 (x : Ω) : 0 ≤ g x := mul_nonneg (hf0 _) (norm_nonneg _)
    have hfs : Measurable f := Real.continuous_sqrt.measurable.comp (hwsec alpha v)
    have hgs : Measurable g := hfs.mul hG.norm
    have hfI : Integrable (fun x => f x ^ 2) P :=
      (integrable_const (1 : ℝ)).mono' (hfs.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by rw [hf2, Real.norm_eq_abs, abs_of_pos (hwp alpha v (G x))]; exact hwle alpha v (G x))
    have hg2 (x : Ω) : g x ^ 2 ≤ ‖G x‖ ^ 2 := by
      change (f x * ‖G x‖)^2 ≤ _
      rw [mul_pow, hf2]
      exact mul_le_of_le_one_left (sq_nonneg _) (hwle alpha v (G x))
    have hgI : Integrable (fun x => g x ^ 2) P := hGSq.mono' (hgs.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hg2 x)
    have hflp := (memLp_two_iff_integrable_sq hfs.aestronglyMeasurable).2 hfI
    have hglp := (memLp_two_iff_integrable_sq hgs.aestronglyMeasurable).2 hgI
    have hc := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0)
      (by simpa using hflp) (by simpa using hglp)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hc
    have hfe : (∫ x, f x ^ 2 ∂P) = mass alpha v := integral_congr_ae (Filter.Eventually.of_forall hf2)
    have hn1 : ‖num alpha v‖ ≤ ∫ x, f x * g x ∂P := by
      apply (norm_integral_le_integral_norm (fun x => w alpha v (G x) • G x)).trans
      apply le_of_eq
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      change ‖w alpha v (G x) • G x‖ = f x * (f x * ‖G x‖)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hwp alpha v (G x))]
      rw [← mul_assoc, ← pow_two, hf2]
    have hsq : ‖num alpha v‖ ^ 2 ≤ mass alpha v * (∫ x, ‖G x‖ ^ 2 ∂P) := by
      have hi := integral_mono hgI hGSq hg2
      have he := hn1.trans hc
      rw [hfe] at he
      have hb := pow_le_pow_left₀ (norm_nonneg _) he 2
      rw [mul_pow, Real.sq_sqrt (hmass_nonneg alpha v), Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left hi (hmass_nonneg alpha v))
    rcases (hmass_nonneg alpha v).eq_or_lt with hz | hp'
    · rw [show M alpha v = 0 by dsimp [M]; rw [← hz, zero_mul]]
      exact integral_nonneg fun _ => sq_nonneg _
    · have hp0 : 0 < mass alpha v := hp'
      change mass alpha v * ‖(mass alpha v)⁻¹ • num alpha v‖ ^ 2 ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp0), mul_pow, inv_pow]
      have hnz := hp0.ne'
      calc
        _ = ‖num alpha v‖ ^ 2 / mass alpha v := by field_simp <;> ring
        _ ≤ _ := (div_le_iff₀ hp0).2 (by simpa only [mul_comm] using hsq)
  have hbound : (∫ x, ∑ alpha : Fin k → Fin (p+p), Statlib.HighDim.Vocabulary.nuclearNorm
        (weightedHermiteMean P G Gamma a h sigma alpha (V0 x)) ∂P) ≤
      2 * (∫ x, ∑ alpha, M alpha (V0 x) ∂P) -
        (∫ x, H (G x) * F (V0 x + sigma • G x) * (1 - F (V0 x + sigma • G x)) ^ k ∂P) := by
    let ν := Measure.map V0 P
    let μ := Measure.map G P
    haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hV.aemeasurable
    haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hG.aemeasurable
    have hjoint : Measure.map (fun x => (V0 x, G x)) P = ν.prod μ :=
      (indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hG.aemeasurable).mp hInd
    have hCH : Continuous H := (continuous_norm.pow 2).sub continuous_const
    have hHμ : Integrable H μ := (integrable_map_measure hCH.stronglyMeasurable.aestronglyMeasurable hG.aemeasurable).2 hHI
    let J (alpha : Fin k → Fin (p+p)) (vg : Support r × Support r) := H vg.2 * w alpha vg.1 vg.2
    have hJC (alpha : Fin k → Fin (p+p)) : Continuous (J alpha) := (hCH.comp continuous_snd).mul (hwc alpha)
    have hJI (alpha : Fin k → Fin (p+p)) : Integrable (J alpha) (ν.prod μ) := by
      apply (hHμ.norm.comp_snd ν).mono' (hJC alpha).stronglyMeasurable.aestronglyMeasurable
      refine Filter.Eventually.of_forall fun vg => ?_
      change ‖H vg.2 * w alpha vg.1 vg.2‖ ≤ ‖H vg.2‖
      rw [norm_mul, Real.norm_eq_abs (w alpha vg.1 vg.2), abs_of_pos (hwp alpha vg.1 vg.2)]
      exact mul_le_of_le_one_right (norm_nonneg _) (hwle alpha vg.1 vg.2)
    have hsec (alpha : Fin k → Fin (p+p)) (v : Support r) :
        (∫ g, J alpha (v, g) ∂μ) = T alpha v := by
      have hp' : Continuous (fun g : Support r => (v,g)) := continuous_const.prodMk continuous_id
      have hc' : Continuous ((J alpha) ∘ fun g : Support r => (v,g)) := (hJC alpha).comp hp'
      exact integral_map hG.aemeasurable hc'.stronglyMeasurable.aestronglyMeasurable
    have hsecFun (alpha : Fin k → Fin (p+p)) : (fun v => ∫ g, J alpha (v, g) ∂μ) = T alpha :=
      funext (hsec alpha)
    have hTm (alpha : Fin k → Fin (p+p)) : StronglyMeasurable (T alpha) := by
      rw [← hsecFun alpha]
      exact (hJC alpha).stronglyMeasurable.integral_prod_right' (ν := μ)
    have hTI (alpha : Fin k → Fin (p+p)) : Integrable (fun x => T alpha (V0 x)) P := by
      apply (integrable_map_measure (hTm alpha).aestronglyMeasurable hV.aemeasurable).1
      rw [← hsecFun alpha]
      exact (hJI alpha).integral_prod_left
    have hTe (alpha : Fin k → Fin (p+p)) : (∫ x, T alpha (V0 x) ∂P) = ∫ x, J alpha (V0 x, G x) ∂P := by
      calc
        _ = ∫ v, T alpha v ∂ν := (integral_map hV.aemeasurable (hTm alpha).aestronglyMeasurable).symm
        _ = ∫ vg, J alpha vg ∂(ν.prod μ) := by
          simp only [← hsec alpha]
          exact (integral_prod (J alpha) (hJI alpha)).symm
        _ = _ := by
          rw [← hjoint]
          exact integral_map (hV.prodMk hG).aemeasurable (hJC alpha).stronglyMeasurable.aestronglyMeasurable
    have hTI' (alpha : Fin k → Fin (p+p)) : Integrable (fun x => J alpha (V0 x, G x)) P := by
      apply (integrable_map_measure (hJC alpha).stronglyMeasurable.aestronglyMeasurable (hV.prodMk hG).aemeasurable).1
      rw [hjoint]
      exact hJI alpha
    have hTraceSum : (∫ x, ∑ alpha, T alpha (V0 x) ∂P) =
        ∫ x, H (G x) * F (V0 x + sigma • G x) * (1 - F (V0 x + sigma • G x)) ^ k ∂P := by
      rw [integral_finset_sum _ (fun i _ => hTI i)]
      simp only [hTe]
      rw [← integral_finset_sum _ (fun i _ => hTI' i)]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      change (∑ alpha, H (G x) * w alpha (V0 x) (G x)) =
        H (G x) * F (V0 x + sigma • G x) * (1 - F (V0 x + sigma • G x)) ^ k
      rw [← Finset.mul_sum, hsum, mul_assoc]
    have hMI (alpha : Fin k → Fin (p+p)) : Integrable (fun x => M alpha (V0 x)) P := by
      have hw' : Measurable (fun xg : Ω × Ω => w alpha (V0 xg.1) (G xg.2)) := by
        have hp' : Measurable (fun xg : Ω × Ω => (V0 xg.1, G xg.2)) :=
          (hV.comp measurable_fst).prodMk (hG.comp measurable_snd)
        change Measurable ((fun vg : Support r × Support r => w alpha vg.1 vg.2) ∘ (fun xg : Ω × Ω => (V0 xg.1, G xg.2)))
        exact (hwc alpha).measurable.comp hp'
      have hm' : Measurable (fun x => mass alpha (V0 x)) := (hw'.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
      have hn' : Measurable (fun x => num alpha (V0 x)) :=
        ((hw'.smul (hG.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν := P)).measurable
      have hM' : Measurable (fun x => M alpha (V0 x)) := hm'.mul ((hm'.inv.smul hn').norm.pow_const 2)
      refine (integrable_const (∫ x, ‖G x‖ ^ 2 ∂P)).mono' hM'.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun x => ?_
      have hnon : 0 ≤ M alpha (V0 x) := mul_nonneg (hmass_nonneg _ _) (sq_nonneg _)
      change ‖M alpha (V0 x)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg hnon]
      exact hMbnd _ _
    have hMs : Integrable (fun x => ∑ alpha, M alpha (V0 x)) P := integrable_finset_sum _ (fun i _ => hMI i)
    have hTs : Integrable (fun x => ∑ alpha, T alpha (V0 x)) P := integrable_finset_sum _ (fun i _ => hTI i)
    have hsumB : (∫ x, ∑ alpha : Fin k → Fin (p+p), Statlib.HighDim.Vocabulary.nuclearNorm
        (weightedHermiteMean P G Gamma a h sigma alpha (V0 x)) ∂P) ≤
        ∫ x, 2 * (∑ alpha, M alpha (V0 x)) - (∑ alpha, T alpha (V0 x)) ∂P := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun i _ =>
          (Statlib.HighDim.MatrixAnalysis.nuclearNorm_nonneg _).1
      · exact (hMs.const_mul 2).sub hTs
      · refine Filter.Eventually.of_forall fun x => ?_
        change _ ≤ 2 * (∑ alpha, M alpha (V0 x)) - (∑ alpha, T alpha (V0 x))
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun i _ => hpoint i (V0 x)
    rw [integral_sub (hMs.const_mul 2) hTs, integral_const_mul, hTraceSum] at hsumB
    exact hsumB
  have hsimple : L p + delta / sigma * L p ^ ((3 : ℝ) / 2) ≤ 2 * L p := by
    have hL0 : 0 ≤ L p := by linarith
    have hs : delta / sigma * Real.sqrt (L p) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hsigma]
      exact hsig
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add (by linarith : 0 < L p), Real.rpow_one, ← Real.sqrt_eq_rpow]
    calc
      _ = L p + (delta / sigma * Real.sqrt (L p)) * L p := by ring
      _ ≤ 2 * L p := by linarith [mul_le_mul_of_nonneg_right hs hL0]
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hallpow : ∀ j : ℕ, j + 1 ≤ 2 ^ j := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ]
      omega
  have hkpowN := hallpow k
  have hkpow : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast hkpowN
  have hkap : 0 ≤ kappa := by linarith
  have hL0 : 0 ≤ L p := by linarith
  have hdiv : (2 : ℝ)^k * h / (k : ℝ) ≤ (2 : ℝ)^k * h := by
    apply (div_le_iff₀ (by linarith : 0 < (k : ℝ))).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hkR (by positivity : 0 ≤ (2 : ℝ)^k * h)
  have hTb : |∫ x, H (G x) * F (V0 x + sigma • G x) * (1 - F (V0 x + sigma • G x)) ^ k ∂P| ≤
      CT * ((2 : ℝ)^k * h) * kappa * (2 * L p) := by
    refine hT'.trans ?_
    gcongr
  have hMb : CM * ((k : ℝ) + 1) * h * kappa * L p ≤ CM * (2 : ℝ)^k * h * kappa * L p := by
    gcongr
  have hconst : (2 * CM + 2 * CT) * (2 : ℝ)^k ≤ B ^ (k+1) := by
    have hb2 : (2 : ℝ) ≤ B := by dsimp [B]; linarith [le_max_left (1 : ℝ) (2 * CM + 2 * CT)]
    have hbC : 2 * CM + 2 * CT ≤ B := by
      have hm := le_max_right (1 : ℝ) (2 * CM + 2 * CT)
      dsimp [B]
      linarith
    rw [pow_succ, mul_comm (B^k) B]
    exact mul_le_mul hbC (pow_le_pow_left₀ (by norm_num) hb2 k) (by positivity) (by linarith)
  refine hbound.trans ?_
  have hntr := neg_le_abs (∫ x, H (G x) * F (V0 x + sigma • G x) * (1 - F (V0 x + sigma • G x)) ^ k ∂P)
  calc
    _ ≤ (2 * CM + 2 * CT) * (2 : ℝ)^k * h * kappa * L p := by linarith [hM.trans hMb, hntr.trans hTb]
    _ ≤ _ := by gcongr
  /- @proof-region region.root.26c73aeffb4b end -/

end

end Statlib.Imported

