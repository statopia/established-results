import Lean
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Vocabulary
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Base
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.ProvedNodes.Node_3525845265_318a21c5_484debd6
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.ProvedNodes.Node_957212621_139c94c3_2119da12

namespace PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem ridge_weighted_trace_limits_e043af0b : ∀ (n p : ℕ → ℕ) (gamma C : ℝ)
    (hn : ∀ k : ℕ, 0 < n k) (hp : ∀ k : ℕ, 0 < p k)
    (hgamma : 0 < gamma) (hC : 0 < C)
    (haspect : Tendsto (fun k : ℕ => (p k : ℝ) / (n k : ℝ)) atTop (𝓝 gamma))
    (Sigma : (k : ℕ) → Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (hSigma : ∀ k : ℕ, (Sigma k).PosSemidef)
    (hSigmaUpper : ∀ k : ℕ,
      (C • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) - Sigma k).PosSemidef)
    (A : (k : ℕ) → Matrix (Fin (n k)) (Fin (p k)) ℝ)
    (G : ProbabilityMeasure ℝ)
    (hG : (G : Measure ℝ) (Set.Iio (0 : ℝ)) = 0)
    (hweak : ridgeWeakConverges (fun k : ℕ => ridgeCompanionSpectral (A k)) G),
    let gammaP := fun k : ℕ => (p k : ℝ) / (n k : ℝ)
    let Q := fun (k : ℕ) (lam : ℝ) =>
      (ridgeSampleCov (A k) + lam • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ))⁻¹
    let K := fun (k : ℕ) (lam : ℝ) => (p k : ℝ)⁻¹ * Matrix.trace (Sigma k * Q k lam)
    let L := fun (k : ℕ) (lam : ℝ) => (p k : ℝ)⁻¹ * Matrix.trace (Sigma k * (Q k lam) ^ (2 : ℕ))
    let V := fun lam : ℝ => (ridgeStieltjes (G : Measure ℝ) (-(lam : ℂ))).re
    let D := fun lam : ℝ => (ridgeStieltjesDeriv (G : Measure ℝ) (-(lam : ℂ))).re
    let kappa := fun lam : ℝ => gamma⁻¹ * ((lam * V lam)⁻¹ - 1)
    (∀ q : ℚ, 0 < q →
      Tendsto (fun k : ℕ =>
        (q : ℝ) * (ridgeStieltjes (ridgeCompanionSpectral (A k)) (-((q : ℝ) : ℂ))).re -
          (1 + gammaP k * K k (q : ℝ))⁻¹) atTop (𝓝 (0 : ℝ))) →
    ∀ lam : ℝ, 0 < lam →
      0 < V lam ∧
      Tendsto (fun k : ℕ => K k lam) atTop (𝓝 (kappa lam)) ∧
      Tendsto (fun k : ℕ => L k lam) atTop
        (𝓝 ((V lam - lam * D lam) / (gamma * (lam * V lam) ^ (2 : ℕ)))) ∧
      (∀ lamSeq : ℕ → ℝ, (∀ k : ℕ, 0 < lamSeq k) →
        Tendsto lamSeq atTop (𝓝 lam) →
        Tendsto (fun k : ℕ => K k (lamSeq k)) atTop (𝓝 (kappa lam))) := by
  /- @proof-region region.target-node.session.ed100aefb0c39823 begin -/
  intro n p gamma C hn hp hgamma hC haspect Sigma hSigma hSigmaUpper A G hG hweak
  intro gammaP Q K L V D kappa hmatch
  have hVD (x : ℝ) (hx : 0 < x) : HasDerivAt V (-D x) x := by
    have hz : (-(x : ℂ)) ∉ Complex.ofReal '' Set.Ici (0 : ℝ) := by
      rintro ⟨t, ht, he⟩
      have hh : t = -x := by simpa using congrArg Complex.re he
      change 0 ≤ t at ht
      linarith
    have hd := ridge_stieltjes_offcut_derivative_139c94c3 G hG (-(x : ℂ)) hz
    rw [← Complex.ofReal_neg] at hd
    have hid : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    simpa [V, D, Function.comp_def, Complex.ofReal_neg] using
      (hd.real_of_complex.comp x hid)
  have hCpos (k : ℕ) : ridgeCompanionSpectral (A k) (Set.Iio (0 : ℝ)) = 0 := by
    let H := (Matrix.posSemidef_self_mul_conjTranspose (A k)).smul
      (inv_nonneg.mpr (Nat.cast_nonneg (n k) : (0 : ℝ) ≤ (n k : ℝ)))
    change ridgeSpectralMeasure H.isHermitian _ = _
    rw [ridgeSpectralMeasure, Measure.smul_apply, Measure.finset_sum_apply]
    have he (i : Fin (n k)) : H.isHermitian.eigenvalues i ∉ Set.Iio (0 : ℝ) :=
      not_lt_of_ge (H.eigenvalues_nonneg i)
    simp [Set.indicator, he]
  have htest (x : ℝ) (hx : 0 < x) :
      ∃ f : BoundedContinuousFunction ℝ ℝ, (∀ t, 0 < f t) ∧
        ∀ μ : Measure ℝ, μ (Set.Iio (0 : ℝ)) = 0 →
          (ridgeStieltjes μ (-(x : ℂ))).re = ∫ t, f t ∂μ := by
    let g : ℝ → ℝ := fun t => (max t 0 + x)⁻¹
    have hpos (t : ℝ) : 0 < max t 0 + x := by linarith [le_max_right t (0 : ℝ)]
    have hg (t : ℝ) : 0 < g t := inv_pos.mpr (hpos t)
    have hb (t : ℝ) : g t ≤ x⁻¹ :=
      (inv_le_inv₀ (hpos t) hx).2 (by linarith [le_max_right t (0 : ℝ)])
    have hcont : Continuous g := by fun_prop (disch := exact fun t => (hpos t).ne')
    let f := BoundedContinuousFunction.mkOfBound ⟨g, hcont⟩ x⁻¹ (by
      intro a b
      change dist (g a) (g b) ≤ _
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hg a, hg b, hb a, hb b])
    refine ⟨f, hg, ?_⟩
    intro μ hμ
    have hae : ∀ᵐ t ∂μ, t ∈ Set.Ici (0 : ℝ) := by
      rw [ae_iff]
      simpa only [Set.mem_Ici, not_le] using hμ
    rw [ridgeStieltjes, Measure.restrict_eq_self_of_ae_mem hae]
    have he : (∫ t, ((t : ℂ) - -(x : ℂ))⁻¹ ∂μ) = ∫ t, ((f t : ℝ) : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hae] with t ht
      change 0 ≤ t at ht
      change ((t : ℂ) - -(x : ℂ))⁻¹ = ((g t : ℝ) : ℂ)
      simp [g, max_eq_left ht, Complex.ofReal_inv, Complex.ofReal_add]
    rw [he, integral_complex_ofReal, Complex.ofReal_re]
  have hVpos (x : ℝ) (hx : 0 < x) : 0 < V x := by
    obtain ⟨f, hf, he⟩ := htest x hx
    change 0 < (ridgeStieltjes (G : Measure ℝ) (-(x : ℂ))).re
    rw [he _ hG, integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun t => (hf t).le) (f.integrable _)]
    have hs : Function.support (⇑f) = Set.univ := by
      ext t
      simp [Function.support, (hf t).ne']
    rw [hs, IsProbabilityMeasure.measure_univ]
    exact zero_lt_one
  have hVlim (x : ℝ) (hx : 0 < x) : Tendsto
      (fun k => (ridgeStieltjes (ridgeCompanionSpectral (A k)) (-(x : ℂ))).re)
      atTop (𝓝 (V x)) := by
    obtain ⟨f, _, he⟩ := htest x hx
    simpa only [← he _ hG, ← fun k => he _ (hCpos k)] using hweak f
  have hspec (k : ℕ) : ∃ t w : Fin (p k) → ℝ,
      (∀ i, 0 ≤ t i ∧ 0 ≤ w i ∧ w i ≤ C) ∧
      ∀ x : ℝ, 0 < x → K k x = (p k : ℝ)⁻¹ * ∑ i, w i / (t i + x) ∧
        L k x = (p k : ℝ)⁻¹ * ∑ i, w i / (t i + x) ^ (2 : ℕ) := by
    have hS : (ridgeSampleCov (A k)).PosSemidef :=
      (Matrix.posSemidef_conjTranspose_mul_self (A k)).smul
        (inv_nonneg.mpr (Nat.cast_nonneg (n k)))
    obtain ⟨t, w, htw, hf⟩ := ridge_psd_weighted_resolvent_spectral_318a21c5
      (p k) C (ridgeSampleCov (A k)) (Sigma k) hS (hSigma k) (hSigmaUpper k)
    refine ⟨t, w, htw, fun x hx => ?_⟩
    exact ⟨congrArg ((p k : ℝ)⁻¹ * ·) (hf x hx).1, congrArg ((p k : ℝ)⁻¹ * ·) (hf x hx).2⟩
  have hkapD (x : ℝ) (hx : 0 < x) :
      HasDerivAt kappa (-((V x - x * D x) / (gamma * (x * V x) ^ (2 : ℕ)))) x := by
    have hm : HasDerivAt (fun y => y * V y) (V x - x * D x) x := by
      convert (hasDerivAt_id x).mul (hVD x hx) using 1 <;> simp [sub_eq_add_neg]
    have hne : x * V x ≠ 0 := (mul_pos hx (hVpos x hx)).ne'
    convert ((hm.inv hne).sub_const 1).const_mul gamma⁻¹ using 1
    field_simp [hgamma.ne', hne]
  have hRat (q : ℚ) (hq : 0 < q) :
      Tendsto (fun k => K k (q : ℝ)) atTop (𝓝 (kappa (q : ℝ))) := by
    have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
    have hv := (hVlim (q : ℝ) hqr).const_mul (q : ℝ)
    have hb : Tendsto (fun k => (1 + gammaP k * K k (q : ℝ))⁻¹)
        atTop (𝓝 ((q : ℝ) * V (q : ℝ))) := by
      convert hv.sub (hmatch q hq) using 1
      · funext k
        ring
      · ring_nf
    have hi := hb.inv₀ (mul_pos hqr (hVpos _ hqr)).ne'
    have hprod : Tendsto (fun k => gammaP k * K k (q : ℝ)) atTop
        (𝓝 (((q : ℝ) * V (q : ℝ))⁻¹ - 1)) := by
      simpa only [inv_inv, add_sub_cancel_left] using
        hi.sub (tendsto_const_nhds (x := (1 : ℝ)))
    change Tendsto gammaP atTop (𝓝 gamma) at haspect
    have hh := hprod.div haspect hgamma.ne'
    change Tendsto (fun k => (gammaP k * K k (q : ℝ)) / gammaP k) atTop
      (𝓝 ((((q : ℝ) * V (q : ℝ))⁻¹ - 1) / gamma)) at hh
    have he (k : ℕ) : gammaP k ≠ 0 := (div_pos (by exact_mod_cast hp k)
      (by exact_mod_cast hn k)).ne'
    convert hh using 1
    · funext k
      rw [mul_comm (gammaP k), mul_div_cancel_right₀ _ (he k)]
    · unfold kappa
      ring
  have hAvg (k : ℕ) (a : Fin (p k) → ℝ) (B : ℝ) (ha : ∀ i, |a i| ≤ B) :
      |(p k : ℝ)⁻¹ * ∑ i, a i| ≤ B := by
    have hp' : 0 < (p k : ℝ) := by exact_mod_cast hp k
    rw [abs_mul, abs_of_pos (inv_pos.mpr hp')]
    calc
      _ ≤ (p k : ℝ)⁻¹ * (∑ i, |a i|) :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs a _) (inv_pos.mpr hp').le
      _ ≤ (p k : ℝ)⁻¹ * ∑ _i : Fin (p k), B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ha i) (inv_pos.mpr hp').le
      _ = B := by simp [Finset.sum_const, nsmul_eq_mul, hp'.ne']
  have hLip (b : ℝ) (hb : 0 < b) (x y : ℝ) (hx : b ≤ x) (hy : b ≤ y) (k : ℕ) :
      dist (K k x) (K k y) ≤ C / b^2 * dist x y := by
    obtain ⟨t, w, htw, hf⟩ := hspec k
    rw [Real.dist_eq, Real.dist_eq, (hf x (hb.trans_le hx)).1, (hf y (hb.trans_le hy)).1,
      ← mul_sub, ← Finset.sum_sub_distrib]
    apply hAvg
    intro i
    obtain ⟨ht, hw, hwC⟩ := htw i
    have px : 0 < t i + x := by linarith
    have py : 0 < t i + y := by linarith
    have he : w i / (t i + x) - w i / (t i + y) =
        (w i / ((t i + x) * (t i + y))) * (-(x - y)) := by
      field_simp [px.ne', py.ne']
      ring
    have hden : b^2 ≤ (t i + x) * (t i + y) := by
      simpa only [pow_two] using mul_le_mul (show b ≤ t i + x by linarith)
        (show b ≤ t i + y by linarith) hb.le px.le
    rw [he, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hw (mul_nonneg px.le py.le))]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply (div_le_div_iff₀ (mul_pos px py) (by positivity)).2
    exact mul_le_mul hwC hden (by positivity) hC.le
  have htri (a b c : ℝ) : dist a c ≤ dist a b + dist b c := dist_triangle a b c
  have hK (x : ℝ) (hx : 0 < x) : Tendsto (fun k => K k x) atTop (𝓝 (kappa x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (hkapD x hx).continuousAt (ε/3) (by positivity)
    let M : ℝ := C / (x/2)^2
    have hM : 0 < M := by dsimp [M]; positivity
    have hδ' : 0 < min δ (ε/3/M) := by positivity
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show x < x + min δ (ε/3/M) by linarith)
    have hqx : dist (q : ℝ) x < min δ (ε/3/M) := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq)]
      linarith
    have hκ := hcont (hqx.trans_le (min_le_left _ _))
    have hqpos : 0 < q := by exact_mod_cast hx.trans hq
    have hclose := Metric.tendsto_nhds.mp (hRat q hqpos) (ε/3) (by positivity)
    filter_upwards [hclose] with k hk
    have hl := hLip (x/2) (by positivity) (q : ℝ) x (by linarith) (by linarith) k
    change dist (K k (q : ℝ)) (K k x) ≤ M * dist (q : ℝ) x at hl
    have hl' : M * dist (q : ℝ) x < ε/3 := by
      have hh := (lt_div_iff₀ hM).mp (hqx.trans_le (min_le_right _ _))
      linarith
    have h₁ := htri (K k x) (K k (q : ℝ)) (kappa x)
    rw [dist_comm (K k x) (K k (q : ℝ))] at h₁
    linarith [htri (K k (q : ℝ)) (kappa (q : ℝ)) (kappa x)]
  intro lam hlam
  refine ⟨hVpos lam hlam, hK lam hlam, ?_, ?_⟩
  · let B : ℝ := (V lam - lam * D lam) / (gamma * (lam * V lam) ^ (2 : ℕ))
    let F : ℝ → ℕ → ℝ := fun h k => (K k lam - K k (lam+h)) / h
    let f : ℝ → ℝ := fun h => (kappa lam - kappa (lam+h)) / h
    have hF (h : ℝ) (hh : 0 < h) : Tendsto (F h) atTop (𝓝 (f h)) :=
      ((hK lam hlam).sub (hK (lam+h) (by positivity))).div_const h
    have hf : Tendsto f (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (𝓝 B) := by
      have hd := (hkapD lam hlam).tendsto_slope_zero_right.neg
      change Tendsto (fun h : ℝ => -(h⁻¹ • (kappa (lam+h) - kappa lam)))
        (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (𝓝 (- -B)) at hd
      rw [neg_neg] at hd
      convert hd using 1
      funext h
      unfold f
      rw [smul_eq_mul, div_eq_mul_inv]
      ring
    have hdiff (h : ℝ) (hh : 0 < h) (k : ℕ) : dist (L k lam) (F h k) ≤ C*h/lam^3 := by
      obtain ⟨t, w, htw, htr⟩ := hspec k
      have hpos : 0 < lam + h := by positivity
      unfold F
      rw [Real.dist_eq, (htr lam hlam).1, (htr (lam+h) hpos).1, (htr lam hlam).2,
        ← mul_sub, mul_div_assoc, ← Finset.sum_sub_distrib, Finset.sum_div, ← mul_sub,
        ← Finset.sum_sub_distrib]
      apply hAvg
      intro i
      obtain ⟨ht, hw, hwC⟩ := htw i
      have pa : 0 < t i + lam := by linarith
      have pb : 0 < t i + (lam+h) := by linarith
      have he : w i / (t i + lam)^2 -
          (w i / (t i + lam) - w i / (t i + (lam+h))) / h =
          w i * h / ((t i + lam)^2 * (t i + (lam+h))) := by
        field_simp [pa.ne', pb.ne', hh.ne']
        <;> ring
      have ha : lam^2 ≤ (t i + lam)^2 := by
        simpa only [pow_two] using mul_le_mul (show lam ≤ t i + lam by linarith)
          (show lam ≤ t i + lam by linarith) hlam.le pa.le
      have hden : lam^3 ≤ (t i + lam)^2 * (t i + (lam+h)) := by
        calc
          lam^3 = lam^2 * lam := by ring
          _ ≤ (t i + lam)^2 * (t i + (lam+h)) :=
            mul_le_mul ha (by linarith) hlam.le (sq_nonneg _)
      rw [he, abs_of_nonneg (by positivity)]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      exact mul_le_mul (mul_le_mul_of_nonneg_right hwC hh.le) hden (by positivity) (by positivity)
    change Tendsto (fun k => L k lam) atTop (𝓝 B)
    rw [Metric.tendsto_nhds]
    intro ε hε
    haveI : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hsmall : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), h < ε/3 * lam^3 / C :=
      nhdsWithin_le_nhds (eventually_lt_nhds (by positivity))
    have hhpos : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < h := self_mem_nhdsWithin
    have hfclose := Metric.tendsto_nhds.mp hf (ε/3) (by positivity)
    have hex : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0),
        0 < h ∧ h < ε/3 * lam^3 / C ∧ dist (f h) B < ε/3 := by
      filter_upwards [hhpos, hsmall, hfclose] with h hp hs hc using ⟨hp, hs, hc⟩
    obtain ⟨h, hh, hs, hc⟩ := hex.exists
    have herr : C*h/lam^3 < ε/3 := by
      apply (div_lt_iff₀ (by positivity)).2
      have hs' := (lt_div_iff₀ hC).mp hs
      linarith
    have hclose := Metric.tendsto_nhds.mp (hF h hh) (ε/3) (by positivity)
    filter_upwards [hclose] with k hk
    linarith [htri (L k lam) (F h k) B, htri (F h k) (f h) B, hdiff h hh k]
  · intro lamSeq _ hseq
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M : ℝ := C / (lam/2)^2
    have hM : 0 < M := by dsimp [M]; positivity
    have hb : ∀ᶠ k in atTop, lam/2 < lamSeq k := hseq.eventually (Ioi_mem_nhds (by linarith))
    have hclose := Metric.tendsto_nhds.mp hseq (ε/2/M) (by positivity)
    have hfix := Metric.tendsto_nhds.mp (hK lam hlam) (ε/2) (by positivity)
    filter_upwards [hb, hclose, hfix] with k hk hc hf
    have hl := hLip (lam/2) (by positivity) (lamSeq k) lam hk.le (by linarith) k
    change dist (K k (lamSeq k)) (K k lam) ≤ M * dist (lamSeq k) lam at hl
    have hp := (lt_div_iff₀ hM).mp hc
    linarith [htri (K k (lamSeq k)) (K k lam) (kappa lam)]
  /- @proof-region region.target-node.session.ed100aefb0c39823 end -/

end Statlib.Imported

