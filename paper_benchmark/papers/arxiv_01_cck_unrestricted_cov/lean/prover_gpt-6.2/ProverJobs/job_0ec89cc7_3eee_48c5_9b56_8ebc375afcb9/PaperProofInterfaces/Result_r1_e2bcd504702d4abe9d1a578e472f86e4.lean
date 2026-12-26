import Lean
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Vocabulary
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.ProvedNodes
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Base

namespace PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem paper_01e83d9fb8b74bec8195365f08afe244 :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (n p r : ℕ) (delta : ℝ) (u : Fin p → g2Space r)
        (orig copy copyAlt : Fin n → Ω → g2Space r) (G : Ω → g2Space r),
        0 < n → 0 < p → 0 < r → r ≤ p → 0 ≤ delta →
        (∀ j : Fin p, ‖u j‖ = 1) →
        Function.Injective (fun (x : g2Space r) (j : Fin p) => g2Dot (u j) x) →
        (∀ i : Fin n, Measurable (orig i) ∧ Measurable (copy i) ∧ Measurable (copyAlt i)) →
        (∀ i : Fin n, IdentDistrib (copy i) (orig i) P P ∧
          IdentDistrib (copyAlt i) (orig i) P P) →
        (∀ i : Fin n, MemLp (orig i) 2 P) →
        (∀ i : Fin n, (∫ ω, orig i ω ∂P) = 0) →
        (∀ d e : Fin r,
          (∑ i : Fin n, ∫ ω, orig i ω d * orig i ω e ∂P) = if d = e then 1 else 0) →
        (∀ i : Fin n, ∀ᵐ ω ∂P, g2Envelope (g2SignedNormals u) (orig i ω) ≤ delta) →
        Measurable G →
        Measure.map (fun (ω : Ω) (d : Fin r) => G ω d) P =
          _root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r →
        ∀ (h : ℝ), 0 < h → A * delta ≤ h →
          let L : ℝ := Real.log (Real.exp 1 * (p : ℝ))
          let eps : ℝ := L * h ^ (2 : ℕ)
          eps < 1 / 4 →
          ∀ (a : Fin (p + p) → ℝ) (t : ℝ), 0 < t → t < 1 →
            ∀ (mask : Fin n → Ω → Bool),
              (∀ i : Fin n, Measurable (mask i)) →
              (∀ i : Fin n, P.real {ω | mask i ω = true} = (1 - t) / (1 + t) ^ (2 : ℕ)) →
              g2JointlyIndependent P orig copy copyAlt mask G →
              let m : ℝ := 2 * (p : ℝ)
              let U := g2SignedNormals u
              let v : ℝ := t + eps
              let scale : ℝ := Real.sqrt (1 + eps)
              let b : Fin (p + p) → ℝ := fun j => scale * a j
              let ell : ℝ := scale * h
              let average := g2Average P orig copy copyAlt mask G t eps
              let single := average (g2SingleIntegrand U b ell)
              let pair := fun (j k : Fin (p + p)) => average (g2PairIntegrand U b ell j k)
              let total := average (g2TotalIntegrand U b ell)
              |single| ≤ C * m * (r : ℝ) * delta ^ (2 : ℕ) / v ^ ((3 : ℝ) / 2) ∧
              (∀ j k : Fin (p + p), j < k →
                let nu := g2Angle U j k
                (0 < nu → |pair j k| ≤ C * min
                  (delta ^ (2 : ℕ) * nu / h ^ (2 : ℕ))
                  ((r : ℝ) * delta ^ (2 : ℕ) / (nu * v))) ∧
                (nu = 0 → pair j k = 0)) ∧
              |total| ≤ C * m * (r : ℝ) * delta ^ (2 : ℕ) / v ^ ((3 : ℝ) / 2) +
                C * m ^ (2 : ℕ) * Real.sqrt (r : ℝ) * delta ^ (2 : ℕ) / (h * Real.sqrt v)
:= by
  /- @proof-region region.root.4e14632cb128 begin -/
  obtain ⟨Kg, hKg, gaussianEstimate⟩ := gaussian_weighted_remainder_bound_00136a4c
  obtain ⟨Ka, hKa, angularEstimate⟩ := angular_direct_pair_bound_2bfce88b
  let C : ℝ := 32 * (Kg + Ka)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨8, C, by norm_num, hC, ?_⟩
  intro Ω inst P instP n p r delta u orig copy copyAlt G hn hp hr hrp hdelta hu huinj
    hmeas hdist hlp hmean hcov henv hG hGlaw h hh hwidth L eps heps a t ht ht1 mask hmask hmaskLaw hind
    m U v scale b ell average single pair total
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hL : 1 ≤ L := by
    change 1 ≤ Real.log (Real.exp 1 * (p : ℝ))
    have hexp : Real.exp 1 ≤ Real.exp 1 * (p : ℝ) := by nlinarith [Real.exp_pos 1]
    calc
      1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := by gcongr
  have hepspos : 0 < eps := by
    change 0 < L * h ^ 2
    exact mul_pos (by linarith) (by positivity)
  have hv : 0 < v := by dsimp [v]; positivity
  have hscale : 1 ≤ scale := by
    change 1 ≤ Real.sqrt (1 + eps)
    exact Real.one_le_sqrt.mpr (by linarith)
  have hhell : h ≤ ell := by
    change h ≤ scale * h
    nlinarith
  have hell : 0 < ell := lt_of_lt_of_le hh hhell
  have hwidthell : 8 * delta ≤ ell := hwidth.trans hhell
  have hU : ∀ j, ‖U j‖ = 1 := by
    intro j
    refine Fin.addCases (motive := fun j => ‖U j‖ = 1) ?_ ?_ j
    · intro k
      simpa [U, g2SignedNormals] using hu k
    · intro k
      change ‖g2SignedNormals u (Fin.natAdd p k)‖ = 1
      rw [g2SignedNormals, Fin.addCases_right]
      simpa using hu k
  have hsplit := g2_fourth_derivative_face_decomposition_f42ff0b9
    (p + p) r U hU b ell hell
  let rateS : ℝ := C * m * (r : ℝ) * delta ^ 2 / v ^ ((3 : ℝ) / 2)
  let rateP : ℝ := C * Real.sqrt (r : ℝ) * delta ^ 2 / (h * Real.sqrt v)
  have hrateP : 0 ≤ rateP := by dsimp [rateP]; positivity
  have hpairFromMin (j k : Fin (p + p))
      (hpair : (0 < g2Angle U j k → |pair j k| ≤ C * min
        (delta ^ 2 * g2Angle U j k / h ^ 2)
        ((r : ℝ) * delta ^ 2 / (g2Angle U j k * v))) ∧
        (g2Angle U j k = 0 → pair j k = 0)) : |pair j k| ≤ rateP := by
    let nu := g2Angle U j k
    have hnu : 0 ≤ nu := Real.sqrt_nonneg _
    rcases hnu.eq_or_lt with hzero | hpos
    · rw [hpair.2 hzero.symm, abs_zero]
      exact hrateP
    · let x : ℝ := delta ^ 2 * nu / h ^ 2
      let y : ℝ := (r : ℝ) * delta ^ 2 / (nu * v)
      have hx : 0 ≤ x := by dsimp [x]; positivity
      have hy : 0 ≤ y := by dsimp [y]; positivity
      have hmin : 0 ≤ min x y := le_min hx hy
      have hbound : |pair j k| ≤ C * min x y := hpair.1 hpos
      have hmul : (C * min x y) ^ 2 ≤ C ^ 2 * (x * y) := by
        have h1 := mul_le_mul (min_le_left x y) (min_le_right x y) hmin hx
        calc
          (C * min x y) ^ 2 = C ^ 2 * (min x y * min x y) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg C)
      have hsq : C ^ 2 * (x * y) = rateP ^ 2 := by
        have hs := Real.sq_sqrt hv.le
        have hsr := Real.sq_sqrt (show (0 : ℝ) ≤ r by positivity)
        change C ^ 2 * ((delta ^ 2 * nu / h ^ 2) *
          ((r : ℝ) * delta ^ 2 / (nu * v))) =
          (C * Real.sqrt (r : ℝ) * delta ^ 2 / (h * Real.sqrt v)) ^ 2
        simp only [div_pow (C * Real.sqrt (r : ℝ) * delta ^ 2), mul_pow, hs, hsr]
        field_simp [hh.ne', hv.ne', hpos.ne']
        <;> ring
      rw [hsq] at hmul
      have hnonneg : 0 ≤ C * min x y := mul_nonneg hC.le hmin
      exact hbound.trans (by nlinarith)
  have hfinish (hS : |single| ≤ rateS)
      (hP : ∀ j k : Fin (p + p), j < k →
        (0 < g2Angle U j k → |pair j k| ≤ C * min
          (delta ^ 2 * g2Angle U j k / h ^ 2)
          ((r : ℝ) * delta ^ 2 / (g2Angle U j k * v))) ∧
        (g2Angle U j k = 0 → pair j k = 0))
      (hT : total = single + ∑ j : Fin (p + p),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (p + p) => j < k), pair j k) :
      |total| ≤ rateS + C * m ^ 2 * Real.sqrt (r : ℝ) * delta ^ 2 / (h * Real.sqrt v) := by
    have hm : ((p + p : ℕ) : ℝ) = m := by push_cast; dsimp [m]; ring
    have hsum : |∑ j : Fin (p + p),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (p + p) => j < k), pair j k| ≤ m ^ 2 * rateP := by
      calc
        _ ≤ ∑ j : Fin (p + p), ∑ k ∈ Finset.univ.filter
            (fun k : Fin (p + p) => j < k), |pair j k| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (p + p), ∑ _k : Fin (p + p), rateP := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (Finset.sum_le_sum fun k hk => hpairFromMin j k
            (hP j k (Finset.mem_filter.mp hk).2)).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hrateP)
        _ = _ := by simp [hm]; ring
    rw [hT]
    refine (abs_add_le _ _).trans ?_
    calc
      _ ≤ rateS + m ^ 2 * rateP := add_le_add hS hsum
      _ = _ := by dsimp [rateP]; ring
  have hmpos : 0 < p + p := by omega
  let Q : Measure (Ω × g2Space r) := P.prod (Measure.map G P)
  let c (i : Fin n) (z : Ω × g2Space r) := copy i z.1
  let cAlt (i : Fin n) (z : Ω × g2Space r) := copyAlt i z.1
  let X (i : Fin n) (z : Ω × g2Space r) : g2Space r :=
    (1 + t) • (if mask i z.1 = true then orig i z.1 else 0)
  let G1 (z : Ω × g2Space r) := G z.1
  let sigma := Real.sqrt (v / 2)
  let GA (z : Ω × g2Space r) : g2Space r := sigma • z.2
  let Gfull (z : Ω × g2Space r) : g2Space r := GA z + sigma • G1 z
  let V0 (z : Ω × g2Space r) := (∑ i, X i z) + GA z
  let Y (z : Ω × g2Space r) := (∑ i, X i z) + Gfull z
  let shift (i : Fin n) (s : ℝ) (z : Ω × g2Space r) :=
    -X i z + (s * (1 + t)) • c i z
  have hdata := g2_calibrated_split_path_setup_9e709ab6 P n (p + p) r U delta t eps
    orig copy copyAlt mask G hn hmpos hr hdelta ht ht1 hepspos heps
    (fun i => ⟨(hmeas i).1, (hmeas i).2.1, (hmeas i).2.2, hmask i⟩)
    hG hind hdist hlp hmean hcov henv hmaskLaw hGlaw
  dsimp only at hdata
  obtain ⟨hQ, hmData, hmG0, hmG1, hmGA, hmGfull, hmV0, hmY, hXdata, hcData,
    hcCov, hshiftBound, hG1Law, hgaussA, hmeanA, hgaussFull, hmeanFull,
    hindA, hindFull, hcovSplit, hcopyV, hcopyY, hreserve, hEvalLaw, hSplitY⟩ := hdata
  letI : IsProbabilityMeasure Q := hQ
  have hsigma : 0 < sigma := by dsimp [sigma]; positivity
  have hsigma2 : sigma ^ 2 = v / 2 := Real.sq_sqrt (by positivity)
  have hGaussianQ := @gaussianEstimate (Ω × g2Space r) _ Q _ n (p + p) r U X GA
    delta ell (1 - t + (t + eps) / 2) hmpos hr hU
    (fun i => (hmData i).1) (fun i => (hXdata i).1) (fun i => (hXdata i).2.1)
    hmGA hgaussA hmeanA hindA hdelta hell hwidthell (fun i => (hXdata i).2.2)
    (by linarith) (by linarith) (fun j k => (hcovSplit j k).1) sigma hsigma b
  have hAngularQ := @angularEstimate (Ω × g2Space r) _ Q _ n (p + p) r U X Gfull
    delta ell (1 + eps) hmpos hr hU
    (fun i => (hmData i).1) (fun i => (hXdata i).1) (fun i => (hXdata i).2.1)
    hmGfull hgaussFull hmeanFull hindFull hdelta hell hwidthell (fun i => (hXdata i).2.2)
    (by linarith) (by linarith) (fun j k => (hcovSplit j k).2)
  let pick (alt : Bool) (a : g2Space r × g2Space r) := if alt then a.2 else a.1
  let D (alt : Bool) (i : Fin n) (ω : Ω × g2Space r) := pick alt (c i ω, cAlt i ω)
  have mpick (a : Bool) : Measurable (pick a) := by
    cases a
    · exact measurable_fst
    · exact measurable_snd
  have mD (a : Bool) (i : Fin n) : Measurable (D a i) :=
    (mpick a).comp ((hmData i).2.1.prodMk (hmData i).2.2.1)
  have lpD (a : Bool) (i : Fin n) : MemLp (D a i) 2 Q := by
    cases a
    · exact (hcData i).1
    · exact (hcData i).2.1
  have envD (a : Bool) (i : Fin n) : ∀ᵐ ω ∂Q, g2Envelope U (D a i ω) ≤ delta := by
    cases a
    · exact (hcData i).2.2.mono fun _ h => h.1
    · exact (hcData i).2.2.mono fun _ h => h.2
  have covD (a : Bool) (j k : Fin r) :
      (∑ i, ∫ ω, D a i ω j * D a i ω k ∂Q) = if j = k then 1 else 0 := by
    cases a
    · exact (hcCov j k).1
    · exact (hcCov j k).2
  have indDV (a : Bool) : IndepFun (fun ω i => D a i ω) V0 Q := by
    exact hcopyV.comp (φ := fun f i => pick a (f i)) (ψ := id)
      (measurable_pi_lambda _ fun i => (mpick a).comp (measurable_pi_apply i)) measurable_id
  have indDY (a c₁ c₂ : Bool) :
      IndepFun (fun ω i => (D a i ω, D c₁ i ω, D c₂ i ω)) Y Q := by
    exact hcopyY.comp (φ := fun f i => (pick a (f i), pick c₁ (f i), pick c₂ (f i))) (ψ := id)
      (measurable_pi_lambda _ fun i => ((mpick a).prodMk ((mpick c₁).prodMk (mpick c₂))).comp
        (measurable_pi_apply i)) measurable_id
  have hDot (x : g2Space r) : Continuous (g2Dot x) := by
    unfold g2Dot
    fun_prop
  have hDotInner (x y : g2Space r) : g2Dot x y = inner ℝ x y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [g2Dot, dotProduct, mul_comm]
  have hRho (j k : Fin (p + p)) : |g2Dot (U j) (U k)| ≤ 1 := by
    rw [hDotInner]
    simpa only [hU, one_mul] using abs_real_inner_le_norm (U j) (U k)
  have proj (x : g2Space r) (j : Fin (p + p)) : |g2Dot (U j) x| ≤ g2Envelope U x := by
    unfold g2Envelope
    exact le_ciSup (Finite.bddAbove_range (fun k => |g2Dot (U k) x|)) j
  have remAngular (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (a c₁ c₂ : Bool) :=
    hAngularQ n (D a) (D c₁) (D c₂) (fun i => shift i s)
      (fun i => ⟨mD a i, mD c₁ i, mD c₂ i⟩) (indDY a c₁ c₂)
      (fun i => (envD a i).and ((envD c₁ i).and (envD c₂ i)))
      (fun i => ⟨lpD c₁ i, lpD c₂ i⟩) (fun j k => ⟨covD c₁ j k, covD c₂ j k⟩)
      (fun i => (hmData i).2.2.2 s) (fun i => hshiftBound i s hs) b
  have remGauss (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (a c₁ c₂ : Bool)
      (cf : g2Space r → g2Space r → ℝ) (mcf : Measurable (fun x : g2Space r × g2Space r => cf x.1 x.2))
      (hcf : ∀ x y, g2Envelope U x ≤ delta → g2Envelope U y ≤ delta → |cf x y| ≤ 4 * delta ^ 2)
      (alpha : Fin (p + p) ⊕ {jk : Fin (p + p) × Fin (p + p) // 0 < g2Angle U jk.1 jk.2}) := by
    let coeff (i : Fin n) (ω : Ω × g2Space r) := cf (D c₁ i ω) (D c₂ i ω)
    have iG : IndepFun G1 (fun ω => (V0 ω, fun i => (D a i ω, coeff i ω, shift i s ω))) Q := by
      let φ (x : g2Space r × (Fin n → g2Space r × g2Space r × g2Space r)) :=
        (x.1, fun i =>
          let v := x.2 i
          let y := (v.1, v.2.1)
          (pick a y, cf (pick c₁ y) (pick c₂ y), -v.2.2 + (s * (1 + t)) • v.1))
      have mφ : Measurable φ := by
        refine measurable_fst.prodMk (measurable_pi_lambda _ fun i => ?_)
        have mV : Measurable (fun x : g2Space r × (Fin n → g2Space r × g2Space r × g2Space r) => x.2 i) :=
          (measurable_pi_apply i).comp measurable_snd
        have mY := mV.fst.prodMk mV.snd.fst
        exact ((mpick a).comp mY).prodMk
          ((mcf.comp (((mpick c₁).comp mY).prodMk ((mpick c₂).comp mY))).prodMk
            (mV.snd.snd.neg.add (measurable_const.smul mV.fst)))
      exact hreserve.comp (φ := id) (ψ := φ) measurable_id mφ
    exact hGaussianQ alpha n (D a) coeff (fun i => shift i s) G1
      (fun i => ⟨mD a i, mcf.comp ((mD c₁ i).prodMk (mD c₂ i)), (hmData i).2.2.2 s⟩)
      (fun i => ((envD c₁ i).and (envD c₂ i)).mono fun ω h => hcf _ _ h.1 h.2)
      (fun i => hshiftBound i s hs) (lpD a) (indDV a) (covD a) hmG1 hG1Law iG
  let S (j : Fin (p + p)) (x d z w : g2Space r) :=
    -ell⁻¹ * (g2Dot (U j) z * g2Dot (U j) w *
      g2Directional d (g2Directional d (g2Directional (U j)
        (fun y => g2Smoother U b ell y * g2Pi U b ell j y))) x)
  let RQ (F : g2Space r → g2Space r → g2Space r → g2Space r → ℝ)
      (s : ℝ) (a c₁ c₂ : Bool) :=
    ∑ i : Fin n, ∫ ω, F (Y ω + shift i s ω) (D a i ω) (D c₁ i ω) (D c₂ i ω) ∂Q
  have mcfS (j : Fin (p + p)) :
      Measurable (fun x : g2Space r × g2Space r => g2Dot (U j) x.1 * g2Dot (U j) x.2) :=
    ((hDot (U j)).measurable.comp measurable_fst).mul ((hDot (U j)).measurable.comp measurable_snd)
  have hcfS (j : Fin (p + p)) (x y : g2Space r) (hx : g2Envelope U x ≤ delta)
      (hy : g2Envelope U y ≤ delta) : |g2Dot (U j) x * g2Dot (U j) y| ≤ 4 * delta ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul ((proj x j).trans hx) ((proj y j).trans hy) (abs_nonneg _) hdelta).trans (by nlinarith [sq_nonneg delta])
  have mcfP (j k : Fin (p + p)) : Measurable (fun x : g2Space r × g2Space r => g2Bilinear U j k x.1 x.2) := by
    unfold g2Bilinear
    exact ((((hDot (U j)).measurable.comp measurable_fst).mul ((hDot (U k)).measurable.comp measurable_snd)).add
      (((hDot (U k)).measurable.comp measurable_fst).mul ((hDot (U j)).measurable.comp measurable_snd))).sub
      (measurable_const.mul ((mcfS j).add (mcfS k)))
  have hcfP (j k : Fin (p + p)) (x y : g2Space r) (hx : g2Envelope U x ≤ delta)
      (hy : g2Envelope U y ≤ delta) : |g2Bilinear U j k x y| ≤ 4 * delta ^ 2 := by
    have hp' (l k : Fin (p + p)) : |g2Dot (U l) x * g2Dot (U k) y| ≤ delta ^ 2 := by
      rw [abs_mul, pow_two]
      exact mul_le_mul ((proj x l).trans hx) ((proj y k).trans hy) (abs_nonneg _) hdelta
    unfold g2Bilinear
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (hp' j k) (hp' k j)))
      (show |g2Dot (U j) (U k) * (g2Dot (U j) x * g2Dot (U j) y + g2Dot (U k) x * g2Dot (U k) y)| ≤
          1 * (delta ^ 2 + delta ^ 2) by
        rw [abs_mul]
        exact mul_le_mul (hRho j k) ((abs_add_le _ _).trans (add_le_add (hp' j j) (hp' k k)))
          (abs_nonneg _) zero_le_one)).trans (by ring_nf; exact le_rfl))
  have hvpow : v ^ ((3 : ℝ) / 2) = v * Real.sqrt v := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hv, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hsigmaLower : Real.sqrt v / 2 ≤ sigma := by
    have hsqv := Real.sq_sqrt hv.le
    have hnv := Real.sqrt_nonneg v
    nlinarith
  have boundSQ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (a c₁ c₂ : Bool) (j : Fin (p+p)) :
      |RQ (S j) s a c₁ c₂| ≤ 4 * Kg * (r : ℝ) * delta ^ 2 / v ^ ((3 : ℝ) / 2) := by
    have hg := remGauss s hs a c₁ c₂ _ (mcfS j) (hcfS j) (.inl j)
    dsimp only at hg
    have hArg (ω : Ω × g2Space r) : (∑ i, X i ω) + GA ω + sigma • G1 ω = Y ω := (hSplitY ω).symm
    have hbase : |RQ (S j) s a c₁ c₂| ≤ Kg * |-1 / ell| * (sigma ^ 3)⁻¹ * delta ^ 2 * (r : ℝ) * ell := by
      simpa only [RQ, S, Finset.mul_sum, ← integral_const_mul, neg_div, one_div, hArg] using hg
    have hEq : Kg * |-1 / ell| * (sigma ^ 3)⁻¹ * delta ^ 2 * (r : ℝ) * ell =
        Kg * (r : ℝ) * delta ^ 2 / (v / 2 * sigma) := by
      rw [neg_div, abs_neg, abs_of_pos (by positivity : 0 < 1 / ell),
        show sigma ^ 3 = sigma ^ 2 * sigma by ring, hsigma2]
      field_simp [hell.ne', hv.ne', hsigma.ne']
      <;> ring
    rw [hEq] at hbase
    rw [hvpow]
    refine hbase.trans ?_
    have hd1 : 0 < v / 2 * sigma := by positivity
    have hd2 : 0 < v * Real.sqrt v := by positivity
    apply (div_le_div_iff₀ hd1 hd2).2
    have hden : v * Real.sqrt v ≤ 4 * (v / 2 * sigma) := by
      have := mul_le_mul_of_nonneg_left hsigmaLower hv.le
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hden (show 0 ≤ Kg * (r : ℝ) * delta ^ 2 by positivity)]
  have boundPQ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (a c₁ c₂ : Bool) (j k : Fin (p+p))
      (hnu : 0 < g2Angle U j k) :
      |RQ (g2PairIntegrand U b ell j k) s a c₁ c₂| ≤
        4 * Kg * (r : ℝ) * delta ^ 2 / (g2Angle U j k * v) := by
    have hg := remGauss s hs a c₁ c₂ _ (mcfP j k) (hcfP j k) (.inr ⟨(j,k), hnu⟩)
    dsimp only at hg
    have hArg (ω : Ω × g2Space r) : (∑ i, X i ω) + GA ω + sigma • G1 ω = Y ω := (hSplitY ω).symm
    have hbase : |RQ (g2PairIntegrand U b ell j k) s a c₁ c₂| ≤
        Kg * |2 / ell ^ 2| * (sigma ^ 2)⁻¹ * delta ^ 2 * (r : ℝ) *
          (ell ^ 2 / g2Angle U j k) := by
      simpa only [RQ, g2PairIntegrand, Finset.mul_sum, ← integral_const_mul, mul_assoc, hArg] using hg
    refine hbase.trans_eq ?_
    rw [abs_of_pos (by positivity : 0 < 2 / ell ^ 2), hsigma2]
    field_simp [hell.ne', hv.ne', hnu.ne']
    <;> ring
  obtain ⟨hWs, hWp, ⟨B, hB⟩, _, _⟩ :=
    logistic_weight_differentials_a72177c1 U b ell hmpos hr hU hell
  let WS (j : Fin (p+p)) (x : g2Space r) := g2Smoother U b ell x * g2Pi U b ell j x
  let WP (j k : Fin (p+p)) (x : g2Space r) := WS j x * g2Pi U b ell k x
  let T2 (W : g2Space r → ℝ) (x d : g2Space r) := g2Directional d (g2Directional d W) x
  let T3 (W : g2Space r → ℝ) (u x d : g2Space r) :=
    g2Directional d (g2Directional d (g2Directional u W)) x
  have hDstep (W : g2Space r → ℝ) (hW : ContDiff ℝ 3 W)
      (k : ℕ) (hk : k < 3) (v : Fin k → g2Space r) (z x : g2Space r) :
      g2Directional z (fun y => iteratedFDeriv ℝ k W y v) x =
        iteratedFDeriv ℝ (k+1) W x (Fin.cons z v) := by
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => g2Space r) ℝ v
    have hk' : (k : WithTop ℕ∞) < 3 := by exact_mod_cast hk
    have hdif := (hW.differentiable_iteratedFDeriv hk' x).hasFDerivAt
    have hc := (L.hasFDerivAt.comp x hdif).fderiv
    rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
    change fderiv ℝ (L ∘ fun y => iteratedFDeriv ℝ k W y) x z = _
    rw [hc]
    rfl
  have hT2' (W : g2Space r → ℝ) (hW : ContDiff ℝ 3 W) (d u x : g2Space r) :
      g2Directional d (g2Directional u W) x =
        iteratedFDeriv ℝ 2 W x (Fin.cons d (fun _ : Fin 1 => u)) := by
    have h1 : g2Directional u W = fun x => iteratedFDeriv ℝ 1 W x (fun _ => u) := by
      funext x
      rw [iteratedFDeriv_one_apply]
      rfl
    rw [h1]
    exact hDstep W hW 1 (by decide) _ d x
  have hT2 (W : g2Space r → ℝ) (hW : ContDiff ℝ 3 W) (x d : g2Space r) :
      T2 W x d = iteratedFDeriv ℝ 2 W x (Fin.cons d (fun _ : Fin 1 => d)) := hT2' W hW d d x
  have hT3 (W : g2Space r → ℝ) (hW : ContDiff ℝ 3 W) (u x d : g2Space r) :
      T3 W u x d = iteratedFDeriv ℝ 3 W x (Fin.cons d (Fin.cons d (fun _ : Fin 1 => u))) := by
    unfold T3
    rw [show g2Directional d (g2Directional u W) = fun y =>
      iteratedFDeriv ℝ 2 W y (Fin.cons d (fun _ : Fin 1 => u)) from funext (hT2' W hW d u)]
    exact hDstep W hW 2 (by decide) _ d x
  have cT2 (W : g2Space r → ℝ) (hW : ContDiff ℝ 3 W) :
      Continuous (fun x : g2Space r × g2Space r => T2 W x.1 x.2) := by
    simp_rw [hT2 W hW]
    have hc := hW.continuous_iteratedFDeriv (m := 2) (by decide)
    have hd : Continuous (fun x : g2Space r × g2Space r =>
        (Fin.cons x.2 (fun _ : Fin 1 => x.2) : Fin 2 → g2Space r)) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    fun_prop
  have cT3 (W : g2Space r → ℝ) (hW : ContDiff ℝ 3 W) (u : g2Space r) :
      Continuous (fun x : g2Space r × g2Space r => T3 W u x.1 x.2) := by
    simp_rw [hT3 W hW]
    have hc := hW.continuous_iteratedFDeriv (m := 3) (by decide)
    have hd : Continuous (fun x : g2Space r × g2Space r =>
        (Fin.cons x.2 (Fin.cons x.2 (fun _ : Fin 1 => u)) : Fin 3 → g2Space r)) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_snd
      · exact continuous_snd
      · exact continuous_const
    fun_prop
  have hBS (j : Fin (p+p)) (x d : g2Space r) :
      ‖T3 (WS j) (U j) x d‖ ≤ B * ‖d‖ ^ 2 := by
    rw [hT3 (WS j) (hWs j)]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [hU, pow_two, ← mul_assoc]
    gcongr
    exact (hB 3 (by decide) x).1 j
  have hBP (j k : Fin (p+p)) (x d : g2Space r) :
      ‖T2 (WP j k) x d‖ ≤ B * ‖d‖ ^ 2 := by
    rw [hT2 (WP j k) (hWp j k)]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Fin.prod_univ_succ]
    simp [pow_two, ← mul_assoc]
    gcongr
    exact (hB 2 (by decide) x).2 j k
  let E := g2Space r
  let Fn := E → E → E → E → ℝ
  let unc (F : Fn) (x : E × E × E × E) := F x.1 x.2.1 x.2.2.1 x.2.2.2
  have mS (j : Fin (p+p)) : Measurable (unc (S j)) := by
    exact measurable_const.mul
      (((mcfS j).comp (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd)).mul
        ((cT3 (WS j) (hWs j) (U j)).measurable.comp (measurable_fst.prodMk measurable_snd.fst)))
  have mP (j k : Fin (p+p)) : Measurable (unc (g2PairIntegrand U b ell j k)) := by
    exact (measurable_const.mul ((mcfP j k).comp (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd))).mul
      ((cT2 (WP j k) (hWp j k)).measurable.comp (measurable_fst.prodMk measurable_snd.fst))
  let Good (F : Fn) := Measurable (unc F) ∧ ∃ M : ℝ, 0 ≤ M ∧
    ∀ x d z w : E, g2Envelope U z ≤ delta → g2Envelope U w ≤ delta → ‖F x d z w‖ ≤ M * ‖d‖ ^ 2
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) ((hB 2 (by decide) 0).1 ⟨0, hmpos⟩)
  have goodS (j : Fin (p+p)) : Good (S j) := by
    refine ⟨mS j, ‖-ell⁻¹‖ * (4 * delta ^ 2) * B, by positivity, ?_⟩
    intro x d z w hz hw
    change ‖-ell⁻¹ * ((g2Dot (U j) z * g2Dot (U j) w) * T3 (WS j) (U j) x d)‖ ≤ _
    have hcoeff : ‖g2Dot (U j) z * g2Dot (U j) w‖ ≤ 4 * delta ^ 2 := by
      simpa only [Real.norm_eq_abs] using hcfS j z w hz hw
    rw [norm_mul, norm_mul]
    calc
      _ ≤ ‖-ell⁻¹‖ * ((4 * delta ^ 2) * (B * ‖d‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hcoeff (hBS j x d) (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ = _ := by ring
  have goodP (j k : Fin (p+p)) : Good (g2PairIntegrand U b ell j k) := by
    let lam : ℝ := 2 / ell ^ 2
    refine ⟨mP j k, ‖lam‖ * (4 * delta ^ 2) * B, by positivity, ?_⟩
    intro x d z w hz hw
    change ‖lam * g2Bilinear U j k z w * T2 (WP j k) x d‖ ≤ _
    have hcoeff : ‖g2Bilinear U j k z w‖ ≤ 4 * delta ^ 2 := by
      simpa only [Real.norm_eq_abs] using hcfP j k z w hz hw
    rw [norm_mul, norm_mul, mul_assoc ‖lam‖]
    calc
      _ ≤ ‖lam‖ * ((4 * delta ^ 2) * (B * ‖d‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hcoeff (hBP j k x d) (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ = _ := by ring
  let DO (alt : Bool) (i : Fin n) (ω : Ω) := pick alt (copy i ω, copyAlt i ω)
  have mDO (a : Bool) (i : Fin n) : Measurable (DO a i) :=
    (mpick a).comp ((hmeas i).2.1.prodMk (hmeas i).2.2)
  have lpDO (a : Bool) (i : Fin n) : MemLp (DO a i) 2 P := by
    cases a
    · exact (hdist i).1.symm.memLp_snd (hlp i)
    · exact (hdist i).2.symm.memLp_snd (hlp i)
  have hEnvSet : MeasurableSet {x : E | g2Envelope U x ≤ delta} := by
    have hh (x : E) : g2Envelope U x ≤ delta ↔ ∀ j, |g2Dot (U j) x| ≤ delta := by
      constructor
      · exact fun h j => (proj x j).trans h
      · intro hh
        letI : Nonempty (Fin (p+p)) := ⟨⟨0, hmpos⟩⟩
        exact ciSup_le hh
    have he : {x : E | g2Envelope U x ≤ delta} = ⋂ j : Fin (p+p), {x : E | |g2Dot (U j) x| ≤ delta} := by
      ext x
      simpa only [Set.mem_iInter, Set.mem_setOf_eq] using hh x
    rw [he]
    exact MeasurableSet.iInter fun j => measurableSet_le (hDot (U j)).abs.measurable measurable_const
  have envDO (a : Bool) (i : Fin n) : ∀ᵐ ω ∂P, g2Envelope U (DO a i ω) ≤ delta := by
    cases a
    · exact (hdist i).1.symm.ae_snd hEnvSet (henv i)
    · exact (hdist i).2.symm.ae_snd hEnvSet (henv i)
  have mEJoint (i : Fin n) : Measurable (fun x : ℝ × Ω => g2EvalPoint orig copy mask G t eps x.1 i x.2) := by
    let Xo (k : Fin n) (ω : Ω) : g2Space r := if mask k ω = true then orig k ω else 0
    have hm (k : Fin n) : Measurable (Xo k) := by
      have hs : MeasurableSet {ω | mask k ω = true} := by
        change MeasurableSet (mask k ⁻¹' {true})
        exact (hmask k) (measurableSet_singleton true)
      exact Measurable.ite hs (hmeas k).1 measurable_const
    have hsum : Measurable (fun ω : Ω => ∑ k : Fin n, Xo k ω) :=
      Finset.measurable_sum _ fun k _ => hm k
    have hp : Measurable (g2Path orig mask G t eps) := by
      change Measurable (fun ω : Ω => (1+t) • (∑ k : Fin n, Xo k ω) + Real.sqrt (t+eps) • G ω)
      exact (measurable_const.smul hsum).add (measurable_const.smul hG)
    have hp' : Measurable (fun x : ℝ × Ω => g2Path orig mask G t eps x.2) := hp.comp measurable_snd
    have hX' : Measurable (fun x : ℝ × Ω => (1+t) • Xo i x.2) :=
      measurable_const.smul ((hm i).comp measurable_snd)
    have hcoeff : Measurable (fun x : ℝ × Ω => x.1 * (1+t)) := measurable_fst.mul measurable_const
    have hCp : Measurable (fun x : ℝ × Ω => copy i x.2) := (hmeas i).2.1.comp measurable_snd
    change Measurable (fun x : ℝ × Ω =>
      g2Path orig mask G t eps x.2 - (1+t) • Xo i x.2 + (x.1 * (1+t)) • copy i x.2)
    exact (hp'.sub hX').add (hcoeff.smul hCp)
  have mE (i : Fin n) (s : ℝ) : Measurable (g2EvalPoint orig copy mask G t eps s i) := by
    let f : Ω → ℝ × Ω := fun ω => (s, ω)
    have hf : Measurable f := (show Measurable (fun _ : Ω => s) from measurable_const).prodMk measurable_id
    change Measurable ((fun x : ℝ × Ω => g2EvalPoint orig copy mask G t eps x.1 i x.2) ∘ f)
    exact (mEJoint i).comp hf
  let I (F : Fn) (i : Fin n) (s : ℝ) (a c₁ c₂ : Bool) (ω : Ω) :=
    F (g2EvalPoint orig copy mask G t eps s i ω) (DO a i ω) (DO c₁ i ω) (DO c₂ i ω)
  let J (F : Fn) (i : Fin n) (s : ℝ) (a c₁ c₂ : Bool) := ∫ ω, I F i s a c₁ c₂ ω ∂P
  let R (F : Fn) (s : ℝ) (a c₁ c₂ : Bool) := ∑ i : Fin n, J F i s a c₁ c₂
  have lawR (F : Fn) (mF : Measurable (unc F)) (s : ℝ) (a c₁ c₂ : Bool) :
      R F s a c₁ c₂ = RQ F s a c₁ c₂ := by
    apply Finset.sum_congr rfl
    intro i _
    let f (y : E × E × E) := F y.1 (pick a (y.2.1, y.2.2))
      (pick c₁ (y.2.1, y.2.2)) (pick c₂ (y.2.1, y.2.2))
    have mp : Measurable (fun y : E × E × E => (y.2.1, y.2.2)) := measurable_snd.fst.prodMk measurable_snd.snd
    have mf : Measurable f := mF.comp (measurable_fst.prodMk
      (((mpick a).comp mp).prodMk (((mpick c₁).comp mp).prodMk ((mpick c₂).comp mp))))
    have ml := (mE i s).prodMk ((hmeas i).2.1.prodMk (hmeas i).2.2)
    have mr := (hmY.add ((hmData i).2.2.2 s)).prodMk ((hmData i).2.1.prodMk (hmData i).2.2.1)
    let leftMap (ω : Ω) : E × E × E := (g2EvalPoint orig copy mask G t eps s i ω, copy i ω, copyAlt i ω)
    let rightMap (ω : Ω × E) : E × E × E := (Y ω + shift i s ω, c i ω, cAlt i ω)
    have leftEq : (∫ ω, f (leftMap ω) ∂P) = ∫ y, f y ∂(Measure.map leftMap P) :=
      (integral_map (φ := leftMap) ml.aemeasurable mf.aestronglyMeasurable).symm
    have rightEq : (∫ y, f y ∂(Measure.map rightMap Q)) = ∫ ω, f (rightMap ω) ∂Q :=
      integral_map (φ := rightMap) mr.aemeasurable mf.aestronglyMeasurable
    change (∫ ω, f (leftMap ω) ∂P) = ∫ ω, f (rightMap ω) ∂Q
    rw [leftEq, ← rightEq]
    have law : Measure.map rightMap Q = Measure.map leftMap P := hEvalLaw i s
    rw [law]
  let ka (s : ℝ) := (1 + t) * (1 - s) ^ (2 : ℕ) * ((3 - t) * s - 2 * t) / 6
  let kb (s : ℝ) := (1 - t) * (1 - s) / 2
  let kc (_s : ℝ) := t * (1 - t) / (3 * (1 + t))
  have mka : Measurable ka := by dsimp [ka]; fun_prop
  have mkb : Measurable kb := by dsimp [kb]; fun_prop
  have mkc : Measurable kc := measurable_const
  have kbound (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      |ka s| ≤ 2 ∧ |kb s| ≤ 1 ∧ |kc s| ≤ 1 := by
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
    have h3t : 0 ≤ 3 - t := by linarith
    have h0t : 0 ≤ 1 + t := by positivity
    have hs2 : (1 - s) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hs.1 h1s]
    have hlin : |(3 - t) * s - 2 * t| ≤ 5 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg h3t hs.1), abs_of_nonneg (by positivity : 0 ≤ 2*t)]
      have := mul_le_mul_of_nonneg_left hs.2 h3t
      linarith
    constructor
    · dsimp [ka]
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg h0t, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).2
      have hk := mul_le_mul (show 1 + t ≤ 2 by linarith) hs2 (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      exact (mul_le_mul hk hlin (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2 * 1)).trans (by norm_num)
    constructor
    · dsimp [kb]
      rw [abs_of_nonneg (by positivity : 0 ≤ (1 - t) * (1 - s) / 2)]
      have := mul_le_mul (show 1-t ≤ 1 by linarith) (show 1-s ≤ 1 by linarith [hs.1]) h1s zero_le_one
      linarith
    · dsimp [kc]
      rw [abs_of_nonneg (by positivity : 0 ≤ t * (1-t) / (3*(1+t)))]
      apply (div_le_iff₀ (by positivity : 0 < 3 * (1 + t))).2
      nlinarith [sq_nonneg t]
  let H (F : Fn) (i : Fin n) (s : ℝ) :=
    ka s * J F i s false false false + kb s * J F i s true false false +
      kc s * J F i s true true false
  have intF (F : Fn) (hF : Good F) (i : Fin n) (a c₁ c₂ : Bool) :
      (∀ s, Integrable (I F i s a c₁ c₂) P) ∧
      Measurable (fun s => J F i s a c₁ c₂) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ s, |J F i s a c₁ c₂| ≤ M := by
    obtain ⟨mF, W, hW, hbd⟩ := hF
    let g (ω : Ω) := W * ‖DO a i ω‖ ^ (2 : ℕ)
    have hg : Integrable g P := by
      have hl : MemLp (DO a i) (↑(2 : ℕ)) P := by simpa using lpDO a i
      exact (hl.integrable_norm_pow (by decide)).const_mul W
    have mI : Measurable (fun x : ℝ × Ω => I F i x.1 a c₁ c₂ x.2) := by
      exact mF.comp ((mEJoint i).prodMk (((mDO a i).comp measurable_snd).prodMk
        (((mDO c₁ i).comp measurable_snd).prodMk ((mDO c₂ i).comp measurable_snd))))
    have hb (s : ℝ) : ∀ᵐ ω ∂P, ‖I F i s a c₁ c₂ ω‖ ≤ g ω :=
      ((envDO c₁ i).and (envDO c₂ i)).mono fun ω h => hbd _ _ _ _ h.1 h.2
    refine ⟨fun s => hg.mono' (mI.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (hb s),
      mI.stronglyMeasurable.integral_prod_right.measurable, ∫ ω, g ω ∂P, ?_, ?_⟩
    · exact integral_nonneg fun _ => by dsimp [g]; positivity
    · intro s
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hg (hb s))
  have int01 (f : ℝ → ℝ) (mf : Measurable f) (M : ℝ)
      (hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, |f s| ≤ M) : IntervalIntegrable f volume 0 1 := by
    have hi : IntegrableOn (fun _ : ℝ => M) (Set.Icc (0 : ℝ) 1) volume :=
      integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
      (hi.mono' mf.aestronglyMeasurable ?_)
    exact (ae_restrict_mem measurableSet_Icc).mono fun s hs => by simpa only [Real.norm_eq_abs] using hb s hs
  have intH (F : Fn) (hF : Good F) (i : Fin n) :
      IntervalIntegrable (H F i) volume 0 1 := by
    obtain ⟨_, m1, M1, hM1, h1⟩ := intF F hF i false false false
    obtain ⟨_, m2, M2, hM2, h2⟩ := intF F hF i true false false
    obtain ⟨_, m3, M3, hM3, h3⟩ := intF F hF i true true false
    refine int01 _ ((mka.mul m1).add (mkb.mul m2) |>.add (mkc.mul m3)) (2*M1 + M2 + M3) ?_
    intro s hs
    obtain ⟨hk1, hk2, hk3⟩ := kbound s hs
    unfold H
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]
      exact mul_le_mul hk1 (h1 s) (abs_nonneg _) (by norm_num)
    · rw [abs_mul, ← one_mul M2]
      exact mul_le_mul hk2 (h2 s) (abs_nonneg _) zero_le_one
    · rw [abs_mul, ← one_mul M3]
      exact mul_le_mul hk3 (h3 s) (abs_nonneg _) zero_le_one
  have avgH (F : Fn) (hF : Good F) : average F = ∑ i : Fin n, ∫ s in (0 : ℝ)..1, H F i s := by
    apply Finset.sum_congr rfl
    intro i _
    apply intervalIntegral.integral_congr
    intro s _
    change (∫ ω, ka s * I F i s false false false ω + kb s * I F i s true false false ω +
      kc s * I F i s true true false ω ∂P) = H F i s
    have i1 := ((intF F hF i false false false).1 s).const_mul (ka s)
    have i2 := ((intF F hF i true false false).1 s).const_mul (kb s)
    have i3 := ((intF F hF i true true false).1 s).const_mul (kc s)
    calc
      _ = (∫ ω, ka s * I F i s false false false ω + kb s * I F i s true false false ω ∂P) +
          ∫ ω, kc s * I F i s true true false ω ∂P := integral_add (i1.add i2) i3
      _ = _ := by rw [integral_add i1 i2]; simp only [H, J, integral_const_mul]
  have avgR (F : Fn) (hF : Good F) : average F = ∫ s in (0 : ℝ)..1,
      ka s * R F s false false false + kb s * R F s true false false + kc s * R F s true true false := by
    rw [avgH F hF, ← intervalIntegral.integral_finset_sum (fun i _ => intH F hF i)]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [H, R, Finset.sum_add_distrib, Finset.mul_sum]
  let HF (F : Fn) (s : ℝ) :=
    ka s * R F s false false false + kb s * R F s true false false + kc s * R F s true true false
  have intHF (F : Fn) (hF : Good F) : IntervalIntegrable (HF F) volume 0 1 := by
    have hsum : HF F = ∑ i : Fin n, H F i := by
      funext s
      simp only [Finset.sum_apply, HF, R, H, Finset.mul_sum, Finset.sum_add_distrib]
    rw [hsum]
    exact IntervalIntegrable.sum Finset.univ (f := H F) (fun i _ => intH F hF i)
  have avgBd (F : Fn) (hF : Good F) (M : ℝ) (hM : 0 ≤ M)
      (hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a c₁ c₂, |R F s a c₁ c₂| ≤ M) :
      |average F| ≤ 4 * M := by
    rw [avgR F hF]
    change |∫ s in (0 : ℝ)..1, HF F s| ≤ 4 * M
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    have hconst : IntervalIntegrable (fun _ : ℝ => 4 * M) volume 0 1 :=
      intervalIntegral.intervalIntegrable_const
    calc
      _ ≤ ∫ _s in (0 : ℝ)..1, 4 * M := by
        refine intervalIntegral.integral_mono_on zero_le_one ((intHF F hF).abs) hconst ?_
        intro s hs
        obtain ⟨hk1, hk2, hk3⟩ := kbound s hs
        have h1 : |ka s * R F s false false false| ≤ 2*M := by
          rw [abs_mul]
          exact mul_le_mul hk1 (hb s hs _ _ _) (abs_nonneg _) (by norm_num)
        have h2 : |kb s * R F s true false false| ≤ M := by
          rw [abs_mul, ← one_mul M]
          exact mul_le_mul hk2 (hb s hs _ _ _) (abs_nonneg _) zero_le_one
        have h3 : |kc s * R F s true true false| ≤ M := by
          rw [abs_mul, ← one_mul M]
          exact mul_le_mul hk3 (hb s hs _ _ _) (abs_nonneg _) zero_le_one
        calc
          |HF F s| ≤ (2*M + M) + M := (abs_add_le _ _).trans
            (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
          _ = _ := by ring
      _ = _ := by rw [intervalIntegral.integral_const]; simp
  have avgZero (F : Fn) (hF : Good F)
      (hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a c₁ c₂, R F s a c₁ c₂ = 0) : average F = 0 := by
    have hz := avgBd F hF 0 le_rfl (fun s hs a c₁ c₂ => by rw [hb s hs a c₁ c₂, abs_zero])
    simpa using hz
  let Plus (F K : Fn) : Fn := fun x d z w => F x d z w + K x d z w
  have goodZero : Good (fun _ _ _ _ => 0) :=
    ⟨measurable_const, 0, le_rfl, by intros; simp⟩
  have goodPlus (F K : Fn) (hF : Good F) (hK : Good K) : Good (Plus F K) := by
    obtain ⟨mF, MF, hMF, hbF⟩ := hF
    obtain ⟨mK, MK, hMK, hbK⟩ := hK
    refine ⟨mF.add mK, MF+MK, add_nonneg hMF hMK, ?_⟩
    intro x d z w hz hw
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hbF x d z w hz hw) (hbK x d z w hz hw))
  have avgPlus (F K : Fn) (hF : Good F) (hK : Good K) :
      average (Plus F K) = average F + average K := by
    have jp (i : Fin n) (s : ℝ) (a c₁ c₂ : Bool) :
        J (Plus F K) i s a c₁ c₂ = J F i s a c₁ c₂ + J K i s a c₁ c₂ :=
      integral_add ((intF F hF i a c₁ c₂).1 s) ((intF K hK i a c₁ c₂).1 s)
    rw [avgH _ (goodPlus F K hF hK), avgH F hF, avgH K hK, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← intervalIntegral.integral_add (intH F hF i) (intH K hK i)]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [H, jp]
    ring
  have avgSum {ι : Type} (T : Finset ι) (f : ι → Fn) (hf : ∀ j ∈ T, Good (f j)) :
      Good (fun x d z w => ∑ j ∈ T, f j x d z w) ∧
        average (fun x d z w => ∑ j ∈ T, f j x d z w) = ∑ j ∈ T, average (f j) := by
    classical
    induction T using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (show Good (fun _ _ _ _ => 0) ∧ average (fun _ _ _ _ => 0) = 0 from
          ⟨goodZero, by simp [average, g2Average]⟩)
    | @insert j T hj ih =>
      obtain ⟨hG, hsum⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hfj := hf j (Finset.mem_insert_self j T)
      simp only [Finset.sum_insert hj]
      let tail : Fn := fun x d z w => ∑ k ∈ T, f k x d z w
      change Good (Plus (f j) tail) ∧ average (Plus (f j) tail) = _
      refine ⟨goodPlus (f j) tail hfj hG, (avgPlus (f j) tail hfj hG).trans ?_⟩
      exact congrArg (fun a => average (f j) + a) hsum
  have hSingle : g2SingleIntegrand U b ell = fun x d z w => ∑ j : Fin (p+p), S j x d z w := by
    funext x d z w
    simp only [g2SingleIntegrand, S, Finset.mul_sum]
  have sSum := avgSum (Finset.univ : Finset (Fin (p+p))) S (fun j _ => goodS j)
  have hSj (j : Fin (p+p)) : |average (S j)| ≤ C * (r : ℝ) * delta ^ 2 / v ^ ((3:ℝ)/2) := by
    let M := 4 * Kg * (r : ℝ) * delta ^ 2 / v ^ ((3 : ℝ) / 2)
    have h0 : 0 ≤ M := by dsimp [M]; positivity
    have hb := avgBd (S j) (goodS j) M h0 (fun s hs a c₁ c₂ => by
      rw [lawR (S j) (mS j)]
      exact boundSQ s hs a c₁ c₂ j)
    refine hb.trans ?_
    have hc : 16 * Kg ≤ C := by dsimp [C]; linarith
    dsimp [M]
    have hh : 16 * Kg * (r : ℝ) * delta ^ 2 / v ^ ((3 : ℝ) / 2) ≤
        C * (r : ℝ) * delta ^ 2 / v ^ ((3 : ℝ) / 2) := by gcongr
    convert hh using 1 <;> ring
  have hSfinal : |single| ≤ rateS := by
    change |average (g2SingleIntegrand U b ell)| ≤ _
    rw [hSingle, sSum.2]
    have hh := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (p+p)))) fun j _ => hSj j)
    refine hh.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]
    dsimp [rateS, m]
    ring
  have hPfinal (j k : Fin (p+p)) (_ : j < k) :
      (0 < g2Angle U j k → |pair j k| ≤ C * min
        (delta ^ 2 * g2Angle U j k / h ^ 2) ((r : ℝ) * delta ^ 2 / (g2Angle U j k * v))) ∧
      (g2Angle U j k = 0 → pair j k = 0) := by
    let F := g2PairIntegrand U b ell j k
    let nu := g2Angle U j k
    change (0 < nu → |average F| ≤ C * min (delta ^ 2 * nu / h ^ 2)
      ((r : ℝ) * delta ^ 2 / (nu * v))) ∧ (nu = 0 → average F = 0)
    constructor
    · intro hnu
      let M1 : ℝ := Ka * delta ^ 2 * nu / ell ^ 2
      let M2 : ℝ := 4 * Kg * (r : ℝ) * delta ^ 2 / (nu * v)
      have hm1 : 0 ≤ M1 := by dsimp [M1]; positivity
      have hm2 : 0 ≤ M2 := by dsimp [M2]; positivity
      have b1 := avgBd F (goodP j k) M1 hm1 (fun s hs a c₁ c₂ => by
        rw [lawR F (mP j k)]
        exact (remAngular s hs a c₁ c₂ j k).2 hnu)
      have b2 := avgBd F (goodP j k) M2 hm2 (fun s hs a c₁ c₂ => by
        rw [lawR F (mP j k)]
        exact boundPQ s hs a c₁ c₂ j k hnu)
      rw [mul_min_of_nonneg _ _ hC.le]
      refine le_min (b1.trans ?_) (b2.trans ?_)
      · have hCK : 4 * Ka ≤ C := by dsimp [C]; linarith
        calc
          4*M1 = 4*Ka * (delta ^ 2 * nu / ell ^ 2) := by dsimp [M1]; ring
          _ ≤ C * (delta ^ 2 * nu / ell ^ 2) := mul_le_mul_of_nonneg_right hCK (by positivity)
          _ ≤ _ := by gcongr
      · have hCK : 16 * Kg ≤ C := by dsimp [C]; linarith
        calc
          4*M2 = 16*Kg * ((r : ℝ) * delta ^ 2 / (nu * v)) := by dsimp [M2]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hCK (by positivity)
    · intro hnu
      apply avgZero F (goodP j k)
      intro s hs a c₁ c₂
      rw [lawR F (mP j k)]
      exact (remAngular s hs a c₁ c₂ j k).1 hnu
  let K (j : Fin (p+p)) : Fn := fun x d z w => ∑ k ∈ Finset.univ.filter (fun k => j < k),
    g2PairIntegrand U b ell j k x d z w
  have hgK (j : Fin (p+p)) : Good (K j) ∧ average (K j) =
      ∑ k ∈ Finset.univ.filter (fun k => j < k), pair j k :=
    avgSum _ _ (fun k _ => goodP j k)
  have hKs := avgSum (Finset.univ : Finset (Fin (p+p))) K (fun j _ => (hgK j).1)
  have hTfinal : total = single + ∑ j : Fin (p+p),
      ∑ k ∈ Finset.univ.filter (fun k : Fin (p+p) => j < k), pair j k := by
    have he : g2TotalIntegrand U b ell = Plus (g2SingleIntegrand U b ell)
        (fun x d z w => ∑ j : Fin (p+p), K j x d z w) := by
      funext x d z w
      exact hsplit x d z w
    have hg : Good (g2SingleIntegrand U b ell) := by rw [hSingle]; exact sSum.1
    change average (g2TotalIntegrand U b ell) = _
    rw [he, avgPlus _ _ hg hKs.1, hKs.2]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (hgK j).2
  exact ⟨hSfinal, hPfinal, hfinish hSfinal hPfinal hTfinal⟩
  /- @proof-region region.root.4e14632cb128 end -/

end Statlib.Imported

