import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_1333162004_6ed3c13e_0a61ce1c
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_1630752045_e28ddced_0be53c85
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_3343104226_6c158dbb_7a570bea

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530



run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v

set_option autoImplicit false in
theorem displaced_shell_endpoints_c2bc98f1 : ∀ (C0 C1 : ℝ) (hC0 : 0 < C0) (hC1 : 0 ≤ C1),
    ∃ C : ℝ, 0 < C ∧
      ∀ (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r)
        (R : Matrix (Fin m) (Fin r) ℝ)
        (hR : ∀ j : Fin m, (∑ k : Fin r, R j k ^ (2 : ℕ)) = 1)
        (ell B t : ℝ) (hell : 0 < ell) (hB : 0 < B)
        (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2))
        (d : Fin m → ℝ) (kappa delta : ℝ) (hkappa : 0 < kappa)
        (hdelta : 0 ≤ delta) (hdeltaB : delta ≤ B)
        {Ω : Type*} (mSub : MeasurableSpace Ω) [mAmbient : MeasurableSpace Ω]
        (P : @Measure Ω mAmbient) [IsProbabilityMeasure P]
        (hSub : mSub ≤ mAmbient)
        (M : Ω → Fin m → ℝ) (hM : @Measurable Ω (Fin m → ℝ) mAmbient inferInstance M)
        (K : @Kernel Ω (Fin m → ℝ) mSub inferInstance)
        [hK : @IsMarkovKernel Ω (Fin m → ℝ) mSub inferInstance K]
        (hLaw : ∀ (S : Set (Fin m → ℝ)) (J : Set Ω),
          MeasurableSet S → @MeasurableSet Ω mSub J →
          (@lintegral Ω mAmbient (@Measure.restrict Ω mAmbient P J)
            (fun a : Ω => (@Kernel.toFun Ω (Fin m → ℝ) mSub inferInstance K a) S)) =
            P (J ∩ M ⁻¹' S))
        (hShell : ∀ᵐ a ∂P, ∀ (z : Fin m → ℝ) (lo width : ℝ),
          0 < width →
            (@Kernel.toFun Ω (Fin m → ℝ) mSub inferInstance K a).real {x : Fin m → ℝ |
              (⨆ j : Fin m, x j + z j) ∈ Set.Icc lo (lo + width)} ≤
              C0 * kappa * (width + delta))
        {Xi : Type*} [MeasurableSpace Xi] (Q : Measure Xi) [IsProbabilityMeasure Q]
        (shock : Option (Fin m) → Xi → ℝ)
        (hShockMeas : ∀ i : Option (Fin m), Measurable (shock i))
        (hShockIndep : iIndepFun shock Q)
        (hShockExp : ∀ i : Option (Fin m), Measure.map (shock i) Q = expMeasure 1),
        let F (x : Fin m → ℝ) : ℝ := (1 + ∑ j : Fin m, Real.exp (x j / ell))⁻¹
        let w (j : Fin m) (x : Fin m → ℝ) : ℝ :=
          F x ^ (2 : ℕ) * Real.exp (x j / ell) / ell
        let A (s : Xi) (j : Fin m) : ℝ := ell * Real.log (shock (some j) s / shock none s)
        (∀ x : Fin m → ℝ, F x = Q.real {s : Xi | (⨆ j : Fin m, x j - A s j) ≤ 0}) →
        let gamma : Measure (EuclideanSpace ℝ (Fin r)) :=
          Measure.map (MeasurableEquiv.toLp 2 (Fin r → ℝ))
            (Measure.pi (fun _ : Fin r => gaussianReal 0 1))
        let gaussianShift : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin m → ℝ) :=
          LinearMap.toContinuousLinearMap
            ((Matrix.mulVecLin (Real.sqrt (max t 0) • R)).comp
              (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).toLinearMap)
        let U (x : Fin m → ℝ) : ℝ := -(∫ g, F (x + gaussianShift g) ∂gamma)
        let p (x : Fin m → ℝ) (j : Fin m) : ℝ := fderiv ℝ U x (Pi.single j (1 : ℝ))
        let q (x : Fin m → ℝ) : ℝ := ∑ j : Fin m, p x j
        ∀ (tau beta lam : ℝ) (htau : 0 < tau) (hbeta : 0 < beta) (hlam : |lam| ≤ ell / 1024)
          (Y : (Fin m → ℝ) → (Fin m → ℝ)),
          (∀ x : Fin m → ℝ,
            Y x = x + fun j : Fin m => lam * Real.log (beta * (p (Y x) j + tau))) →
          (∀ x : Fin m → ℝ, ‖Y x - x‖ ≤ C1 * B) →
          let Phi (v : Fin m → ℝ) : ℝ :=
            ∑ j : Fin m, (∫ s in (0 : ℝ)..v j, Real.log (beta * (s + tau)))
          let u (x : Fin m → ℝ) : ℝ :=
            let y := Y x
            U y + (∑ j : Fin m, p y j * (x j - y j)) + lam * Phi (p y)
          let muB : Measure ℝ := ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0 : ℝ) B)
          let T (x : Fin m → ℝ) (s : ℝ) : Fin m → ℝ := fun j : Fin m => x j - d j - s
          let X (v : Ω × ℝ) : Fin m → ℝ := T (M v.1) v.2
          let KY (a : Ω) : Measure (Fin m → ℝ) :=
            Measure.map (fun v : (Fin m → ℝ) × ℝ => Y (T v.1 v.2))
              ((@Kernel.toFun Ω (Fin m → ℝ) mSub inferInstance K a).prod muB)
          let joint := @Measure.prod Ω ℝ mAmbient inferInstance P muB
          (∀ᵐ a ∂P,
            (∀ (z : Fin m → ℝ) (lo width : ℝ), 0 < width →
              (KY a).real {y : Fin m → ℝ |
                (⨆ j : Fin m, y j + z j) ∈ Set.Icc lo (lo + width)} ≤ C * kappa * width) ∧
            (∀ z : Fin m → ℝ, (∫ y, (∑ j : Fin m, w j (y + z)) ∂(KY a)) ≤ C * kappa) ∧
            (∫ y, q y ∂(KY a)) ≤ C * kappa) ∧
          |(∫ v : Ω × ℝ, u (X v) ∂joint) - (∫ v : Ω × ℝ, U (X v) ∂joint)| ≤
            C * kappa * (B + |lam|) := by
  /- @proof-region region.target-node.session.b624c0275030662b begin -/
  classical
  intro C0 C1 hC0 hC1
  refine ⟨32 * C0 * (1 + C1)^2, by positivity, ?_⟩
  intro m r hm hr R hrows ell B t hell hB ht d kappa delta hkappa hdelta hdeltaB
  intro Ω Fsub ms P hP hFsub M hM K hKprob hKlaw hcoarse
  intro ΩE msE PE hPE shock hshock_meas hshock_indep hshock_law
  intro F weight A hrepr gamma T U p q tau beta lam htau hbeta hlam Y hY hdisp
  intro Phi u shiftLaw translate X Kshift Pshift
  let correction (y : Fin m → ℝ) : Fin m → ℝ := fun j => lam * Real.log (beta * (p y j + tau))
  obtain ⟨Y₀, hY₀c, hY₀s, hY₀, hY₀d⟩ :=
    entropy_displacement_6c158dbb m r hm hr ell hell R hrows 0 (1 / 2)
      (le_refl _) (by norm_num) (le_refl _) tau beta lam htau hbeta hlam
  obtain ⟨hcorr, hsol⟩ := hY₀ t ht
  have hYeq (x : Fin m → ℝ) : Y x = Y₀ t x := (hsol x).2.1 _ (hY x)
  have hcor (x y : Fin m → ℝ) :
      ‖correction x - correction y‖ ≤ (1 / 3 : ℝ) * ‖x - y‖ := by
    have hh : LipschitzWith (1 / 3 : NNReal) correction := hcorr
    have hh' := hh.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at hh'
    exact hh'
  have hYlip (x y : Fin m → ℝ) : ‖Y x - Y y‖ ≤ (3 / 2 : ℝ) * ‖x - y‖ := by
    have heq : Y x - Y y = (x - y) + (correction (Y x) - correction (Y y)) := by
      conv_lhs => rw [hY x, hY y]
      change (x + correction (Y x)) - (y + correction (Y y)) = _
      abel
    have h := (norm_add_le (x - y) (correction (Y x) - correction (Y y)))
    rw [← heq] at h
    linarith [hcor (Y x) (Y y)]
  have hYcont : Continuous Y := by
    rw [show Y = Y₀ t from funext hYeq]
    exact continuous_iff_continuousAt.mpr fun x => ((hsol x).2.2.2.1).continuousAt
  letI : IsProbabilityMeasure gamma := by
    dsimp [gamma]
    exact Measure.isProbabilityMeasure_map (MeasurableEquiv.toLp 2 (Fin r → ℝ)).measurable.aemeasurable
  obtain ⟨hF, hw, hws, hUc, hUd, hp⟩ :=
    soft_logistic_translated_derivative_6ed3c13e m ell hell gamma T T.continuous.measurable
  have hpint (y : Fin m → ℝ) (j : Fin m) : p y j = ∫ g, weight j (y + T g) ∂gamma := hp y j
  letI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let cvec : ℝ → Fin m → ℝ := fun a _ => a
  let vmax : (Fin m → ℝ) → ℝ := fun x => ⨆ j, x j
  have hmax_le (x : Fin m → ℝ) (a : ℝ) : vmax x ≤ a ↔ ∀ j, x j ≤ a :=
    ⟨fun h j => (Finite.le_ciSup x j).trans h, ciSup_le⟩
  have hmax_add (x : Fin m → ℝ) (a : ℝ) : vmax (x + cvec a) = vmax x + a := by
    apply le_antisymm
    · exact (hmax_le _ _).2 fun j => add_le_add_left (Finite.le_ciSup x j) a
    · have h : vmax x ≤ vmax (x + cvec a) - a := (hmax_le _ _).2 fun j =>
        le_sub_iff_add_le.mpr (Finite.le_ciSup (x + cvec a) j)
      linarith
  have hmax_meas : Measurable vmax := Measurable.iSup fun j => measurable_pi_apply j
  have hAm : Measurable A := by
    apply measurable_pi_lambda
    intro j
    exact measurable_const.mul (Real.measurable_log.comp ((hshock_meas (some j)).div (hshock_meas none)))
  have htr : Measurable (fun xs : (Fin m → ℝ) × ℝ => translate xs.1 xs.2) := by
    change Measurable (fun xs : (Fin m → ℝ) × ℝ => xs.1 - d - cvec xs.2)
    exact (measurable_fst.sub measurable_const).sub
      (measurable_pi_lambda _ fun _ => measurable_snd)
  have hYtr : Measurable (fun xs : (Fin m → ℝ) × ℝ => Y (translate xs.1 xs.2)) :=
    hYcont.measurable.comp htr
  have hXm : @Measurable (Ω × ℝ) (Fin m → ℝ) (@MeasurableSpace.prod Ω ℝ ms inferInstance) inferInstance X := htr.comp ((hM.comp measurable_fst).prodMk measurable_snd)
  have hmonoF (x y : Fin m → ℝ) (h : ∀ j, x j ≤ y j) : F y ≤ F x := by
    have hxy : (∑ j, Real.exp (x j / ell)) ≤ ∑ j, Real.exp (y j / ell) :=
      Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (h j) hell.le)
    dsimp [F]
    apply inv_anti₀
    · exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le)
    · exact add_le_add_right hxy 1
  have hcoord (x : Fin m → ℝ) (j : Fin m) : |x j| ≤ ‖x‖ := norm_le_pi_norm x j
  have hmax_bound (x y : Fin m → ℝ) (D : ℝ) (h : ∀ j, y j ≤ x j + D) : vmax y ≤ vmax x + D :=
    (hmax_le _ _).2 fun j => (h j).trans (add_le_add_left (Finite.le_ciSup x j) D)
  have hshift_mono (x z : Fin m → ℝ) (s s' : ℝ) (hs : s ≤ s') :
      vmax (Y (translate x s') + z) ≤ vmax (Y (translate x s) + z) - (s' - s) / 2 := by
    have hsub : translate x s - translate x s' = cvec (s' - s) := by
      funext j
      change x j - d j - s - (x j - d j - s') = s' - s
      ring
    have hnorm : ‖translate x s - translate x s'‖ = s' - s := by
      rw [hsub]
      change ‖(fun _ : Fin m => s' - s)‖ = s' - s
      rw [pi_norm_const, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs)]
    have hh := hcor (Y (translate x s)) (Y (translate x s'))
    have hYl := hYlip (translate x s) (translate x s')
    rw [hnorm] at hYl
    have hcor' : ‖correction (Y (translate x s)) - correction (Y (translate x s'))‖ ≤
        (s' - s) / 2 := by linarith
    have hb := hmax_bound (Y (translate x s) + z) (Y (translate x s') + z) (-(s' - s) / 2) (by
      intro j
      have hhj := (hcoord _ j).trans hcor'
      change |correction (Y (translate x s)) j - correction (Y (translate x s')) j| ≤ _ at hhj
      have hjs := congrFun (hY (translate x s)) j
      have hjs' := congrFun (hY (translate x s')) j
      change Y (translate x s) j = x j - d j - s + correction (Y (translate x s)) j at hjs
      change Y (translate x s') j = x j - d j - s' + correction (Y (translate x s')) j at hjs'
      change Y (translate x s') j + z j ≤ Y (translate x s) j + z j + _
      linarith [(abs_le.mp hhj).1])
    linarith
  have hVol : volume (Set.Icc 0 B) = ENNReal.ofReal B := by rw [Real.volume_Icc, sub_zero]
  have hBne : ENNReal.ofReal B ≠ 0 := by simpa using (show 0 < ENNReal.ofReal B from by positivity).ne'
  letI : IsProbabilityMeasure shiftLaw := by
    apply cond_isProbabilityMeasure_of_finite
    · rwa [hVol]
    · rw [hVol]
      exact ENNReal.ofReal_ne_top
  have hShift (S : Set ℝ) : shiftLaw S = (ENNReal.ofReal B)⁻¹ * volume (Set.Icc 0 B ∩ S) := by
    unfold shiftLaw
    rw [cond_apply measurableSet_Icc, hVol]
  let L : Ω → Measure (Fin m → ℝ) := @Kernel.toFun Ω (Fin m → ℝ) Fsub inferInstance K
  have hKmeasure (a : Ω) : IsProbabilityMeasure (L a) := by
    letI : MeasurableSpace Ω := Fsub
    change IsProbabilityMeasure (K a)
    infer_instance
  have hKYprob (a : Ω) : IsProbabilityMeasure (Kshift a) := by
    letI : IsProbabilityMeasure (L a) := hKmeasure a
    change IsProbabilityMeasure (Measure.map _ ((L a).prod shiftLaw))
    exact Measure.isProbabilityMeasure_map hYtr.aemeasurable
  let D := (1 + C1) * B
  have hD : 0 < D := mul_pos (by linarith) hB
  have hdispMax (x z : Fin m → ℝ) (s : ℝ) (hs : s ∈ Set.Icc 0 B) :
      |vmax (Y (translate x s) + z) - vmax (x + (z - d))| ≤ D := by
    have hc (j : Fin m) : |Y (translate x s) j - translate x s j| ≤ C1 * B :=
      (hcoord _ j).trans (hdisp _)
    have h1 := hmax_bound (x + (z - d)) (Y (translate x s) + z) D (by
      intro j
      have hj := (abs_le.mp (hc j)).2
      change Y (translate x s) j - (x j - d j - s) ≤ _ at hj
      change Y (translate x s) j + z j ≤ x j + (z j - d j) + D
      dsimp only [D]
      nlinarith [hs.1])
    have h2 := hmax_bound (Y (translate x s) + z) (x + (z - d)) D (by
      intro j
      have hj := (abs_le.mp (hc j)).1
      change -(C1 * B) ≤ Y (translate x s) j - (x j - d j - s) at hj
      change x j + (z j - d j) ≤ Y (translate x s) j + z j + D
      dsimp only [D]
      nlinarith [hs.2])
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hver (x z : Fin m → ℝ) (lo width : ℝ) (hwid : 0 < width) :
      shiftLaw {s | vmax (Y (translate x s) + z) ∈ Set.Icc lo (lo + width)} ≤
        ENNReal.ofReal (min 1 (2 * width / B)) := by
    let S := {s : ℝ | vmax (Y (translate x s) + z) ∈ Set.Icc lo (lo + width)}
    let J := Set.Icc 0 B ∩ S
    change shiftLaw S ≤ _
    rw [hShift]
    change (ENNReal.ofReal B)⁻¹ * volume J ≤ _
    have hJvol : volume J ≤ ENNReal.ofReal (2 * width) := by
      by_cases hJ : J.Nonempty
      · have hbelow : BddBelow J := ⟨0, fun s hs => hs.1.1⟩
        have hsub : J ⊆ Set.Icc (sInf J) (sInf J + 2 * width) := by
          intro s hs
          refine ⟨csInf_le hbelow hs, ?_⟩
          have hb : s - 2 * width ≤ sInf J := by
            apply le_csInf hJ
            intro v hv
            by_cases hv' : v ≤ s
            · have hvs := hshift_mono x z v s hv'
              have hslo : lo ≤ vmax (Y (translate x s) + z) := hs.2.1
              have hvhi : vmax (Y (translate x v) + z) ≤ lo + width := hv.2.2
              linarith
            · linarith
          linarith
        refine (measure_mono hsub).trans_eq ?_
        rw [Real.volume_Icc]
        congr 1
        ring
      · rw [Set.not_nonempty_iff_eq_empty.mp hJ, measure_empty]
        exact zero_le _
    have h1 : (ENNReal.ofReal B)⁻¹ * volume J ≤ ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one, ← ENNReal.inv_mul_cancel hBne ENNReal.ofReal_ne_top, ← hVol]
      exact mul_le_mul_left' (measure_mono Set.inter_subset_left) _
    have h2 : (ENNReal.ofReal B)⁻¹ * volume J ≤ ENNReal.ofReal (2 * width / B) := by
      rw [ENNReal.ofReal_div_of_pos hB, div_eq_mul_inv, mul_comm (ENNReal.ofReal (2 * width))]
      exact mul_le_mul_left' hJvol _
    rcases le_total (1 : ℝ) (2 * width / B) with hh | hh
    · simpa only [min_eq_left hh] using h1
    · simpa only [min_eq_right hh] using h2
  let H := 8 * C0 * (1 + C1)
  have hH : 0 < H := by dsimp [H]; positivity
  let push (μ : Measure (Fin m → ℝ)) : Measure (Fin m → ℝ) :=
    Measure.map (fun xs : (Fin m → ℝ) × ℝ => Y (translate xs.1 xs.2)) (μ.prod shiftLaw)
  have hpushProb (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ] : IsProbabilityMeasure (push μ) :=
    Measure.isProbabilityMeasure_map hYtr.aemeasurable
  have hshortGen (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ]
      (ha : ∀ (z : Fin m → ℝ) (lo width : ℝ), 0 < width →
        μ.real {x | vmax (x + z) ∈ Set.Icc lo (lo + width)} ≤ C0 * kappa * (width + delta)) :
      ∀ (z : Fin m → ℝ) (lo width : ℝ), 0 < width →
        (push μ).real {y | vmax (y + z) ∈ Set.Icc lo (lo + width)} ≤ H * kappa * width := by
    intro z lo width hwid
    let J : Set (Fin m → ℝ) := {x | vmax (x + (z - d)) ∈ Set.Icc (lo - D) (lo + width + D)}
    let S : Set (Fin m → ℝ) := {y | vmax (y + z) ∈ Set.Icc lo (lo + width)}
    let f : (Fin m → ℝ) × ℝ → Fin m → ℝ := fun xs => Y (translate xs.1 xs.2)
    let b := min 1 (2 * width / B)
    have hSm : MeasurableSet S := (hmax_meas.comp (measurable_id.add measurable_const)) measurableSet_Icc
    have hJm : MeasurableSet J := (hmax_meas.comp (measurable_id.add measurable_const)) measurableSet_Icc
    have hb (x : Fin m → ℝ) : shiftLaw (Prod.mk x ⁻¹' (f ⁻¹' S)) ≤
        J.indicator (fun _ => ENNReal.ofReal b) x := by
      by_cases hx : x ∈ J
      · rw [Set.indicator_of_mem hx]
        exact hver x z lo width hwid
      · rw [Set.indicator_of_notMem hx, hShift]
        have he : Set.Icc 0 B ∩ (Prod.mk x ⁻¹' (f ⁻¹' S)) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro s hs
          have h := abs_le.mp (hdispMax x z s hs.1)
          have h' : vmax (Y (translate x s) + z) ∈ Set.Icc lo (lo + width) := hs.2
          apply hx
          exact ⟨by linarith [h'.1, h.2], by linarith [h'.2, h.1]⟩
        rw [he, measure_empty, mul_zero]
    have hmass : push μ S ≤ ENNReal.ofReal b * μ J := by
      change Measure.map f (μ.prod shiftLaw) S ≤ _
      rw [Measure.map_apply hYtr hSm, Measure.prod_apply (hYtr hSm)]
      refine (lintegral_mono hb).trans_eq ?_
      rw [lintegral_indicator hJm]
      simp
    have hJeq : J = {x | vmax (x + (z - d)) ∈ Set.Icc (lo - D) ((lo - D) + (width + 2 * D))} := by
      have he : lo + width + D = (lo - D) + (width + 2 * D) := by ring
      unfold J
      rw [he]
    have hc : μ.real J ≤ C0 * kappa * (width + 2 * D + delta) := by
      rw [hJeq]
      exact ha (z - d) (lo - D) (width + 2 * D) (by linarith)
    have hb0 : 0 ≤ b := le_min zero_le_one (by positivity)
    have hbudget : b * (width + 2 * D + delta) ≤ 8 * (1 + C1) * width := by
      by_cases hsmall : width ≤ B
      · have hb' : b ≤ 2 * width / B := min_le_right _ _
        have hsize : width + 2 * D + delta ≤ 4 * (1 + C1) * B := by
          dsimp only [D]
          nlinarith [mul_nonneg hC1 hB.le]
        calc
          _ ≤ (2 * width / B) * (4 * (1 + C1) * B) := mul_le_mul hb' hsize (by positivity) (by positivity)
          _ = _ := by field_simp; ring
      · have hh : B ≤ width := le_of_lt (lt_of_not_ge hsmall)
        have hsize : width + 2 * D + delta ≤ 8 * (1 + C1) * width := by
          dsimp only [D]
          nlinarith [mul_nonneg hC1 (sub_nonneg.mpr hh), mul_nonneg hC1 hwid.le]
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (by simpa using hsize)
    have hmass' : push μ S ≤ ENNReal.ofReal (H * kappa * width) := by
      refine hmass.trans ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ J), ← ENNReal.ofReal_mul hb0]
      apply ENNReal.ofReal_le_ofReal
      calc
        b * μ.real J ≤ b * (C0 * kappa * (width + 2 * D + delta)) := mul_le_mul_of_nonneg_left hc hb0
        _ = (C0 * kappa) * (b * (width + 2 * D + delta)) := by ring
        _ ≤ (C0 * kappa) * (8 * (1 + C1) * width) := mul_le_mul_of_nonneg_left hbudget (by positivity)
        _ = H * kappa * width := by dsimp [H]; ring
    letI := hpushProb μ
    have hh := (ENNReal.toReal_le_toReal (measure_ne_top (push μ) S) ENNReal.ofReal_ne_top).2 hmass'
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ H * kappa * width)] at hh
    exact hh
  have hshort : ∀ᵐ a ∂P, ∀ (z : Fin m → ℝ) (lo width : ℝ), 0 < width →
      (Kshift a).real {y | vmax (y + z) ∈ Set.Icc lo (lo + width)} ≤ H * kappa * width := by
    filter_upwards [hcoarse] with a ha
    letI := hKmeasure a
    exact hshortGen (L a) ha
  let μM := Measure.map M P
  letI : IsProbabilityMeasure μM := Measure.isProbabilityMeasure_map hM.aemeasurable
  have hMcoarse (z : Fin m → ℝ) (lo width : ℝ) (hwid : 0 < width) :
      μM.real {x | vmax (x + z) ∈ Set.Icc lo (lo + width)} ≤ C0 * kappa * (width + delta) := by
    let S : Set (Fin m → ℝ) := {x | vmax (x + z) ∈ Set.Icc lo (lo + width)}
    have hSm : MeasurableSet S := (hmax_meas.comp (measurable_id.add measurable_const)) measurableSet_Icc
    let b := C0 * kappa * (width + delta)
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hLaw : (∫⁻ a, L a S ∂P) = μM S := by
      have hh := hKlaw S Set.univ hSm MeasurableSet.univ
      rw [Measure.restrict_univ, Set.univ_inter] at hh
      rw [show μM S = P (M ⁻¹' S) from Measure.map_apply hM hSm]
      exact hh
    have hmass : μM S ≤ ENNReal.ofReal b := by
      rw [← hLaw]
      calc
        _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal b ∂P := by
          apply lintegral_mono_ae
          filter_upwards [hcoarse] with a ha
          letI := hKmeasure a
          rw [← ENNReal.ofReal_toReal (measure_ne_top (L a) S)]
          exact ENNReal.ofReal_le_ofReal (ha z lo width hwid)
        _ = _ := by simp
    have hh := (ENNReal.toReal_le_toReal (measure_ne_top μM S) ENNReal.ofReal_ne_top).2 hmass
    rwa [ENNReal.toReal_ofReal hb] at hh
  have hFm : Measurable F := by
    change Measurable (fun x : Fin m → ℝ => (1 + ∑ j : Fin m, Real.exp (x j / ell))⁻¹)
    have hf (j : Fin m) : Measurable (fun x : Fin m → ℝ => Real.exp (x j / ell)) :=
      Real.measurable_exp.comp ((measurable_pi_apply j).div measurable_const)
    exact (measurable_const.add (Finset.measurable_sum _ fun j _ => hf j)).inv
  have hFgap (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ]
      (hS : ∀ (z : Fin m → ℝ) (lo width : ℝ), 0 < width →
        μ.real {y | vmax (y + z) ∈ Set.Icc lo (lo + width)} ≤ H * kappa * width)
      (z : Fin m → ℝ) (b : ℝ) (hb : 0 ≤ b) :
      (∫ y, (F (y + z + cvec (-b)) - F (y + z + cvec b)) ∂μ) ≤ H * kappa * (2 * b) := by
    rcases hb.eq_or_lt with hb | hb
    · subst b
      simp
    let J : Set ((Fin m → ℝ) × ΩE) := {ys | vmax (ys.1 + (z - A ys.2)) ∈ Set.Ioc (-b) b}
    have hJm : MeasurableSet J :=
      (hmax_meas.comp (measurable_fst.add (measurable_const.sub (hAm.comp measurable_snd)))) measurableSet_Ioc
    let g : (Fin m → ℝ) × ΩE → ℝ := J.indicator (fun _ => 1)
    have hgm : Measurable g := measurable_const.indicator hJm
    have hgInt : Integrable g (μ.prod PE) := by
      refine Integrable.of_bound hgm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun a => ?_)
      by_cases ha : a ∈ J
      · simp [g, Set.indicator_of_mem ha]
      · simp [g, Set.indicator_of_notMem ha]
    have hgQ (y : Fin m → ℝ) :
        (∫ s, g (y,s) ∂PE) = F (y + z + cvec (-b)) - F (y + z + cvec b) := by
      let S₁ : Set ΩE := {s | vmax (y + (z - A s)) ≤ b}
      let S₂ : Set ΩE := {s | vmax (y + (z - A s)) ≤ -b}
      have hm : Measurable (fun s => vmax (y + (z - A s))) :=
        hmax_meas.comp (measurable_const.add (measurable_const.sub hAm))
      have hS₂ : MeasurableSet S₂ := hm measurableSet_Iic
      have hg' : (fun s => g (y,s)) = (S₁ \ S₂).indicator (fun _ => (1 : ℝ)) := by
        funext s
        have he : (y,s) ∈ J ↔ s ∈ S₁ \ S₂ := by
          change (-b < vmax (y + (z - A s)) ∧ vmax (y + (z - A s)) ≤ b) ↔
            (vmax (y + (z - A s)) ≤ b ∧ ¬ vmax (y + (z - A s)) ≤ -b)
          rw [not_le, and_comm]
        by_cases hs : (y,s) ∈ J
        · simp [g, Set.indicator_of_mem hs, Set.indicator_of_mem (he.mp hs)]
        · simp [g, Set.indicator_of_notMem hs, Set.indicator_of_notMem (fun hs' => hs (he.mpr hs'))]
      have hrepr' (a : ℝ) : F (y + z + cvec a) = PE.real {s | vmax (y + (z - A s)) ≤ -a} := by
        rw [hrepr]
        congr 1
        ext s
        change vmax (y + z + cvec a - A s) ≤ 0 ↔ vmax (y + (z - A s)) ≤ -a
        have he : y + z + cvec a - A s = (y + (z - A s)) + cvec a := by abel
        rw [he, hmax_add]
        constructor <;> intro hh <;> linarith
      have hS₁ : MeasurableSet S₁ := hm measurableSet_Iic
      have hsub : S₂ ⊆ S₁ := by
        intro s hs
        exact (show vmax (y + (z - A s)) ≤ -b from hs).trans (by linarith : -b ≤ b)
      rw [hg', integral_indicator (hS₁.diff hS₂)]
      simp only [integral_const, smul_eq_mul, mul_one]
      rw [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
        measureReal_diff hsub hS₂, hrepr', hrepr', neg_neg]
    have hgμ (s : ΩE) : (∫ y, g (y,s) ∂μ) ≤ H * kappa * (2 * b) := by
      let J' : Set (Fin m → ℝ) := {y | vmax (y + (z - A s)) ∈ Set.Ioc (-b) b}
      have hgm : MeasurableSet J' := (hmax_meas.comp (measurable_id.add measurable_const)) measurableSet_Ioc
      have he : (fun y => g (y,s)) = J'.indicator (fun _ => (1 : ℝ)) := rfl
      rw [he, integral_indicator hgm]
      simp only [integral_const, smul_eq_mul, mul_one]
      rw [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter]
      refine (measureReal_mono (s₂ := {y | vmax (y + (z - A s)) ∈ Set.Icc (-b) ((-b) + 2 * b)}) ?_).trans
        (hS (z - A s) (-b) (2 * b) (by positivity))
      intro y hy
      exact ⟨hy.1.le, by have hh := hy.2; change vmax (y + (z - A s)) ≤ b at hh; linarith⟩
    calc
      _ = ∫ ys, g ys ∂μ.prod PE := by
        rw [integral_prod g hgInt]
        exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hgQ y).symm)
      _ = ∫ s, (∫ y, g (y,s) ∂μ) ∂PE := integral_prod_symm g hgInt
      _ ≤ ∫ _ : ΩE, H * kappa * (2 * b) ∂PE := integral_mono hgInt.integral_prod_right (integrable_const _) hgμ
      _ = _ := by simp
  let W : (Fin m → ℝ) → ℝ := fun x => ∑ j, weight j x
  have hWm : Measurable W := Finset.measurable_sum _ fun j _ => (hw j).1.measurable
  have hWbounds (x : Fin m → ℝ) : 0 ≤ W x ∧ W x ≤ 1 / ell :=
    ⟨Finset.sum_nonneg fun j _ => (hw j).2 x, hws x⟩
  let b₀ := ell * Real.log 2
  have hb₀ : 0 < b₀ := mul_pos hell (Real.log_pos (by norm_num))
  have hWpoint (x : Fin m → ℝ) : W x ≤ (2 / ell) * (F (x + cvec (-b₀)) - F (x + cvec b₀)) := by
    let E : ℝ := ∑ j : Fin m, Real.exp (x j / ell)
    have hE : 0 ≤ E := Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
    have hshift (a : ℝ) : F (x + cvec a) = (1 + Real.exp (a / ell) * E)⁻¹ := by
      change (1 + ∑ j : Fin m, Real.exp ((x j + a) / ell))⁻¹ = _
      congr 2
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [add_div, Real.exp_add, mul_comm]
    have hbexp : Real.exp (b₀ / ell) = 2 := by
      have he : b₀ / ell = Real.log 2 := by dsimp [b₀]; field_simp
      rw [he, Real.exp_log (by norm_num)]
    have hbneg : Real.exp (-b₀ / ell) = 1 / 2 := by
      rw [neg_div, Real.exp_neg, hbexp]
      norm_num
    have hW : W x = (1 + E)⁻¹ ^ 2 * E / ell := by
      change (∑ j : Fin m, F x ^ 2 * Real.exp (x j / ell) / ell) = _
      simp only [← Finset.sum_div, ← Finset.mul_sum]
      rfl
    rw [hshift, hshift, hbexp, hbneg, hW]
    have h₁ : 0 < 1 + E := by linarith
    have h₂ : 0 < 1 + 1 / 2 * E := by linarith
    have h₃ : 0 < 1 + 2 * E := by linarith
    field_simp
    nlinarith [sq_nonneg E, mul_nonneg hE (sq_nonneg E)]
  have hWint (μ : Measure (Fin m → ℝ)) [IsFiniteMeasure μ] (z : Fin m → ℝ) :
      Integrable (fun y => W (y + z)) μ := by
    apply Integrable.of_bound (hWm.comp (measurable_id.add measurable_const)).aestronglyMeasurable (1 / ell)
    exact Filter.Eventually.of_forall fun x => by
      change ‖W (x + z)‖ ≤ 1 / ell
      rw [Real.norm_eq_abs, abs_of_nonneg (hWbounds (x + z)).1]
      exact (hWbounds (x + z)).2
  have hWavg (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ]
      (hS : ∀ (z : Fin m → ℝ) (lo width : ℝ), 0 < width →
        μ.real {y | vmax (y + z) ∈ Set.Icc lo (lo + width)} ≤ H * kappa * width)
      (z : Fin m → ℝ) : (∫ y, W (y + z) ∂μ) ≤ 4 * H * kappa := by
    have hi (a : ℝ) : Integrable (fun y => F (y + z + cvec a)) μ := by
      apply Integrable.of_bound (hFm.comp ((measurable_id.add measurable_const).add measurable_const)).aestronglyMeasurable 1
      exact Filter.Eventually.of_forall fun x => by
        change ‖F (x + z + cvec a)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (hF (x + z + cvec a)).1]
        exact (hF _).2
    calc
      _ ≤ ∫ y, (2 / ell) * (F (y + z + cvec (-b₀)) - F (y + z + cvec b₀)) ∂μ :=
        integral_mono (hWint μ z) (((hi (-b₀)).sub (hi b₀)).const_mul _) fun y => hWpoint (y + z)
      _ = (2 / ell) * (∫ y, (F (y + z + cvec (-b₀)) - F (y + z + cvec b₀)) ∂μ) := integral_const_mul _ _
      _ ≤ (2 / ell) * (H * kappa * (2 * b₀)) := mul_le_mul_of_nonneg_left (hFgap μ hS z b₀ hb₀.le) (by positivity)
      _ = 4 * H * kappa * Real.log 2 := by dsimp [b₀]; field_simp; ring
      _ ≤ _ := by
        have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        nlinarith [mul_nonneg (show 0 ≤ 4 * H * kappa by positivity) (sub_nonneg.mpr hlog)]
  have hwbound (y : Fin m → ℝ) (j : Fin m) : 0 ≤ weight j y ∧ weight j y ≤ 1 / ell :=
    ⟨(hw j).2 y, (Finset.single_le_sum (fun k _ => (hw k).2 y) (Finset.mem_univ j)).trans (hWbounds y).2⟩
  have hqform (y : Fin m → ℝ) : q y = ∫ g, W (y + T g) ∂gamma := by
    unfold q W
    rw [integral_finset_sum]
    · exact Finset.sum_congr rfl fun j _ => hpint y j
    · intro j _
      have hmj : Measurable (fun g => weight j (y + T g)) :=
        (hw j).1.measurable.comp (measurable_const.add T.continuous.measurable)
      apply Integrable.of_bound hmj.aestronglyMeasurable (1 / ell)
      exact Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hwbound (y + T g) j).1]
        exact (hwbound (y + T g) j).2
  have hp0 (y : Fin m → ℝ) (j : Fin m) : 0 ≤ p y j := by
    rw [hpint]
    exact integral_nonneg fun g => (hwbound (y + T g) j).1
  have hqbound (y : Fin m → ℝ) : 0 ≤ q y ∧ q y ≤ 1 / ell := by
    rw [hqform]
    refine ⟨integral_nonneg fun g => (hWbounds _).1, ?_⟩
    have hi : Integrable (fun g => W (y + T g)) gamma := by
      have hm' : Measurable (fun g => W (y + T g)) :=
        hWm.comp (measurable_const.add T.continuous.measurable)
      apply Integrable.of_bound hm'.aestronglyMeasurable (1 / ell)
      exact Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hWbounds (y + T g)).1]
        exact (hWbounds _).2
    simpa using integral_mono hi (integrable_const (1 / ell)) (fun g => (hWbounds (y + T g)).2)
  have hqavg (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ]
      (hS : ∀ (z : Fin m → ℝ) (lo width : ℝ), 0 < width →
        μ.real {y | vmax (y + z) ∈ Set.Icc lo (lo + width)} ≤ H * kappa * width) :
      (∫ y, q y ∂μ) ≤ 4 * H * kappa := by
    let f : (Fin m → ℝ) × EuclideanSpace ℝ (Fin r) → ℝ := fun yg => W (yg.1 + T yg.2)
    have hf : Measurable f := hWm.comp (measurable_fst.add (T.continuous.measurable.comp measurable_snd))
    have hi : Integrable f (μ.prod gamma) := by
      apply Integrable.of_bound hf.aestronglyMeasurable (1 / ell)
      exact Filter.Eventually.of_forall fun yg => by
        change ‖W (yg.1 + T yg.2)‖ ≤ 1 / ell
        rw [Real.norm_eq_abs, abs_of_nonneg (hWbounds (yg.1 + T yg.2)).1]
        exact (hWbounds _).2
    calc
      _ = ∫ yg, f yg ∂μ.prod gamma := by
        rw [integral_prod f hi]
        exact integral_congr_ae (Filter.Eventually.of_forall hqform)
      _ = ∫ g, (∫ y, f (y,g) ∂μ) ∂gamma := integral_prod_symm f hi
      _ ≤ ∫ _ : EuclideanSpace ℝ (Fin r), 4 * H * kappa ∂gamma :=
        integral_mono hi.integral_prod_right (integrable_const _) (fun g => hWavg μ hS (T g))
      _ = _ := by simp
  have hCbig : 4 * H ≤ 32 * C0 * (1 + C1)^2 := by
    dsimp only [H]
    nlinarith [mul_nonneg hC0.le (mul_nonneg hC1 (show 0 ≤ 1 + C1 by linarith))]
  refine ⟨?_, ?_⟩
  · filter_upwards [hshort] with a ha
    letI := hKYprob a
    refine ⟨fun z lo width hwid => (ha z lo width hwid).trans ?_, fun z => (hWavg _ ha z).trans ?_, (hqavg _ ha).trans ?_⟩
    · gcongr
      linarith [hH]
    · gcongr
    · gcongr
  · let μ := push μM
    let yX : Ω × ℝ → Fin m → ℝ := Y ∘ X
    letI : IsProbabilityMeasure Pshift := by
      change IsProbabilityMeasure (P.prod shiftLaw)
      infer_instance
    letI : IsProbabilityMeasure μ := hpushProb μM
    have hyXm : Measurable yX := hYcont.measurable.comp hXm
    have hmap : Measure.map yX Pshift = μ := by
      have hmprod : μM.prod shiftLaw = Measure.map (Prod.map M (id : ℝ → ℝ)) Pshift := by
        simpa only [Measure.map_id] using Measure.map_prod_map P shiftLaw hM (measurable_id : Measurable (id : ℝ → ℝ))
      change _ = Measure.map _ (μM.prod shiftLaw)
      rw [hmprod, Measure.map_map hYtr (hM.prodMap measurable_id)]
      rfl
    have hsμ := hshortGen μM hMcoarse
    have hpmeas (j : Fin m) : Measurable (fun y => p y j) := by
      have h : Measurable (fun yg : (Fin m → ℝ) × EuclideanSpace ℝ (Fin r) => weight j (yg.1 + T yg.2)) :=
        (hw j).1.measurable.comp (measurable_fst.add (T.continuous.measurable.comp measurable_snd))
      simp_rw [hpint]
      exact h.stronglyMeasurable.integral_prod_right.measurable
    have hqm : Measurable q := Finset.measurable_sum _ fun j _ => hpmeas j
    have hqX : (∫ v, q (yX v) ∂Pshift) ≤ 4 * H * kappa := by
      rw [← integral_map hyXm.aemeasurable hqm.aestronglyMeasurable, hmap]
      exact hqavg μ hsμ
    have hUbound (x : Fin m → ℝ) : ‖U x‖ ≤ 1 := by
      change ‖-(∫ g, F (x + T g) ∂gamma)‖ ≤ 1
      rw [norm_neg]
      have hb : ∀ᵐ g ∂gamma, ‖F (x + T g)‖ ≤ (1 : ℝ) := Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hF (x + T g)).1]
        exact (hF _).2
      simpa using norm_integral_le_of_norm_le_const hb
    have hUi : Integrable (U ∘ X) Pshift :=
      Integrable.of_bound (hUc.measurable.comp hXm).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun v => hUbound (X v))
    have hUYi : Integrable (U ∘ yX) Pshift :=
      Integrable.of_bound (hUc.measurable.comp hyXm).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun v => hUbound (yX v))
    have hentropy (v : ℝ) (hv : 0 ≤ v) :
        (∫ a in (0 : ℝ)..v, Real.log (beta * (a + tau))) - v * Real.log (beta * (v + tau)) =
          tau * Real.log ((v + tau) / tau) - v := by
      let f := fun a : ℝ => (a + tau) * Real.log (beta * (a + tau)) - (a + tau)
      have hf (a : ℝ) (ha : a ∈ Set.uIcc (0 : ℝ) v) :
          HasDerivAt f (Real.log (beta * (a + tau))) a := by
        rw [Set.uIcc_of_le hv] at ha
        have hp' : 0 < a + tau := add_pos_of_nonneg_of_pos ha.1 htau
        have hpa : 0 < beta * (a + tau) := mul_pos hbeta hp'
        have hd := (hasDerivAt_id a).add_const tau
        have hl := (Real.hasDerivAt_log hpa.ne').comp a (hd.const_mul beta)
        have hh := (hd.mul hl).sub hd
        convert hh using 1
        change Real.log (beta * (a + tau)) =
          1 * Real.log (beta * (a + tau)) + (a + tau) * ((beta * (a + tau))⁻¹ * (beta * 1)) - 1
        field_simp
        ring
      have hi : IntervalIntegrable (fun a => Real.log (beta * (a + tau))) volume 0 v := by
        apply ContinuousOn.intervalIntegrable
        apply ContinuousOn.log (continuous_const.mul (continuous_id.add continuous_const)).continuousOn
        intro a ha
        rw [Set.uIcc_of_le hv] at ha
        exact (mul_pos hbeta (add_pos_of_nonneg_of_pos ha.1 htau)).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf hi,
        Real.log_div (add_pos_of_nonneg_of_pos hv htau).ne' htau.ne']
      dsimp [f]
      rw [zero_add, Real.log_mul hbeta.ne' (add_pos_of_nonneg_of_pos hv htau).ne', Real.log_mul hbeta.ne' htau.ne']
      ring
    let en (v : ℝ) := tau * Real.log ((v + tau) / tau) - v
    have hen (v : ℝ) (hv : 0 ≤ v) : -v ≤ en v ∧ en v ≤ 0 := by
      have hh : 1 ≤ (v + tau) / tau := (le_div_iff₀ htau).2 (by linarith)
      have hl := Real.log_nonneg hh
      have hlog := Real.log_le_sub_one_of_pos (show 0 < (v + tau) / tau by linarith)
      have he : tau * ((v + tau) / tau - 1) = v := by field_simp; ring
      have hh' := mul_le_mul_of_nonneg_left hlog htau.le
      rw [he] at hh'
      exact ⟨by dsimp [en]; linarith [mul_nonneg htau.le hl], by dsimp [en]; linarith⟩
    let err (x : Fin m → ℝ) := lam * ∑ j : Fin m, en (p (Y x) j)
    have herrform (x : Fin m → ℝ) : u x = U (Y x) + err x := by
      change U (Y x) + (∑ j, p (Y x) j * (x j - Y x j)) + lam * Phi (p (Y x)) = _
      have he (j : Fin m) : x j - Y x j = -(lam * Real.log (beta * (p (Y x) j + tau))) := by
        have hh := congrFun (hY x) j
        change Y x j = x j + lam * Real.log (beta * (p (Y x) j + tau)) at hh
        linarith
      simp only [he, Phi, err]
      rw [add_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hh := hentropy (p (Y x) j) (hp0 _ _)
      change _ = en (p (Y x) j) at hh
      rw [← hh]
      ring
    have herr (x : Fin m → ℝ) : |err x| ≤ |lam| * q (Y x) := by
      have hsum : (∑ j, en (p (Y x) j)) ≤ 0 := Finset.sum_nonpos fun j _ => (hen _ (hp0 _ j)).2
      have hlower : -(q (Y x)) ≤ ∑ j, en (p (Y x) j) := by
        unfold q
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun j _ => (hen _ (hp0 _ j)).1
      dsimp [err]
      rw [abs_mul, abs_of_nonpos hsum]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have henm : Measurable en := by
      unfold en
      exact (measurable_const.mul (Real.measurable_log.comp ((measurable_id.add measurable_const).div measurable_const))).sub measurable_id
    have herrm : Measurable err :=
      measurable_const.mul (Finset.measurable_sum _ fun j _ => henm.comp ((hpmeas j).comp hYcont.measurable))
    have herri : Integrable (err ∘ X) Pshift := by
      apply Integrable.of_bound (herrm.comp hXm).aestronglyMeasurable (|lam| * (1 / ell))
      exact Filter.Eventually.of_forall fun v => by
        change ‖err (X v)‖ ≤ _
        rw [Real.norm_eq_abs]
        exact (herr _).trans (mul_le_mul_of_nonneg_left (hqbound _).2 (abs_nonneg _))
    have herravg : |∫ v, err (X v) ∂Pshift| ≤ |lam| * (4 * H * kappa) := by
      have hi : Integrable (fun v => |lam| * q (yX v)) Pshift := by
        have hme : Measurable (fun v => |lam| * q (yX v)) := measurable_const.mul (hqm.comp hyXm)
        apply Integrable.of_bound hme.aestronglyMeasurable (|lam| * (1 / ell))
        exact Filter.Eventually.of_forall fun v => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hqbound _).1)]
          exact mul_le_mul_of_nonneg_left (hqbound _).2 (abs_nonneg _)
      calc
        _ ≤ ∫ v, |err (X v)| ∂Pshift := abs_integral_le_integral_abs
        _ ≤ ∫ v, |lam| * q (yX v) ∂Pshift := integral_mono herri.abs hi (fun v => herr (X v))
        _ = |lam| * (∫ v, q (yX v) ∂Pshift) := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hqX (abs_nonneg _)
    let b := C1 * B
    have hb : 0 ≤ b := mul_nonneg hC1 hB.le
    have hUiμ (a : ℝ) : Integrable (fun y => U (y + cvec a)) μ := by
      have hm' : Measurable (fun y => U (y + cvec a)) := hUc.measurable.comp (measurable_id.add measurable_const)
      exact Integrable.of_bound hm'.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun y => hUbound _)
    have hUg : (∫ y, (U (y + cvec b) - U (y + cvec (-b))) ∂μ) ≤ H * kappa * (2 * b) := by
      let f : (Fin m → ℝ) × EuclideanSpace ℝ (Fin r) → ℝ :=
        fun yg => F (yg.1 + T yg.2 + cvec (-b)) - F (yg.1 + T yg.2 + cvec b)
      have hfm : Measurable f := by
        have hm' : Measurable (fun yg : (Fin m → ℝ) × EuclideanSpace ℝ (Fin r) => yg.1 + T yg.2) :=
          measurable_fst.add (T.continuous.measurable.comp measurable_snd)
        exact (hFm.comp (hm'.add measurable_const)).sub (hFm.comp (hm'.add measurable_const))
      have hi : Integrable f (μ.prod gamma) := by
        apply Integrable.of_bound hfm.aestronglyMeasurable 1
        exact Filter.Eventually.of_forall fun yg => by
          change ‖F (yg.1 + T yg.2 + cvec (-b)) - F (yg.1 + T yg.2 + cvec b)‖ ≤ 1
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [(hF (yg.1 + T yg.2 + cvec (-b))).1, (hF (yg.1 + T yg.2 + cvec b)).2],
            by linarith [(hF (yg.1 + T yg.2 + cvec (-b))).2, (hF (yg.1 + T yg.2 + cvec b)).1]⟩
      have hfi (y : Fin m → ℝ) (a : ℝ) : Integrable (fun g => F (y + cvec a + T g)) gamma := by
        have hm' : Measurable (fun g => F (y + cvec a + T g)) := hFm.comp (measurable_const.add T.continuous.measurable)
        apply Integrable.of_bound hm'.aestronglyMeasurable 1
        exact Filter.Eventually.of_forall fun g => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hF (y + cvec a + T g)).1]
          exact (hF _).2
      calc
        _ = ∫ yg, f yg ∂μ.prod gamma := by
          rw [integral_prod f hi]
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun y => by
            have he (g : EuclideanSpace ℝ (Fin r)) (a : ℝ) : y + T g + cvec a = y + cvec a + T g := by abel
            have he' : (fun g => f (y,g)) = fun g => F (y + cvec (-b) + T g) - F (y + cvec b + T g) := by
              funext g
              dsimp [f]
              rw [he, he]
            change U (y + cvec b) - U (y + cvec (-b)) = ∫ g, f (y,g) ∂gamma
            rw [he', integral_sub (hfi y (-b)) (hfi y b)]
            dsimp [U]
            ring
        _ = ∫ g, (∫ y, f (y,g) ∂μ) ∂gamma := integral_prod_symm f hi
        _ ≤ ∫ _ : EuclideanSpace ℝ (Fin r), H * kappa * (2 * b) ∂gamma :=
          integral_mono hi.integral_prod_right (integrable_const _) (fun g => hFgap μ hsμ (T g) b hb)
        _ = _ := by simp
    have hmonoU (x y : Fin m → ℝ) (hxy : ∀ j, x j ≤ y j) : U x ≤ U y := by
      have hi (v : Fin m → ℝ) : Integrable (fun g => F (v + T g)) gamma := by
        have hm' : Measurable (fun g => F (v + T g)) := hFm.comp (measurable_const.add T.continuous.measurable)
        apply Integrable.of_bound hm'.aestronglyMeasurable 1
        exact Filter.Eventually.of_forall fun g => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hF (v + T g)).1]
          exact (hF _).2
      unfold U
      exact neg_le_neg (integral_mono (hi y) (hi x) fun g => hmonoF _ _ fun j => add_le_add_left (hxy j) (T g j))
    have hbracket (x : Fin m → ℝ) : |U (Y x) - U x| ≤ U (Y x + cvec b) - U (Y x + cvec (-b)) := by
      have hx (j : Fin m) : -b ≤ Y x j - x j ∧ Y x j - x j ≤ b :=
        abs_le.mp ((hcoord (Y x - x) j).trans (hdisp x))
      have h1 := hmonoU (Y x + cvec (-b)) x (fun j => by
        change Y x j + -b ≤ x j
        linarith [(hx j).2])
      have h2 := hmonoU x (Y x + cvec b) (fun j => by
        change x j ≤ Y x j + b
        linarith [(hx j).1])
      have h3 := hmonoU (Y x + cvec (-b)) (Y x) (fun j => by change Y x j + -b ≤ Y x j; linarith)
      have h4 := hmonoU (Y x) (Y x + cvec b) (fun j => by change Y x j ≤ Y x j + b; linarith)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hgapm : Measurable (fun y => U (y + cvec b) - U (y + cvec (-b))) :=
      (hUc.measurable.comp (measurable_id.add measurable_const)).sub (hUc.measurable.comp (measurable_id.add measurable_const))
    have hgapi : Integrable (fun v => U (yX v + cvec b) - U (yX v + cvec (-b))) Pshift := by
      have hi (a : ℝ) : Integrable (fun v => U (yX v + cvec a)) Pshift := by
        have hm' : Measurable (fun v => U (yX v + cvec a)) := hUc.measurable.comp (hyXm.add measurable_const)
        exact Integrable.of_bound hm'.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun v => hUbound _)
      exact (hi b).sub (hi (-b))
    have hUavg : |(∫ v, U (yX v) ∂Pshift) - ∫ v, U (X v) ∂Pshift| ≤ H * kappa * (2 * b) := by
      rw [← integral_sub (show Integrable (fun v => U (yX v)) Pshift from hUYi)
        (show Integrable (fun v => U (X v)) Pshift from hUi)]
      calc
        _ ≤ ∫ v, |U (yX v) - U (X v)| ∂Pshift := abs_integral_le_integral_abs
        _ ≤ ∫ v, (U (yX v + cvec b) - U (yX v + cvec (-b))) ∂Pshift :=
          integral_mono (hUYi.sub hUi).abs hgapi (fun v => hbracket (X v))
        _ = ∫ y, (U (y + cvec b) - U (y + cvec (-b))) ∂μ := by
          rw [← integral_map hyXm.aemeasurable hgapm.aestronglyMeasurable, hmap]
        _ ≤ _ := hUg
    have he : (∫ v, u (X v) ∂Pshift) = (∫ v, U (yX v) ∂Pshift) + ∫ v, err (X v) ∂Pshift := by
      simp_rw [herrform]
      exact integral_add hUYi herri
    rw [he]
    have hcB : 2 * H * C1 ≤ 32 * C0 * (1 + C1)^2 := by
      dsimp only [H]
      nlinarith [mul_nonneg hC0.le (sq_nonneg C1), mul_nonneg hC0.le hC1]
    calc
      _ = |((∫ v, U (yX v) ∂Pshift) - ∫ v, U (X v) ∂Pshift) + ∫ v, err (X v) ∂Pshift| := by congr 1; ring
      _ ≤ _ + _ := abs_add_le _ _
      _ ≤ H * kappa * (2 * b) + |lam| * (4 * H * kappa) := add_le_add hUavg herravg
      _ = (2 * H * C1) * kappa * B + (4 * H) * kappa * |lam| := by dsimp only [b]; ring
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcB hkappa.le) hB.le
        have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCbig hkappa.le) (abs_nonneg lam)
        linarith only [h₁, h₂]
  /- @proof-region region.target-node.session.b624c0275030662b end -/

end Statlib.Imported

