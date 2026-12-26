import Statlib.StatFoundation.RandomVariable.Gaussian.LogSobolev
import Lean
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Vocabulary
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.ProvedNodes
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Base

namespace PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem paper_f343686b07f6487f805e7e9ce4f31aa1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (p r : ℕ) (Gamma : Matrix (Fin p) (Fin r) ℝ),
        0 < p → 0 < r → Function.Injective (Matrix.mulVec Gamma) →
        (∀ j : Fin p, (∑ k : Fin r, (Gamma j k) ^ 2) = 1) →
        let L : ℝ := Real.log (Real.exp 1 * (p : ℝ))
        (∀ (n : ℕ) (X : Fin n → Ω → Fin r → ℝ) (eta v : ℝ),
          0 < n → (∀ i : Fin n, Measurable (X i)) → iIndepFun X P →
          (∀ i : Fin n, (∫ ω, X i ω ∂P) = 0) →
          (∀ i : Fin n, ∀ᵐ ω ∂P, rectangleFaceNorm Gamma (X i ω) ≤ eta) →
          let V : Ω → Fin r → ℝ := fun ω => ∑ i : Fin n, X i ω
          0 < v →
          (∀ alpha : Fin (2 * p),
            variance (fun ω => rectangleFaceProjection Gamma alpha (V ω)) P = v) →
          ∀ (R : Ω → Fin r → ℝ), Measurable R →
            IndepFun R (fun ω (i : Fin n) => X i ω) P →
            ∀ (a : Fin (2 * p) → ℝ) (s : ℝ), 0 < s →
              P.real {ω | V ω + R ω ∈
                rectangleShiftedRegion Gamma a s \ rectangleShiftedRegion Gamma a (-s)} ≤
                C * min 1 (min (((s + eta) / v) * (∫ ω, rectangleFaceNorm Gamma (V ω) ∂P))
                  ((s + eta) * Real.sqrt (L / v)))) ∧
        (∀ (G : Ω → Fin r → ℝ) (v : ℝ),
          Measurable G → IsGaussian (Measure.map G P) → (∫ ω, G ω ∂P) = 0 → 0 < v →
          (∀ alpha : Fin (2 * p),
            variance (fun ω => rectangleFaceProjection Gamma alpha (G ω)) P = v) →
          ∀ (R : Ω → Fin r → ℝ), Measurable R → IndepFun R G P →
            ∀ (a : Fin (2 * p) → ℝ) (s : ℝ), 0 < s →
              let bound : ℝ := min 1 ((2 * s / v) * (∫ ω, rectangleFaceNorm Gamma (G ω) ∂P))
              P.real {ω | G ω + R ω ∈
                rectangleShiftedRegion Gamma a s \ rectangleShiftedRegion Gamma a (-s)} ≤ bound ∧
              bound ≤ C * min 1 (s * Real.sqrt (L / v)))
:= by
  /- @proof-region region.root.726345f72c9f begin -/
  refine ⟨256, by norm_num, ?_⟩
  intro Ω _ P _ p r Gamma hp hr hInject hRows L
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hL : 0 ≤ L := by
    dsimp [L]
    rw [Real.log_mul (by positivity) hp0.ne', Real.log_exp]
    linarith [Real.log_nonneg hpR]
  have projAdd (alpha : Fin (2 * p)) (x y : Fin r → ℝ) :
      rectangleFaceProjection Gamma alpha (x + y) =
        rectangleFaceProjection Gamma alpha x + rectangleFaceProjection Gamma alpha y := by
    unfold rectangleFaceProjection
    generalize Fin.cast (two_mul p) alpha = i
    induction i using Fin.addCases with
    | left j => simp [Matrix.mulVec_add]
    | right j =>
      simp only [Fin.addCases_right, Matrix.mulVec_add]
      change -(Gamma.mulVec x j + Gamma.mulVec y j) = _
      ring
  have projScale (alpha : Fin (2 * p)) (c : ℝ) (x : Fin r → ℝ) :
      rectangleFaceProjection Gamma alpha (c • x) = c * rectangleFaceProjection Gamma alpha x := by
    unfold rectangleFaceProjection
    generalize Fin.cast (two_mul p) alpha = i
    induction i using Fin.addCases with
    | left j => simp [Matrix.mulVec_smul]
    | right j =>
      simp only [Fin.addCases_right, Matrix.mulVec_smul]
      change -(c * Gamma.mulVec x j) = c * -Gamma.mulVec x j
      ring
  have normScale (c : ℝ) (x : Fin r → ℝ) :
      rectangleFaceNorm Gamma (c • x) = ‖c‖ * rectangleFaceNorm Gamma x := by
    simp only [rectangleFaceNorm, Matrix.mulVec_smul, norm_smul]
  have intScale (U : Ω → Fin r → ℝ) (c : ℝ) (hc : 0 ≤ c) :
      (∫ ω, rectangleFaceNorm Gamma (c • U ω) ∂P) =
        c * ∫ ω, rectangleFaceNorm Gamma (U ω) ∂P := by
    simp only [normScale, Real.norm_eq_abs, abs_of_nonneg hc]
    exact integral_smul c (fun ω => rectangleFaceNorm Gamma (U ω))
  have shellScale (c : ℝ) (hc : 0 < c) (x : Fin r → ℝ)
      (a : Fin (2 * p) → ℝ) (s : ℝ) :
      c • x ∈ rectangleShiftedRegion Gamma (fun i => c * a i) (c * s) \
        rectangleShiftedRegion Gamma (fun i => c * a i) (-(c * s)) ↔
      x ∈ rectangleShiftedRegion Gamma a s \ rectangleShiftedRegion Gamma a (-s) := by
    change ((∀ i, rectangleFaceProjection Gamma i (c • x) ≤ c * a i + c * s) ∧
      ¬ (∀ i, rectangleFaceProjection Gamma i (c • x) ≤ c * a i + -(c * s))) ↔ _
    have hcancel (u w : ℝ) : c * u ≤ c * w ↔ u ≤ w := by
      constructor
      · intro h
        by_contra! h'
        linarith [mul_lt_mul_of_pos_left h' hc]
      · exact fun h => mul_le_mul_of_nonneg_left h hc.le
    simp only [projScale, ← mul_neg, ← mul_add, hcancel]
    rfl
  have normIntNonneg (U : Ω → Fin r → ℝ) :
      0 ≤ ∫ ω, rectangleFaceNorm Gamma (U ω) ∂P := integral_nonneg fun _ => norm_nonneg _
  have projMeas (alpha : Fin (2 * p)) :
      Measurable (rectangleFaceProjection Gamma alpha) := by
    have hm (j : Fin p) : Measurable (fun x : Fin r → ℝ => Gamma.mulVec x j) := by
      change Measurable (fun x : Fin r → ℝ => ∑ k, Gamma j k * x k)
      exact Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).const_mul _
    unfold rectangleFaceProjection
    generalize Fin.cast (two_mul p) alpha = i
    induction i using Fin.addCases with
    | left j => simpa only [Fin.addCases_left] using hm j
    | right j => simpa only [Fin.addCases_right] using (hm j).neg
  have regionMeas (a : Fin (2 * p) → ℝ) (s : ℝ) :
      MeasurableSet (rectangleShiftedRegion Gamma a s) := by
    have heq : rectangleShiftedRegion Gamma a s =
        ⋂ i : Fin (2 * p), {x | rectangleFaceProjection Gamma i x ≤ a i + s} := by
      ext x
      simp [rectangleShiftedRegion]
    rw [heq]
    exact MeasurableSet.iInter fun i => measurableSet_le (projMeas i) measurable_const
  have liftShift (U R : Ω → Fin r → ℝ) (hU : Measurable U) (hR : Measurable R)
      (hi : IndepFun R U P) (a : Fin (2 * p) → ℝ) (s B : ℝ) (hB : 0 ≤ B)
      (h : ∀ b : Fin (2 * p) → ℝ, P.real {ω | U ω ∈
        rectangleShiftedRegion Gamma b s \ rectangleShiftedRegion Gamma b (-s)} ≤ B) :
      P.real {ω | U ω + R ω ∈
        rectangleShiftedRegion Gamma a s \ rectangleShiftedRegion Gamma a (-s)} ≤ B := by
    let S := rectangleShiftedRegion Gamma a s \ rectangleShiftedRegion Gamma a (-s)
    let T : Set ((Fin r → ℝ) × (Fin r → ℝ)) := {z | z.2 + z.1 ∈ S}
    have hT : MeasurableSet T :=
      ((regionMeas a s).diff (regionMeas a (-s))).preimage (measurable_snd.add measurable_fst)
    letI : IsProbabilityMeasure (Measure.map U P) := ⟨by rw [Measure.map_apply hU MeasurableSet.univ]; simp⟩
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map hR.aemeasurable hU.aemeasurable).mp hi
    have heq : P {ω | U ω + R ω ∈ S} = ((Measure.map R P).prod (Measure.map U P)) T := by
      rw [← hmap, Measure.map_apply (hR.prodMk hU) hT]
      rfl
    change (P {ω | U ω + R ω ∈ S}).toReal ≤ B
    have hcast := ENNReal.toReal_le_toReal (measure_ne_top P {ω | U ω + R ω ∈ S})
      (ENNReal.ofReal_ne_top (r := B))
    rw [ENNReal.toReal_ofReal hB] at hcast
    apply hcast.mpr
    rw [heq, Measure.prod_apply hT]
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal B ∂Measure.map R P := by
        apply lintegral_mono
        intro z
        let b : Fin (2 * p) → ℝ := fun i => a i - rectangleFaceProjection Gamma i z
        have hz : Prod.mk z ⁻¹' T =
            rectangleShiftedRegion Gamma b s \ rectangleShiftedRegion Gamma b (-s) := by
          ext x
          have hineq (i : Fin (2 * p)) (t : ℝ) :
              rectangleFaceProjection Gamma i (x + z) ≤ a i + t ↔
              rectangleFaceProjection Gamma i x ≤ b i + t := by
            rw [projAdd]
            dsimp [b]
            constructor <;> intro hh <;> linarith
          change ((∀ i, rectangleFaceProjection Gamma i (x + z) ≤ a i + s) ∧
            ¬ (∀ i, rectangleFaceProjection Gamma i (x + z) ≤ a i + -s)) ↔ _
          simp only [hineq]
          rfl
        change (Measure.map U P) (Prod.mk z ⁻¹' T) ≤ ENNReal.ofReal B
        rw [hz, Measure.map_apply hU ((regionMeas b s).diff (regionMeas b (-s)))]
        apply (ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mp
        simpa only [Measure.real_def, ENNReal.toReal_ofReal hB] using h b
      _ = ENNReal.ofReal B := by
        rw [lintegral_const, Measure.map_apply hR MeasurableSet.univ]
        simp
  have scaleVariance (U : Ω → Fin r → ℝ) (v c : ℝ) (hc : c ^ 2 * v = 1)
      (h : ∀ i : Fin (2 * p), variance (fun ω => rectangleFaceProjection Gamma i (U ω)) P = v)
      (i : Fin (2 * p)) :
      variance (fun ω => rectangleFaceProjection Gamma i (c • U ω)) P = 1 := by
    simp only [projScale, variance_const_mul, h i, hc]
  have scaleEvent (U : Ω → Fin r → ℝ) (c : ℝ) (hc : 0 < c)
      (b : Fin (2 * p) → ℝ) (s : ℝ) :
      {ω | c • U ω ∈ rectangleShiftedRegion Gamma (fun i => c * b i) (c * s) \
          rectangleShiftedRegion Gamma (fun i => c * b i) (-(c * s))} =
      {ω | U ω ∈ rectangleShiftedRegion Gamma b s \ rectangleShiftedRegion Gamma b (-s)} :=
    Set.ext fun ω => shellScale c hc (U ω) b s
  constructor
  · intro n X eta v hn hX hXi hX0 hXb V hv hV R hR hRi a s hs
    obtain ⟨ω, hω⟩ := (hXb ⟨0, hn⟩).exists
    have heta : 0 ≤ eta := (norm_nonneg _).trans hω
    let c : ℝ := (Real.sqrt v)⁻¹
    have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos_of_pos hv)
    have hq := Real.sq_sqrt hv.le
    have hc2 : c ^ 2 * v = 1 := by
      dsimp [c]
      field_simp [ne_of_gt (Real.sqrt_pos_of_pos hv)]
      exact hq.symm
    have hc2' : c ^ 2 = 1 / v := (eq_div_iff hv.ne').2 (by simpa using hc2)
    have hsqrt : Real.sqrt (L / v) = c * Real.sqrt L := by
      rw [Real.sqrt_div hL]
      dsimp [c]
      ring
    let Y : Fin n → Ω → Fin r → ℝ := fun i ω => c • X i ω
    have hY (i : Fin n) : Measurable (Y i) := (hX i).const_smul c
    have hYi : iIndepFun Y P :=
      hXi.comp (fun _ x => c • x) fun _ => measurable_id.const_smul c
    have hY0 (i : Fin n) : (∫ ω, Y i ω ∂P) = 0 := by
      change (∫ ω, c • X i ω ∂P) = 0
      rw [integral_smul, hX0 i, smul_zero]
    have hYb (i : Fin n) : ∀ᵐ ω ∂P, rectangleFaceNorm Gamma (Y i ω) ≤ c * eta := by
      filter_upwards [hXb i] with ω hω
      change rectangleFaceNorm Gamma (c • X i ω) ≤ _
      rw [normScale, Real.norm_eq_abs, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left hω hc.le
    have hsum (ω : Ω) : (∑ i, Y i ω) = c • V ω := by
      exact Finset.smul_sum.symm
    have hYv (i : Fin (2 * p)) :
        variance (fun ω => rectangleFaceProjection Gamma i (∑ j, Y j ω)) P = 1 := by
      simpa only [hsum] using scaleVariance V v c hc2 hV i
    let M : ℝ := ∫ ω, rectangleFaceNorm Gamma (V ω) ∂P
    have hM : 0 ≤ M := normIntNonneg V
    have hmax : c * M ≤ 2 * Real.sqrt L + 2 * (c * eta) * L := by
      have h := bounded_face_log_maximum_a715a3bd P p r n Gamma hp hr hn hInject hRows
        Y (c * eta) (mul_nonneg hc.le heta) hY hYi hY0 hYb hYv
      simpa only [hsum, intScale V c hc.le] using h
    have hbase (b : Fin (2 * p) → ℝ) : P.real {ω | V ω ∈
        rectangleShiftedRegion Gamma b s \ rectangleShiftedRegion Gamma b (-s)} ≤
        64 * (c * s + c * eta) * (c * M) := by
      have h := bounded_shell_unit_intrinsic_8f067b71 P p r n hp hr hn Gamma hInject hRows
        Y (c * eta) (mul_nonneg hc.le heta) hY hYi hY0 hYb hYv
        (fun i => c * b i) (c * s) (mul_pos hc hs)
      dsimp only at h
      simpa only [hsum, scaleEvent V c hc b s, intScale V c hc.le] using h
    have hVm : Measurable V := Finset.measurable_sum _ fun i _ => hX i
    have hVi : IndepFun R V P :=
      hRi.comp measurable_id (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
    have hse : 0 ≤ s + eta := by linarith
    have hcoef : 0 ≤ 64 * (c * s + c * eta) := by positivity
    have hin := liftShift V R hVm hR hVi a s _ (mul_nonneg hcoef (mul_nonneg hc.le hM)) hbase
    have hI : 64 * (c * s + c * eta) * (c * M) = 64 * (((s + eta) / v) * M) := by
      calc
        _ = 64 * ((s + eta) * c ^ 2 * M) := by ring
        _ = _ := by rw [hc2']; ring
    rw [hI] at hin
    have hlog : P.real {ω | V ω + R ω ∈ rectangleShiftedRegion Gamma a s \
        rectangleShiftedRegion Gamma a (-s)} ≤ 256 * ((s + eta) * Real.sqrt (L / v)) := by
      rw [hsqrt]
      by_cases hsmall : (c * eta) * Real.sqrt L ≤ 1
      · have hηL : (c * eta) * L ≤ Real.sqrt L := by
          calc
            (c * eta) * L = ((c * eta) * Real.sqrt L) * Real.sqrt L := by
              calc
                _ = (c * eta) * Real.sqrt L ^ 2 := congrArg ((c * eta) * ·) (Real.sq_sqrt hL).symm
                _ = _ := by ring
            _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg L)
        have hM' : c * M ≤ 4 * Real.sqrt L := by linarith
        have hshift := liftShift V R hVm hR hVi a s _
          (mul_nonneg hcoef (mul_nonneg hc.le hM)) hbase
        refine hshift.trans ?_
        calc
          _ ≤ (64 * (c * s + c * eta)) * (4 * Real.sqrt L) :=
            mul_le_mul_of_nonneg_left hM' hcoef
          _ = _ := by ring
      · have hb : 1 ≤ (s + eta) * (c * Real.sqrt L) := by
          have ht := mul_nonneg hs.le (mul_nonneg hc.le (Real.sqrt_nonneg L))
          push_neg at hsmall
          nlinarith only [ht, hsmall]
        exact measureReal_le_one.trans (by linarith)
    have hA : 0 ≤ ((s + eta) / v) * M := mul_nonneg (div_nonneg hse hv.le) hM
    change _ ≤ (256 : ℝ) * min 1 (min (((s + eta) / v) * M) ((s + eta) * Real.sqrt (L / v)))
    rcases le_total (((s + eta) / v) * M) ((s + eta) * Real.sqrt (L / v)) with hAB | hBA
    · rw [min_eq_left hAB]
      rcases le_total (1 : ℝ) (((s + eta) / v) * M) with h | h
      · rw [min_eq_left h]
        exact measureReal_le_one.trans (by norm_num)
      · rw [min_eq_right h]
        exact hin.trans (by linarith)
    · rw [min_eq_right hBA]
      rcases le_total (1 : ℝ) ((s + eta) * Real.sqrt (L / v)) with h | h
      · rw [min_eq_left h]
        exact measureReal_le_one.trans (by norm_num)
      · rwa [min_eq_right h]
  · intro G v hG hGg hG0 hv hV R hR hRi a s hs bound
    let c : ℝ := (Real.sqrt v)⁻¹
    have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos_of_pos hv)
    have hc2 : c ^ 2 * v = 1 := by
      dsimp [c]
      field_simp [ne_of_gt (Real.sqrt_pos_of_pos hv)]
      exact (Real.sq_sqrt hv.le).symm
    have hc2' : c ^ 2 = 1 / v := (eq_div_iff hv.ne').2 (by simpa using hc2)
    let D : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) := c • ContinuousLinearMap.id ℝ _
    let Y : Ω → Fin r → ℝ := fun ω => c • G ω
    have hY : Measurable Y := hG.const_smul c
    letI : IsGaussian (Measure.map G P) := hGg
    have hYg : IsGaussian (Measure.map Y P) := by
      have h := isGaussian_map (μ := Measure.map G P) D
      rw [Measure.map_map D.continuous.measurable hG] at h
      exact h
    have hY0 : (∫ ω, Y ω ∂P) = 0 := by
      change (∫ ω, c • G ω ∂P) = 0
      rw [integral_smul, hG0, smul_zero]
    have hYv := scaleVariance G v c hc2 hV
    let M : ℝ := ∫ ω, rectangleFaceNorm Gamma (G ω) ∂P
    have hM : 0 ≤ M := normIntNonneg G
    have hbase (b : Fin (2 * p) → ℝ) : P.real {ω | G ω ∈
        rectangleShiftedRegion Gamma b s \ rectangleShiftedRegion Gamma b (-s)} ≤
        (2 * s / v) * M := by
      have h := gaussian_shell_unit_intrinsic_2c916982 P p r Gamma hp hr hInject hRows
        Y hY hYg hY0 hYv (fun i => c * b i) (c * s) (mul_pos hc hs)
      dsimp only [Y] at h
      rw [scaleEvent G c hc b s, intScale G c hc.le] at h
      refine h.trans_eq ?_
      change 2 * (c * s) * (c * M) = _
      calc
        _ = 2 * s * c ^ 2 * M := by ring
        _ = _ := by rw [hc2']; ring
    have hA : 0 ≤ (2 * s / v) * M := mul_nonneg (by positivity) hM
    refine ⟨le_min measureReal_le_one (liftShift G R hG hR hRi a s _ hA hbase), ?_⟩
    letI : IsGaussian (Measure.map Y P) := hYg
    have hYi : Integrable Y P := by
      have h := (IsGaussian.memLp_id (Measure.map Y P) 1 (by simp)).integrable (by simp)
      exact (integrable_map_measure measurable_id.aestronglyMeasurable hY.aemeasurable).mp h
    let row (j : Fin p) : (Fin r → ℝ) →L[ℝ] ℝ :=
      ∑ k : Fin r, Gamma j k • ContinuousLinearMap.proj k
    have row_apply (j : Fin p) (x : Fin r → ℝ) : row j x = Gamma.mulVec x j := by
      simp [row, Matrix.mulVec, dotProduct]
    let face (i : Fin (2 * p)) : (Fin r → ℝ) →L[ℝ] ℝ :=
      Fin.addCases (motive := fun _ : Fin (p + p) => (Fin r → ℝ) →L[ℝ] ℝ)
        row (fun j => -row j) (Fin.cast (two_mul p) i)
    have face_apply (i : Fin (2 * p)) (x : Fin r → ℝ) :
        face i x = rectangleFaceProjection Gamma i x := by
      unfold face rectangleFaceProjection
      generalize Fin.cast (two_mul p) i = j
      induction j using Fin.addCases with
      | left j => simp only [Fin.addCases_left, row_apply]
      | right j => simp only [Fin.addCases_right, ContinuousLinearMap.neg_apply, row_apply]
    have law (i : Fin (2 * p)) :
        Measure.map (fun ω => rectangleFaceProjection Gamma i (Y ω)) P = gaussianReal 0 1 := by
      have heq : (fun ω => rectangleFaceProjection Gamma i (Y ω)) = (face i) ∘ Y :=
        funext fun ω => (face_apply i (Y ω)).symm
      rw [heq, ← Measure.map_map (face i).continuous.measurable hY, IsGaussian.map_eq_gaussianReal]
      rw [integral_map hY.aemeasurable (face i).continuous.measurable.aestronglyMeasurable,
        (face i).integral_comp_comm hYi, hY0, map_zero,
        variance_map (face i).continuous.measurable.aemeasurable hY.aemeasurable, ← heq, hYv i]
      simp
    let Z : Ω → ℝ := fun ω => rectangleFaceNorm Gamma (Y ω)
    have hzint : Integrable Z P := by
      have heq (x : Fin r → ℝ) : ContinuousLinearMap.pi row x = Gamma.mulVec x := by
        funext j
        exact row_apply j x
      simpa only [Z, rectangleFaceNorm, heq] using ((ContinuousLinearMap.pi row).integrable_comp hYi).norm
    have hL' : 0 < L := by
      dsimp [L]
      rw [Real.log_mul (by positivity) hp0.ne', Real.log_exp]
      linarith [Real.log_nonneg hpR]
    let lam : ℝ := 2 * Real.sqrt L
    have hlam : 0 < lam := by dsimp [lam]; positivity
    let f : Fin (2 * p) → Ω → ℝ := fun i ω =>
      Real.exp (lam * rectangleFaceProjection Gamma i (Y ω))
    have hf (i : Fin (2 * p)) : Integrable (f i) P := by
      let g : ℝ → ℝ := fun x => Real.exp (lam * x)
      have hg : Measurable g := Real.continuous_exp.measurable.comp (measurable_id.const_mul lam)
      have hh : Integrable g (gaussianReal 0 1) := by
        apply (Statlib.StatFoundation.RandomVariable.Gaussian.integrable_exp_abs_gaussianReal 0 1 lam).mono'
          hg.aestronglyMeasurable
        filter_upwards [] with x
        change |Real.exp (lam * x)| ≤ _
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_monotone (mul_le_mul_of_nonneg_left (le_abs_self x) hlam.le)
      have hm := (projMeas i).comp hY
      have hh' : Integrable g (Measure.map (fun ω => rectangleFaceProjection Gamma i (Y ω)) P) := by
        rw [law i]
        exact hh
      exact (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mp hh'
    let B : Ω → ℝ := fun ω => 1 + ∑ i, f i ω
    have hBi : Integrable B P :=
      (integrable_const (1 : ℝ)).add (integrable_finset_sum _ fun i _ => hf i)
    have hdom (ω : Ω) : Real.exp (lam * Z ω) ≤ B ω := by
      have hB1 : 1 ≤ B ω := by
        dsimp [B]
        have h : 0 ≤ ∑ i, f i ω := Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
        linarith
      have hB0 : 0 < B ω := by linarith
      have hface (i : Fin (2 * p)) :
          rectangleFaceProjection Gamma i (Y ω) ≤ Real.log (B ω) / lam := by
        apply (le_div_iff₀ hlam).2
        rw [mul_comm, ← Real.exp_le_exp, Real.exp_log hB0]
        have h : f i ω ≤ ∑ k, f k ω :=
          Finset.single_le_sum (f := fun k => f k ω) (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
        change f i ω ≤ B ω
        dsimp [B]
        linarith
      have hz : Z ω ≤ Real.log (B ω) / lam := by
        apply (pi_norm_le_iff_of_nonneg (div_nonneg (Real.log_nonneg hB1) hlam.le)).2
        intro j
        have hpos := hface (Fin.cast (two_mul p).symm (Fin.castAdd p j))
        have hneg := hface (Fin.cast (two_mul p).symm (Fin.natAdd p j))
        have hj₁ : Gamma.mulVec (Y ω) j ≤ Real.log (B ω) / lam := by
          simpa [rectangleFaceProjection, Fin.cast_cast, Fin.addCases_left] using hpos
        have hj₂ : -Gamma.mulVec (Y ω) j ≤ Real.log (B ω) / lam := by
          have heq : Fin.cast (two_mul p) (Fin.cast (two_mul p).symm (Fin.natAdd p j)) = Fin.natAdd p j := by
            ext
            rfl
          unfold rectangleFaceProjection at hneg
          rw [heq, Fin.addCases_right] at hneg
          exact hneg
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith, hj₁⟩
      calc
        _ ≤ Real.exp (Real.log (B ω)) := Real.exp_monotone (by
          rw [mul_comm]
          exact (le_div_iff₀ hlam).mp hz)
        _ = _ := Real.exp_log hB0
    have hexpi : Integrable (fun ω => Real.exp (lam * Z ω)) P := by
      have hm : AEMeasurable (fun ω => lam * Z ω) P := hzint.aestronglyMeasurable.aemeasurable.const_mul lam
      apply hBi.mono' (Real.continuous_exp.measurable.comp_aemeasurable hm).aestronglyMeasurable
      filter_upwards [] with ω
      change |Real.exp (lam * Z ω)| ≤ B ω
      rw [abs_of_pos (Real.exp_pos _)]
      exact hdom ω
    have hJ := strictConvexOn_exp.convexOn.map_integral_le Real.continuous_exp.continuousOn
      isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
      (hzint.const_mul lam) hexpi
    have hfmean (i : Fin (2 * p)) : (∫ ω, f i ω ∂P) = Real.exp (lam ^ 2 / 2) := by
      have h := mgf_gaussianReal (law i) lam
      simpa [mgf, f] using h
    have hmean : (∫ ω, B ω ∂P) = 1 + (2 * (p : ℝ)) * Real.exp (lam ^ 2 / 2) := by
      dsimp [B]
      rw [integral_add (integrable_const _) (integrable_finset_sum _ fun i _ => hf i),
        integral_finset_sum _ (fun i _ => hf i)]
      simp [hfmean, Nat.cast_mul]
    have hJ' : Real.exp (lam * (∫ ω, Z ω ∂P)) ≤
        1 + (2 * (p : ℝ)) * Real.exp (lam ^ 2 / 2) := by
      rw [← hmean]
      have haux : (∫ ω, lam * Z ω ∂P) = lam * (∫ ω, Z ω ∂P) := integral_smul lam Z
      rw [haux] at hJ
      exact hJ.trans (integral_mono hexpi hBi hdom)
    have he1 : 1 ≤ Real.exp (lam ^ 2 / 2) := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      positivity
    have hep : (2 : ℝ) * p + 1 ≤ Real.exp (2 * L) := by
      have htwo : 2 * L = L + L := by ring
      rw [htwo, Real.exp_add]
      have heL : Real.exp L = Real.exp 1 * (p : ℝ) := Real.exp_log (by positivity)
      rw [heL]
      have he : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hP : 2 * (p : ℝ) ≤ Real.exp 1 * (p : ℝ) := mul_le_mul_of_nonneg_right he hp0.le
      have hP2 := mul_le_mul hP hP (by positivity : 0 ≤ 2 * (p : ℝ)) (by positivity : 0 ≤ Real.exp 1 * (p : ℝ))
      exact le_trans (by nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hpR)]) hP2
    have hlam2 : lam ^ 2 / 2 = 2 * L := by
      dsimp [lam]
      nlinarith only [Real.sq_sqrt hL]
    have hE : (∫ ω, Z ω ∂P) ≤ 2 * Real.sqrt L := by
      have hh : Real.exp (lam * (∫ ω, Z ω ∂P)) ≤ Real.exp (lam * (2 * Real.sqrt L)) := by
        refine hJ'.trans ?_
        calc
          _ ≤ ((2 : ℝ) * p + 1) * Real.exp (lam ^ 2 / 2) := by linarith
          _ ≤ Real.exp (2 * L) * Real.exp (lam ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hep (Real.exp_pos _).le
          _ = _ := by
            rw [← Real.exp_add, hlam2]
            congr 1
            dsimp [lam]
            nlinarith only [Real.sq_sqrt hL]
      have hh' := Real.exp_le_exp.mp hh
      by_contra! h
      linarith [mul_lt_mul_of_pos_left h hlam]
    have hEM : c * M ≤ 2 * Real.sqrt L := by
      simpa only [Z, Y, intScale G c hc.le] using hE
    have hsqrt : Real.sqrt (L / v) = c * Real.sqrt L := by
      rw [Real.sqrt_div hL]
      dsimp [c]
      ring
    let K := s * Real.sqrt (L / v)
    have hk : 0 ≤ K := mul_nonneg hs.le (Real.sqrt_nonneg _)
    have hAK : (2 * s / v) * M ≤ 4 * K := by
      have hh := mul_le_mul_of_nonneg_left hEM (show 0 ≤ 2 * s * c by positivity)
      calc
        _ = (2 * s * c) * (c * M) := by rw [div_eq_mul_inv, ← one_div v, ← hc2']; ring
        _ ≤ (2 * s * c) * (2 * Real.sqrt L) := hh
        _ = _ := by dsimp [K]; rw [hsqrt]; ring
    change min 1 ((2 * s / v) * M) ≤ 256 * min 1 K
    rcases le_total (1 : ℝ) K with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by norm_num)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (hAK.trans (by linarith))
  /- @proof-region region.root.726345f72c9f end -/

end Statlib.Imported

