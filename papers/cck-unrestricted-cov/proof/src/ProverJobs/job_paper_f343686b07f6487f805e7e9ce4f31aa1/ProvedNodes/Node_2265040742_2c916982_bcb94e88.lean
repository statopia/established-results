import Lean
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Vocabulary
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Base
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.ProvedNodes.Node_241804205_293a7873_91dfe3eb
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.ProvedNodes.Node_2682049005_3a05ec51_d18ec0af
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.ProvedNodes.Node_3372391737_5dca171b_34d233e2

namespace PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported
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

set_option autoImplicit false in
theorem gaussian_shell_unit_intrinsic_2c916982 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p r : ℕ) (Gamma : Matrix (Fin p) (Fin r) ℝ)
    (hp : 0 < p) (hr : 0 < r)
    (hGamma_inj : Function.Injective (Matrix.mulVec Gamma))
    (hGamma_unit : ∀ j : Fin p, (∑ k : Fin r, (Gamma j k) ^ 2) = 1)
    (Y : Ω → Fin r → ℝ) (hY_meas : Measurable Y)
    (hY_gauss : IsGaussian (Measure.map Y P))
    (hY_center : (∫ ω : Ω, Y ω ∂P) = 0)
    (hY_var : ∀ alpha : Fin (2 * p),
      variance (fun ω : Ω => rectangleFaceProjection Gamma alpha (Y ω)) P = 1)
    (a : Fin (2 * p) → ℝ) (s : ℝ) (hs : 0 < s),
    P.real {ω : Ω | Y ω ∈ rectangleShiftedRegion Gamma a s \
      rectangleShiftedRegion Gamma a (-s)} ≤
      2 * s * (∫ ω : Ω, rectangleFaceNorm Gamma (Y ω) ∂P) := by
  /- @proof-region region.target-node.session.303c612575afd941 begin -/
  classical
  intro Ω _ P _ p r Gamma hp hr hGamma_inj hGamma_unit Y hY_meas hY_gauss hY_center hY_var a s hs
  let m := 2 * p
  have hm : 0 < m := by dsimp [m]; omega
  letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let pos : Fin p → Fin m := fun j => Fin.cast (two_mul p).symm (Fin.castAdd p j)
  let neg : Fin p → Fin m := fun j => Fin.cast (two_mul p).symm (Fin.natAdd p j)
  have hpos (j : Fin p) (x : Fin r → ℝ) :
      rectangleFaceProjection Gamma (pos j) x = Matrix.mulVec Gamma x j := by
    simp [pos, rectangleFaceProjection]
  have hneg (j : Fin p) (x : Fin r → ℝ) :
      rectangleFaceProjection Gamma (neg j) x = -(Matrix.mulVec Gamma x j) := by
    unfold neg rectangleFaceProjection
    rw [Fin.cast_cast, Fin.cast_eq_self]
    exact Fin.addCases_right (motive := fun _ => ℝ) j
  have hcases (i : Fin m) : (∃ j, i = pos j) ∨ (∃ j, i = neg j) := by
    let b : Fin (p + p) := Fin.cast (two_mul p) i
    have hb : i = Fin.cast (two_mul p).symm b := by simp [b]
    rw [hb]
    refine Fin.addCases (motive := fun z =>
      (∃ j, Fin.cast (two_mul p).symm z = pos j) ∨
      (∃ j, Fin.cast (two_mul p).symm z = neg j)) ?_ ?_ b
    · intro j; exact Or.inl ⟨j, rfl⟩
    · intro j; exact Or.inr ⟨j, rfl⟩
  let F : (Fin r → ℝ) → ℝ := fun x => Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin m => rectangleFaceProjection Gamma i x - a i)
  have hregion (x : Fin r → ℝ) (t : ℝ) :
      x ∈ rectangleShiftedRegion Gamma a t ↔ F x ≤ t := by
    change (∀ i : Fin m, rectangleFaceProjection Gamma i x ≤ a i + t) ↔ _
    simp only [F, Finset.sup'_le_iff, Finset.mem_univ, true_implies, sub_le_iff_le_add]
    simp only [add_comm t]
  have hshell : {ω : Ω | Y ω ∈ rectangleShiftedRegion Gamma a s \
      rectangleShiftedRegion Gamma a (-s)} = {ω : Ω | F (Y ω) ∈ Set.Ioc (-s) s} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_diff, hregion, not_le, Set.mem_Ioc, and_comm]
  let L : Fin m → (Fin r → ℝ) →L[ℝ] ℝ := fun i =>
    Fin.addCases (motive := fun _ : Fin (p + p) => (Fin r → ℝ) →L[ℝ] ℝ)
      (fun j : Fin p => (ContinuousLinearMap.proj j).comp Gamma.mulVecLin.toContinuousLinearMap)
      (fun j : Fin p => -((ContinuousLinearMap.proj j).comp Gamma.mulVecLin.toContinuousLinearMap))
      (Fin.cast (two_mul p) i)
  have hL (i : Fin m) (x : Fin r → ℝ) : L i x = rectangleFaceProjection Gamma i x := by
    rcases hcases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [hpos]
      simp [L, pos]
    · rw [hneg]
      dsimp only [L, neg]
      rw [Fin.cast_cast, Fin.cast_eq_self, Fin.addCases_right]
      rfl
  let E := EuclideanSpace ℝ (Fin r)
  let X := Fin r → ℝ
  let e : E ≃L[ℝ] X := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r => ℝ)
  let Z : X → E := e.symm
  let gamma : Measure X := Measure.pi (fun _ : Fin r => gaussianReal 0 1)
  letI : IsProbabilityMeasure gamma := by dsimp [gamma]; infer_instance
  have hZ : Measurable Z := e.symm.continuous.measurable
  have hZlaw : Measure.map (fun z : X => fun k : Fin r => Z z k) gamma = gamma := by
    have heq : (fun z : X => fun k : Fin r => Z z k) = id := by
      funext z
      exact e.apply_symm_apply z
    rw [heq, Measure.map_id]
  have hcenter : (∫ x : X, x ∂Measure.map Y P) = 0 := by
    exact (integral_map hY_meas.aemeasurable
      (continuous_id.aestronglyMeasurable : AEStronglyMeasurable (id : X → X) (Measure.map Y P))).trans hY_center
  obtain ⟨hproj, hrepr⟩ := centered_gaussian_standard_linear_representation_3a05ec51 r hr
  obtain ⟨A, hA⟩ := hrepr (Measure.map Y P) hY_gauss hcenter
  change Measure.map (fun z : X => A (Z z)) gamma = Measure.map Y P at hA
  have hAZ : Measurable (fun z : X => A (Z z)) := A.continuous.measurable.comp hZ
  let w : Fin m → E := fun i => (InnerProductSpace.toDual ℝ E).symm ((L i).comp A)
  have hw (i : Fin m) (x : E) : Inner.inner ℝ (w i) x = rectangleFaceProjection Gamma i (A x) := by
    rw [show Inner.inner ℝ (w i) x = ((L i).comp A) x from InnerProductSpace.toDual_symm_apply]
    exact hL i (A x)
  have hwunit (i : Fin m) : ‖w i‖ = 1 := by
    have hmap : Measure.map (fun ω : Ω => L i (Y ω)) P =
        gaussianReal 0 (‖w i‖₊ ^ (2 : ℕ)) := by
      change Measure.map ((L i) ∘ Y) P = _
      rw [← Measure.map_map (L i).continuous.measurable hY_meas, ← hA,
        Measure.map_map (L i).continuous.measurable hAZ]
      have heq : (L i) ∘ (fun z : X => A (Z z)) = fun z : X => Inner.inner ℝ (w i) (Z z) :=
        funext fun z => (hL i (A (Z z))).trans (hw i (Z z)).symm
      rw [heq]
      exact hproj (w i)
    have hv := variance_map (μ := P) (X := id) (Y := fun ω : Ω => L i (Y ω))
      measurable_id.aemeasurable ((L i).continuous.measurable.comp hY_meas).aemeasurable
    rw [hmap, variance_id_gaussianReal] at hv
    have heq : (id ∘ (fun ω : Ω => L i (Y ω))) =
        fun ω : Ω => rectangleFaceProjection Gamma i (Y ω) := funext (fun ω => hL i (Y ω))
    rw [heq, hY_var i] at hv
    change ‖w i‖ ^ 2 = 1 at hv
    nlinarith [norm_nonneg (w i)]
  have hF_meas : Measurable F := by
    have hsub (i : Fin m) : Measurable (fun x : X => rectangleFaceProjection Gamma i x - a i) := by
      simpa only [← hL i] using ((L i).continuous.measurable.sub (measurable_const (a := a i)))
    have hsup := Finset.measurable_sup' Finset.univ_nonempty (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => hsub i)
    have hpoint : (Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin m => fun x : X => rectangleFaceProjection Gamma i x - a i)) = F := by
      funext x
      exact Finset.sup'_apply _ _ x
    rwa [hpoint] at hsup
  let G : E → ℝ := fun x => Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin m => Inner.inner ℝ (w i) x - a i)
  have hG (x : E) : G x = F (A x) := by simp only [G, F, hw]
  have hG_meas : Measurable G := by
    rw [show G = F ∘ A from funext hG]
    exact hF_meas.comp A.continuous.measurable
  have hnorm_meas : Measurable (rectangleFaceNorm Gamma) := by
    exact Gamma.mulVecLin.toContinuousLinearMap.continuous.norm.measurable
  have hprob : P.real {ω : Ω | F (Y ω) ∈ Set.Ioc (-s) s} =
      gamma.real {z : X | G (Z z) ∈ Set.Ioc (-s) s} := by
    have hset : MeasurableSet (F ⁻¹' Set.Ioc (-s) s) := measurableSet_Ioc.preimage hF_meas
    have heq : (Measure.map (fun z : X => A (Z z)) gamma) (F ⁻¹' Set.Ioc (-s) s) =
        (Measure.map Y P) (F ⁻¹' Set.Ioc (-s) s) :=
      congrArg (fun μ : Measure X => μ (F ⁻¹' Set.Ioc (-s) s)) hA
    rw [Measure.map_apply hAZ hset, Measure.map_apply hY_meas hset] at heq
    simp only [measureReal_def]
    have heq' : gamma {z : X | G (Z z) ∈ Set.Ioc (-s) s} =
        P {ω : Ω | F (Y ω) ∈ Set.Ioc (-s) s} := by
      simpa only [hG] using heq
    rw [heq']
  have hexp : (∫ ω : Ω, rectangleFaceNorm Gamma (Y ω) ∂P) =
      ∫ z : X, rectangleFaceNorm Gamma (A (Z z)) ∂gamma := by
    rw [← integral_map hY_meas.aemeasurable hnorm_meas.aestronglyMeasurable, ← hA,
      integral_map hAZ.aemeasurable hnorm_meas.aestronglyMeasurable]
  have hN (x : E) : max 0 (Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin m => Inner.inner ℝ (w i) x)) = rectangleFaceNorm Gamma (A x) := by
    apply le_antisymm
    · apply max_le (norm_nonneg _)
      apply Finset.sup'_le _ _
      intro i _
      rw [hw]
      rcases hcases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [hpos]
        exact (le_abs_self _).trans (norm_le_pi_norm (Gamma.mulVec (A x)) j)
      · rw [hneg]
        exact (neg_le_abs _).trans (norm_le_pi_norm (Gamma.mulVec (A x)) j)
    · rw [rectangleFaceNorm, pi_norm_le_iff_of_nonneg (le_max_left _ _)]
      intro j
      rw [Real.norm_eq_abs, abs_le]
      have hle (i : Fin m) : rectangleFaceProjection Gamma i (A x) ≤
          max 0 (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m => Inner.inner ℝ (w i) x)) := by
        rw [← hw]
        exact (Finset.le_sup' (fun i : Fin m => Inner.inner ℝ (w i) x)
          (Finset.mem_univ i)).trans (le_max_right _ _)
      have hpj := hle (pos j)
      have hnj := hle (neg j)
      rw [hpos] at hpj
      rw [hneg] at hnj
      exact ⟨by linarith, hpj⟩
  have hhyper (v : E) (hv : v ≠ 0) (c : ℝ) :
      ∀ᵐ z ∂gamma, Inner.inner ℝ v (Z z) ≠ c := by
    have hmap : Measure.map (fun z : X => Inner.inner ℝ v (Z z)) gamma =
        gaussianReal 0 (‖v‖₊ ^ (2 : ℕ)) := hproj v
    have hmeas : Measurable (fun z : X => Inner.inner ℝ v (Z z)) := hZ.const_inner
    have hvar : ‖v‖₊ ^ (2 : ℕ) ≠ 0 := pow_ne_zero _ (nnnorm_ne_zero_iff.mpr hv)
    letI : NoAtoms (gaussianReal 0 (‖v‖₊ ^ (2 : ℕ))) := noAtoms_gaussianReal hvar
    have hzero : (gaussianReal 0 (‖v‖₊ ^ (2 : ℕ))) {c} = 0 := NoAtoms.measure_singleton c
    rw [← hmap, Measure.map_apply hmeas (MeasurableSet.singleton _)] at hzero
    rw [ae_iff]
    simpa only [not_not] using hzero
  have htie : ∀ᵐ z ∂gamma, ∀ i j : Fin m,
      Inner.inner ℝ (w i) (Z z) - a i = Inner.inner ℝ (w j) (Z z) - a j → w i = w j := by
    simp only [ae_all_iff]
    intro i j
    by_cases h : w i = w j
    · exact Filter.Eventually.of_forall (fun _ _ => h)
    · filter_upwards [hhyper (w i - w j) (sub_ne_zero.mpr h) (a i - a j)] with z hz hscore
      exfalso
      apply hz
      rw [inner_sub_left]
      linarith
  have hlevel (c : ℝ) : ∀ᵐ z ∂gamma, G (Z z) ≠ c := by
    have hall : ∀ᵐ z ∂gamma, ∀ i : Fin m, Inner.inner ℝ (w i) (Z z) ≠ c + a i := by
      rw [ae_all_iff]
      intro i
      apply hhyper
      intro h
      have hi := hwunit i
      rw [h, norm_zero] at hi
      norm_num at hi
    filter_upwards [hall] with z hz heq
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin m => Inner.inner ℝ (w i) (Z z) - a i)
    change G (Z z) = _ at hi
    apply hz i
    linarith
  let B : ℝ := ∫ z : X, max 0 (Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin m => Inner.inner ℝ (w i) (Z z))) ∂gamma
  have htest (psi : ℝ → ℝ) (hpsi_range : ∀ t, psi t ∈ Set.Icc (0 : ℝ) 1)
      (hpsi_mono : Monotone psi) (hpsi_C1 : ContDiff ℝ 1 psi)
      (K : ℝ) (hK : 0 ≤ K) (hpsi_bdd : ∀ t, |deriv psi t| ≤ K) :
      (∫ z : X, deriv psi (G (Z z)) ∂gamma) ≤ B := by
    exact gaussian_hardmax_test_from_softmax_293a7873 gamma r m hr hm w hwunit a Z hZ hZlaw
      htie psi hpsi_range hpsi_mono hpsi_C1 K hK hpsi_bdd
  rw [hshell, hprob, hexp]
  simp_rw [← hN]
  change gamma.real {z : X | G (Z z) ∈ Set.Ioc (-s) s} ≤ 2 * s * B
  let K : ℝ := (2 * s)⁻¹
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKs : (2 * s) * K = 1 := by dsimp [K]; field_simp
  let q (n : ℕ) (t : ℝ) : ℝ := K * min 1 (max 0 (((n : ℝ) + 1) * (s - |t|)))
  have hqC (n : ℕ) : Continuous (q n) := by
    exact continuous_const.mul (continuous_const.min (continuous_const.max
      (continuous_const.mul (continuous_const.sub continuous_abs))))
  have hq0 (n : ℕ) (t : ℝ) : 0 ≤ q n t :=
    mul_nonneg hK (le_min zero_le_one (le_max_left _ _))
  have hqK (n : ℕ) (t : ℝ) : q n t ≤ K := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (min_le_left (1 : ℝ) (max 0 (((n : ℝ) + 1) * (s - |t|)))) hK
  have hqoff (n : ℕ) (t : ℝ) (ht : s ≤ |t|) : q n t = 0 := by
    have hle : ((n : ℝ) + 1) * (s - |t|) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht)
    simp [q, max_eq_left hle]
  let psi (n : ℕ) (t : ℝ) : ℝ := ∫ u in (-s)..t, q n u
  have hder (n : ℕ) (t : ℝ) : HasDerivAt (psi n) (q n t) t :=
    intervalIntegral.integral_hasDerivAt_right ((hqC n).intervalIntegrable (-s) t)
      ((hqC n).stronglyMeasurableAtFilter volume (nhds t)) (hqC n).continuousAt
  have hderEq (n : ℕ) : deriv (psi n) = q n := funext fun t => (hder n t).deriv
  have hpsiC (n : ℕ) : ContDiff ℝ 1 (psi n) := by
    apply contDiff_one_iff_deriv.mpr
    exact ⟨fun t => (hder n t).differentiableAt, by rw [hderEq]; exact hqC n⟩
  have hpsiM (n : ℕ) : Monotone (psi n) := by
    apply monotone_of_deriv_nonneg (fun t => (hder n t).differentiableAt)
    rw [hderEq]
    exact hq0 n
  have hpsi_lo (n : ℕ) (t : ℝ) (ht : t ≤ -s) : psi n t = 0 := by
    change (∫ u in (-s)..t, q n u) = 0
    rw [← intervalIntegral.integral_zero (a := -s) (b := t) (E := ℝ) (μ := volume)]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_ge ht]
    intro u hu
    exact hqoff n u (by linarith [hu.2, neg_le_abs u])
  have hpsi_hi (n : ℕ) (t : ℝ) (ht : s ≤ t) : psi n t = psi n s := by
    have hz : (∫ u in s..t, q n u) = 0 := by
      rw [← intervalIntegral.integral_zero (a := s) (b := t) (E := ℝ) (μ := volume)]
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le ht]
      intro u hu
      exact hqoff n u (hu.1.trans (le_abs_self u))
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hqC n).intervalIntegrable (-s) s) ((hqC n).intervalIntegrable s t)
    rw [hz, add_zero] at hadd
    exact hadd.symm
  have hpsi_at_s (n : ℕ) : psi n s ≤ 1 := by
    calc
      psi n s ≤ ∫ u in (-s)..s, K :=
        intervalIntegral.integral_mono_on (by linarith) ((hqC n).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) (fun t _ => hqK n t)
      _ = 1 := by
        rw [intervalIntegral.integral_const]
        change (s - -s) * K = 1
        convert hKs using 1 <;> ring
  have hpsiR (n : ℕ) (t : ℝ) : psi n t ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · by_cases ht : t ≤ -s
      · rw [hpsi_lo n t ht]
      · have hlo := hpsiM n (le_of_not_ge ht)
        rw [hpsi_lo n (-s) le_rfl] at hlo
        exact hlo
    · by_cases ht : t ≤ s
      · exact (hpsiM n ht).trans (hpsi_at_s n)
      · rw [hpsi_hi n t (le_of_not_ge ht)]
        exact hpsi_at_s n
  have hbound (n : ℕ) : (∫ z : X, q n (G (Z z)) ∂gamma) ≤ B := by
    have hh := htest (psi n) (hpsiR n) (hpsiM n) (hpsiC n) K hK (fun t => by
      rw [hderEq n, abs_of_nonneg (hq0 n t)]
      exact hqK n t)
    simpa only [hderEq n] using hh
  let S : Set X := {z | G (Z z) ∈ Set.Ioc (-s) s}
  have hS : MeasurableSet S := measurableSet_Ioc.preimage (hG_meas.comp hZ)
  have hpt : ∀ᵐ z ∂gamma, Filter.Tendsto (fun n => q n (G (Z z))) Filter.atTop
      (nhds (S.indicator (fun _ : X => K) z)) := by
    filter_upwards [hlevel s] with z hz
    apply (Filter.tendsto_congr' (f₂ := fun _ : ℕ => S.indicator (fun _ : X => K) z) ?_).mpr
      tendsto_const_nhds
    by_cases h : |G (Z z)| < s
    · have hmS : z ∈ S := by
        change -s < G (Z z) ∧ G (Z z) ≤ s
        exact ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩
      have hd : 0 < s - |G (Z z)| := sub_pos.mpr h
      obtain ⟨N, hN'⟩ := exists_nat_ge (1 / (s - |G (Z z)|))
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hle : 1 ≤ ((n : ℝ) + 1) * (s - |G (Z z)|) :=
        (div_le_iff₀ hd).mp (by linarith)
      have hmax : 1 ≤ max 0 (((n : ℝ) + 1) * (s - |G (Z z)|)) :=
        hle.trans (le_max_right _ _)
      simp [q, min_eq_left hmax, hmS]
    · have hmS : z ∉ S := by
        intro hzS
        change -s < G (Z z) ∧ G (Z z) ≤ s at hzS
        exact h (abs_lt.mpr ⟨hzS.1, lt_of_le_of_ne hzS.2 hz⟩)
      exact Filter.Eventually.of_forall (fun n => by simp [hqoff n _ (le_of_not_gt h), hmS])
  have hlim := tendsto_integral_of_dominated_convergence (μ := gamma) (fun _ : X => K)
    (fun n => ((hqC n).measurable.comp (hG_meas.comp hZ)).aestronglyMeasurable)
    (integrable_const K)
    (fun n => Filter.Eventually.of_forall (fun z => by
      change ‖q n (G (Z z))‖ ≤ K
      rw [Real.norm_eq_abs, abs_of_nonneg (hq0 n _)]
      exact hqK n _)) hpt
  have hle : (∫ z : X, S.indicator (fun _ : X => K) z ∂gamma) ≤ B :=
    le_of_tendsto hlim (Filter.Eventually.of_forall hbound)
  rw [integral_indicator hS, integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * s by positivity)
  rw [mul_left_comm (2 * s) (gamma.real S) K, hKs, mul_one] at hmul
  exact hmul
  /- @proof-region region.target-node.session.303c612575afd941 end -/

end Statlib.Imported

