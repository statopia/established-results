import Lean
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Vocabulary
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Base
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.ProvedNodes.Node_1463317521_9cbe570b_d1e5253d
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.ProvedNodes.Node_2189446685_af868217_b6116d6f

namespace PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold
open GaussianThreshold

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold

set_option autoImplicit false in
theorem gaussian_boundary_calculus_9f61a296 : ∀ (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (u : Fin m → Support r) (hu : ∀ j : Fin m, ‖u j‖ = 1)
    (hli : LinearIndependent ℝ u),
    let F : (Fin m → ℝ) → ℝ := fun b => (standardLaw r).real (region u b 0)
    let F1 : Fin m → (Fin m → ℝ) → ℝ := fun j b =>
      deriv (fun t : ℝ => F (Function.update b j t)) (b j)
    let F2 : Fin m → Fin m → (Fin m → ℝ) → ℝ := fun j l b =>
      deriv (fun t : ℝ => F1 j (Function.update b l t)) (b l)
    let rho : Fin m → Fin m → ℝ := fun j l => Inner.inner ℝ (u j) (u l)
    let S : Finset (Fin m) → Submodule ℝ (Support r) := fun I =>
      Submodule.span ℝ (u '' (I : Set (Fin m)))
    let isCenter : Finset (Fin m) → (Fin m → ℝ) → Support r → Prop :=
      fun I b x => x ∈ S I ∧ ∀ i : Fin m, i ∈ I → Inner.inner ℝ (u i) x = b i
    let z : Finset (Fin m) → (Fin m → ℝ) → Support r := fun I b =>
      Classical.epsilon (isCenter I b)
    let residualLaw : Finset (Fin m) → Measure (Support r) := fun I =>
      Measure.map (fun w : Support r => (S I).orthogonal.starProjection w) (standardLaw r)
    let q : Finset (Fin m) → (Fin m → ℝ) → ℝ := fun I b =>
      (residualLaw I).real {h : Support r | ∀ a : Fin m, a ∉ I →
        Inner.inner ℝ (u a) (z I b + h) < b a}
    ContDiff ℝ 2 F ∧
      (∀ (b : Fin m → ℝ) (I : Finset (Fin m)), I.card = 1 ∨ I.card = 2 →
        isCenter I b (z I b) ∧ (∀ x : Support r, isCenter I b x → x = z I b)) ∧
      (∀ (b : Fin m → ℝ) (j : Fin m),
        F1 j b = gaussianPDFReal 0 1 (b j) * q {j} b ∧
        0 ≤ F1 j b ∧
        F2 j j b = -(b j) * F1 j b -
          ∑ l ∈ (Finset.univ.erase j), rho j l * F2 j l b) ∧
      (∀ (b : Fin m → ℝ) (j l : Fin m), j ≠ l →
        F2 j l b =
          (((2 * Real.pi)⁻¹ * Real.exp (-(‖z {j, l} b‖ ^ 2) / 2)) /
            Real.sqrt (1 - (rho j l) ^ 2)) * q {j, l} b ∧
        0 ≤ F2 j l b ∧ F2 j l b = F2 l j b) := by
  /- @proof-region region.target-node.session.f0619d16eb1da40a begin -/
  classical
  intro m r hm hr u hu hli F F1 F2 rho S isCenter z residualLaw q
  have hspan (I : Finset (Fin m)) (v : Support r)
      (hv : ∀ i ∈ I, Inner.inner ℝ (u i) v = 0) : v ∈ (S I).orthogonal := by
    apply (Submodule.mem_orthogonal (S I) v).2
    intro w hw
    change w ∈ Submodule.span ℝ (u '' (I : Set (Fin m))) at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact hv i hi
    | zero => simp
    | add x y hx hy ex ey => simp [inner_add_left, ex, ey]
    | smul a x hx ex => simp [real_inner_smul_left, ex]
  have hzero (I : Finset (Fin m)) (v : Support r) (hmv : v ∈ S I)
      (hv : ∀ i ∈ I, Inner.inner ℝ (u i) v = 0) : v = 0 := by
    have h : v ∈ S I ⊓ (S I).orthogonal := ⟨hmv, hspan I v hv⟩
    rw [Submodule.inf_orthogonal_eq_bot] at h
    simpa using h
  have hcenterExists (I : Finset (Fin m)) (b : Fin m → ℝ) : ∃ x, isCenter I b x := by
    let G : ((i : ↥I) → ℝ) →ₗ[ℝ] ((i : ↥I) → ℝ) :=
      { toFun := fun c i => ∑ k : ↥I, c k * Inner.inner ℝ (u i) (u k)
        map_add' := by
          intro x y
          ext i
          simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by
          intro a x
          ext i
          simp [mul_assoc, Finset.mul_sum] }
    have hcomb (c : ↥I → ℝ) : (∑ k : ↥I, c k • u k) ∈ S I := by
      apply Submodule.sum_mem
      intro k _
      apply Submodule.smul_mem
      exact Submodule.mem_span_of_mem ⟨k, k.property, rfl⟩
    have hG (c : ↥I → ℝ) (i : ↥I) :
        Inner.inner ℝ (u i) (∑ k : ↥I, c k • u k) = G c i := by
      simp [G, inner_sum, real_inner_smul_right]
    have hGinj : Function.Injective G := by
      intro c d hcd
      have heq : G (c - d) = 0 := by rw [map_sub, hcd, sub_self]
      have h : (∑ k : ↥I, (c - d) k • u k) = 0 := by
        apply hzero I _ (hcomb _)
        intro i hi
        rw [hG (c - d) ⟨i, hi⟩, heq]
        rfl
      have hliI : LinearIndependent ℝ (fun k : ↥I => u k) :=
        hli.comp Subtype.val Subtype.val_injective
      have hc := Fintype.linearIndependent_iff.mp hliI (c - d) h
      funext k
      exact sub_eq_zero.mp (hc k)
    obtain ⟨c, hc⟩ := (LinearMap.surjective_of_injective hGinj) (fun k : ↥I => b k)
    refine ⟨∑ k : ↥I, c k • u k, hcomb c, ?_⟩
    intro i hi
    rw [hG c ⟨i, hi⟩, hc]
  have hcenter (I : Finset (Fin m)) (b : Fin m → ℝ) :
      isCenter I b (z I b) ∧ (∀ x, isCenter I b x → x = z I b) := by
    have hz : isCenter I b (z I b) := Classical.epsilon_spec (hcenterExists I b)
    refine ⟨hz, fun x hx => sub_eq_zero.mp (hzero I _ ((S I).sub_mem hx.1 hz.1) ?_)⟩
    intro i hi
    rw [inner_sub_right, hx.2 i hi, hz.2 i hi, sub_self]
  have hS1 (j : Fin m) : S {j} = Submodule.span ℝ ({u j} : Set (Support r)) := by
    simp [S]
  have hz1 (j : Fin m) (b : Fin m → ℝ) : z {j} b = b j • u j := by
    symm
    apply (hcenter {j} b).2
    refine ⟨?_, ?_⟩
    · rw [hS1]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_of_mem (by simp))
    · intro i hi
      have hij : i = j := by simpa using hi
      subst i
      simp [real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  have hF1' (j : Fin m) :
      (∀ b, HasDerivAt (fun t : ℝ => F (Function.update b j t))
        (gaussianPDFReal 0 1 (b j) * q {j} b) (b j)) ∧
      Continuous (fun b => gaussianPDFReal 0 1 (b j) * q {j} b) := by
    simpa only [F, region, add_zero, q, residualLaw, hS1, hz1, hu, Finset.mem_singleton,
      one_pow, div_one] using
      (gaussian_single_face_endpoint_9cbe570b r hr u hli j)
  have hF1 (j : Fin m) (b : Fin m → ℝ) : F1 j b = gaussianPDFReal 0 1 (b j) * q {j} b :=
    ((hF1' j).1 b).deriv
  have hF1cont (j : Fin m) : Continuous (F1 j) := by
    rw [show F1 j = (fun b => gaussianPDFReal 0 1 (b j) * q {j} b) from funext (hF1 j)]
    exact (hF1' j).2
  let O (j : Fin m) := (S {j}).orthogonal
  let J (j : Fin m) := {a : Fin m // a ≠ j}
  let v (j : Fin m) (a : J j) : Support r := (O j).starProjection (u a)
  have hP (j : Fin m) (w : Support r) :
      (O j).starProjection w = w - Inner.inner ℝ (u j) w • u j := by
    change (S {j}).orthogonal.starProjection w = _
    rw [hS1, Submodule.starProjection_orthogonal]
    change w - (ℝ ∙ u j).starProjection w = _
    rw [Submodule.starProjection_singleton]
    simp [hu]
  have hvi (j : Fin m) : LinearIndependent ℝ (v j) := by
    apply Fintype.linearIndependent_iff.2
    intro c hc a
    let w : Support r := ∑ k : J j, c k • u k
    have hw : (O j).starProjection w = 0 := by
      simpa [w, v, map_sum] using hc
    let t : ℝ := Inner.inner ℝ (u j) w
    have heq : w = t • u j := by
      rw [hP] at hw
      exact sub_eq_zero.mp hw
    let d (k : Fin m) : ℝ := if hk : k ≠ j then c ⟨k, hk⟩ else -t
    have hd (k : J j) : d k = c k := dif_pos k.property
    have hsum : (∑ k : Fin m, d k • u k) = 0 := by
      rw [← Finset.sum_erase_add Finset.univ (fun k : Fin m => d k • u k)
        (Finset.mem_univ j)]
      rw [Finset.sum_subtype (Finset.univ.erase j) (p := fun k : Fin m => k ≠ j)
        (by simp)]
      simp only [hd, show d j = -t from dif_neg (not_not_intro rfl)]
      change w + (-t) • u j = 0
      rw [heq, neg_smul, add_neg_cancel]
    rw [← hd a]
    exact Fintype.linearIndependent_iff.mp hli d hsum a
  let R (j : Fin m) (d : J j → ℝ) : ℝ :=
    (standardLaw r).real {w | ∀ a : J j, Inner.inner ℝ (v j a) w ≤ d a}
  let T (j : Fin m) (b : Fin m → ℝ) (a : J j) : ℝ := b a - rho j a * b j
  let K (j : Fin m) (a : J j) : Submodule ℝ (Support r) := ℝ ∙ v j a
  let σ (j : Fin m) (a : J j) : ℝ := ‖v j a‖
  let c (j : Fin m) (a : J j) (s : ℝ) : Support r := (s / σ j a ^ 2) • v j a
  let D (j : Fin m) (a : J j) (d : J j → ℝ) : ℝ :=
    (gaussianPDFReal 0 1 (d a / σ j a) / σ j a) *
      (Measure.map (K j a).orthogonal.starProjection (standardLaw r)).real
        {h | ∀ k : J j, k ≠ a → Inner.inner ℝ (v j k) (c j a (d a) + h) < d k}
  have hD (j : Fin m) (a : J j) :
      (∀ d, HasDerivAt (fun t : ℝ => R j (Function.update d a t)) (D j a d) (d a)) ∧
      Continuous (D j a) := gaussian_single_face_endpoint_9cbe570b r hr (v j) (hvi j) a
  have hR (j : Fin m) := has_f_deriv_at_of_continuous_update_partials_af868217
    (R j) (D j) (fun a => (hD j a).2) (fun d a => (hD j a).1 d)
  have hF := has_f_deriv_at_of_continuous_update_partials_af868217
    F F1 hF1cont (fun b j => by rw [hF1]; exact (hF1' j).1 b)
  letI : IsProbabilityMeasure (standardLaw r) := by
    unfold standardLaw
    letI : IsProbabilityMeasure (_root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r) := by
      unfold _root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi
      infer_instance
    apply Measure.isProbabilityMeasure_map
    exact (PiLp.continuous_toLp 2 (fun _ : Fin r => ℝ)).measurable.aemeasurable
  have hq1 (j : Fin m) (b : Fin m → ℝ) : q {j} b = R j (T j b) := by
    let A : Set (Support r) := {h | ∀ a : Fin m, a ∉ ({j} : Finset (Fin m)) →
      Inner.inner ℝ (u a) (z {j} b + h) < b a}
    have hA : A = ⋂ a : J j, {h | Inner.inner ℝ (u a) (z {j} b + h) < b a} := by
      ext h
      simp only [A, Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_singleton]
      exact ⟨fun e a => e a a.property, fun e a ha => e ⟨a, ha⟩⟩
    have hmA : MeasurableSet A := by
      rw [hA]
      apply MeasurableSet.iInter
      intro a
      exact measurableSet_lt (continuous_const.inner (continuous_const.add continuous_id)).measurable
        measurable_const
    change (Measure.map (O j).starProjection (standardLaw r)).real A = _
    rw [Measure.real, Measure.map_apply (O j).starProjection.continuous.measurable hmA]
    have hpre : (O j).starProjection ⁻¹' A =
        {w | ∀ a : J j, Inner.inner ℝ (v j a) w < T j b a} := by
      ext w
      rw [hA]
      simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_setOf_eq, hz1, inner_add_right,
        real_inner_smul_right]
      apply forall_congr'
      intro a
      have hproj : Inner.inner ℝ (u a) ((O j).starProjection w) = Inner.inner ℝ (v j a) w :=
        ((O j).inner_starProjection_left_eq_right (u a) w).symm
      rw [hproj, real_inner_comm (u j) (u a)]
      change b j * rho j a + Inner.inner ℝ (v j a) w < b a ↔
        Inner.inner ℝ (v j a) w < b a - rho j a * b j
      rw [mul_comm (b j)]
      constructor <;> intro h <;> linarith
    rw [hpre]
    let d := T j b
    let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    let d' (n : ℕ) (a : J j) := d a - e n
    let B (n : ℕ) : Set (Support r) := {w | ∀ a : J j, Inner.inner ℝ (v j a) w ≤ d' n a}
    have he : Filter.Tendsto e Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hB : (⋃ n, B n) = {w | ∀ a : J j, Inner.inner ℝ (v j a) w < d a} := by
      ext w
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      constructor
      · rintro ⟨n, hn⟩ a
        have hp : 0 < e n := by dsimp [e]; positivity
        exact (hn a).trans_lt (sub_lt_self _ hp)
      · intro hw
        have hEventually : ∀ᶠ n : ℕ in Filter.atTop, ∀ a : J j,
            e n < d a - Inner.inner ℝ (v j a) w :=
          Filter.eventually_all.2 (fun a => he.eventually_lt_const (sub_pos.mpr (hw a)))
        obtain ⟨n, hn⟩ := hEventually.exists
        exact ⟨n, fun a => le_of_lt (lt_sub_comm.mp (hn a))⟩
    have hmono : Monotone B := by
      intro n k hnk w hw a
      have hnk' : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnk
      have hne : e k ≤ e n := one_div_le_one_div_of_le (by positivity) (by linarith)
      exact (hw a).trans (sub_le_sub_left hne _)
    have hacc (n : ℕ) : Set.accumulate B n = B n := by
      ext w
      simp only [Set.accumulate, Set.mem_iUnion]
      exact ⟨fun ⟨k, hk, hw⟩ => hmono hk hw, fun hw => ⟨n, le_rfl, hw⟩⟩
    have hlim := tendsto_measure_iUnion_accumulate (μ := standardLaw r) (f := B)
    simp only [hacc] at hlim
    have hlim' := (ENNReal.continuousAt_toReal (measure_ne_top (standardLaw r) (⋃ n, B n))).tendsto.comp hlim
    have hdlim : Filter.Tendsto d' Filter.atTop (nhds d) := by
      apply tendsto_pi_nhds.mpr
      intro a
      simpa [d'] using he.const_sub (d a)
    have hrlim := ((hR j).2.2.continuous.tendsto d).comp hdlim
    rw [← hB]
    exact tendsto_nhds_unique hlim' hrlim
  have hF1R (j : Fin m) (b : Fin m → ℝ) :
      F1 j b = gaussianPDFReal 0 1 (b j) * R j (T j b) := by rw [hF1, hq1]
  let TL (j : Fin m) : (Fin m → ℝ) →L[ℝ] (J j → ℝ) :=
    ContinuousLinearMap.pi (fun a : J j =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) (a : Fin m)) -
        rho j a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j)
  have hTL (j : Fin m) : (TL j : (Fin m → ℝ) → (J j → ℝ)) = T j := rfl
  have hpdf (s : ℝ) : gaussianPDFReal 0 1 s =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s ^ 2) / 2) := by
    rw [gaussianPDFReal_def]
    norm_num
  have hF1diff (j : Fin m) : ContDiff ℝ 1 (F1 j) := by
    rw [show F1 j = (fun b => gaussianPDFReal 0 1 (b j) * R j (T j b)) from funext (hF1R j)]
    apply ContDiff.mul
    · simp only [hpdf]
      fun_prop
    · rw [← hTL]
      exact (hR j).2.2.comp (TL j).contDiff
  have hC2 : ContDiff ℝ 2 F := by
    apply (contDiff_succ_iff_fderiv (n := 1)).2
    refine ⟨(fun b => (hF.1 b).differentiableAt), (by simp), ?_⟩
    have heq : fderiv ℝ F = fun b => ∑ j : Fin m,
        F1 j b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j :=
      funext (fun b => (hF.1 b).fderiv)
    rw [heq]
    exact ContDiff.sum (fun j _ => (hF1diff j).smul contDiff_const)
  have hF2R (j : Fin m) (a : J j) (b : Fin m → ℝ) :
      F2 j a b = gaussianPDFReal 0 1 (b j) * D j a (T j b) := by
    have hTupd (t : ℝ) : T j (Function.update b a t) =
        Function.update (T j b) a (t - rho j a * b j) := by
      funext k
      by_cases h : k = a
      · subst k
        simp [T, Function.update_of_ne (Ne.symm a.property)]
      · have hk : (k : Fin m) ≠ a := fun e => h (Subtype.ext e)
        simp [T, Function.update_of_ne hk, Function.update_of_ne h,
          Function.update_of_ne (Ne.symm a.property)]
    have heq : (fun t : ℝ => F1 j (Function.update b a t)) =
        (fun t : ℝ => gaussianPDFReal 0 1 (b j) *
          R j (Function.update (T j b) a (t - rho j a * b j))) := by
      funext t
      rw [hF1R, hTupd, Function.update_of_ne (Ne.symm a.property)]
    change deriv (fun t : ℝ => F1 j (Function.update b a t)) (b a) = _
    rw [heq]
    have hd := ((hD j a).1 (T j b)).comp (b a) ((hasDerivAt_id (b a)).sub_const (rho j a * b j))
    simpa [Function.comp_def, T] using (hd.const_mul (gaussianPDFReal 0 1 (b j))).deriv
  have hdiag (j : Fin m) (b : Fin m → ℝ) :
      F2 j j b = -(b j) * F1 j b - ∑ l ∈ Finset.univ.erase j, rho j l * F2 j l b := by
    let d : J j → ℝ := fun a => -rho j a
    have hpath (t : ℝ) : T j (Function.update b j t) = T j b + (t - b j) • d := by
      funext a
      change Function.update b j t a - rho j a * Function.update b j t j =
        b a - rho j a * b j + (t - b j) * (-rho j a)
      rw [Function.update_of_ne a.property, Function.update_self]
      ring
    have hpath' : HasDerivAt (fun t : ℝ => T j (Function.update b j t)) d (b j) := by
      simp only [hpath]
      have hh := (((hasDerivAt_id (b j)).sub_const (b j)).smul_const (F := J j → ℝ) d).const_add (T j b)
      rw [one_smul] at hh
      exact hh
    have hpos : T j (Function.update b j (b j)) = T j b := by simp [hpath]
    have hR' := (hR j).1 (T j b)
    have hR'' : HasDerivAt (fun t : ℝ => R j (T j (Function.update b j t)))
        (∑ a : J j, D j a (T j b) * (-rho j a)) (b j) := by
      have hh := (show HasFDerivAt (R j) _ (T j (Function.update b j (b j))) by rw [hpos]; exact hR').comp_hasDerivAt (b j) hpath'
      simpa [Function.comp_def, ContinuousLinearMap.sum_apply, d] using hh
    have hGauss : HasDerivAt (gaussianPDFReal 0 1) (-(b j) * gaussianPDFReal 0 1 (b j)) (b j) := by
      have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * b j) (b j) := by
        simpa using (hasDerivAt_id (b j)).pow 2
      have hexp : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-(b j)) (b j) := by
        convert hpow.neg.div_const 2 using 1 <;> ring
      have hh := hexp.exp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹)
      rw [show gaussianPDFReal 0 1 = (fun s : ℝ =>
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s ^ 2) / 2)) from funext hpdf]
      convert hh using 1 <;> ring
    have heq : (fun t : ℝ => F1 j (Function.update b j t)) =
        (fun t => gaussianPDFReal 0 1 t * R j (T j (Function.update b j t))) := by
      funext t
      rw [hF1R, Function.update_self]
    change deriv (fun t : ℝ => F1 j (Function.update b j t)) (b j) = _
    rw [heq]
    change deriv (gaussianPDFReal 0 1 * (fun t => R j (T j (Function.update b j t)))) (b j) = _
    rw [(hGauss.mul hR'').deriv, hpos, hF1R]
    rw [Finset.sum_subtype (Finset.univ.erase j) (p := fun k : Fin m => k ≠ j) (by simp)]
    simp only [hF2R, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro a _
      ring
  have hgeom (j : Fin m) (a : J j) (b : Fin m → ℝ) :
      z {j, (a : Fin m)} b = b j • u j + c j a (T j b a) ∧
      σ j a = Real.sqrt (1 - (rho j a) ^ 2) ∧
      ‖z {j, (a : Fin m)} b‖ ^ 2 = (b j) ^ 2 + (T j b a / σ j a) ^ 2 ∧
      (∀ w : Support r, (O j).starProjection ((K j a).orthogonal.starProjection w) =
        (S {j, (a : Fin m)}).orthogonal.starProjection w) := by
    let I : Finset (Fin m) := {j, (a : Fin m)}
    have hmem (i : Fin m) (hi : i ∈ I) : u i ∈ S I :=
      Submodule.mem_span_of_mem ⟨i, hi, rfl⟩
    have hj : u j ∈ S I := hmem j (by simp [I])
    have ha : u a ∈ S I := hmem a (by simp [I])
    have huj : u j ∈ S {j} := Submodule.mem_span_of_mem ⟨j, by simp, rfl⟩
    have hvO : v j a ∈ O j := (O j).starProjection_apply_mem (u a)
    have hvS : v j a ∈ S I := by
      change (O j).starProjection (u a) ∈ S I
      rw [hP]
      exact (S I).sub_mem ha ((S I).smul_mem _ hj)
    have horth : Inner.inner ℝ (u j) (v j a) = 0 :=
      (Submodule.mem_orthogonal (S {j}) _).1 hvO _ huj
    have hvself : Inner.inner ℝ (v j a) (v j a) = Inner.inner ℝ (u a) (v j a) := by
      change Inner.inner ℝ ((O j).starProjection (u a)) (v j a) = _
      rw [(O j).inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hvO]
    have hs : 0 < σ j a := norm_pos_iff.mpr (LinearIndependent.ne_zero a (hvi j))
    have hsq : σ j a ^ 2 = 1 - (rho j a) ^ 2 := by
      calc
        σ j a ^ 2 = Inner.inner ℝ (u a) (v j a) := by
          rw [← hvself, real_inner_self_eq_norm_sq]
        _ = 1 - (rho j a) ^ 2 := by
          change Inner.inner ℝ (u a) ((O j).starProjection (u a)) = _
          rw [hP, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
            real_inner_comm (u j) (u a)]
          change (1 : ℝ) ^ 2 - rho j a * rho j a = _
          ring
    have hz : z I b = b j • u j + c j a (T j b a) := by
      symm
      apply (hcenter I b).2
      refine ⟨(S I).add_mem ((S I).smul_mem _ hj) ((S I).smul_mem _ hvS), ?_⟩
      intro i hi
      have hi' : i = j ∨ i = (a : Fin m) := by simpa [I] using hi
      change Inner.inner ℝ (u i) (b j • u j + c j a (T j b a)) = b i
      rcases hi' with hi' | hi'
      · rw [hi']
        simp [c, inner_add_right, real_inner_smul_right, hu, horth]
      · rw [hi']
        change Inner.inner ℝ (u a) (b j • u j + (T j b a / σ j a ^ 2) • v j a) = b a
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm (u j) (u a), ← hvself, real_inner_self_eq_norm_sq]
        change b j * rho j a + (T j b a / σ j a ^ 2) * σ j a ^ 2 = b a
        rw [div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
        dsimp [T]
        ring
    refine ⟨hz, ?_, ?_, ?_⟩
    · rw [← hsq, Real.sqrt_sq hs.le]
    · rw [hz, norm_add_sq_real]
      have h0 : Inner.inner ℝ (b j • u j) (c j a (T j b a)) = 0 := by
        simp [c, real_inner_smul_left, real_inner_smul_right, horth]
      rw [h0]
      simp only [c, norm_smul, Real.norm_eq_abs, hu, mul_one, mul_zero, add_zero,
        mul_pow, sq_abs, ← show σ j a = ‖v j a‖ from rfl]
      field_simp
    · intro w
      let y := (O j).starProjection ((K j a).orthogonal.starProjection w)
      have hy : y ∈ (S I).orthogonal := by
        apply hspan I
        intro i hi
        have hi' : i = j ∨ i = (a : Fin m) := by simpa [I] using hi
        rcases hi' with hi' | hi'
        · rw [hi']
          exact (Submodule.mem_orthogonal (S {j}) _).1
            ((O j).starProjection_apply_mem _) _ huj
        · rw [hi']
          change Inner.inner ℝ (u a) ((O j).starProjection ((K j a).orthogonal.starProjection w)) = 0
          rw [← (O j).inner_starProjection_left_eq_right]
          have hva : v j a ∈ K j a := Submodule.mem_span_of_mem (by simp)
          exact (Submodule.mem_orthogonal (K j a) _).1
            ((K j a).orthogonal.starProjection_apply_mem w) _ hva
      have hKS : K j a ≤ S I := by
        apply Submodule.span_le.2
        simpa [K] using hvS
      have hw : w - y ∈ S I := by
        have hK : (K j a).starProjection w ∈ S I := hKS ((K j a).starProjection_apply_mem w)
        rw [show y = (K j a).orthogonal.starProjection w -
            Inner.inner ℝ (u j) ((K j a).orthogonal.starProjection w) • u j from hP j _,
          Submodule.starProjection_orthogonal]
        change w - ((w - (K j a).starProjection w) -
          Inner.inner ℝ (u j) (w - (K j a).starProjection w) • u j) ∈ S I
        rw [show w - ((w - (K j a).starProjection w) -
            Inner.inner ℝ (u j) (w - (K j a).starProjection w) • u j) =
            (K j a).starProjection w + Inner.inner ℝ (u j) (w - (K j a).starProjection w) • u j by abel]
        exact (S I).add_mem hK ((S I).smul_mem _ hj)
      have hP0 : (S I).orthogonal.starProjection (w - y) = 0 :=
        ((S I).orthogonal.starProjection_apply_eq_zero_iff).2 (by
          rw [Submodule.orthogonal_orthogonal]; exact hw)
      rw [map_sub, Submodule.starProjection_eq_self_iff.2 hy] at hP0
      exact (sub_eq_zero.mp hP0).symm
  have hq2 (j : Fin m) (a : J j) (b : Fin m → ℝ) :
      (Measure.map (K j a).orthogonal.starProjection (standardLaw r)).real
        {h | ∀ k : J j, k ≠ a → Inner.inner ℝ (v j k) (c j a (T j b a) + h) < T j b k} =
        q {j, (a : Fin m)} b := by
    let I : Finset (Fin m) := {j, (a : Fin m)}
    let y := c j a (T j b a)
    let A : Set (Support r) := {h | ∀ k : J j, k ≠ a → Inner.inner ℝ (v j k) (y + h) < T j b k}
    let B : Set (Support r) := {h | ∀ k : Fin m, k ∉ I → Inner.inner ℝ (u k) (z I b + h) < b k}
    have hA : A = ⋂ k : {k : J j // k ≠ a}, {h | Inner.inner ℝ (v j k) (y + h) < T j b k} := by
      ext h
      simp only [A, Set.mem_setOf_eq, Set.mem_iInter]
      exact ⟨fun f k => f k k.property, fun f k hk => f ⟨k, hk⟩⟩
    have hB : B = ⋂ k : {k : Fin m // k ∉ I}, {h | Inner.inner ℝ (u k) (z I b + h) < b k} := by
      ext h
      simp only [B, Set.mem_setOf_eq, Set.mem_iInter]
      exact ⟨fun f k => f k k.property, fun f k hk => f ⟨k, hk⟩⟩
    have hmA : MeasurableSet A := by
      rw [hA]
      apply MeasurableSet.iInter
      intro k
      exact measurableSet_lt (continuous_const.inner (continuous_const.add continuous_id)).measurable measurable_const
    have hmB : MeasurableSet B := by
      rw [hB]
      apply MeasurableSet.iInter
      intro k
      exact measurableSet_lt (continuous_const.inner (continuous_const.add continuous_id)).measurable measurable_const
    change (Measure.map (K j a).orthogonal.starProjection (standardLaw r)).real A =
      (Measure.map (S I).orthogonal.starProjection (standardLaw r)).real B
    rw [Measure.real, Measure.real,
      Measure.map_apply (K j a).orthogonal.starProjection.measurable hmA,
      Measure.map_apply (S I).orthogonal.starProjection.measurable hmB]
    have hy : (O j).starProjection y = y := by
      apply Submodule.starProjection_eq_self_iff.2
      exact (O j).smul_mem _ ((O j).starProjection_apply_mem (u a))
    have hineq (w : Support r) (k : J j) :
        Inner.inner ℝ (v j k) (y + (K j a).orthogonal.starProjection w) < T j b k ↔
          Inner.inner ℝ (u k) (z I b + (S I).orthogonal.starProjection w) < b k := by
      have hp := (hgeom j a b).2.2.2 w
      have hz := (hgeom j a b).1
      change z I b = b j • u j + y at hz
      change (O j).starProjection ((K j a).orthogonal.starProjection w) =
        (S I).orthogonal.starProjection w at hp
      change Inner.inner ℝ ((O j).starProjection (u k)) _ < _ ↔ _
      have hright : Inner.inner ℝ (u k) (z I b + (S I).orthogonal.starProjection w) =
          b j * rho j k + Inner.inner ℝ (u k) (y + (S I).orthogonal.starProjection w) := by
        rw [hz, add_assoc, inner_add_right, real_inner_smul_right, real_inner_comm (u j) (u k)]
      rw [(O j).inner_starProjection_left_eq_right, map_add, hy, hp, hright]
      change Inner.inner ℝ (u k) (y + (S I).orthogonal.starProjection w) < b k - rho j k * b j ↔
        b j * rho j k + Inner.inner ℝ (u k) (y + (S I).orthogonal.starProjection w) < b k
      rw [mul_comm (b j)]
      constructor <;> intro h <;> linarith
    have hpre : (K j a).orthogonal.starProjection ⁻¹' A = (S I).orthogonal.starProjection ⁻¹' B := by
      ext w
      simp only [Set.mem_preimage, A, B, Set.mem_setOf_eq, hineq]
      constructor
      · intro h k hk
        have hk' : k ≠ j ∧ k ≠ (a : Fin m) := by simpa [I] using hk
        exact h ⟨k, hk'.1⟩ (fun he => hk'.2 (congrArg Subtype.val he))
      · intro h k hk
        apply h k
        have hk' : (k : Fin m) ≠ (a : Fin m) := fun he => hk (Subtype.ext he)
        simpa [I] using And.intro k.property hk'
    rw [hpre]
  have hmix (b : Fin m → ℝ) (j l : Fin m) (hjl : j ≠ l) :
      F2 j l b = (((2 * Real.pi)⁻¹ * Real.exp (-(‖z {j, l} b‖ ^ 2) / 2)) /
        Real.sqrt (1 - (rho j l) ^ 2)) * q {j, l} b := by
    let a : J j := ⟨l, hjl.symm⟩
    obtain ⟨_, hs, hn, _⟩ := hgeom j a b
    rw [hF2R j a b]
    change gaussianPDFReal 0 1 (b j) * ((gaussianPDFReal 0 1 (T j b a / σ j a) / σ j a) * _) = _
    rw [hq2 j a b, ← hs, hn]
    simp only [hpdf]
    have hE : -(b j ^ 2 + (T j b a / σ j a) ^ 2) / 2 =
        -(b j ^ 2) / 2 + -((T j b a / σ j a) ^ 2) / 2 := by ring
    rw [hE, Real.exp_add]
    have hC : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
      have hp : 0 < 2 * Real.pi := by positivity
      have hsq := Real.sq_sqrt hp.le
      have hn : Real.sqrt (2 * Real.pi) ≠ 0 := by
        intro h
        rw [h] at hsq
        norm_num at hsq
      calc
        _ = ((Real.sqrt (2 * Real.pi)) ^ 2)⁻¹ := by field_simp
        _ = _ := by rw [hsq]
    rw [← hC]
    ring
  refine ⟨hC2, fun b I _ => hcenter I b, ?_, ?_⟩
  · intro b j
    refine ⟨hF1 j b, ?_, ?_⟩
    · rw [hF1]
      exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) measureReal_nonneg
    · exact hdiag j b
  · intro b j l hjl
    refine ⟨hmix b j l hjl, ?_, ?_⟩
    · rw [hmix b j l hjl]
      exact mul_nonneg (by positivity) measureReal_nonneg
    · have hrho : rho l j = rho j l := real_inner_comm (u j) (u l)
      rw [hmix b j l hjl, hmix b l j hjl.symm, hrho, Finset.pair_comm l j]
  /- @proof-region region.target-node.session.f0619d16eb1da40a end -/

end

end Statlib.Imported

